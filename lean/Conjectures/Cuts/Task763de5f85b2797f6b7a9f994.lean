import Mathlib

theorem Conjectures.Cuts.Task763de5f85b2797f6b7a9f994 : (have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); ∀ (x2 : ℕ), (1 : ℕ) ≤ x2 → ((∃ (x4 : ℕ) (x5 : ℕ), x1 x4 ∧ x1 x5 ∧ x4 + x5 = (6 : ℕ) * x2 + (4 : ℕ)) ↔ x1 ((6 : ℕ) * x2 + (1 : ℕ)) ∨ ∃ (x4 : ℕ) (x5 : ℕ), x4 + x5 + (1 : ℕ) = x2 ∧ x1 ((6 : ℕ) * x4 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * x5 + (5 : ℕ)))) := by
  dsimp only
  intro n hn
  have residue (p : ℕ) (hp : Nat.Prime p) :
      p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5 := by
    by_cases h2 : p = 2
    · exact Or.inl h2
    by_cases h3 : p = 3
    · exact Or.inr (Or.inl h3)
    have hm2 : p % 2 ≠ 0 := by
      intro he
      have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero he
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · omega
      · exact h2 h.symm
    have hm3 : p % 3 ≠ 0 := by
      intro he
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero he
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · omega
      · exact h3 h.symm
    exact Or.inr (Or.inr (by omega))
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    have hpprime := hp.1
    have hqprime := hq.1
    have hp2 : p ≠ 2 := by
      intro h
      have hd : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Nat.dvd_prime hqprime).mp hd with he | he <;> omega
    have hq2 : q ≠ 2 := by
      intro h
      have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Nat.dvd_prime hpprime).mp hd with he | he <;> omega
    by_cases hp3 : p = 3
    · left
      have h : q = 6 * n + 1 := by omega
      simpa only [← h] using hq
    by_cases hq3 : q = 3
    · left
      have h : p = 6 * n + 1 := by omega
      simpa only [← h] using hp
    have rp := ((residue p hpprime).resolve_left hp2).resolve_left hp3
    have rq := ((residue q hqprime).resolve_left hq2).resolve_left hq3
    have hp5 : p % 6 = 5 := by omega
    have hq5 : q % 6 = 5 := by omega
    have ep : 6 * (p / 6) + 5 = p := by omega
    have eq : 6 * (q / 6) + 5 = q := by omega
    right
    exact ⟨p / 6, q / 6, by omega, by simpa only [ep] using hp,
      by simpa only [eq] using hq⟩
  · rintro (h | ⟨a, b, hab, ha, hb⟩)
    · have hthree : Nat.Prime 3 ∧ (3 + 2 : ℕ).primeFactorsList.length ≤ 2 := by
        have h5 : Nat.Prime 5 := by decide
        change Nat.Prime 3 ∧ (5 : ℕ).primeFactorsList.length ≤ 2
        rw [Nat.primeFactorsList_prime h5]
        decide
      exact ⟨3, 6 * n + 1, hthree, h, by omega⟩
    · exact ⟨6 * a + 5, 6 * b + 5, ha, hb, by omega⟩
