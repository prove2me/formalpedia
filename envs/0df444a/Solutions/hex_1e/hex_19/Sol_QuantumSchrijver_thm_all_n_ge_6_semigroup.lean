-- Prove2me | solution 1 for QuantumSchrijver.thm_all_n_ge_6_semigroup
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:46:53.38347+00:00
-- url     : https://prove2.me/submissions/b8a8733c-ba99-4bd2-8c5e-ccebb040551d

theorem solution : ∀ n : Nat, 6 ≤ n →
    ∃ a b c d : Nat, 4 * a + 6 * b + 7 * c + 9 * d = n
  | 6, _ => ⟨0, 1, 0, 0, rfl⟩
  | 7, _ => ⟨0, 0, 1, 0, rfl⟩
  | 8, _ => ⟨2, 0, 0, 0, rfl⟩
  | 9, _ => ⟨0, 0, 0, 1, rfl⟩
  | n + 10, _ => by
      obtain ⟨a, b, c, d, heq⟩ := solution (n + 6) (by omega)
      exact ⟨a + 1, b, c, d, by omega⟩
