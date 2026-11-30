-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_8_S4_involutions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:30:22.438452+00:00
-- url     : https://prove2.me/submissions/793c9dbb-5943-4eb0-b613-ad9b50d9da9f

import Mathlib

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 1000000

theorem solution :
    (∀ z : Equiv.Perm (Fin 4), z ≠ 1 → z ^ 2 = 1 →
      ∃ u : Equiv.Perm (Fin 4), u ≠ 1 ∧ u ^ 2 = 1 ∧ u ≠ z ∧ u * z = z * u ∧ Equiv.Perm.sign u = 1) ∧
    (∀ z : Equiv.Perm (Fin 4), z ^ 2 = 1 → Equiv.Perm.sign z = -1 →
      ∀ z' : Equiv.Perm (Fin 4), z' ^ 2 = 1 → Equiv.Perm.sign z' = -1 → z' * z = z * z' → z' ≠ z →
        (z * z') ≠ 1 ∧ (z * z') ^ 2 = 1 ∧ Equiv.Perm.sign (z * z') = 1 ∧
          (z * z') * z = z * (z * z') ∧ z * z' ≠ z) := by
  refine ⟨by decide +kernel, by decide +kernel⟩
