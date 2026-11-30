-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.certified_answers_agree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:17:00.631687+00:00
-- url     : https://prove2.me/submissions/3d9ac1f4-f5d5-40d3-a496-a5e4f665dc78

import Mathlib
set_option autoImplicit false
theorem solution (J : ℕ) (cert : Fin J → Prop) (z : Fin J → ℤ) (count : ℤ)
    (hexact : ∀ j, cert j → z j = count) :
    (∀ j, cert j → (0 < z j ↔ 0 < count)) ∧
      (∀ j k, cert j → cert k → (0 < z j ↔ 0 < z k)) := by
  refine ⟨fun j hj => by rw [hexact j hj], fun j k hj hk => by rw [hexact j hj, hexact k hk]⟩
