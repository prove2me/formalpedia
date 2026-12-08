-- Prove2me | solution 2 for Kyprianou.Ch04.bvNNRealFiniteAffineLeftCoercionV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:23.896394+00:00
-- url     : https://prove2.me/submissions/a1307f63-d6cd-47c8-913d-d1ff690de6bc

import Mathlib
open MeasureTheory Filter Set
set_option autoImplicit false
theorem solution {I : Type} (τ : I → NNReal) (j : I → ℝ) (a c : ℝ)
    (S : Finset I) (u : NNReal) :
    a + c * (u : ℝ) + (∑ i ∈ S, if (τ i : ℝ) < (u : ℝ) then j i else 0) =
      a + c * (u : ℝ) + ∑ i ∈ S, if τ i < u then j i else 0 := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
