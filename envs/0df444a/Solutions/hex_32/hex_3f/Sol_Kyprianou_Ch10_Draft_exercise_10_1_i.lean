-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_1_i
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:20:48.875183+00:00
-- url     : https://prove2.me/submissions/c4aa2f78-492e-4464-a550-ef2b6f467122

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_a9.hex_b0.Thm_Kyprianou_Ch10_Grey_no_zero_under_linear_mechanism_ceiling

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution : Kyprianou.Ch10.StageD1Certificates.certExercise10_1_i := by
  intro Ω m Y T c rate F _ hM hCd hY _ _ _ _ _ hψ x hx
  refine Kyprianou.Ch10.Grey.no_zero_under_linear_mechanism_ceiling Y T hM hCd hY c ?_ x hx
  intro θ
  rw [hψ]
  apply sub_le_self
  refine mul_nonneg rate.coe_nonneg (integral_nonneg fun z => ?_)
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg θ.coe_nonneg z.coe_nonneg)))
