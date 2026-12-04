-- Prove2me | solution 1 for GlobalTheory.WhitBump.Shear.det_lin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:40:56.519381+00:00
-- url     : https://prove2.me/submissions/6e97143c-5e9f-401d-bdeb-8ed0f8bd5774

import Mathlib
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_79.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTranslationMeasurePreserving
import Theorems.hex_fe.hex_2e.Thm_GlobalTheory_WhitBump_Shear_det_eq_one_of_isNilpotent_sub_one
import Theorems.hex_e9.hex_bd.Thm_GlobalTheory_WhitBump_Shear_isNilpotent_lin_sub_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WhitBump GlobalTheory.WhitBump.Shear
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem solution {u : Matrix (Fin n) (Fin n) (Cinf E)} (hl : ∀ i j, j < i → u i j = 0)
    (hd : ∀ i, u i i = 1) : LinearMap.det (lin u) = 1 := by
  exact det_eq_one_of_isNilpotent_sub_one _ (isNilpotent_lin_sub_one hl hd)
