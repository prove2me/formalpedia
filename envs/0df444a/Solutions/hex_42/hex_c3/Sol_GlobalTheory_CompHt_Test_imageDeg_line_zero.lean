-- Prove2me | solution 1 for GlobalTheory.CompHt.Test.imageDeg_line_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:57:05.88526+00:00
-- url     : https://prove2.me/submissions/3129671b-0490-43b6-b685-300a85e3a9aa

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero
import Theorems.hex_0e.hex_f2.Thm_GlobalTheory_CompHt_Test_not_isChowFormInt_line_zero
import Theorems.hex_29.hex_57.Thm_GlobalTheory_CompHt_imageDeg_pos_iff
import Theorems.hex_55.hex_ec.Thm_GlobalTheory_CompHt_imageIdeal_std
import Theorems.hex_65.hex_40.Thm_GlobalTheory_CompHt_isChowFormInt_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.Test
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt GlobalTheory.CompHt
open scoped ENNReal
namespace GlobalTheory.CompHt.Test
theorem _root_.solution : imageDeg (stdPoint 2) 0 = 0 := by
  by_contra h
  obtain ⟨N, b, f, hf⟩ := (imageDeg_pos_iff _ 0).1 (Nat.pos_of_ne_zero h)
  have hf' := isChowFormInt_basis _ b (Pi.basisFun ℚ (Fin 2)) hf
  rw [imageIdeal_std] at hf'
  exact not_isChowFormInt_line_zero hf'
end GlobalTheory.CompHt.Test
