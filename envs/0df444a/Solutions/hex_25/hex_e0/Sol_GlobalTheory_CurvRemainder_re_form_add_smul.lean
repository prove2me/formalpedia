-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.re_form_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:48:50.349436+00:00
-- url     : https://prove2.me/submissions/0f5ebd46-b0d7-4fab-bd5b-ef0e9ae6a175

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
import Theorems.hex_b6.hex_71.Thm_GlobalTheory_CurvRemainder_re_form_swap
import Theorems.hex_a2.hex_07.Thm_GlobalTheory_HermFrame_form_add_left
import Theorems.hex_bf.hex_be.Thm_GlobalTheory_HermFrame_form_add_right
import Theorems.hex_d2.hex_5e.Thm_GlobalTheory_HermFrame_form_smul_right
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]
namespace GlobalTheory.CurvRemainder
theorem _root_.solution {H : Matrix n n ℂ} (hH : H.PosSemidef) (Y v : n → ℂ) (c : ℂ) :
    (form H (Y + c • v) (Y + c • v)).re
      = (form H Y Y).re + 2 * (conj c * form H Y v).re + (form H (c • v) (c • v)).re := by
  have e1 : (form H (c • v) Y).re = (conj c * form H Y v).re := by
    rw [re_form_swap hH.isHermitian, form_smul_right]
  simp only [form_add_left, form_add_right, Complex.add_re]
  rw [e1, form_smul_right H c Y v]
  ring
end GlobalTheory.CurvRemainder
