-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.form_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:55.265028+00:00
-- url     : https://prove2.me/submissions/35942782-a8ab-4691-b25f-3a9f2499239a

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
import Theorems.hex_f3.hex_96.Thm_GlobalTheory_HermFrame_form_add
import Theorems.hex_63.hex_66.Thm_GlobalTheory_HermFrame_form_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]
namespace GlobalTheory.CurvRemainder
theorem _root_.solution (P₀ P : Matrix n n ℂ) (σ : ℝ) (x y : n → ℂ) :
    form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) x y
      = ((1 - σ : ℝ) : ℂ) * form P₀ x y + (σ : ℂ) * form P x y := by
  rw [form_add, form_smul, form_smul]
end GlobalTheory.CurvRemainder
