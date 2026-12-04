-- Prove2me | solution 1 for GlobalTheory.KJInf.evalAt_mul_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:28:38.266615+00:00
-- url     : https://prove2.me/submissions/f56e8af7-c618-4e0b-b3a0-0db45e05aac6

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_00.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentities
import Theorems.hex_46.hex_a9.Thm_GlobalTheory_KJInf_evalAt_frDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KJInf
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.KJInf
theorem _root_.solution (y : ι → Matrix (Fin a) (Fin a) ℂ) (F : PY ι a) :
    evalAt y (F * ∏ τ, (frDet ℂ a τ : PY ι a)) = evalAt y F * ∏ τ, (y τ).det := by
  unfold evalAt
  rw [map_mul, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun τ _ => evalAt_frDet y τ
end GlobalTheory.KJInf
