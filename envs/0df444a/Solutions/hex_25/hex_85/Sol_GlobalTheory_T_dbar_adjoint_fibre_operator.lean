-- Prove2me | solution 1 for GlobalTheory.T.dbar_adjoint_fibre_operator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:09.533133+00:00
-- url     : https://prove2.me/submissions/4aa6d264-6e77-44df-ac66-3802c7f58349

import Mathlib
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperator
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_5d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperatorStatement
import Theorems.hex_e8.hex_c1.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbarV_add_dbarAdj_const_eq_fibreOp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (b : E) (z : Fin g → ℂ)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : Differentiable ℝ f)
    (hh : DifferentiableAt ℝ h (b, z)) (hpos : 0 < h (b, z)),
    dbarV (fun P : Pt E g => f P.2) (b, z) + dbarAdj τ h (fun P : Pt E g => f P.2) (b, z) =
      fibreOp ((2 : ℂ) • imPart τ b) (fun z' => (Real.log (h (b, z')) : ℂ)) f z := by
  first | exact @GlobalTheory.TorsionForm.FlatAcyc.dbarV_add_dbarAdj_const_eq_fibreOp | exact GlobalTheory.TorsionForm.FlatAcyc.dbarV_add_dbarAdj_const_eq_fibreOp | (intros; apply GlobalTheory.TorsionForm.FlatAcyc.dbarV_add_dbarAdj_const_eq_fibreOp <;> assumption)
end _root_.GlobalTheory.T
