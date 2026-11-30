-- Prove2me | solution 1 for P2M_GlobalTheory_TorsionForm_FlatAcyc_fderiv_comp_snd_apply__04b1a561fc7e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:48:36.769577+00:00
-- url     : https://prove2.me/submissions/50891f76-6d61-40a3-a25f-9cf631441b52

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperator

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
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [SMul ℂ W]
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {F : (Fin g → ℂ) → W} {b : E} {z : Fin g → ℂ}
    (hF : DifferentiableAt ℝ F z) (v : Pt E g) :
    fderiv ℝ (fun P : Pt E g => F P.2) (b, z) v = fderiv ℝ F z v.2 := by
  have : HasFDerivAt (fun P : Pt E g => F P.2)
      ((fderiv ℝ F z).comp (ContinuousLinearMap.snd ℝ E (Fin g → ℂ))) (b, z) :=
    hF.hasFDerivAt.comp (b, z) hasFDerivAt_snd
  rw [this.fderiv]; rfl
end GlobalTheory.TorsionForm.FlatAcyc
