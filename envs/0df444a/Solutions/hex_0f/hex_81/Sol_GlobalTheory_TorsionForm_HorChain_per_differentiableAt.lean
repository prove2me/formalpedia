-- Prove2me | solution 1 for GlobalTheory.TorsionForm.HorChain.per_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:27:02.038308+00:00
-- url     : https://prove2.me/submissions/93786868-48de-4a6d-bbc9-1b42eb181f48

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_78.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.HorChain
namespace GlobalTheory.TorsionForm.HorChain
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (x : Fl g) (b : E)
    (hτ : ∀ i j, DifferentiableAt ℂ (fun b => τ b i j) b) :
    DifferentiableAt ℂ (fun b => per (τ b) x) b := by
  rw [differentiableAt_pi]
  intro i
  simp only [per, Pi.add_apply, Matrix.vecMul, dotProduct]
  apply DifferentiableAt.add _ (differentiableAt_const _)
  apply DifferentiableAt.fun_sum
  intro j _
  exact (differentiableAt_const _).mul (hτ j i)
end GlobalTheory.TorsionForm.HorChain
