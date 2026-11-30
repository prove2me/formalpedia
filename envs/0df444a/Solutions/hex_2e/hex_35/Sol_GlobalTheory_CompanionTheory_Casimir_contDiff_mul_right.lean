-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Casimir.contDiff_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:28:32.556891+00:00
-- url     : https://prove2.me/submissions/1dc2992e-a67d-4eb6-acf9-6079e61e7d54

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_7c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirOperatorFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Casimir
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.Casimir
theorem _root_.solution (X : Mat n) : ContDiff ℝ ∞ (fun g : Mat n => g * X) :=
  ((LinearMap.mulRight ℝ X).toContinuousLinearMap).contDiff
end GlobalTheory.CompanionTheory.Casimir
