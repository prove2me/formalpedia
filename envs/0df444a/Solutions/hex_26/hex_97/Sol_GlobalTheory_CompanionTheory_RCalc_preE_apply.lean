-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.preE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:12:08.138198+00:00
-- url     : https://prove2.me/submissions/a4b9e40c-dd24-4488-9df9-b115bb6e7701

import Mathlib
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs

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
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution (φ : Mat n →L[ℝ] Mat n) (hφ : Set.MapsTo φ (GLs n) (GLs n)) (h : Sm n V) {g : Mat n} (hg : g ∈ GLs n) :
    (preE φ hφ h).1 g = h.1 (φ g) :=
  preF_apply φ hφ h hg
end GlobalTheory.CompanionTheory.RCalc
