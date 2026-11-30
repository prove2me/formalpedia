-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.fderiv_comp_clm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:14:10.172399+00:00
-- url     : https://prove2.me/submissions/1643d1c9-ad39-411b-920e-01f9bd289902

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
variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution {h : E → F} (A : E →L[ℝ] E) {g : E} (hd : DifferentiableAt ℝ h (A g)) (v : E) :
    fderiv ℝ (fun y => h (A y)) g v = fderiv ℝ h (A g) (A v) := by
  have := (hd.hasFDerivAt.comp g A.hasFDerivAt).fderiv
  have e : (fun y => h (A y)) = h ∘ A := rfl
  rw [e, this]; rfl
end GlobalTheory.CompanionTheory.RCalc
