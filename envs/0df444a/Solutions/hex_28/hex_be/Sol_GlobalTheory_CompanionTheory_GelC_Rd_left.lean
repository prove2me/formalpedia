-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelC.Rd_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:39:03.869808+00:00
-- url     : https://prove2.me/submissions/ecaccbb2-55b5-4d6a-869a-979c6877bcd3

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
import Theorems.hex_83.hex_c5.Thm_GlobalTheory_CompanionTheory_RCalc_differentiableAt_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
namespace GlobalTheory.CompanionTheory.GelC
theorem _root_.solution (X h : Mat n) (hh : h ∈ GLs n) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) {g : Mat n}
    (hg : g ∈ GLs n) : Rd X (fun y => f (h * y)) g = Rd X f (h * g) := by
  have h1 := ((differentiableAt_of_smooth hf (mul_mem hh hg)).hasFDerivAt.comp g (mulL h).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => f (h * y)) g = (fderiv ℝ f (h * g)).comp (mulL h) := h1
  show fderiv ℝ (fun y => f (h * y)) g (g * X) = fderiv ℝ f (h * g) (h * g * X)
  rw [h2, mul_assoc]
  rfl
end GlobalTheory.CompanionTheory.GelC
