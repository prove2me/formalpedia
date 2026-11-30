-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.coe_toC0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:09:27.418435+00:00
-- url     : https://prove2.me/submissions/91982092-6707-4d62-be66-d614bd070a48

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
theorem _root_.solution {f : ℝ → ℂ} (h : Continuous f ∧ Tendsto f (cocompact ℝ) (𝓝 0)) : ⇑(toC0 f) = f := by
  unfold toC0
  rw [dif_pos h]
  rfl
end GlobalTheory.CompanionTheory.WaveFc.Asm
