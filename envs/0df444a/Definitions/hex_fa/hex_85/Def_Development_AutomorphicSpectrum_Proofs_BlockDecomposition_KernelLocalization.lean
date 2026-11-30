-- Prove2me | Definitions.hex_fa.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelLocalization
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelLocalization
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:14:04.119594+00:00
-- url     : https://prove2.me/theorems/fa853f87-bedf-5d05-9d59-65ffb3fb5001
-- title:
--   Kernel Localization
-- statement:
--   Definitions and structural lemmas for Kernel Localization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelLocalization.lean

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_55.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivTwoSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff ZeroAtInfty InnerProductSpace
namespace GlobalTheory.CompanionTheory.WaveLoc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def step (r s : ℝ) : ℝ := Real.smoothTransition (r + 1 - s)
def cutAt (r : ℝ) (x y : Mat n) : ℝ := step r (lg (x⁻¹ * y))
def cutSec {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (r : ℝ) (x : Mat n) (f : Mat n → V) : Mat n → V :=
  fun y => ((cutAt r x y : ℝ) : ℂ) • f y
end GlobalTheory.CompanionTheory.WaveLoc


