-- Prove2me | Definitions.hex_6f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeAverageIsWave
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeAverageIsWave
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:21:07.778788+00:00
-- url     : https://prove2.me/theorems/6fc5cf88-9293-52da-91ae-42bef1b2716f
-- title:
--   Wave Time Average Is Wave
-- statement:
--   Definitions and structural lemmas for Wave Time Average Is Wave, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveTimeAverageIsWave.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d3.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenInvertibleMatrices
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
import Definitions.hex_fe.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeReversal
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_7e.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniqOfWaveSpeed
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
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveMult.WaveAvg
section Generic
variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
end Generic
section Ops
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
def av (g : ℝ → ℝ) (U : ℝ → Mat n → V) : ℝ → Mat n → V :=
  fun t x => ∫ s, (g s : ℂ) • U (t + s) x
def JS (U : ℝ → Mat n → V) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry U) (Set.univ ×ˢ GLs n)
variable [CompleteSpace V]
def Good (L : (Mat n → V) → (Mat n → V)) : Prop :=
  (∀ U, JS U → JS fun s => L (U s)) ∧
    (∀ f f', Set.EqOn f f' (GLs n) → Set.EqOn (L f) (L f') (GLs n)) ∧
    ∀ (U : ℝ → Mat n → V) (g : ℝ → ℝ) (T : ℝ), JS U → IsBump g T → ∀ t, ∀ x ∈ GLs n,
      L (av g U t) x = av g (fun s => L (U s)) t x
end Ops
end GlobalTheory.CompanionTheory.WaveMult.WaveAvg


