-- Prove2me | Definitions.hex_df.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWave
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:19:32.82197+00:00
-- url     : https://prove2.me/theorems/dfaf1dfc-9c59-4c4d-b6c8-9c0cc0ada757
-- title:
--   Center Operator Preserves Wave
-- statement:
--   Definitions and structural lemmas for Center Operator Preserves Wave, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CenterOperatorPreservesWave.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdEqFderiv
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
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
namespace GlobalTheory.CompanionTheory.WaveMult.WaveZ
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
def Dt (U : ℝ → Mat n → V) : ℝ → Mat n → V := fun t x => deriv (fun s => U s x) t
def Good (Φ : (Mat n → V) → (Mat n → V)) : Prop :=
  ZJoint.Pres Φ ∧ (∀ F F' : Mat n → V, (∀ g ∈ GLs n, F g = F' g) → ∀ x ∈ GLs n, Φ F x = Φ F' x) ∧
    ∀ U : ℝ → Mat n → V, ContDiffOn ℝ ∞ (Function.uncurry U) (Set.univ ×ˢ GLs n) →
      ∀ (t : ℝ), ∀ g ∈ GLs n, deriv (fun s => Φ (U s) g) t = Φ (Dt U t) g
end GlobalTheory.CompanionTheory.WaveMult.WaveZ


