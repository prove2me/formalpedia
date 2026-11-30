-- Prove2me | Definitions.hex_50.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WavePairingTimeSymmetry
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WavePairingTimeSymmetry
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:30:09.093042+00:00
-- url     : https://prove2.me/theorems/5043887d-dc31-58c6-b593-5d572b76b3bb
-- title:
--   Wave Pairing Time Symmetry
-- statement:
--   Definitions and structural lemmas for Wave Pairing Time Symmetry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WavePairingTimeSymmetry.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ab.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorAdjointStatement
import Definitions.hex_f5.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveCptBoundedTime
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
namespace GlobalTheory.CompanionTheory.WaveMult.WaveSymm
variable {n : ℕ}
section Int
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
end Int
section Time
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
def dt (a : ℝ → Mat n → V) : ℝ → Mat n → V := fun t y => deriv (fun s => a s y) t
def Sm (a : ℝ → Mat n → V) : Prop := ContDiffOn ℝ ∞ (Function.uncurry a) (Set.univ ×ˢ GLs n)
def Sp (a : ℝ → Mat n → V) : Prop := ∀ B : ℝ, ∃ R : ℝ, ∀ t, |t| ≤ B → ∀ y ∈ GLs n, R < lg y → a t y = 0
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
def Pr (a b : ℝ → Mat n → V) (t s : ℝ) : ℂ := ∫ y : G n, ⟪a t y.val, b s y.val⟫_ℂ ∂μ
end Time
section Gel
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end Gel
section Om
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [CompleteSpace V] [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
end Om
section Wave
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
end Wave
end GlobalTheory.CompanionTheory.WaveMult.WaveSymm


