-- Prove2me | Definitions.hex_b2.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightWordL2LaplacianBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightWordL2LaplacianBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T01:39:16.091052+00:00
-- url     : https://prove2.me/theorems/b26632a1-15c6-5c52-a652-c1ef3dd57f89
-- title:
--   Right Word L2 Laplacian Bound
-- statement:
--   Definitions and structural lemmas for Right Word L2 Laplacian Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightWordL2LaplacianBound.lean

import Mathlib
import Definitions.hex_8a.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSupportApplyClm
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
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.SobSecK
variable {n : ℕ}
section Words
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end Words
section HWords
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [MeasurableSpace (G n)] {μ : Measure (G n)}
end HWords
section Skew
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
end Skew
section Bracket
def cf (M : Mat n) (p : Ix n) : ℝ := if p.1 then (M p.2.1 p.2.2).re else (M p.2.1 p.2.2).im
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end Bracket
section HBracket
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [MeasurableSpace (G n)] {μ : Measure (G n)}
end HBracket
section Sections
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end Sections
section Powers
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
end Powers
section Main
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
end Main
end GlobalTheory.CompanionTheory.SobSecK


