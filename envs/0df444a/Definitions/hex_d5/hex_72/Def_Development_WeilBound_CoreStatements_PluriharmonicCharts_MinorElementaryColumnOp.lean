-- Prove2me | Definitions.hex_d5.hex_72.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorElementaryColumnOp
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorElementaryColumnOp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T23:00:09.368359+00:00
-- url     : https://prove2.me/theorems/d572e777-43b2-506e-b98c-80dffb4d4678
-- title:
--   Minor Elementary Column Op
-- statement:
--   Definitions and structural lemmas for Minor Elementary Column Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorElementaryColumnOp.lean

import Mathlib
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Definitions.hex_ef.hex_69.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorCommutation
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.Xgp.W
local instance (priority := 2000) intAlg3 {Φ : Type} [Field Φ] : Algebra ℤ (RatFunc Φ) := Ring.toIntAlgebra _
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
section Minor
variable {R : Type} [CommRing R] {N j : ℕ}
variable {a b ca cb : Fin N}
end Minor
variable {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
  {τ : Ψ} {a b ca cb : Fin N} {k₀ : K}
end PositivityTheory.Xgp.W


