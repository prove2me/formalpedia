-- Prove2me | Definitions.hex_5f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesPullback
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesPullback
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:57:00.928616+00:00
-- url     : https://prove2.me/theorems/5fb7cf19-42e7-5888-8e4c-f911713960bd
-- title:
--   Flag Cover Frames Pullback
-- statement:
--   Definitions and structural lemmas for Flag Cover Frames Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverFramesPullback.lean

import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_c1.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMinorSumFrameIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.CovGraph.StepExpr
section Minors
variable {R S : Type} [CommRing R] [CommRing S] {N : ℕ}
end Minors
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
end GlobalTheory.CompanionTheory.Ar.PB.CovGraph.StepExpr


