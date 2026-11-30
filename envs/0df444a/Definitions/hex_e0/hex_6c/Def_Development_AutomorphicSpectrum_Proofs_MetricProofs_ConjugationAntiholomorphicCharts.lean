-- Prove2me | Definitions.hex_e0.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugationAntiholomorphicCharts
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugationAntiholomorphicCharts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:02:56.663627+00:00
-- url     : https://prove2.me/theorems/e06c932a-ddb5-45c0-8efb-741b020f88ea
-- title:
--   Conjugation Antiholomorphic Charts
-- statement:
--   Definitions and structural lemmas for Conjugation Antiholomorphic Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConjugationAntiholomorphicCharts.lean

import Mathlib
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_ff.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticOfImmersionCompositionStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Topology
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.Cj
section Helpers
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end Helpers
end GlobalTheory.CompanionTheory.Ar.PB.Cj


