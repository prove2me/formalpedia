-- Prove2me | Definitions.hex_4f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetPosIffLinearIndependent
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetPosIffLinearIndependent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:48:13.2452+00:00
-- url     : https://prove2.me/theorems/4f7842aa-674d-5039-ada5-5568c88585c3
-- title:
--   Gram Det Pos Iff Linear Independent
-- statement:
--   Definitions and structural lemmas for Gram Det Pos Iff Linear Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GramDetPosIffLinearIndependent.lean

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
namespace GlobalTheory.CompanionTheory.Ar.Cusp.GramPos
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
  [Module (𝓞 E) Λ]
end GlobalTheory.CompanionTheory.Ar.Cusp.GramPos


