-- Prove2me | Definitions.hex_1d.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemSpanOfRealCombinationPeriods
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_MemSpanOfRealCombinationPeriods
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:37:14.103504+00:00
-- url     : https://prove2.me/theorems/1d04f9a1-c991-5299-b130-c81fc74ea7d2
-- title:
--   Mem Span Of Real Combination Periods
-- statement:
--   Definitions and structural lemmas for Mem Span Of Real Combination Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MemSpanOfRealCombinationPeriods.lean

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_14.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientLatticeByIsotropicSubmoduleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
namespace GlobalTheory.CompanionTheory.Ar.Cusp
end GlobalTheory.CompanionTheory.Ar.Cusp


