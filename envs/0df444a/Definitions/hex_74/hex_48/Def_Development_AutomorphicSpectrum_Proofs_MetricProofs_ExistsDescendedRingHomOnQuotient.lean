-- Prove2me | Definitions.hex_74.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsDescendedRingHomOnQuotient
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsDescendedRingHomOnQuotient
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:39:18.792132+00:00
-- url     : https://prove2.me/theorems/7448f2e4-c692-5eb5-b2ab-e6152f6df306
-- title:
--   Exists Descended Ring Hom On Quotient
-- statement:
--   Definitions and structural lemmas for Exists Descended Ring Hom On Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsDescendedRingHomOnQuotient.lean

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
namespace GlobalTheory.CompanionTheory.Ar.QuotUniv
end GlobalTheory.CompanionTheory.Ar.QuotUniv


