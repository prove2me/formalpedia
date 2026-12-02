-- Prove2me | Definitions.hex_db.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspSubmodulesLocallyFinite
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspSubmodulesLocallyFinite
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T17:30:08.923164+00:00
-- url     : https://prove2.me/theorems/dba2e9f9-3755-54b0-94dd-bf2f93c166cb
-- title:
--   Cusp Submodules Locally Finite
-- statement:
--   Definitions and structural lemmas for Cusp Submodules Locally Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CuspSubmodulesLocallyFinite.lean

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_ad.hex_19.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicFamilySmoothEntriesStatement
import Definitions.hex_80.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeGramDeterminantStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_c1.hex_fc.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CuspsLocallyFiniteFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular


