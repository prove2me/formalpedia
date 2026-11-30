-- Prove2me | Definitions.hex_8e.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SignedConvergenceStatementHolds
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SignedConvergenceStatementHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:08:20.491404+00:00
-- url     : https://prove2.me/theorems/8ec56b41-ccb7-5201-904e-92d6b0bf6bbf
-- title:
--   Signed Convergence Statement Holds
-- statement:
--   Definitions and structural lemmas for Signed Convergence Statement Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SignedConvergenceStatementHolds.lean

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_76.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHoldsStatement
import Definitions.hex_ef.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalDensityInclusionExclusionStatement
import Definitions.hex_69.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSetStatement
import Definitions.hex_47.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ZeroWeightRegularFamilyStatement
import Definitions.hex_66.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFamilyEventuallySmoothPshStatement
import Definitions.hex_c3.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshAddPshPotentialOnOpenStatement
import Definitions.hex_db.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExpandMIntStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.Ar.Giv.SignedConv
end GlobalTheory.CompanionTheory.Ar.Giv.SignedConv


