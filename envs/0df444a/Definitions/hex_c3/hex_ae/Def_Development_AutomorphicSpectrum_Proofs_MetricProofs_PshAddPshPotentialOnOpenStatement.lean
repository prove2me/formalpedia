-- Prove2me | Definitions.hex_c3.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshAddPshPotentialOnOpenStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_PshAddPshPotentialOnOpenStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:58:28.905568+00:00
-- url     : https://prove2.me/theorems/c3aefa4c-eef3-5deb-aa8e-41a5af0ded6d
-- title:
--   Psh Add Psh Potential On Open Statement
-- statement:
--   Definitions and structural lemmas for Psh Add Psh Potential On Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PshAddPshPotentialOnOpenStatement.lean

import Mathlib
import Definitions.hex_f5.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshAddPshPotentialOnOpen
import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_76.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHoldsStatement
import Definitions.hex_ef.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalDensityInclusionExclusionStatement
import Definitions.hex_69.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSetStatement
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


