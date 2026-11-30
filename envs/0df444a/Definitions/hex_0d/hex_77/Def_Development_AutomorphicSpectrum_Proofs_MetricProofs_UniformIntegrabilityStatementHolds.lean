-- Prove2me | Definitions.hex_0d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformIntegrabilityStatementHolds
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformIntegrabilityStatementHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:38:10.372268+00:00
-- url     : https://prove2.me/theorems/0d77cffd-c1f2-5ddd-935c-e2aedfac4299
-- title:
--   Uniform Integrability Statement Holds
-- statement:
--   Definitions and structural lemmas for Uniform Integrability Statement Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformIntegrabilityStatementHolds.lean

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_fc.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_OfListTailLog
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_76.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHoldsStatement
import Definitions.hex_04.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedMeasureConvergenceSncStatement
import Definitions.hex_2b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeakConvergenceOffZeroSetStatement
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
namespace GlobalTheory.CompanionTheory.Ar.Giv
end GlobalTheory.CompanionTheory.Ar.Giv


