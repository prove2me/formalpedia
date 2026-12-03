-- Prove2me | Definitions.hex_54.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightIntegrableOnFundamentalSet
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightIntegrableOnFundamentalSet
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T03:56:14.469071+00:00
-- url     : https://prove2.me/theorems/5463cc83-153c-5aca-add5-93e04f1cbefe
-- title:
--   Cusp Weight Integrable On Fundamental Set
-- statement:
--   Definitions and structural lemmas for Cusp Weight Integrable On Fundamental Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CuspWeightIntegrableOnFundamentalSet.lean

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_aa.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGroupDictionaryStatement
import Definitions.hex_7f.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FundamentalSetToFundamentalDomainStatement
import Definitions.hex_ef.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumIntegralBoundStatement
import Definitions.hex_ae.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumContinuousCuspWeightMeasurableStatement
import Definitions.hex_12.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmFieldSmallIntegralBasisStatement
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BallMean
open GroundTheory.Heights₂.Heights.LowerBound
end GlobalTheory.CompanionTheory.Ar.Cusp.BallMean
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BallMean
section Card
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end Card
section Dens
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}
end Dens
end GlobalTheory.CompanionTheory.Ar.Cusp.BallMean
namespace GlobalTheory.CompanionTheory.Ar.Cusp
open BallMean
end GlobalTheory.CompanionTheory.Ar.Cusp


