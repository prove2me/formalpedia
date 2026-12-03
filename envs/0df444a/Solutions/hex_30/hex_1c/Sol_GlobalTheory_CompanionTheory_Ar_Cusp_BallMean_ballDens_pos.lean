-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BallMean.ballDens_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T04:02:20.788289+00:00
-- url     : https://prove2.me/submissions/2fb6787d-e576-43d4-a4f9-4767c27a3fdc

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
import Definitions.hex_54.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightIntegrableOnFundamentalSet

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BallMean
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BallMean
theorem _root_.solution (q : Ψ × Fin j × Fin j' ≃ Fin n) (t : Fin n → ℂ) : 0 < ballDens q t := Real.exp_pos _
end GlobalTheory.CompanionTheory.Ar.Cusp.BallMean
