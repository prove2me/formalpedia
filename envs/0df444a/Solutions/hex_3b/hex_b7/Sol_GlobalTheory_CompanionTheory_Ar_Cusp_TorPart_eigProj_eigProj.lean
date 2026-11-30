-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.eigProj_eigProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:44.093691+00:00
-- url     : https://prove2.me/submissions/6b833b95-d1e1-40b8-bbb7-bee900a16ae6

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_92.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E L V : Type} [Field E] [NumberField E] [Field L] [AddCommGroup V] [Module L V]
variable [Fintype (E →+* L)]
variable [CharZero L]
variable [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
open Classical
omit [Fintype (E →+* L)] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
theorem _root_.solution (ρ : 𝓞 E →+* Module.End L V) {t u : E →+* L} (y : V) :
    HT.eigProj ρ t (HT.eigProj ρ u y) = if u = t then HT.eigProj ρ u y else 0 := by
  split_ifs with h
  · subst h
    exact HT.LatBasic.eigProj_of_mem (HT.LatBasic.eigProj_mem ρ u y)
  · exact HT.LatBasic.eigProj_of_ne (Ne.symm h) (HT.LatBasic.eigProj_mem ρ u y)
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
