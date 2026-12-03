-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.Sw.mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T00:58:13.48031+00:00
-- url     : https://prove2.me/submissions/c95733fc-a33d-4f44-bbec-3e17c53253ee

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Definitions.hex_52.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirst
import Definitions.hex_54.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPointStatement
import Definitions.hex_6c.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighthStatement
import Definitions.hex_ad.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSecondStatement
import Definitions.hex_e5.hex_0d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_PullDegSome
import Definitions.hex_1e.hex_55.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LocalAnalyticSectionCoords
import Theorems.hex_ab.hex_fe.Thm_PositivityTheory_Xgp_c_sqsys_fst_orbit
import Theorems.hex_4d.hex_60.Thm_PositivityTheory_Xgp_c_sqsys_Sw_data
import Theorems.hex_73.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_base_mem
import Theorems.hex_08.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_basePart_orbit
import Theorems.hex_61.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_basePart_orbit
import Theorems.hex_e6.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_mCoordIdeal_eq_of_orbit
import Theorems.hex_70.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_back
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_20.hex_19.Thm_GlobalTheory_T_flag_model_base_projection_points
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {M : FlagModel y Ψ N j} {τ : Ψ} {a b : Fin N} {k₀ : K} {ca cb : Fin N} {d : ℕ}
namespace PositivityTheory.Xgp.c_sqsys
namespace Sw
theorem _root_.solution (S : Sw M τ a b k₀ ca cb) {z : (Σ o : Option K, ι (o.getD k₀)) → ℂ}
    (h₀ : fstPt k₀ z ∈ mcPts (mCoordIdeal y)) (h₁ : sndPt k₀ z ∈ mcPts (mCoordIdeal y)) :
    z ∈ mcPts (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) := by
  obtain ⟨F, hF, hG⟩ := (GlobalTheory.T.flag_model_base_projection_points K ι Φ y Ψ N j M).2.1 _ (CPts.base_mem M h₀)
  obtain ⟨z', ho, h, t, H, H'⟩ := S.data h₀ h₁ hF hG
  have m₀ := mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal y) (fst_orbit ho) h₀
  have hG' : M.GoodAt F (mCoordIdeal (basePart M.blk (fstPt k₀ z'))) := by
    rw [FibreCount.mCoordIdeal_eq_of_orbit (FibreCount.basePart_orbit M.blk (fst_orbit ho))]; exact hG
  exact mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal _) (orbit_symm ho)
    (Pts.back M S.hb S.hab S.hk S.hca S.hcb hF (CPts.base_mem M m₀) hG' H H')
end Sw
end PositivityTheory.Xgp.c_sqsys
