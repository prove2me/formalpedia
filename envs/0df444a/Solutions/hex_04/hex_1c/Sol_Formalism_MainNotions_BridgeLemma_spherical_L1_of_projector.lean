-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.spherical_L1_of_projector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:58:34.090859+00:00
-- url     : https://prove2.me/submissions/723031bd-d0b3-48b6-87a6-a6e280c5900c

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Theorems.hex_85.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_L1_hs_le_cols
import Theorems.hex_42.hex_e8.Thm_Formalism_MainNotions_BridgeLemma_L1_integrable_of_decay
import Theorems.hex_8b.hex_7b.Thm_Formalism_MainNotions_BridgeLemma_L1_exists_sign
import Theorems.hex_a0.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_L1_card_SgIx_le
import Theorems.hex_33.hex_01.Thm_Formalism_MainNotions_BridgeLemma_L1_rate_lt
import Theorems.hex_ce.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_lowest_K_type_decay
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9d.hex_da.Thm_Formalism_REAL_continuous_coeMatrix
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Kronecker
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.REAL
open L1
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
open scoped InnerProductSpace
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hP : LowestKTypeProjectorExists) (hDec : DiscreteSeriesDecayBound D) : MatrixCoefficientIntegrable D := by
  intro n ε lam hlam H _ _ _ σ hσ w hw h hgap hh
  obtain ⟨E, hE⟩ := hP n ε lam hlam H σ hσ
  have hU := hσ.2.2.1
  obtain ⟨s, hcs⟩ := exists_sign ε
  set q0 : ℕ := min (pOf ε) (qOf ε) with hq0
  let f : UJ ε → ℂ := fun g => star (coefOn σ w w g)
  have hcont : Continuous f := by
    have h1 : Continuous fun g : UJ ε => σ (umat g) w :=
      (hU.2.2 w).comp_continuous (continuous_coeMatrix ε) (fun g => g.2)
    exact continuous_star.comp (continuous_const.inner h1)
  have hone : ∀ g, ‖f g‖ ≤ 1 := by
    intro g
    show ‖star (⟪w, σ (umat g) w⟫_ℂ)‖ ≤ 1
    rw [norm_star]
    calc ‖⟪w, σ (umat g) w⟫_ℂ‖ ≤ ‖w‖ * ‖σ (umat g) w‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hU.2.1 _ g.2 w, hw.1, mul_one]
  have hint : Integrable f (muG ε) := by
    rcases Nat.eq_zero_or_pos q0 with hz | hpos
    · refine integrable_of_decay ε s f hcont hone 1 (by rw [hcs, hz]; norm_num) (fun g hg => ?_)
      exfalso
      have h3 := hs_le_cols s g.2
      have : IsEmpty (SgIx ε s) := Fintype.card_eq_zero_iff.1 (by rw [hcs, hz])
      have h4 : hsR (umat g * P0 ε s) = 0 := by
        simp [hsR]
      rw [h4] at h3
      have h5 : (n : ℝ) ≤ n * Real.exp 2 :=
        le_mul_of_one_le_right (Nat.cast_nonneg n) (Real.one_le_exp (by norm_num))
      have h6 : hsG g ≤ n + 2 * 0 := h3
      linarith
    · have hn1 : 1 ≤ n := le_trans hpos (hcs ▸ card_SgIx_le ε s)
      have hrate := rate_lt hn1 hpos hh
      refine integrable_of_decay ε s f hcont hone (h / 8 / Real.sqrt (2 * (q0 : ℝ))) (by rw [hcs]; exact hrate)
        (fun g hg => ?_)
      obtain ⟨t, ht1, ht2⟩ := lowest_K_type_decay D hDec hlam hσ hE hw hgap hh hpos g hg
      exact ⟨t, ht1, by show ‖star (coefOn σ w w g)‖ ≤ _; rw [norm_star]; exact ht2⟩
  exact hint.const_mul _
end Formalism.MainNotions.BridgeLemma
