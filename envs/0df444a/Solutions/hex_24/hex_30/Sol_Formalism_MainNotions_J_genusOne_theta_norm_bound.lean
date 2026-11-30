-- Prove2me | solution 1 for Formalism.MainNotions.J.genusOne_theta_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:52:06.061938+00:00
-- url     : https://prove2.me/submissions/8af608ad-f6c3-47e9-837d-fae76bb9503c

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (Cn C cL : ℝ) (h : flipTwoThree.adm2 D Cn C large₂.sc.x)
    (hN : NumsL D large₂ Cn cL) : placeRankTwoOne.GenusOneThetaNorm D large₂ (C * cL) := by
  have hm : 0 < D.R.m := by have := D.R.two_le_m; omega
  have h2 := (h D.u₀ _ _ _ _ _ (hN D.u₀) 0 hm).2
  have key : ∀ s, Real.log (flipTwoThree.thetaLocalFactorAtIndex D D.u₀ 0 s ^ 2) =
      ((D.R.f : ℝ) * D.R.N 0 * D.R.N 1) * Real.log (D.gx.thOne s ^ 2) := by
    intro s
    unfold flipTwoThree.thetaLocalFactorAtIndex
    rw [← pow_mul, mul_comm _ 2, pow_mul, Real.log_pow, Nat.cast_mul, Nat.cast_mul, zero_add]
  simp only [key, zero_add] at h2
  rw [← Finset.mul_sum] at h2
  have hcard : (Fintype.card (D.what₂.LL →+* ℂ) : ℝ) = (Module.finrank ℚ D.what₂.LL : ℝ) := by
    norm_cast
    convert NumberField.Embeddings.card D.what₂.LL ℂ
  rw [hcard] at h2
  have hf2 : 2 ≤ 2 * D.R.ord := le_trans D.R.two_le_m D.R.m_le_f
  have hf : (0 : ℝ) < D.R.f := by
    show (0 : ℝ) < ((2 * D.R.ord : ℕ) : ℝ)
    exact_mod_cast (by omega : 0 < 2 * D.R.ord)
  have hk := D.R.m_add_three_le_k
  have hN0 : (0 : ℝ) < D.R.N 0 := by
    show (0 : ℝ) < ((D.R.k + 0 * (D.R.t + 1) : ℕ) : ℝ)
    exact_mod_cast (by omega : 0 < D.R.k + 0 * (D.R.t + 1))
  have hN1 : (0 : ℝ) < D.R.N 1 := by
    show (0 : ℝ) < ((D.R.k + 1 * (D.R.t + 1) : ℕ) : ℝ)
    exact_mod_cast (by omega : 0 < D.R.k + 1 * (D.R.t + 1))
  have hn : (0 : ℝ) < (D.R.f : ℝ) * D.R.N 0 * D.R.N 1 := mul_pos (mul_pos hf hN0) hN1
  unfold placeRankTwoOne.GenusOneThetaNorm placeRankTwoOne.thMean DV.meanE
  have e : (D.R.f : ℝ) * D.R.N 0 * D.R.N 1 *
      ((∑ s, Real.log (D.gx.thOne s ^ 2)) / (Module.finrank ℚ D.what₂.LL : ℝ)) ≤
      (D.R.f : ℝ) * D.R.N 0 * D.R.N 1 * (C * cL * large₂.sc.L) := by
    rw [← mul_div_assoc]
    linarith
  exact le_of_mul_le_mul_left e hn
end Formalism.MainNotions.J
