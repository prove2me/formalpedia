-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.omAct_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:56:57.070357+00:00
-- url     : https://prove2.me/submissions/82445e0e-c41f-414c-9b77-d584a2563d46

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Theorems.hex_68.hex_5c.Thm_Formalism_MainNotions_DIV_Inh_IsAdj_smul
import Theorems.hex_cb.hex_85.Thm_Formalism_MainNotions_DIV_Inh_IsAdj_sum
import Theorems.hex_cb.hex_4e.Thm_Formalism_MainNotions_DIV_Inh_eps_sq
import Theorems.hex_85.hex_3a.Thm_Formalism_MainNotions_DIV_Inh_adj_omE
import Theorems.hex_1f.hex_bd.Thm_Formalism_BasicNotions_TH_lineEquiv_isLeft
import Theorems.hex_11.hex_d6.Thm_Formalism_BasicNotions_TH_omAct_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
open MvPolynomial
variable {p q r s : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : Pol p q r s →ₗ[ℂ] H)
variable {ι}
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (hIP : FockIP ι) {Z : Mat (p * r + q * s) (p * s + q * r)}
    (hZ : Z ∈ upq (p * r + q * s) (p * s + q * r)) :
    IsAdj ι (omAct p q r s (Matrix.reindex (lineEquiv p q r s).symm (lineEquiv p q r s).symm Z))
      (-(omAct p q r s (Matrix.reindex (lineEquiv p q r s).symm (lineEquiv p q r s).symm Z))) := by
  set e := lineEquiv p q r s
  have hent : ∀ l l', star (Z (e l) (e l')) * (eps l * eps l') = -Z (e l') (e l) := by
    intro l l'
    have h0 : Zᴴ * Jm _ _ + Jm _ _ * Z = 0 := hZ
    have h1 := congrFun (congrFun h0 (e l')) (e l)
    simp only [Matrix.add_apply, Matrix.mul_apply, Jm_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
      mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      lineEquiv_isLeft, e] at h1
    have h2 : star (Z (e l) (e l')) * eps l + eps l' * Z (e l') (e l) = 0 := by
      unfold eps; simpa [e] using h1
    have h3 : star (Z (e l) (e l')) * eps l = -(eps l' * Z (e l') (e l)) := eq_neg_of_add_eq_zero_left h2
    calc star (Z (e l) (e l')) * (eps l * eps l') = (star (Z (e l) (e l')) * eps l) * eps l' := by ring
      _ = -((eps l' * eps l') * Z (e l') (e l)) := by rw [h3]; ring
      _ = _ := by rw [eps_sq, one_mul]
  rw [omAct_apply]
  have hs : IsAdj ι (∑ l, ∑ l', (Matrix.reindex e.symm e.symm Z) l l' • omE l l')
      (∑ l, ∑ l', star ((Matrix.reindex e.symm e.symm Z) l l') • ((eps l * eps l') • omE l' l)) :=
    IsAdj.sum _ fun l _ => IsAdj.sum _ fun l' _ => (adj_omE hIP l l').smul _
  have he : (∑ l, ∑ l', star ((Matrix.reindex e.symm e.symm Z) l l') • ((eps l * eps l') • omE l' l)) =
      -(∑ l, ∑ l', (Matrix.reindex e.symm e.symm Z) l l' • omE l l') := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, ← neg_smul]
    congr 1
    simpa using hent l l'
  rw [he] at hs
  exact hs
end Formalism.MainNotions.DIV.Inh
