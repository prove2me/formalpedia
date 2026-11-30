-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.la_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:26:26.678143+00:00
-- url     : https://prove2.me/submissions/c58b2eec-e29f-4ce0-ae70-f789a701f6b0

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_89.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_la_rowAct_map
import Theorems.hex_54.hex_6c.Thm_Formalism_MainNotions_G_LatticeSystems_la_factor
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf]
    (hinj : Function.Injective (algebraMap O Kf)) : H0IndepOfBasis O Kf := by
  intro m lam g h hg hh heq
  obtain ⟨U, hU⟩ := la_factor g h heq.ge
  obtain ⟨U2, hU2⟩ := la_factor h g heq.le
  have hUU : U * U2 = 1 := by
    have h1 : g * (U * U2).map (algebraMap O Kf) = g * 1 := by
      rw [Matrix.mul_one, Matrix.map_mul, ← Matrix.mul_assoc, ← hU, ← hU2]
    have hgu : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).2 hg
    have h2 : (U * U2).map (algebraMap O Kf) = 1 := hgu.mul_left_cancel h1
    apply Matrix.map_injective hinj
    beta_reduce
    rw [h2]
    simp
  have hdet : U.det * U2.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
  let u : Oˣ := ⟨U.det, U2.det, hdet, by rw [mul_comm]; exact hdet⟩
  have hdU : (U.map (algebraMap O Kf)).det = algebraMap O Kf U.det := by
    rw [RingHom.map_det]; rfl
  have hc : algebraMap O Kf U.det ≠ 0 := by
    intro h0
    have := congrArg (algebraMap O Kf) hdet
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hz : ∀ e : ℤ, algebraMap O Kf ((u ^ e : Oˣ) : O) = (algebraMap O Kf U.det) ^ e := by
    intro e
    have h1 : ((Units.map (algebraMap O Kf : O →* Kf) u ^ e : Kfˣ) : Kf) = (algebraMap O Kf U.det) ^ e := by
      rw [Units.val_zpow_eq_zpow_val]; rfl
    rw [← h1, ← map_zpow]
    rfl
  rintro _ ⟨F, hF, rfl⟩
  have hFh : F ∈ nablaL O Kf (m + 1) (m + 1) (fun t => (lam t - lam (Fin.last m)).toNat) h := by
    obtain ⟨f, hf, hfe⟩ := hF
    refine ⟨rowAct O U f, dualWeylRowStable O _ _ _ U f hf, ?_⟩
    have h3 : rowAct Kf (n := m + 1) h = (rowAct Kf (U.map (algebraMap O Kf))).comp (rowAct Kf g) := by
      rw [rowActMul, hU]
    change map (algebraMap O Kf) (rowAct O U f) = rowAct Kf h F
    rw [h3, AlgHom.comp_apply, ← la_rowAct_map]
    congr 1
  refine ⟨((u ^ (lam (Fin.last m)) : Oˣ) : O) • F, Submodule.smul_mem _ _ hFh, ?_⟩
  change h.det ^ (-(lam (Fin.last m))) • (((u ^ (lam (Fin.last m)) : Oˣ) : O) • F) =
    g.det ^ (-(lam (Fin.last m))) • F
  rw [← algebraMap_smul Kf (((u ^ (lam (Fin.last m)) : Oˣ) : O)) F, hz, smul_smul, hU, Matrix.det_mul, hdU,
    mul_zpow, mul_assoc, ← zpow_add₀ hc, neg_add_cancel, zpow_zero, mul_one]
end Formalism.MainNotions.G.LatticeSystems
