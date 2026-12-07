-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.grading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:33:27.351021+00:00
-- url     : https://prove2.me/submissions/40bbf60a-69ec-4b8a-b53c-941adeee1643

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
import Theorems.hex_fa.hex_ab.Thm_GlobalTheory_BKGal_JumpDR_Horiz_const_mem_of_stable
import Theorems.hex_a0.hex_e2.Thm_GlobalTheory_BKGal_JumpDR_Horiz_exists_Ehat_eq
import Theorems.hex_c0.hex_d0.Thm_GlobalTheory_BKGal_JumpDR_Horiz_isUnit_uhat
import Theorems.hex_ca.hex_fc.Thm_GlobalTheory_BKGal_JumpDR_Horiz_equivAhat_derivative
import Theorems.hex_67.hex_f1.Thm_GlobalTheory_BKGal_JumpDR_Horiz_exists_denom
import Theorems.hex_b2.hex_d0.Thm_GlobalTheory_BKGal_JumpDR_Horiz_stable_EN
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_89.Thm_GlobalTheory_BKGal_JumpDR_Horiz_xiMat_mem_RpiE
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_BKGal_JumpDR_Horiz_xiVec_apply
import Theorems.hex_d3.hex_a0.Thm_GlobalTheory_BK_BKDat_hatTot_conn
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_BK_PhiMod_bas_mem_M
import Theorems.hex_40.hex_33.Thm_GlobalTheory_BK_PhiMod_hatTot_conn
import Theorems.hex_c7.hex_31.Thm_GlobalTheory_BK_PhiMod_mem_Mext_invE_of_mem_divE
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_e9.hex_28.Thm_GlobalTheory_BK_hat_E_pow_mul
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_e3.hex_34.Thm_GlobalTheory_BK_hat_coe_Rpi
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.BKGal.JumpDR.Horiz
theorem _root_.solution [NeZero a] (P : PhiMod O K l e a ι) (hP : ∀ m ∈ P.M, P.EN m ∈ P.Man) (i : ℤ)
    (g : Fin (Fintype.card ι) → ZMod a → Ahat O K l e)
    (hg : InEhat O K l e i (hsum P g (xiVec P))) :
    InEhat O K l e i (hsum P (fun k => kLift O (fun τ => cterm O K l e (g k τ))) (xiVec P)) := by
  obtain ⟨N, hN, hg⟩ := hg
  refine ⟨N, hN, fun τ => ?_⟩
  set p := (i + N).toNat
  set ψ := AhatEq.equivAhat O K l e
  set φ := algebraMap (Ahat O K l e) (AhatE O K l e)
  set Ξ : Fin (Fintype.card ι) → ι → AhatE O K l e := fun k => P.hatTot (xiVec P k) τ
  have hb (j : ι) : E K l e • P.conn (bas j) ∈ P.Mext (Rpi O K l e) := hP _ (P.bas_mem_M j)
  have hb' (j : ι) : P.conn (bas j) ∈ P.Mext (RpiE O K l e) :=
    P.mem_Mext_invE_of_mem_divE (n := 1) (by rw [pow_one]; exact hb j)
  have hΓ (j i : ι) : ∃ γ : Ahat O K l e, φ γ = φ (Ehat O K l e) * P.hatTot (P.conn (bas j)) τ i := by
    refine ⟨toHat O K l e ⟨_, mem_tot.1 (hb j) τ i⟩, ?_⟩
    rw [← hat_coe_Rpi]
    have := hat_E_pow_mul (O := O) l e 1 (mem_tot.1 (hb' j) τ i)
    rw [pow_one, pow_one] at this
    exact this
  have hΞ (k) (i : ι) : NHatE O K l e (Ξ k i) + ∑ j, Ξ k j * P.hatTot (P.conn (bas j)) τ i = 0 := by
    have hv : xiVec P k ∈ P.Mext (RpiE O K l e) := mem_tot.2 fun τ i => by
      rw [xiVec_apply]; exact xiMat_mem_RpiE P τ i _
    have h1 := congrFun (congrFun (P.hatTot_conn hb' hv) τ) i
    rw [xiVec, P.conn_xi] at h1
    exact h1.symm.trans ((hat_coe l e 0).trans (map_zero _))
  obtain ⟨α, hα⟩ := exists_denom (fun q : Fin (Fintype.card ι) × ι => Ξ q.1 q.2)
  choose ξ hξ using hα
  obtain ⟨w, hw⟩ := exists_Ehat_eq O K l e
  obtain ⟨u', hu'⟩ := (isUnit_uhat O K l e).exists_left_inv
  let Λ : Submodule (AdjoinRoot (Polynomial.X ^ e + Polynomial.C (l : K)))⟦X⟧
      (Fin (Fintype.card ι) → (AdjoinRoot (Polynomial.X ^ e + Polynomial.C (l : K)))⟦X⟧) :=
    { carrier := {v | ∀ i, ∃ x : Ahat O K l e, φ (Ehat O K l e ^ p * x) =
        φ (Ehat O K l e ^ N) * ∑ k, φ (ψ (v k)) * Ξ k i}
      add_mem' := fun {v v'} hv hv' i => by
        obtain ⟨x, hx⟩ := hv i
        obtain ⟨x', hx'⟩ := hv' i
        refine ⟨x + x', ?_⟩
        simp only [mul_add, map_add, hx, hx', Pi.add_apply, add_mul, Finset.sum_add_distrib]
      zero_mem' := fun i => ⟨0, by simp⟩
      smul_mem' := fun c v hv i => by
        obtain ⟨x, hx⟩ := hv i
        refine ⟨ψ c * x, ?_⟩
        rw [mul_left_comm, map_mul, hx, mul_left_comm, Finset.mul_sum]
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc] }
  have hmem : (fun k => ψ.symm (g k τ)) ∈ Λ := fun i => by
    simp only [AlgEquiv.apply_symm_apply]
    exact hg τ i
  refine const_mem_of_stable (fun n => ?_) Λ (α + p) (fun h i => ?_) (fun v hv => ?_) hmem
  · rw [← map_natCast (algebraMap K _)]
    exact IsUnit.map (algebraMap K _) (IsUnit.mk0 _ (natCast_ne_zero' (K := K) l n.succ_ne_zero))
  · refine ⟨Ehat O K l e ^ N * ψ w ^ (α + p) * ∑ k, ψ (h k) * ξ (k, i), ?_⟩
    have hξ' (k) : φ (ξ (k, i)) = φ (Ehat O K l e) ^ α * Ξ k i := (hξ (k, i)).trans (by rw [map_pow])
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sum, map_pow, Finset.mul_sum, hξ']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ψ X = _ from hw, map_mul]
    ring
  · have h1 : (fun k => ψ.symm (Ehat O K l e * (uhat O K l e * dHat O K l e (ψ (v k))))) ∈ Λ :=
      fun i => by
        simpa only [AlgEquiv.apply_symm_apply] using stable_EN Ξ _ hΓ hΞ N p (fun k => ψ (v k)) hv i
    convert Λ.smul_mem (w * ψ.symm u') h1 using 1
    funext k
    apply ψ.injective
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]
    rw [show ψ X = _ from hw, show ψ (PowerSeries.derivative _ (v k)) = _ from equivAhat_derivative (v k)]
    linear_combination (-(Ehat O K l e * ψ w * dHat O K l e (ψ (v k)))) * hu'
end GlobalTheory.BKGal.JumpDR.Horiz
