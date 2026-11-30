-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.gcCondition_of_twoSums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:55.815406+00:00
-- url     : https://prove2.me/submissions/966506de-5c35-4657-882a-34940e46d530

import Definitions.hex_04.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExistsAtPiG1EqCPowMulIntegralSeries
import Definitions.hex_30.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TwoSumsCondition
import Theorems.hex_c5.hex_8f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_neg
import Theorems.hex_76.hex_5a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_mu_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_db.hex_e3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_add
import Theorems.hex_71.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_expK
import Theorems.hex_9e.hex_1d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_psubst
import Theorems.hex_ab.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_subst
import Theorems.hex_ce.hex_6b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_sum
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_19.hex_b3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_coordZ_const
import Theorems.hex_c0.hex_23.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_exists_atPi_G1_eq_C_pow_mul_integral_series
import Theorems.hex_cc.hex_7b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_expK_add
import Theorems.hex_9e.hex_57.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_hhS_const
import Theorems.hex_24.hex_5a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_natCast_inv_mem_Rp
import Theorems.hex_28.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_Gt_const
import Theorems.hex_96.hex_df.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_coordZ_int
import Theorems.hex_11.hex_d6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_map_Gser
import Theorems.hex_b2.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_map_ren
import Theorems.hex_0b.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_subst_expK
import Theorems.hex_71.hex_23.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_subst_ren
import Theorems.hex_bb.hex_cf.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_subst_scale
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_75.hex_8a.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_charZero_K__9d0b17a94d72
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


section
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser' AA leadT G1)
variable {p : ℕ} [hp : Fact p.Prime]
private theorem pow_mul_inv_factorial_mem_Rp (K' : Type) [Field K'] [Algebra (K0 p) K'] (vp : K')
    (hvp : vp ^ (p ^ 2 - 1) = (p : K')) (k : ℕ) :
    (vp ^ (p + 1)) ^ k * ((k.factorial : ℕ) : K')⁻¹ ∈ Rp p K' vp := by
  haveI := charZero_K' p K'
  have hpK : (p : K') ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hvR : vp ∈ Rp p K' vp := Subring.subset_closure (Or.inr rfl)
  have hv : (p - 1) * padicValNat p k.factorial ≤ k := by
    rw [sub_one_mul_padicValNat_factorial]
    omega
  have hdec : k.factorial = p ^ padicValNat p k.factorial * ordCompl[p] k.factorial := by
    rw [← Nat.factorization_def _ hp.out]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hnd : ¬ p ∣ ordCompl[p] k.factorial := Nat.not_dvd_ordCompl hp.out (Nat.factorial_ne_zero k)
  have hm0 : ((ordCompl[p] k.factorial : ℕ) : K') ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ordCompl_pos p (Nat.factorial_ne_zero k)).ne'
  have h2 : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    have h1 := hp.out.one_le
    have h3 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by omega)
    zify [h1, h3]
    ring
  set v := padicValNat p k.factorial with hvdef
  set m := ordCompl[p] k.factorial with hmdef
  have hle : (p ^ 2 - 1) * v ≤ (p + 1) * k := by
    rw [h2, mul_assoc]
    exact Nat.mul_le_mul_left _ hv
  have hsplit : (vp ^ (p + 1)) ^ k = (vp ^ (p ^ 2 - 1)) ^ v * vp ^ ((p + 1) * k - (p ^ 2 - 1) * v) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hsplit, hvp, hdec, Nat.cast_mul, Nat.cast_pow]
  have hre : (p : K') ^ v * vp ^ ((p + 1) * k - (p ^ 2 - 1) * v) * ((p : K') ^ v * (m : K'))⁻¹ =
      vp ^ ((p + 1) * k - (p ^ 2 - 1) * v) * (m : K')⁻¹ := by
    field_simp
  rw [hre]
  exact Subring.mul_mem _ (Subring.pow_mem _ hvR _) (natCast_inv_mem_Rp p K' vp _ hnd)
private theorem atPi_C_mul_X_mul_X_pow {K : Type} [Field K] (vp k : K) (x y : Fin 2) (q : ℕ) :
    atPi vp (MvPowerSeries.C k * (MvPowerSeries.X x * MvPowerSeries.X y ^ q)) =
      MvPowerSeries.C (k * vp ^ (q + 1)) * (MvPowerSeries.X x * MvPowerSeries.X y ^ q) := by
  ext n
  change vp ^ n.degree * _ = _
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.X,
    MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial]
  split_ifs with h
  · rw [h, map_add, Finsupp.degree_single, Finsupp.degree_single]
    ring
  · simp
private theorem atPi_add {σ K : Type} [Field K] (vp : K) (f g : MvPowerSeries σ K) :
    atPi vp (f + g) = atPi vp f + atPi vp g := by
  ext n
  rw [map_add]
  change vp ^ n.degree * MvPowerSeries.coeff n (f + g) =
    vp ^ n.degree * MvPowerSeries.coeff n f + vp ^ n.degree * MvPowerSeries.coeff n g
  rw [map_add, mul_add]
private theorem atPi_sub {σ K : Type} [Field K] (vp : K) (f g : MvPowerSeries σ K) :
    atPi vp (f - g) = atPi vp f - atPi vp g := by
  ext n
  rw [map_sub]
  change vp ^ n.degree * MvPowerSeries.coeff n (f - g) =
    vp ^ n.degree * MvPowerSeries.coeff n f - vp ^ n.degree * MvPowerSeries.coeff n g
  rw [map_sub, mul_sub]
end Formalism.MainNotions.FormalGroupSystem.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser' AA leadT G1)
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hT : TwoSumsCondition p) : RestGc p := by
  intro hp5 c hc n' r0 r1 hn hev B K' _ _ vp hvp μ h0 h1
  haveI := charZero_K' p K'
  obtain ⟨u, hu, Y, hY, hsum⟩ := hT hp5 c hc n' r0 r1 hn hev B K' vp hvp μ h0 h1
  have hpK : (p : K') ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hwR : ∀ w : WW p, wK' p K' w ∈ Rp p K' vp := fun w => Subring.subset_closure (Or.inl ⟨w, rfl⟩)
  have hL0 : ∀ x : Eidx n' r0 r1 ⊕ Eidx n' r0 r1, MvPowerSeries.constantCoeff (coordZ B K' (1 : K') x) = 0 := coordZ_const B K' 1
  have hLs : ∀ x : Eidx n' r0 r1 ⊕ Eidx n' r0 r1, PowerSeries.HasSubst (coordZ B K' (1 : K') x) := fun x =>
    PowerSeries.HasSubst.of_constantCoeff_zero (hL0 x)
  have hS0 : ∀ x : Eidx n' r0 r1 ⊕ Eidx n' r0 r1, MvPowerSeries.constantCoeff (sOf B K' μ x) = 0 := by
    intro x
    rw [sOf, PowerSeries.constantCoeff_subst (hLs x)]
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, zero_smul]
    · rw [map_pow, hL0, zero_pow hd.ne', smul_zero]
  have hSI : ∀ x : Eidx n' r0 r1 ⊕ Eidx n' r0 r1, IntR (Rp p K' vp) (sOf B K' μ x) := fun x =>
    IntR_psubst (hL0 x) (th_coordZ_int B K' vp x) (th_mu_int K' vp hvp μ h0 h1)
  have ht : tOf vp μ (coordZ B K' 1) = fun x : Eidx n' r0 r1 ⊕ Eidx n' r0 r1 => MvPowerSeries.C vp * sOf B K' μ x := by
    funext x
    show PowerSeries.subst (coordZ B K' 1 x) (PowerSeries.C vp * μ) = _
    rw [← PowerSeries.smul_eq_C_mul, PowerSeries.subst_smul (hLs x), MvPowerSeries.smul_eq_C_mul]
    rfl
  have ht0 : ∀ x : Eidx n' r0 r1 ⊕ Eidx n' r0 r1, MvPowerSeries.constantCoeff (tOf vp μ (coordZ B K' 1) x) = 0 := by
    intro x
    rw [ht, map_mul, hS0, mul_zero]
  have htS : MvPowerSeries.HasSubst (tOf vp μ (coordZ B K' (r0 := r0) (r1 := r1) 1)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero ht0
  obtain ⟨Rr, hRrI, hRr0, hRr⟩ := exists_atPi_G1_eq_C_pow_mul_integral_series p K' vp hvp (hwR c) (hwR (sigW p c))
  let P : Eidx n' r0 r1 → Fin 2 → MvPowerSeries (Zidx n' r0 r1) K' :=
    fun e => ![sOf B K' μ (Sum.inl e), sOf B K' μ (Sum.inr e)]
  have hP0 : ∀ e i, MvPowerSeries.constantCoeff (P e i) = 0 := by
    intro e i
    fin_cases i
    · exact hS0 _
    · exact hS0 _
  have hPs : ∀ e, MvPowerSeries.HasSubst (P e) := fun e =>
    MvPowerSeries.hasSubst_of_constantCoeff_zero (hP0 e)
  have hPI : ∀ e i, IntR (Rp p K' vp) (P e i) := by
    intro e i
    fin_cases i
    · exact hSI _
    · exact hSI _
  have hA1 : Aser K' p = AA K' p 0 1 := rfl
  have hA2 : Aser' K' p = AA K' p 1 0 := rfl
  have hper : ∀ e, MvPowerSeries.subst (fun k => MvPowerSeries.C vp * P e k)
      (Gser p (wK' p K' c) (wK' p K' (sigW p c))) =
      MvPowerSeries.C (vp ^ (p + 1)) * MvPowerSeries.subst (P e) Rr +
      MvPowerSeries.C (vp ^ (p + 1) / p) *
        (MvPowerSeries.C (wK' p K' c) * (sOf B K' μ (Sum.inl e) * sOf B K' μ (Sum.inr e) ^ p) -
          MvPowerSeries.C (wK' p K' (sigW p c)) * (sOf B K' μ (Sum.inr e) * sOf B K' μ (Sum.inl e) ^ p)) := by
    intro e
    rw [th_subst_scale vp (P e) (hPs e)]
    have hG : Gser p (wK' p K' c) (wK' p K' (sigW p c)) = G1 p (wK' p K' c) (wK' p K' (sigW p c)) +
        (MvPowerSeries.C (wK' p K' c * (p : K')⁻¹) * (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ p) -
          MvPowerSeries.C (wK' p K' (sigW p c) * (p : K')⁻¹) * (MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ p)) := by
      simp only [Gser, G1, leadT, hA1, hA2, map_mul]
      ring
    rw [hG, atPi_add, atPi_sub, hRr, atPi_C_mul_X_mul_X_pow, atPi_C_mul_X_mul_X_pow,
      ← MvPowerSeries.coe_substAlgHom (hPs e)]
    simp only [map_add, map_sub, map_mul, map_pow]
    simp only [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C, MvPowerSeries.subst_X (hPs e)]
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, div_eq_mul_inv, map_mul, map_pow]
    ring
  have hGt0 : MvPowerSeries.constantCoeff (-(MvPowerSeries.map (algebraMap (K0 p) K')
      (Gt p (Eidx n' r0 r1) (wK p c) (wK p (sigW p c))))) = 0 := by
    rw [map_neg, MvPowerSeries.constantCoeff_map, th_Gt_const, map_zero, neg_zero]
  rw [th_subst_expK _ ht0 hGt0]
  set W : MvPowerSeries (Zidx n' r0 r1) K' := ∑ e : Eidx n' r0 r1, MvPowerSeries.subst (P e) Rr with hW
  have hexp : MvPowerSeries.subst (tOf vp μ (coordZ B K' 1)) (-(MvPowerSeries.map (algebraMap (K0 p) K')
      (Gt p (Eidx n' r0 r1) (wK p c) (wK p (sigW p c))))) =
      -(MvPowerSeries.C (vp ^ (p + 1) / p) * hhS p K' u) + MvPowerSeries.C (vp ^ (p + 1)) * (-(Y + W)) := by
    rw [← MvPowerSeries.coe_substAlgHom htS, map_neg, Gt, map_sum, map_sum]
    have hterm : ∀ e : Eidx n' r0 r1, MvPowerSeries.substAlgHom htS (MvPowerSeries.map (algebraMap (K0 p) K')
        (ren ![Sum.inl e, Sum.inr e] (Gser p (wK p c) (wK p (sigW p c))))) =
        MvPowerSeries.C (vp ^ (p + 1)) * MvPowerSeries.subst (P e) Rr +
        MvPowerSeries.C (vp ^ (p + 1) / p) *
          (MvPowerSeries.C (wK' p K' c) * (sOf B K' μ (Sum.inl e) * sOf B K' μ (Sum.inr e) ^ p) -
            MvPowerSeries.C (wK' p K' (sigW p c)) * (sOf B K' μ (Sum.inr e) * sOf B K' μ (Sum.inl e) ^ p)) := by
      intro e
      rw [MvPowerSeries.coe_substAlgHom, th_map_ren, th_map_Gser, th_subst_ren _ htS, ← hper e]
      congr 1
      funext k
      fin_cases k
      · simp [ht, P]
      · simp [ht, P]
    rw [Finset.sum_congr rfl (fun e _ => hterm e), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum]
    have hBA : MvPowerSeries.C (vp ^ (p + 1) / p) * MvPowerSeries.C (p : K') =
        (MvPowerSeries.C (vp ^ (p + 1)) : MvPowerSeries (Zidx n' r0 r1) K') := by
      rw [← map_mul, div_mul_cancel₀ _ hpK]
    linear_combination (-Y) * hBA
  have hY0 : MvPowerSeries.constantCoeff Y = 0 := by
    have hc0 := congrArg MvPowerSeries.constantCoeff hsum
    simp [hS0, hhS_const, zero_pow hp.out.ne_zero, hpK] at hc0
    exact hc0
  have hW0 : MvPowerSeries.constantCoeff W = 0 := by
    rw [hW, map_sum]
    exact Finset.sum_eq_zero fun e _ => MvPowerSeries.constantCoeff_subst_eq_zero (hPs e) (hP0 e) hRr0
  have hWI : IntR (Rp p K' vp) W := IntR_sum _ _ fun e _ => IntR_subst (P e) (hP0 e) (hPI e) hRrI
  rw [hexp, expK_add]
  · exact ⟨u, hu, _, IntR_expK (pow_mul_inv_factorial_mem_Rp K' vp hvp) (IntR_neg (IntR_add hY hWI)), rfl⟩
  · rw [map_neg, map_mul, hhS_const, mul_zero, neg_zero]
  · rw [map_mul, map_neg, map_add, hY0, hW0, add_zero, neg_zero, mul_zero]
end Formalism.MainNotions.FormalGroupSystem.Pf
