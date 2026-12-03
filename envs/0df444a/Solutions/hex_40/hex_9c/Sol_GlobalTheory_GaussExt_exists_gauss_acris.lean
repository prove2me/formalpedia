-- Prove2me | solution 1 for GlobalTheory.GaussExt.exists_gauss_acris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:08:30.333891+00:00
-- url     : https://prove2.me/submissions/e46b0697-a7c6-40d4-8ba5-c6932af459e1

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_8f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorGaussNormUltrametricStatement
import Definitions.hex_05.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorGaussNormMulStatement
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZeroStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcris
import Theorems.hex_6a.hex_bb.Thm_GlobalTheory_GaussExt_exists_ext_loc
import Theorems.hex_80.hex_2b.Thm_GlobalTheory_GaussExt_exists_ext_compl
import Theorems.hex_43.hex_a4.Thm_GlobalTheory_GaussExt_pow_le_factorial
import Theorems.hex_40.hex_d7.Thm_GlobalTheory_GaussExt_untilt_zero
import Theorems.hex_a0.hex_d1.Thm_GlobalTheory_GaussExt_norm_coeff_zero_le
import Theorems.hex_56.hex_f8.Thm_CrisZeroDividedPowersLe_Bridge_Acris0_le_of_dividedPowers
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_MemLoc_acris_basic
import Theorems.hex_07.hex_81.Thm_GlobalTheory_RingBasics_mem_OC
import Theorems.hex_49.hex_04.Thm_GlobalTheory_RingIface_Acris0_le_of_dividedPowers
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_20.hex_c1.Thm_GlobalTheory_T_untilt_norm_ultrametric_eq_zero
import Theorems.hex_1d.hex_18.Thm_GlobalTheory_T_wittVector_gaussNorm_mul
import Theorems.hex_45.hex_d3.Thm_GlobalTheory_T_witt_vector_gauss_norm_ultrametric
import Theorems.hex_12.hex_3b.Thm_IntegralComplexMem_Bridge_RingBasics_mem_OC
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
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
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open GlobalTheory GlobalTheory.GaussExt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc Filter Topology
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.GaussExt
theorem _root_.solution (l : ℕ) [Fact l.Prime] (r : ℝ) (hr : (l : ℝ)⁻¹ ≤ r) (hr1 : r < 1) :
    ∃ N : Per.Acris l → ℝ, (∀ x, 0 ≤ N x ∧ N x ≤ 1) ∧ (∀ x y, N (x + y) ≤ max (N x) (N y)) ∧
      (∀ x, N (-x) = N x) ∧ (∀ x y, N (x * y) = N x * N y) ∧
      ∀ a : Per.Ainf l, N (algebraMap (Per.Ainf l) (Per.Acris l) a) =
        ⨆ n : ℕ, ‖(((a.coeff n).untilt : Per.OC l) : ℂ_[l])‖ ^ ((1 : ℝ) / (l : ℝ) ^ n) * r ^ n := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hr0 : 0 < r := (inv_pos.2 hl).trans_le hr
  let a : Per.Fl l → ℝ := fun x => ‖((x.untilt : Per.OC l) : ℂ_[l])‖
  have a01 : ∀ x, 0 ≤ a x ∧ a x ≤ 1 := fun x => ⟨norm_nonneg _, (GlobalTheory.RingBasics.mem_OC _).1 (x.untilt).2⟩
  have a0 : a 0 = 0 := by simp only [a, untilt_zero]; simp
  have a1 : a 1 = 1 := by simp [a]
  have amul : ∀ x y, a (x * y) = a x * a y := by intro x y; simp [a]
  have aadd : ∀ x y, a (x + y) ≤ max (a x) (a y) := fun x y => (GlobalTheory.T.untilt_norm_ultrametric_eq_zero l x y).1
  obtain ⟨N, hN⟩ : ∃ N : Per.Ainf l → ℝ,
      ∀ x, N x = ⨆ n : ℕ, a (x.coeff n) ^ ((1 : ℝ) / (l : ℝ) ^ n) * r ^ n := ⟨_, fun _ => rfl⟩
  obtain ⟨Nadd, Nneg, -⟩ := GlobalTheory.T.witt_vector_gauss_norm_ultrametric l (Per.Fl l) a a01 a0 a1 amul aadd r hr0 hr1 N hN
  have Nmul := GlobalTheory.T.wittVector_gaussNorm_mul l (Per.Fl l) a a01 a0 a1 amul aadd r hr0 hr1 N hN
  have he : ∀ n : ℕ, (0 : ℝ) < 1 / (l : ℝ) ^ n := fun n => by positivity
  have ht0 : ∀ (y : Per.Fl l) (n : ℕ), 0 ≤ a y ^ ((1 : ℝ) / (l : ℝ) ^ n) * r ^ n := fun y n =>
    mul_nonneg (Real.rpow_nonneg (a01 y).1 _) (pow_nonneg hr0.le _)
  have ht1 : ∀ (y : Per.Fl l) (n : ℕ), a y ^ ((1 : ℝ) / (l : ℝ) ^ n) * r ^ n ≤ r ^ n := fun y n =>
    mul_le_of_le_one_left (pow_nonneg hr0.le _) (Real.rpow_le_one (a01 y).1 (a01 y).2 (he n).le)
  have rank_lt_alt : ∀ x, 0 ≤ N x ∧ N x ≤ 1 := fun x => by
    rw [hN]
    exact ⟨Real.iSup_nonneg fun n => ht0 _ n,
      ciSup_le fun n => (ht1 _ n).trans (pow_le_one₀ hr0.le hr1.le)⟩
  have Nker : ∀ x, Per.θ l x = 0 → N x ≤ r := fun x hx => by
    rw [hN]
    refine ciSup_le fun n => ?_
    rcases n with _ | n
    · simpa using (norm_coeff_zero_le x hx).trans hr
    · exact (ht1 _ _).trans (pow_le_of_le_one hr0.le hr1.le n.succ_ne_zero)
  have Nl : N (l : Per.Ainf l) = r := by
    rw [hN]
    have hterm : ∀ n : ℕ, a ((l : Per.Ainf l).coeff n) ^ ((1 : ℝ) / (l : ℝ) ^ n) * r ^ n =
        if n = 1 then r else 0 := by
      intro n
      rw [WittVector.coeff_p]
      split_ifs with h
      · rw [a1, h, Real.one_rpow, one_mul, pow_one]
      · rw [a0, Real.zero_rpow (he n).ne', zero_mul]
    simp only [hterm]
    refine le_antisymm (ciSup_le fun n => by split_ifs; exacts [le_rfl, hr0.le]) ?_
    refine le_ciSup_of_le ⟨r, ?_⟩ 1 (by simp)
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs
    exacts [le_rfl, hr0.le]
  have N1 : N 1 = 1 := by
    have := Nmul l 1
    rw [mul_one, Nl] at this
    exact (mul_left_cancel₀ hr0.ne' (by rw [mul_one]; exact this)).symm
  have Npow : ∀ (x : Per.Ainf l) (k : ℕ), N (x ^ k) = N x ^ k := by
    intro x k
    induction k with
    | zero => simpa using N1
    | succ k ih => rw [pow_succ, Nmul, ih, pow_succ]
  obtain ⟨M, M0, Madd, Mneg, Mmul, MN⟩ := exists_ext_loc (S := Per.AinfP l)
    (Submonoid.powers (l : Per.Ainf l)) N (fun x => (rank_lt_alt x).1) Nadd Nneg Nmul (by
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Npow, Nl]
      exact pow_ne_zero _ hr0.ne')
  have M1 : ∀ s ∈ Per.Acris0 l, M s ≤ 1 := by
    let B : Subalgebra (Per.Ainf l) (Per.AinfP l) :=
      { carrier := {s | M s ≤ 1}
        mul_mem' := fun {x y} hx hy => by
          have hx' : M x ≤ 1 := hx
          have hy' : M y ≤ 1 := hy
          have : M (x * y) ≤ 1 := by rw [Mmul]; exact mul_le_one₀ hx' (M0 y) hy'
          exact this
        add_mem' := fun {x y} hx hy => by
          have hx' : M x ≤ 1 := hx
          have hy' : M y ≤ 1 := hy
          exact (Madd x y).trans (max_le hx' hy')
        algebraMap_mem' := fun y => by
          have : M (algebraMap (Per.Ainf l) (Per.AinfP l) y) ≤ 1 := by rw [MN]; exact (rank_lt_alt y).2
          exact this }
    have hB : Per.Acris0 l ≤ B := by
      refine GlobalTheory.RingIface.Acris0_le_of_dividedPowers l B fun x n y hx h => ?_
      have h1 := congrArg M h
      rw [Mmul, ← map_natCast (algebraMap (Per.Ainf l) (Per.AinfP l)), ← map_pow, MN, MN, Npow] at h1
      have h2 := pow_le_factorial l N rank_lt_alt N1 Nadd Nmul (by rw [Nl]; exact hr1) n
      rw [Nl] at h2
      have h3 : N x ^ n ≤ r ^ n := pow_le_pow_left₀ (rank_lt_alt x).1 (Nker x hx) n
      have h4 : 0 < r ^ n := pow_pos hr0 n
      have h6 : M y ≤ 1 := by
        by_contra h5
        push Not at h5
        nlinarith
      exact h6
    exact fun s hs => hB hs
  obtain ⟨-, -, hd, hv⟩ := acris_basic l
  obtain ⟨Q, Q01, Qadd, Qneg, Qmul, QM⟩ := exists_ext_compl
    (algebraMap (Per.Acris0 l) (Per.Acris l)) l (fun s : Per.Acris0 l => M (s : Per.AinfP l))
    (fun s => ⟨M0 _, M1 _ s.2⟩) (fun x y => Madd _ _) (fun x => Mneg _) (fun x y => Mmul _ _)
    (by
      have : ((l : Per.Acris0 l) : Per.AinfP l) = algebraMap (Per.Ainf l) (Per.AinfP l) l := by simp
      rw [this, MN, Nl]
      exact hr1) hd (fun s k => (hv s k).1)
  refine ⟨Q, Q01, Qadd, Qneg, Qmul, fun x => ?_⟩
  have h : algebraMap (Per.Ainf l) (Per.Acris l) x =
      algebraMap (Per.Acris0 l) (Per.Acris l) (algebraMap (Per.Ainf l) (Per.Acris0 l) x) :=
    GlobalTheory.RingIface.tower l x
  rw [h, QM, Subalgebra.coe_algebraMap, MN, hN]
end GlobalTheory.GaussExt
