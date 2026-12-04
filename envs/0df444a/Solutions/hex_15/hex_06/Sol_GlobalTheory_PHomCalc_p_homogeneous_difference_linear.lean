-- Prove2me | solution 1 for GlobalTheory.PHomCalc.p_homogeneous_difference_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:26:24.544776+00:00
-- url     : https://prove2.me/submissions/94a37093-e0d5-47b3-b170-6ad6555ce7e5

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PHomogeneousDifferenceLinear
import Theorems.hex_54.hex_b2.Thm_GlobalTheory_PHomCalc_RightAffine_unique
import Theorems.hex_fb.hex_48.Thm_GlobalTheory_PHomCalc_RightAffine_sub_mul
import Theorems.hex_21.hex_d8.Thm_GlobalTheory_PHomCalc_RightAffine_add_linear
import Theorems.hex_15.hex_04.Thm_GlobalTheory_PHomCalc_RightAffine_const_mul
import Theorems.hex_23.hex_24.Thm_GlobalTheory_PHomCalc_RightAffine_comp_mul
import Theorems.hex_0e.hex_73.Thm_GlobalTheory_PHomCalc_RightAffine_congr
import Theorems.hex_64.hex_86.Thm_GlobalTheory_PHomCalc_RightAffine_anti_of_concave
import Theorems.hex_be.hex_b1.Thm_GlobalTheory_PHomCalc_const_of_rightAffine_zero
import Theorems.hex_10.hex_30.Thm_GlobalTheory_PHomCalc_slopes_const
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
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
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PHomCalc
namespace GlobalTheory.PHomCalc
theorem _root_.solution : ∀ (p h s m : ℕ), 2 ≤ p → s < h → 1 ≤ m → ∀ A B : ℝ → ℝ, ConcaveOn ℝ (Set.Ioc 0 1) A → ConcaveOn ℝ (Set.Ioc 0 1) B → ContinuousOn A (Set.Ioc 0 1) → ContinuousOn B (Set.Ioc 0 1) → (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ (k : ℤ) (δ : ℝ), 0 < δ ∧ r + δ ≤ 1 ∧ ∀ t ∈ Set.Icc r (r + δ), A t = A r + k * (t - r)) → (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ (k : ℤ) (δ : ℝ), 0 < δ ∧ r + δ ≤ 1 ∧ ∀ t ∈ Set.Icc r (r + δ), B t = B r + k * (t - r)) → (∀ r ∈ Set.Ioc (0 : ℝ) 1, (p : ℝ) ^ h * B (r / (p : ℝ) ^ h) = B r + s * r) → (∀ r ∈ Set.Ioc (0 : ℝ) (1 / p), A (p * r) - m * B (p * r) = p * (A r - m * B r)) → ∃ n : ℤ, ∀ r ∈ Set.Ioc (0 : ℝ) 1, A r - m * B r = n * r := by
  intro p h s m hp hs hm A B hAc hBc hAcont hBcont hA hB hBq hG
  have hp0 : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hq0 : (0:ℝ) < (p:ℝ) ^ h := by positivity
  have hq1 : (1:ℝ) ≤ (p:ℝ) ^ h := one_le_pow₀ hp1.le
  choose! kA δA hδA hδA1 hA' using hA
  choose! kB δB hδB hδB1 hB' using hB
  have raA : ∀ r ∈ Set.Ioo (0:ℝ) 1, RightAffine A r (kA r) :=
    fun r hr => ⟨δA r, hδA r hr, hA' r hr⟩
  have raB : ∀ r ∈ Set.Ioo (0:ℝ) 1, RightAffine B r (kB r) :=
    fun r hr => ⟨δB r, hδB r hr, hB' r hr⟩
  have antiA : ∀ r t : ℝ, 0 < r → r < t → t < 1 → kA t ≤ kA r := fun r t hr hrt ht => by
    exact_mod_cast RightAffine.anti_of_concave hAc hr hrt ht (raA r ⟨hr, by linarith⟩)
      (raA t ⟨by linarith, ht⟩)
  have antiB : ∀ r t : ℝ, 0 < r → r < t → t < 1 → kB t ≤ kB r := fun r t hr hrt ht => by
    exact_mod_cast RightAffine.anti_of_concave hBc hr hrt ht (raB r ⟨hr, by linarith⟩)
      (raB t ⟨by linarith, ht⟩)
  have hbq : ∀ r : ℝ, 0 < r → r < 1 → kB (r / (p:ℝ) ^ h) = kB r + s := by
    intro r hr hr1
    have hrq : r / (p:ℝ) ^ h ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨by positivity, lt_of_le_of_lt (div_le_self hr.le hq1) hr1⟩
    have h1 := ((raB _ hrq).comp_mul (c := 1 / (p:ℝ) ^ h) (r := r) (by positivity)
      (by ring)).const_mul ((p:ℝ) ^ h)
    have h2 := (raB r ⟨hr, hr1⟩).add_linear (s:ℝ)
    have h3 : RightAffine (fun t => B t + s * t) r
        ((p:ℝ) ^ h * (1 / (p:ℝ) ^ h * kB (r / (p:ℝ) ^ h))) := by
      refine h1.congr (ε := 1 - r) (by linarith) (fun t ht => ?_)
      have := hBq t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [show 1 / (p:ℝ) ^ h * t = t / (p:ℝ) ^ h by ring]; exact this
    have := h3.unique h2
    rw [← mul_assoc, mul_one_div_cancel hq0.ne', one_mul] at this
    exact_mod_cast this
  have hgp : ∀ r : ℝ, 0 < r → r < 1 / (p:ℝ) →
      kA (p * r) - m * kB (p * r) = kA r - m * kB r := by
    intro r hr hrp
    have hpr1 : (p:ℝ) * r < 1 := by rwa [lt_div_iff₀ hp0, mul_comm] at hrp
    have hp1' : 1 / (p:ℝ) < 1 := by rw [div_lt_one hp0]; exact hp1
    have hr1 : r < 1 := by linarith
    have hpr : (p:ℝ) * r ∈ Set.Ioo (0:ℝ) 1 := ⟨by positivity, hpr1⟩
    have h1 := ((raA _ hpr).sub_mul (m:ℝ) (raB _ hpr)).comp_mul (r := r) hp0 rfl
    have h2 := ((raA r ⟨hr, hr1⟩).sub_mul (m:ℝ) (raB r ⟨hr, hr1⟩)).const_mul (p:ℝ)
    have h3 := h1.congr (ε := 1 / (p:ℝ) - r) (by linarith) (fun t ht => by
      exact hG t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have := h3.unique h2
    have := mul_left_cancel₀ hp0.ne' this
    exact_mod_cast this
  have hconst := slopes_const hp hs hm kA kB antiA antiB hbq hgp
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = kA (1/2) - m * kB (1/2) := ⟨_, rfl⟩
  have raG : ∀ r ∈ Set.Ioo (0:ℝ) 1, RightAffine (fun t => A t - m * B t) r n := by
    intro r hr
    have := (raA r hr).sub_mul (m:ℝ) (raB r hr)
    have e := hconst (1/2) r (by norm_num) (by norm_num) hr.1 hr.2
    have e' : ((kA r : ℝ) - m * kB r) = (n:ℝ) := by rw [hn]; exact_mod_cast e
    rwa [e'] at this
  have raH : ∀ r ∈ Set.Ioo (0:ℝ) 1,
      RightAffine (fun t => (fun t => A t - m * B t) t + (-(n:ℝ)) * t) r 0 := by
    intro r hr
    have := (raG r hr).add_linear (-(n:ℝ))
    rwa [add_neg_cancel] at this
  have hcont : ContinuousOn (fun t => (fun t => A t - m * B t) t + (-(n:ℝ)) * t)
      (Set.Ioc 0 1) :=
    (hAcont.sub (continuousOn_const.mul hBcont)).add (continuousOn_const.mul continuousOn_id)
  have hH := const_of_rightAffine_zero hcont raH
  have hpinv : (p:ℝ) * (1 / p) = 1 := mul_one_div_cancel hp0.ne'
  have hpm : (1:ℝ) / p ∈ Set.Ioc (0:ℝ) (1 / p) := ⟨by positivity, le_rfl⟩
  have hGp := hG (1 / p) hpm
  rw [hpinv] at hGp
  have hHp := hH (1 / p) ⟨by positivity, by rw [div_le_one hp0]; exact hp1.le⟩
  simp only at hHp
  have key : ((p:ℝ) - 1) * ((A 1 - m * B 1) - n) = 0 := by
    linear_combination (-1) * hGp + (-(p:ℝ)) * hHp + (-(n:ℝ)) * hpinv
  have hG1 : A 1 - m * B 1 = n := by
    have hne : (p:ℝ) - 1 ≠ 0 := by linarith
    have := (mul_eq_zero.mp key).resolve_left hne
    linarith
  refine ⟨n, fun r hr => ?_⟩
  have := hH r hr
  simp only at this
  linarith
end GlobalTheory.PHomCalc
