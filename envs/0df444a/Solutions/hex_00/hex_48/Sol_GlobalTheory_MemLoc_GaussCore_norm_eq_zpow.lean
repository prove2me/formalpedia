-- Prove2me | solution 1 for GlobalTheory.MemLoc.GaussCore.norm_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:14:34.990301+00:00
-- url     : https://prove2.me/submissions/39388dbf-e051-42c4-b734-ffab65f20ce1

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_82.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcrisStatement
import Definitions.hex_e9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisNormOfNonzeroStatement
import Definitions.hex_6b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisGaussNormEventuallyMonomialStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_52.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowNorm
import Theorems.hex_c9.hex_78.Thm_GlobalTheory_MemLoc_GaussCore_le_of_homog
import Theorems.hex_49.hex_59.Thm_GlobalTheory_MemLoc_GaussCore_exists_pow_norm
import Theorems.hex_87.hex_ee.Thm_GlobalTheory_MemLoc_GaussCore_homog_eq
import Theorems.hex_6b.hex_1f.Thm_GlobalTheory_MemLoc_GaussCore_gauss_l
import Theorems.hex_85.hex_86.Thm_GlobalTheory_MemLoc_GaussCore_exp_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ec.hex_fd.Thm_GlobalTheory_GaussSlope_gauss_l
import Theorems.hex_79.hex_ac.Thm_GlobalTheory_MemLoc_crisP_injective
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d6.hex_17.Thm_GlobalTheory_T_acris_gauss_norm_eventually_monomial
import Theorems.hex_25.hex_c8.Thm_GlobalTheory_T_acris_norm_of_nonzero
import Theorems.hex_04.hex_b8.Thm_GlobalTheory_T_exists_gauss_norm_extension_acris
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.GaussCore
variable {l : ℕ} [Fact l.Prime]
set_option allowUnsafeReducibility true
attribute [local irreducible] Per.Acris Per.Bcris
namespace GlobalTheory.MemLoc.GaussCore
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (C : Core l) (a b : Per.Acris l) (x : Om l),
    b ≠ 0 → x ≠ 0 → C.j a = C.o x * C.j b → ∃ k : ℤ, ‖x‖ = (l : ℝ) ^ k := by
  intro l _ C a b x hb hx h
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hl : (0 : ℝ) < l := one_pos.trans hl1
  have hli : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.2 hl
  have hex : ∀ r : ℝ, ∃ N : Per.Acris l → ℝ, (l : ℝ)⁻¹ ≤ r → r < 1 → (∀ x, 0 ≤ N x ∧ N x ≤ 1) ∧ (∀ x y, N (x + y) ≤ max (N x) (N y)) ∧ (∀ x, N (-x) = N x) ∧ (∀ x y, N (x * y) = N x * N y) ∧ ∀ a : Per.Ainf l, N (algebraMap (Per.Ainf l) (Per.Acris l) a) = ⨆ n : ℕ, ‖(((a.coeff n).untilt : Per.OC l) : ℂ_[l])‖ ^ ((1 : ℝ) / (l : ℝ) ^ n) * r ^ n := by
    intro r
    by_cases h1 : (l : ℝ)⁻¹ ≤ r ∧ r < 1
    · obtain ⟨N, hN⟩ := GlobalTheory.T.exists_gauss_norm_extension_acris l r h1.1 h1.2
      exact ⟨N, fun _ _ => hN⟩
    · exact ⟨fun _ => 0, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose N hN using hex
  have ha : a ≠ 0 := by
    rintro rfl
    apply hb
    apply crisP_injective l C.j C.j_cris
    have := congrArg (fun z => C.o x⁻¹ * z) h
    simp only [map_zero, mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hx, map_one,
      one_mul] at this
    rw [← this, map_zero]
  obtain ⟨r₁, c, k, hr₁, hr₁', hc, hNa⟩ := GlobalTheory.T.acris_gauss_norm_eventually_monomial l N hN a (GlobalTheory.T.acris_norm_of_nonzero l N hN a ha)
  obtain ⟨r₂, c', k', hr₂, hr₂', hc', hNb⟩ := GlobalTheory.T.acris_gauss_norm_eventually_monomial l N hN b (GlobalTheory.T.acris_norm_of_nonzero l N hN b hb)
  obtain ⟨t, s, ht, hts⟩ := exists_pow_norm x hx
  obtain ⟨m, n, rfl⟩ : ∃ m n : ℕ, s = (m : ℤ) - n := ⟨s.toNat, (-s).toNat, by omega⟩
  have hl0 : ((l : ℕ) : Om l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hnl : ‖((l : ℕ) : Om l)‖ = (l : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[l] (Om l)), norm_algebraMap', Padic.norm_p]
  set y : Om l := x ^ t * (l : Om l) ^ m / (l : Om l) ^ n with hy
  have hy1 : ‖y‖ = 1 := by
    rw [hy, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, hts, hnl, zpow_sub₀ hl.ne']
    simp only [zpow_natCast, inv_pow]
    field_simp
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy1; exact zero_ne_one hy1
  have e1 : C.j (a ^ t * (l : Per.Acris l) ^ m) = C.o y * C.j (b ^ t * (l : Per.Acris l) ^ n) := by
    have e : y * (l : Om l) ^ n = x ^ t * (l : Om l) ^ m := div_mul_cancel₀ _ (pow_ne_zero _ hl0)
    have e' := congrArg C.o e
    simp only [map_mul, map_pow, map_natCast] at e' ⊢
    rw [h, mul_pow]
    linear_combination (-(C.j b) ^ t) * e'
  have e2 : C.j (b ^ t * (l : Per.Acris l) ^ n) = C.o y⁻¹ * C.j (a ^ t * (l : Per.Acris l) ^ m) := by
    rw [e1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy0, map_one, one_mul]
  obtain ⟨d1, c1, q1⟩ := homog_eq C _ _ y hy1.le e1
  obtain ⟨d2, c2, q2⟩ := homog_eq C _ _ y⁻¹ (by rw [norm_inv, hy1, inv_one]) e2
  have hk : k * t + m = k' * t + n := by
    refine exp_eq (c := c ^ t) (c' := c' ^ t) hli (lt_min hr₁ hr₂) (pow_pos hc t) fun r h1 h2 => ?_
    have hr : 0 < r := hli.trans h1
    have h3 : r < r₁ := h2.trans_le (min_le_left _ _)
    have h4 : r < r₂ := h2.trans_le (min_le_right _ _)
    obtain ⟨n01, nadd, nneg, nmul, nalg⟩ := hN r h1.le (h3.trans hr₁')
    have hNl : N r (l : Per.Acris l) = r := by
      rw [← map_natCast (algebraMap (Per.Ainf l) (Per.Acris l)), nalg, gauss_l r hr.le]
    have hN1 : N r 1 = 1 := by
      have := nmul (l : Per.Acris l) 1
      rw [mul_one, hNl] at this
      exact (mul_eq_left₀ hr.ne').1 this.symm
    have hpow : ∀ (x : Per.Acris l) (n : ℕ), N r (x ^ n) = N r x ^ n := by
      intro x n
      induction n with
      | zero => simpa using hN1
      | succ n ih => rw [pow_succ, nmul, ih, pow_succ]
    have e := le_antisymm (le_of_homog (N r) n01 nadd nneg nmul _ _ d1 c1 q1 hN1)
      (le_of_homog (N r) n01 nadd nneg nmul _ _ d2 c2 q2 hN1)
    rw [nmul, nmul, hpow, hpow, hpow, hpow, hNl, hNa r h1 h3, hNb r h1 h4] at e
    rw [zpow_add₀ hr.ne', zpow_add₀ hr.ne', zpow_mul, zpow_mul]
    simp only [zpow_natCast]
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, e]
  refine ⟨k' - k, ?_⟩
  apply (pow_left_inj₀ (norm_nonneg _) (zpow_pos hl _).le ht.ne').1
  rw [hts, ← zpow_natCast, ← zpow_mul]
  congr 1
  linear_combination hk
end GlobalTheory.MemLoc.GaussCore
