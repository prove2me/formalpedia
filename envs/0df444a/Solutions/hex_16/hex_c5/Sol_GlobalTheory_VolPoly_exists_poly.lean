-- Prove2me | solution 1 for GlobalTheory.VolPoly.exists_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:43:31.393649+00:00
-- url     : https://prove2.me/submissions/009ff1bf-d0ec-4555-b3a2-b5cf4424fefe

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EventuallySectionAndRelAmplePowDivStatement
import Definitions.hex_0c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsGrowthBasicPropertiesAbelianVarietyStatement
import Definitions.hex_0b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarizedAbelianAmpleExistsPositiveVolumeStatement
import Definitions.hex_37.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousVolumeVeryAmpleProductsStatement
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Definitions.hex_08.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousPolynomialVolumePullbackCombina
import Theorems.hex_cd.hex_76.Thm_GlobalTheory_VolPoly_eval_mul_of_isHomogeneous
import Theorems.hex_d9.hex_19.Thm_GlobalTheory_VolPoly_eval_aeval
import Theorems.hex_e4.hex_c3.Thm_GlobalTheory_VolPoly_eval_eq_of_ample
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open GlobalTheory GlobalTheory.VolPoly
open Filter Topology MvPolynomial
variable {I κ : Type} [Fintype I] [Fintype κ]
variable {g : ℕ} {V : (I → ℤ) → ℝ → Prop} {Am VA Eff : (I → ℤ) → Prop}
namespace GlobalTheory.VolPoly
theorem _root_.solution
    (dom : ∀ x y, Am x → ∀ᶠ t : ℕ in atTop, Eff (t • x - y) ∧ Am (t • x - y))
    (va : ∀ x, Am x → ∃ d : ℕ, 1 ≤ d ∧ VA (d • x))
    (uniq : ∀ x δ δ', V x δ → V x δ' → δ = δ')
    (mono : ∀ x x' δ δ', Eff (x' - x) → V x δ → V x' δ' → δ ≤ δ')
    (pow : ∀ x δ (a : ℕ), 1 ≤ a → V x δ → V (a • x) ((a : ℝ) ^ g * δ))
    (ex : ∀ x, Am x → ∃ δ, V x δ)
    (poly : ∀ (κ : Type) [Fintype κ] (η : Option κ → I → ℤ), (∀ k, VA (η k)) →
      ∃ Φ : MvPolynomial (Option κ) ℚ, Φ.IsHomogeneous g ∧
      ∀ n : Option κ → ℕ, (∀ k, 1 ≤ n k) → V (∑ k, (n k : ℤ) • η k) ((eval (fun k => (n k : ℚ)) Φ : ℚ) : ℝ)) :
    ∃ Φ : MvPolynomial I ℚ, Φ.IsHomogeneous g ∧ ∀ ε, Am ε → V ε ((eval (fun i => (ε i : ℚ)) Φ : ℚ) : ℝ) := by
  classical
  by_cases h : ∃ ε₀, Am ε₀
  swap
  · exact ⟨0, isHomogeneous_zero _ _ _, fun ε hε => (h ⟨ε, hε⟩).elim⟩
  obtain ⟨ε₀, h₀⟩ := h
  obtain ⟨d₀, hd₀, hv₀⟩ := va ε₀ h₀
  choose t ht using fun i : I => (dom ε₀ (-Pi.single i 1) h₀).exists
  choose d hd hv using fun i : I => va _ (ht i).2
  let η : Option I → I → ℤ := fun o => Option.elim o (d₀ • ε₀) fun i => d i • (t i • ε₀ - -Pi.single i 1)
  have hη : ∀ o, VA (η o) := by rintro (_ | i); exacts [hv₀, hv i]
  obtain ⟨Φ, hΦ, hV⟩ := poly I η hη
  let y : Option I → MvPolynomial I ℚ := fun o =>
    Option.elim o (∑ i, C (-(t i : ℚ) / d₀) * X i) fun i => C (1 / (d i : ℚ)) * X i
  have hy : ∀ o, (y o).IsHomogeneous 1 := by
    rintro (_ | i)
    · exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _
    · exact (isHomogeneous_X _ _).C_mul _
  refine ⟨aeval y Φ, by simpa using hΦ.aeval y hy, fun ε hε => ?_⟩
  obtain ⟨δ, hδ⟩ := ex ε hε
  have hdv : ∀ i, ∃ e : ℕ, ∏ j, d j = d i * e := fun i => Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  choose e he using hdv
  have hD : 1 ≤ ∏ j, d j := Nat.succ_le_of_lt (Finset.prod_pos fun j _ => hd j)
  generalize ∏ j, d j = D at he hD
  let m : Option I → ℤ := fun o => Option.elim o (-(D * ∑ i, t i * ε i)) fun i => d₀ * e i * ε i
  have hN : 1 ≤ d₀ * D := Nat.mul_pos hd₀ hD
  have hm : (d₀ * D) • ε = ∑ o, m o • η o := by
    rw [Fintype.sum_option]
    funext j
    have s : ∀ i, (m (some i) • η (some i)) j =
        d₀ * D * ε₀ j * (t i * ε i) + (if j = i then (d₀ * D * ε i : ℤ) else 0) := fun i => by
      have he' : (D : ℤ) = d i * e i := by exact_mod_cast he i
      simp only [m, η, Option.elim, Pi.smul_apply, sub_neg_eq_add, Pi.add_apply, Pi.single_apply, smul_eq_mul,
        nsmul_eq_mul, he', Pi.mul_apply, Pi.natCast_apply]
      split_ifs <;> ring
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_congr rfl fun i _ => s i, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp only [m, η, Option.elim, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast
    ring
  have key := eval_eq_of_ample dom va uniq mono pow
    (fun η' h' => (poly (Option I) η' h').imp fun _ h => h.2) hη hΦ hV hε hδ hN hm
  have e₁ : (fun o => (m o : ℚ)) = fun o => ((d₀ * D : ℕ) : ℚ) * eval (fun i => (ε i : ℚ)) (y o) := by
    have n₀ : (d₀ : ℚ) ≠ 0 := by exact_mod_cast (by omega : d₀ ≠ 0)
    funext o
    rcases o with _ | i
    · simp only [m, y, Option.elim, map_sum, map_mul, eval_C, eval_X]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    · have n₁ : (d i : ℚ) ≠ 0 := by exact_mod_cast (by have := hd i; omega : d i ≠ 0)
      simp only [m, y, Option.elim, map_mul, eval_C, eval_X, he i]
      push_cast
      field_simp
  rw [e₁, eval_mul_of_isHomogeneous hΦ, ← eval_aeval, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] at key
  have hpos : (0 : ℝ) < ((d₀ * D : ℕ) : ℝ) ^ g := pow_pos (by exact_mod_cast hN) g
  rwa [mul_left_cancel₀ hpos.ne' key]
end GlobalTheory.VolPoly
