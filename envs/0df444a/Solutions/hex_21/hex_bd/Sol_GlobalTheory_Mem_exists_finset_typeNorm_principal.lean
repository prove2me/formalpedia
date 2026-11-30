-- Prove2me | solution 1 for GlobalTheory.Mem.exists_finset_typeNorm_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:25:55.813672+00:00
-- url     : https://prove2.me/submissions/fec7c694-f550-456d-b36d-53ef0006cc41

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Theorems.hex_39.hex_54.Thm_GlobalTheory_Mem_span_image_eq_coeSubmodule_map
import Theorems.hex_28.hex_2f.Thm_GlobalTheory_Mem_extendIdealHom_span
import Theorems.hex_82.hex_03.Thm_GlobalTheory_Mem_extendIdealHom_fg
import Theorems.hex_4a.hex_47.Thm_GlobalTheory_Mem_span_singleton_prod_pow
import Theorems.hex_0e.hex_5a.Thm_GlobalTheory_Mem_fg_prod_pow
import Theorems.hex_4c.hex_34.Thm_GlobalTheory_Mem_exists_rep_pow_classNumber
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_29.hex_1a.Thm_GlobalTheory_Mem_norm_typeNorm_sq_eq
import Theorems.hex_39.hex_29.Thm_GlobalTheory_submodule_eq_span_of_pow_eq_span_pow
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
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem
namespace GlobalTheory.Mem
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (r : (E →+* ℂ) → ℕ) (n : ℕ), (∀ τ, r τ + r (ComplexEmbedding.conjugate τ) = n) → ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], (∀ z ∈ S, z ∈ K) → (∀ (τ : E →+* ℂ) x, τ x ∈ K) → ∀ 𝔞 : Ideal (𝓞 E), 𝔞 ≠ ⊥ → ∃ β : K, β ≠ 0 ∧ Submodule.span (𝓞 K) {β} = ∏ τ : E →+* ℂ, Submodule.span (𝓞 K) {x : K | ∃ a ∈ 𝔞, (x : ℂ) = τ (a : E)} ^ r τ ∧ ∀ σ : K →+* ℂ, ‖σ β‖ ^ 2 = (Ideal.absNorm 𝔞 : ℝ) ^ n := by
  intro E _ _ _ _ r n hr
  classical
  set h := Fintype.card (ClassGroup (𝓞 E)) with hh
  have hpos : 0 < h := Fintype.card_pos
  choose 𝔠 γ h𝔠 hγ0 hγ using exists_rep_pow_classNumber E
  have hex : ∀ c, ∃ z : ℂ, z ^ h = ∏ τ : E →+* ℂ, τ (γ c : E) ^ r τ := fun c =>
    IsAlgClosed.exists_pow_nat_eq _ hpos
  choose b hb using hex
  refine ⟨Finset.univ.image b, ?_, ?_⟩
  · intro z hz
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hz
    refine IsAlgebraic.of_pow hpos ?_
    rw [hb]
    refine IsIntegral.isAlgebraic (IsIntegral.prod _ fun τ _ => IsIntegral.pow ?_ _)
    exact (Algebra.IsIntegral.isIntegral (R := ℚ) (γ c : E)).map τ.toRatAlgHom
  intro K _ hS hK 𝔞 h𝔞
  have : NumberField K := NumberField.mk
  let f : (E →+* ℂ) → (E →+* K) := fun τ => τ.codRestrict K (hK τ)
  let N : 𝓞 E → K := fun a => ∏ τ : E →+* ℂ, f τ (a : E) ^ r τ
  have hN0 : ∀ a, a ≠ 0 → N a ≠ 0 := fun a ha =>
    Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (by
      rw [map_ne_zero]; exact_mod_cast ha)
  have hNabs : ∀ (a : 𝓞 E) (σ : K →+* ℂ),
      ‖σ (N a)‖ ^ 2 = (Ideal.absNorm (Ideal.span {a}) : ℝ) ^ n := by
    intro a σ
    have := norm_typeNorm_sq_eq E r n hr K hK (a : E) σ
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    rw [← Algebra.coe_norm_int] at this
    rw [Rat.cast_intCast] at this
    exact this
  let Φ : Ideal (𝓞 E) → Submodule (𝓞 K) K := fun I => ∏ τ : E →+* ℂ, extendIdealHom (f τ) I ^ r τ
  have hΦmul : ∀ I J, Φ (I * J) = Φ I * Φ J := by
    intro I J
    simp only [Φ, map_mul, mul_pow, Finset.prod_mul_distrib]
  have hΦpow : ∀ I, Φ (I ^ h) = Φ I ^ h := by
    intro I
    simp only [Φ, map_pow, ← Finset.prod_pow, ← pow_mul, mul_comm]
  have hΦspan : ∀ a, Φ (Ideal.span {a}) = Submodule.span (𝓞 K) {N a} := by
    intro a
    simp only [Φ, N, extendIdealHom_span, span_singleton_prod_pow]
  have hgoal : ∏ τ : E →+* ℂ, Submodule.span (𝓞 K) {x : K | ∃ a ∈ 𝔞, (x : ℂ) = τ (a : E)} ^ r τ
      = Φ 𝔞 := by
    refine Finset.prod_congr rfl fun τ _ => ?_
    congr 1
    refine Eq.trans ?_ (span_image_eq_coeSubmodule_map (f τ) 𝔞)
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff]
    rfl
  rw [hgoal]
  let 𝔞' : (Ideal (𝓞 E))⁰ := ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞⟩
  set c := ClassGroup.mk0 𝔞' with hc
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 (hc.symm.trans (h𝔠 c).symm)
  have hxy' : Ideal.span {x} * 𝔞 = Ideal.span {y} * (𝔠 c : Ideal (𝓞 E)) := hxy
  let βc : K := ⟨b c, hS _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hβc : βc ^ h = N (γ c) := by
    apply Subtype.ext
    simp only [βc, N, SubmonoidClass.coe_pow, IntermediateField.coe_prod, hb]
    rfl
  have hβc0 : βc ≠ 0 := by
    intro h0
    rw [h0, zero_pow hpos.ne'] at hβc
    exact hN0 _ (hγ0 c) hβc.symm
  have hΦc : Φ (𝔠 c) = Submodule.span (𝓞 K) {βc} := by
    refine GlobalTheory.submodule_eq_span_of_pow_eq_span_pow K _ βc h hpos hβc0
      (fg_prod_pow _ _ _ fun τ => extendIdealHom_fg _ _) ?_
    rw [← hΦpow, hγ, hΦspan, hβc]
  have hcabs : ∀ σ : K →+* ℂ, ‖σ βc‖ ^ 2 = (Ideal.absNorm (𝔠 c : Ideal (𝓞 E)) : ℝ) ^ n := by
    intro σ
    have := hNabs (γ c) σ
    rw [← hγ, ← hβc, map_pow, map_pow, norm_pow, Nat.cast_pow, ← pow_mul, ← pow_mul,
      mul_comm _ 2, mul_comm _ n, pow_mul, pow_mul] at this
    exact (pow_left_inj₀ (by positivity) (by positivity) hpos.ne').1 this
  refine ⟨(N x)⁻¹ * (N y * βc), mul_ne_zero (inv_ne_zero (hN0 x hx)) (mul_ne_zero (hN0 y hy) hβc0),
    ?_, ?_⟩
  · have h1 := congrArg Φ hxy'
    rw [hΦmul, hΦmul, hΦspan, hΦspan, hΦc] at h1
    rw [← Set.singleton_mul_singleton, ← Set.singleton_mul_singleton, ← Submodule.span_mul_span,
      ← Submodule.span_mul_span, ← h1, ← mul_assoc, Submodule.span_mul_span,
      Set.singleton_mul_singleton, inv_mul_cancel₀ (hN0 x hx), ← Submodule.one_eq_span, one_mul]
  · intro σ
    have h1 := congrArg (fun I => (Ideal.absNorm I : ℝ) ^ n) hxy'
    simp only [map_mul, Nat.cast_mul, mul_pow] at h1
    rw [← hNabs x σ, ← hNabs y σ, ← hcabs σ] at h1
    have h2 : ‖σ (N x)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, map_ne_zero]; exact hN0 x hx
    rw [map_mul, map_mul, map_inv₀, norm_mul, norm_mul, norm_inv, mul_pow, mul_pow, ← h1]
    field_simp
end GlobalTheory.Mem
