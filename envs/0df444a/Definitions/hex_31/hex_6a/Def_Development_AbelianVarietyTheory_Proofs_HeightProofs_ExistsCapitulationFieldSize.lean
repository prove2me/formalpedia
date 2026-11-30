-- Prove2me | Definitions.hex_31.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCapitulationFieldSize
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCapitulationFieldSize
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:50.1687+00:00
-- url     : https://prove2.me/theorems/316add2c-eace-5a3f-b07e-88e6027b3f9e
-- title:
--   Exists Capitulation Field Size
-- statement:
--   Definitions and structural lemmas for Exists Capitulation Field Size, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsCapitulationFieldSize.lean

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_28.hex_2f.Thm_GlobalTheory_Mem_extendIdealHom_span
import Theorems.hex_29.hex_1a.Thm_GlobalTheory_Mem_norm_typeNorm_sq_eq
import Theorems.hex_39.hex_54.Thm_GlobalTheory_Mem_span_image_eq_coeSubmodule_map
import Theorems.hex_4a.hex_47.Thm_GlobalTheory_Mem_span_singleton_prod_pow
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
open NumberField IsDedekindDomain GlobalTheory.FieldSize GlobalTheory.Mem
open scoped IntermediateField nonZeroDivisors
namespace GlobalTheory.FieldSize
section
variable {E : Type} [Field E] [NumberField E] (r : (E →+* ℂ) → ℕ) (n : ℕ)
noncomputable def typeNormMod (K : IntermediateField ℚ ℂ) (𝔞 : Ideal (𝓞 E)) : Submodule (𝓞 K) K :=
  ∏ τ : E →+* ℂ, Submodule.span (𝓞 K) {x : K | ∃ a ∈ 𝔞, (x : ℂ) = τ (a : E)} ^ r τ
def GenTypeNorm (K : IntermediateField ℚ ℂ) (β : K) (𝔞 : Ideal (𝓞 E)) : Prop :=
  Submodule.span (𝓞 K) {β} = typeNormMod r K 𝔞 ∧ ∀ σ : K →+* ℂ, ‖σ β‖ ^ 2 = (Ideal.absNorm 𝔞 : ℝ) ^ n
variable {r n}
theorem typeNormMod_eq (K : IntermediateField ℚ ℂ) [NumberField K] (hK : ∀ (τ : E →+* ℂ) x, τ x ∈ K)
    (𝔞 : Ideal (𝓞 E)) :
    typeNormMod r K 𝔞 = ∏ τ : E →+* ℂ, extendIdealHom (τ.codRestrict K (hK τ)) 𝔞 ^ r τ := by
  refine Finset.prod_congr rfl fun τ _ => ?_
  congr 1
  refine Eq.trans ?_ (span_image_eq_coeSubmodule_map (τ.codRestrict K (hK τ)) 𝔞)
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Subtype.ext_iff]
  rfl
theorem typeNormMod_mul (K : IntermediateField ℚ ℂ) [NumberField K] (hK : ∀ (τ : E →+* ℂ) x, τ x ∈ K)
    (I J : Ideal (𝓞 E)) : typeNormMod r K (I * J) = typeNormMod r K I * typeNormMod r K J := by
  simp only [typeNormMod_eq K hK, map_mul, mul_pow, Finset.prod_mul_distrib]
theorem GenTypeNorm.mul {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ∀ (τ : E →+* ℂ) x, τ x ∈ K)
    {I J : Ideal (𝓞 E)} {β γ : K} (h1 : GenTypeNorm r n K β I) (h2 : GenTypeNorm r n K γ J) :
    GenTypeNorm r n K (β * γ) (I * J) := by
  refine ⟨?_, fun σ => ?_⟩
  · rw [typeNormMod_mul K hK, ← h1.1, ← h2.1, Submodule.span_mul_span, Set.singleton_mul_singleton]
  · rw [map_mul, map_mul, norm_mul, mul_pow, h1.2, h2.2, Nat.cast_mul, mul_pow]
theorem GenTypeNorm.cancel {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ∀ (τ : E →+* ℂ) x, τ x ∈ K)
    {I J : Ideal (𝓞 E)} {β γ : K} (hβ : β ≠ 0) (h1 : GenTypeNorm r n K β I) (h2 : GenTypeNorm r n K γ (I * J)) :
    GenTypeNorm r n K (β⁻¹ * γ) J := by
  refine ⟨?_, fun σ => ?_⟩
  · rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span, h2.1, typeNormMod_mul K hK, ← h1.1, ← mul_assoc,
      Submodule.span_mul_span, Set.singleton_mul_singleton, inv_mul_cancel₀ hβ, ← Submodule.one_eq_span, one_mul]
  · have h3 := h2.2 σ
    rw [map_mul, Nat.cast_mul, mul_pow, ← h1.2 σ] at h3
    have h4 : ‖σ β‖ ≠ 0 := by
      rw [norm_ne_zero_iff, map_ne_zero]; exact hβ
    rw [map_mul, map_inv₀, norm_mul, norm_inv, mul_pow, h3]
    field_simp
theorem genTypeNorm_span [IsCMField E] [IsGalois ℚ E] (hr : ∀ τ, r τ + r (ComplexEmbedding.conjugate τ) = n)
    (K : IntermediateField ℚ ℂ) [NumberField K] (hK : ∀ (τ : E →+* ℂ) x, τ x ∈ K) (a : 𝓞 E) :
    GenTypeNorm r n K (∏ τ : E →+* ℂ, (⟨τ (a : E), hK τ _⟩ : K) ^ r τ) (Ideal.span {a}) := by
  refine ⟨?_, fun σ => ?_⟩
  · simp only [typeNormMod_eq K hK, extendIdealHom_span, span_singleton_prod_pow]
    rfl
  · have := norm_typeNorm_sq_eq E r n hr K hK (a : E) σ
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    rw [← Algebra.coe_norm_int] at this
    rw [Rat.cast_intCast] at this
    exact this
variable (r n)
def HasTypeNormGen (F : IntermediateField ℚ ℂ) (𝔞 : Ideal (𝓞 E)) : Prop :=
  ∃ β : F, β ≠ 0 ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (h : F ≤ K),
    GenTypeNorm r n K (IntermediateField.inclusion h β) 𝔞
variable {r n}
theorem HasTypeNormGen.mul {F : IntermediateField ℚ ℂ} (hF : ∀ (τ : E →+* ℂ) x, τ x ∈ F) {I J : Ideal (𝓞 E)}
    (hI : HasTypeNormGen r n F I) (hJ : HasTypeNormGen r n F J) : HasTypeNormGen r n F (I * J) := by
  obtain ⟨β, h0, hβ⟩ := hI
  obtain ⟨γ, h1, hγ⟩ := hJ
  refine ⟨β * γ, mul_ne_zero h0 h1, fun K _ hK => ?_⟩
  rw [map_mul]
  exact (hβ K hK).mul (fun τ x => hK (hF τ x)) (hγ K hK)
theorem HasTypeNormGen.cancel {F : IntermediateField ℚ ℂ} (hF : ∀ (τ : E →+* ℂ) x, τ x ∈ F) {I J : Ideal (𝓞 E)}
    (hI : HasTypeNormGen r n F I) (hJ : HasTypeNormGen r n F (I * J)) : HasTypeNormGen r n F J := by
  obtain ⟨β, h0, hβ⟩ := hI
  obtain ⟨γ, h1, hγ⟩ := hJ
  refine ⟨β⁻¹ * γ, mul_ne_zero (inv_ne_zero h0) h1, fun K _ hK => ?_⟩
  rw [map_mul, map_inv₀]
  exact (hβ K hK).cancel (fun τ x => hK (hF τ x)) ((map_ne_zero _).2 h0) (hγ K hK)
theorem hasTypeNormGen_span [IsCMField E] [IsGalois ℚ E] (hr : ∀ τ, r τ + r (ComplexEmbedding.conjugate τ) = n)
    {F : IntermediateField ℚ ℂ} (hF : ∀ (τ : E →+* ℂ) x, τ x ∈ F) {a : 𝓞 E} (ha : a ≠ 0) :
    HasTypeNormGen r n F (Ideal.span {a}) := by
  refine ⟨∏ τ : E →+* ℂ, (⟨τ (a : E), hF τ _⟩ : F) ^ r τ, ?_, fun K _ hK => ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ ?_
    intro h
    have h' : τ (a : E) = 0 := congrArg Subtype.val h
    rw [map_eq_zero] at h'
    exact ha (by exact_mod_cast h')
  · rw [map_prod]
    simp only [map_pow]
    exact genTypeNorm_span hr K (fun τ x => hK (hF τ x)) a
theorem HasTypeNormGen.hasTypeNormGen_of_class_eq [IsCMField E] [IsGalois ℚ E]
    (hr : ∀ τ, r τ + r (ComplexEmbedding.conjugate τ) = n)
    {F : IntermediateField ℚ ℂ} (hF : ∀ (τ : E →+* ℂ) x, τ x ∈ F) {I J : (Ideal (𝓞 E))⁰}
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) (hJ : HasTypeNormGen r n F (J : Ideal (𝓞 E))) :
    HasTypeNormGen r n F (I : Ideal (𝓞 E)) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 h
  refine (hasTypeNormGen_span hr hF hx).cancel hF ?_
  rw [hxy]
  exact (hasTypeNormGen_span hr hF hy).mul hF hJ
def typeNormClasses [IsCMField E] [IsGalois ℚ E] (hr : ∀ τ, r τ + r (ComplexEmbedding.conjugate τ) = n)
    (F : {F : IntermediateField ℚ ℂ // ∀ (τ : E →+* ℂ) x, τ x ∈ F}) : Subgroup (ClassGroup (𝓞 E)) where
  carrier := {c | ∃ I : (Ideal (𝓞 E))⁰, ClassGroup.mk0 I = c ∧ HasTypeNormGen r n F.1 (I : Ideal (𝓞 E))}
  one_mem' := ⟨1, map_one _, by
    have := hasTypeNormGen_span hr F.2 (a := 1) one_ne_zero
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top] at this
    exact this⟩
  mul_mem' := by
    rintro _ _ ⟨I, rfl, hI⟩ ⟨J, rfl, hJ⟩
    exact ⟨I * J, map_mul _ _ _, hI.mul F.2 hJ⟩
  inv_mem' := by
    rintro _ ⟨I, rfl, hI⟩
    obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 I)⁻¹
    refine ⟨J, hJ, hI.cancel F.2 ?_⟩
    have h1 := hasTypeNormGen_span hr F.2 (a := 1) one_ne_zero
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top] at h1
    exact HasTypeNormGen.hasTypeNormGen_of_class_eq hr F.2 (I := I * J) (J := 1) (by rw [map_mul, hJ, mul_inv_cancel, map_one]) h1
end
end GlobalTheory.FieldSize


