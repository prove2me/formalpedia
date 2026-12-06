-- Prove2me | solution 1 for GlobalTheory.T.rational_central_unipotent_translate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:21:46.271471+00:00
-- url     : https://prove2.me/submissions/4cfc5515-f6cc-4850-9761-acec9db5bcbd

import Mathlib
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_c3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslateStatement
import Theorems.hex_ec.hex_15.Thm_GlobalTheory_ThK_UnipDom_RatCentral_fA_incV
import Theorems.hex_f6.hex_34.Thm_GlobalTheory_ThK_UnipDom_RatCentral_fA_incV_right
import Theorems.hex_d3.hex_c8.Thm_GlobalTheory_ThK_UnipDom_RatCentral_fA_sub_smul
import Theorems.hex_1b.hex_26.Thm_GlobalTheory_ThK_UnipDom_RatCentral_fA_unitary
import Theorems.hex_f8.hex_3a.Thm_GlobalTheory_ThK_UnipDom_RatCentral_form_swap
import Theorems.hex_5f.hex_4b.Thm_GlobalTheory_ThK_UnipDom_RatCentral_gam_map_mulVec
import Theorems.hex_dc.hex_96.Thm_GlobalTheory_ThK_UnipDom_RatCentral_gam_map_unitary
import Theorems.hex_9e.hex_63.Thm_GlobalTheory_ThK_UnipDom_RatCentral_incM_mulVec_incV
import Theorems.hex_72.hex_ee.Thm_GlobalTheory_ThK_UnipDom_RatCentral_inclR_algebraMap
import Theorems.hex_42.hex_cc.Thm_GlobalTheory_ThK_UnipDom_RatCentral_sig_sig
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom.RatCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.ThK.UnipDom.RatCentral
end
end
section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom.RatCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem exists_rat_translate_coC : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ),
    IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ q : F,
    ∃ γ ∈ unip σ W H', γ ∈ ratU σ W.J ∧ ∀ u ∈ unip σ W H', coA σ W.J H' (γ * u) = coA σ W.J H' u ∧
      coC σ W.J H' (γ * u) = algebraMap (AF F) (AE F E) (algebraMap F (AF F) q) + coC σ W.J H' u := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' r s i₀ i₁ hCM hW hH q
  have hσ := sig_sig hCM
  have hJ := hW.skew
  let g : GL (Fin d) E := gamGL σ W.J H'.x hH.xx (algebraMap F E q)
  let γ : UA σ W.J := ⟨Matrix.GeneralLinearGroup.map (inclR (F := F) (E := E) (AF F)) g, gam_map_unitary hσ hJ hH.xx q⟩
  have hmat : ∀ w, mat γ *ᵥ w = w - (inclR (F := F) (AF F) (algebraMap F E q) *
      (incV F (vc σ W.J H'.x) ⬝ᵥ w)) • incV F H'.x := gam_map_mulVec σ W.J H'.x _
  have hcx : ∀ w, incV F (vc σ W.J H'.x) ⬝ᵥ w = fA σ W.J w (incV F H'.x) := fun w => by
    rw [fA_incV_right, dotProduct_comm]
  have hyx : form σ W.J H'.y H'.x = -1 := by rw [form_swap hσ hJ, hH.xy, map_one]
  have hxy : fA σ W.J (incV F H'.x) (incV F H'.y) = 1 := by rw [fA_incV, hH.xy, map_one]
  refine ⟨γ, Subgroup.subset_closure ⟨?_, fun z => ⟨_, by rw [hmat, sub_eq_add_neg, ← neg_smul]⟩⟩,
    Subgroup.mem_subgroupOf.mpr ⟨g, rfl⟩, fun u hu => ?_⟩
  · rw [hmat, hcx, fA_incV, hH.xx, map_zero, mul_zero, zero_smul, sub_zero]
  have hux : mat u *ᵥ incV F H'.x = incV F H'.x :=
    (Subgroup.closure_le (K := stab σ W.J (incV F H'.x))).mpr (fun g hg => hg.1) hu
  refine ⟨funext fun j => ?_, ?_⟩
  · have he : incM F H'.ι *ᵥ Pi.single j 1 = incV F (H'.ι *ᵥ Pi.single j 1) := by
      rw [← incM_mulVec_incV]; congr 1; funext k; by_cases h : k = j <;> simp [incV, Pi.single_apply, h]
    have k0 : fA σ W.J (mat u *ᵥ (incM F H'.ι *ᵥ Pi.single j 1)) (incV F H'.x) = 0 := by
      conv_lhs => rw [← hux]
      rw [fA_unitary, he, fA_incV, (hH.orth _).1, map_zero]
    show fA σ W.J (mat (γ * u) *ᵥ (incM F H'.ι *ᵥ Pi.single j 1)) (incV F H'.y) =
      fA σ W.J (mat u *ᵥ (incM F H'.ι *ᵥ Pi.single j 1)) (incV F H'.y)
    rw [mat_mul, ← Matrix.mulVec_mulVec, hmat, fA_sub_smul, hcx, k0, mul_zero, zero_mul, sub_zero]
  · have k1 : fA σ W.J (mat u *ᵥ incV F H'.y) (incV F H'.x) = -1 := by
      conv_lhs => rw [← hux]
      rw [fA_unitary, fA_incV, hyx, map_neg, map_one]
    show fA σ W.J (mat (γ * u) *ᵥ incV F H'.y) (incV F H'.y) =
      algebraMap (AF F) (AE F E) (algebraMap F (AF F) q) + fA σ W.J (mat u *ᵥ incV F H'.y) (incV F H'.y)
    rw [mat_mul, ← Matrix.mulVec_mulVec, hmat, fA_sub_smul, hcx, k1, hxy, inclR_algebraMap]
    ring
end GlobalTheory.ThK.UnipDom.RatCentral
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ q : F, ∃ γ ∈ unip σ W H', γ ∈ ratU σ W.J ∧ ∀ u ∈ unip σ W H', coA σ W.J H' (γ * u) = coA σ W.J H' u ∧ coC σ W.J H' (γ * u) = algebraMap (AF F) (AE F E) (algebraMap F (AF F) q) + coC σ W.J H' u := by
  first | exact @GlobalTheory.ThK.UnipDom.RatCentral.exists_rat_translate_coC | exact GlobalTheory.ThK.UnipDom.RatCentral.exists_rat_translate_coC | (intros; apply GlobalTheory.ThK.UnipDom.RatCentral.exists_rat_translate_coC <;> assumption)
