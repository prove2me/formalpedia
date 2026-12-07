-- Prove2me | solution 1 for GlobalTheory.T.skew_adapted_plane_pair_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:51:40.20648+00:00
-- url     : https://prove2.me/submissions/cc97c09a-5d78-471e-bdc0-5d072b284eb6

import Mathlib
import Definitions.hex_17.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairDual
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairDualStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e5.hex_e8.Thm_GlobalTheory_EvTwist_conj_ev
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (M₁ : Model σ X W₁) (om₁ : Rep σ X W₁) (r₁ s₁ : ℕ),
      H'.IsAdapted σ B W W₁ i₀ i₁ → IsPair B M₁ χX χW om₁ r s r₁ s₁ → ∀ e, IsEv B M M₁ 1 H'.ι (iso0 n H') e →
      ∀ h₁ m, IsLevi H' 1 h₁ m →
        (∀ Φ ∈ schA F (Fin n × Fin d), (om₁ (1, h₁⁻¹) ∘ₗ e ∘ₗ om (1, m)) Φ ∈ schA F (Fin n × Fin d₁)) ∧
        (∀ z : Matrix (Fin n) (Fin d₁) (AE F E), ∀ Φ ∈ schA F (Fin n × Fin d), (om₁ (1, h₁⁻¹) ∘ₗ e ∘ₗ om (1, m)) (M.co.rho B.ψ (incM F (1 : Matrix (Fin n) (Fin n) E) * z * (incM F H'.ι)ᵀ) Φ) =
          M₁.co.rho B.ψ z ((om₁ (1, h₁⁻¹) ∘ₗ e ∘ₗ om (1, m)) Φ)) ∧
        (∀ u ∈ iso0 n H', ∀ Φ ∈ schA F (Fin n × Fin d), (om₁ (1, h₁⁻¹) ∘ₗ e ∘ₗ om (1, m)) (M.co.rho B.ψ u Φ) =
          (om₁ (1, h₁⁻¹) ∘ₗ e ∘ₗ om (1, m)) Φ) := by
  first | exact @GlobalTheory.EvTwist.conj_ev | exact GlobalTheory.EvTwist.conj_ev | (intros; apply GlobalTheory.EvTwist.conj_ev <;> assumption)
end _root_.GlobalTheory.T
