-- Prove2me | solution 1 for GlobalTheory.T.anisotropic_pair_eisenstein_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T00:33:59.097643+00:00
-- url     : https://prove2.me/submissions/06fb70e8-fa19-4348-ad4c-ae55f3cb2f86

import Mathlib
import Definitions.hex_7d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicPairEisensteinExists
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_71.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicPairEisensteinExistsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_c4.hex_2d.Thm_GlobalTheory_CuspDbl_anisoFamily
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s' r₁ s₁ : ℕ), IsPair B M χX χW om r s' r₁ s₁ → min r s' = 0 → 1 ≤ n → 1 ≤ d →
    ∀ Φ₁ ∈ PolData B M, ∀ Φ₂ ∈ PolData B M,
    ∀ μ : Measure (UA σ W.J), μ.IsHaarMeasure →
    ∃ (Ez : ℂ → UA σ W.J → UA σ W.J → ℂ) (φ : ℂ → UA σ W.J → ℂ) (s₀ κ : ℂ) (R₀ : ℝ), κ ≠ 0 ∧
      (∀ h h', GlobalTheory.ThKLiftCusp.kern M om Φ₁ Φ₂ h h' = κ * Ez s₀ h h') ∧
      GlobalTheory.CuspDbl.IsRegFam (fun h : UA σ W.J => (qht h : ℝ)) s₀ Ez ∧
      ∀ s : ℂ, R₀ < s.re → Integrable (φ s) μ ∧
        ∀ 𝓕 : Set (UA σ W.J), IsFundamentalDomain (ratU σ W.J) 𝓕 μ →
        ∀ f : UA σ W.J → ℂ, Continuous f → (∀ γ ∈ ratU σ W.J, ∀ h, f (γ * h) = f h) →
        (∀ N : ℕ, ∃ C : ℝ, ∀ h, ‖f h‖ * (qht h : ℝ) ^ N ≤ C) → GlobalTheory.ThKLiftCusp.IsCuspW W f →
        ∀ h, ∫ h' in 𝓕, f h' * Ez s h h' ∂μ = ∫ g, φ s g * f (h * g) ∂μ := by
  first | exact @GlobalTheory.CuspDbl.anisoFamily | exact GlobalTheory.CuspDbl.anisoFamily | (intros; apply GlobalTheory.CuspDbl.anisoFamily <;> assumption)
end _root_.GlobalTheory.T
