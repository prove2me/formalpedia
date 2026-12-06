-- Prove2me | solution 1 for GlobalTheory.UAut.isAutOn_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:10:41.790926+00:00
-- url     : https://prove2.me/submissions/98157740-cb28-49f1-9df0-2f79d7d6c229

import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_d0.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsIwasawaOfIsCompact
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height
import Theorems.hex_2c.hex_f2.Thm_GlobalTheory_UAut_dop_add
import Theorems.hex_0e.hex_3f.Thm_GlobalTheory_UAut_dop_smul
import Theorems.hex_6e.hex_ba.Thm_GlobalTheory_UAut_foldr_add
import Theorems.hex_39.hex_70.Thm_GlobalTheory_UAut_foldr_smul
import Theorems.hex_15.hex_e6.Thm_GlobalTheory_UAut_isSm_add
import Theorems.hex_35.hex_6f.Thm_GlobalTheory_UAut_isSm_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (H K : Subgroup (GAd σ J)) (φ ψ : GAd σ J → ℂ) (a : ℂ), IsAutOn σ J H K φ → IsAutOn σ J H K ψ →
    IsAutOn σ J H K (φ + ψ) ∧ IsAutOn σ J H K (a • φ) := by
  intro F E _ _ _ _ _ σ _ n J _ H K φ ψ a h h'
  refine ⟨⟨fun γ hγ g => ?_, ?_, h.cont.add h'.cont, isSm_add h.smooth h'.smooth, ?_, h.kfin.add h'.kfin, ?_⟩,
    ⟨fun γ hγ g => ?_, ?_, h.cont.const_smul a, isSm_smul a h.smooth, ?_, ?_, ?_⟩⟩
  · simp only [Pi.add_apply, h.left γ hγ g, h'.left γ hγ g]
  · obtain ⟨U, hU, hk⟩ := h.level
    obtain ⟨U', hU', hk'⟩ := h'.level
    exact ⟨U ⊓ U', hU.inter hU', fun k h1 h2 g => by simp only [Pi.add_apply, hk k h1.1 h2 g, hk' k h1.2 h2 g]⟩
  · obtain ⟨N, hN⟩ := h.growth
    obtain ⟨N', hN'⟩ := h'.growth
    refine ⟨max N N', fun l hl => ?_⟩
    obtain ⟨C, hC⟩ := hN l hl
    obtain ⟨C', hC'⟩ := hN' l hl
    refine ⟨|C| + |C'|, fun g => ?_⟩
    have h1 : (1 : ℝ) ≤ height σ J g := by exact_mod_cast one_le_height σ J g
    have h0 : (0 : ℝ) ≤ height σ J g := zero_le_one.trans h1
    rw [foldr_add hl h.smooth h'.smooth, Pi.add_apply, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hC g).trans ?_) ((hC' g).trans ?_))
    · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h1 (le_max_left _ _)) (pow_nonneg h0 _) (abs_nonneg _)
    · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h1 (le_max_right _ _)) (pow_nonneg h0 _) (abs_nonneg _)
  · haveI := h.zfin
    haveI := h'.zfin
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f | ∃ z, IsCentral σ J z ∧ f = dop z φ} ⊔
      Submodule.span ℂ {f | ∃ z, IsCentral σ J z ∧ f = dop z ψ}) (Submodule.span_le.2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    rw [dop_add hz.1 h.smooth h'.smooth]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨z, hz, rfl⟩) (Submodule.subset_span ⟨z, hz, rfl⟩)
  · simp only [Pi.smul_apply, h.left γ hγ g]
  · obtain ⟨U, hU, hk⟩ := h.level
    exact ⟨U, hU, fun k h1 h2 g => by simp only [Pi.smul_apply, hk k h1 h2 g]⟩
  · obtain ⟨N, hN⟩ := h.growth
    refine ⟨N, fun l hl => ?_⟩
    obtain ⟨C, hC⟩ := hN l hl
    refine ⟨‖a‖ * C, fun g => ?_⟩
    rw [foldr_smul, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg a)
  · obtain ⟨W, hW, e⟩ := GlobalTheory.Doubling.isKFinite_iff.1 h.kfin
    exact GlobalTheory.Doubling.isKFinite_iff.2 ⟨W, hW, fun k hk => W.smul_mem a (e k hk)⟩
  · haveI := h.zfin
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f | ∃ z, IsCentral σ J z ∧ f = dop z φ})
      (Submodule.span_le.2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    rw [dop_smul]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨z, hz, rfl⟩)
