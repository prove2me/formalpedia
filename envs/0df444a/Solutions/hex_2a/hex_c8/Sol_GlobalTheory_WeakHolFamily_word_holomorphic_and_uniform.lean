-- Prove2me | solution 1 for GlobalTheory.WeakHolFamily.word_holomorphic_and_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:17:33.638917+00:00
-- url     : https://prove2.me/submissions/e370eab1-a63c-48da-afe4-534ed064c2b6

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height
import Theorems.hex_68.hex_c5.Thm_GlobalTheory_WeakHolFamily_bdd_of_pair
import Theorems.hex_1a.hex_37.Thm_GlobalTheory_WeakHolFamily_exists_isModerateForm_seq
import Theorems.hex_45.hex_a4.Thm_GlobalTheory_WeakHolFamily_exists_isModerateForm_word
import Theorems.hex_ce.hex_5a.Thm_GlobalTheory_WeakHolFamily_norm_div_pow_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeakHolFamily
theorem solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
      (J : Matrix (Fin n) (Fin n) E) (H : ℂ → GAd σ J → ℂ) (U D : Set ℂ), IsOpen U → IsCompact D → D ⊆ U →
      (∀ s ∈ U, IsSmoothModerate σ J (H s)) →
      (∀ μ, IsModerateForm σ J μ → DifferentiableOn ℂ (fun s => μ (H s)) U) →
      ∀ l : List (ℝ → GAd σ J), (∀ γ ∈ l, IsRealLine σ J γ) →
        (∀ g, DifferentiableOn ℂ (fun s => l.foldr lineDer (H s) g) U) ∧
        ∃ (N : ℕ) (C : ℝ), ∀ s ∈ D, ∀ g, ‖l.foldr lineDer (H s) g‖ ≤ C * (height σ J g : ℝ) ^ N := by
  intro F E _ _ _ _ _ σ n J H U D _ hD hDU hH hμ l hl
  refine ⟨fun g => ?_, ?_⟩
  · obtain ⟨μ, hμm, hμv⟩ := exists_isModerateForm_word l hl g
    exact (hμ μ hμm).congr fun s hs => (hμv _ (hH s hs).smooth).symm
  · by_contra hcon
    push_neg at hcon
    choose s hs g hg using fun k : ℕ => hcon k k
    have h1 : ∀ k, 1 ≤ (height σ J (g k) : ℝ) := fun k => by exact_mod_cast one_le_height σ J (g k)
    let x : ℕ → ℕ → ℂ := fun m k => wseq l (H (s m)) g k
    have hx : ∀ m, ∃ M, ∀ k, ‖x m k‖ ≤ M := fun m => by
      obtain ⟨N, hN⟩ := (hH _ (hDU (hs m))).growth
      obtain ⟨B, hB⟩ := hN l hl
      exact ⟨_, norm_div_pow_le h1 (y := fun k => l.foldr lineDer (H (s m)) (g k)) (fun k => hB (g k))⟩
    have hpair : ∀ a : lp (fun _ : ℕ => ℂ) 1, ∃ K, ∀ m, ‖∑' k, a k * x m k‖ ≤ K := fun a => by
      obtain ⟨μ, hμm, hμv⟩ := exists_isModerateForm_seq l hl g a
      have hc : ContinuousOn (fun s => μ (H s)) D := ((hμ μ hμm).mono hDU).continuousOn
      obtain ⟨K, hK⟩ := hD.exists_bound_of_continuousOn hc
      refine ⟨K, fun m => ?_⟩
      rw [← hμv _ ⟨(hH _ (hDU (hs m))).smooth, hx m⟩]
      exact hK _ (hs m)
    obtain ⟨M, hM⟩ := bdd_of_pair x hx hpair
    obtain ⟨k, hk⟩ := exists_nat_gt M
    have hpos : 0 < (height σ J (g k) : ℝ) ^ k := pow_pos (by linarith [h1 k]) k
    have hlt : (k : ℝ) < ‖x k k‖ := by
      simp only [x, wseq]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, ← div_eq_mul_inv,
        lt_div_iff₀ hpos]
      exact hg k
    linarith [hM k k]
