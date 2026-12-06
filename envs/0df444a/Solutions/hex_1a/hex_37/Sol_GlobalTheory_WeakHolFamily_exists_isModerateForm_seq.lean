-- Prove2me | solution 1 for GlobalTheory.WeakHolFamily.exists_isModerateForm_seq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:14:21.639514+00:00
-- url     : https://prove2.me/submissions/daa19797-3702-4138-b02c-3ce5a238d480

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height
import Theorems.hex_ce.hex_5a.Thm_GlobalTheory_WeakHolFamily_norm_div_pow_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ContDiff
noncomputable section
namespace GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
end GlobalTheory.WeakHolFamily
end
end
section
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ContDiff
noncomputable section
namespace GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
end GlobalTheory.WeakHolFamily
end
end
section
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ContDiff
noncomputable section
namespace GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
end GlobalTheory.WeakHolFamily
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
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution (l : List (ℝ → GAd σ J)) (hl : ∀ γ ∈ l, IsRealLine σ J γ) (g : ℕ → GAd σ J)
    (a : lp (fun _ : ℕ => ℂ) 1) :
    ∃ μ, IsModerateForm σ J μ ∧ ∀ f ∈ seqSub l hl g, μ f = ∑' k, a k * wseq l f g k := by
  obtain ⟨μ, hμ⟩ := LinearMap.exists_extend (seqLin l hl g a)
  have hv : ∀ f ∈ seqSub l hl g, μ f = ∑' k, a k * wseq l f g k := fun f hf =>
    LinearMap.congr_fun hμ ⟨f, hf⟩
  have h1 : ∀ k, 1 ≤ (height σ J (g k) : ℝ) := fun k => by exact_mod_cast one_le_height σ J (g k)
  refine ⟨μ, fun N => ⟨[l], ‖a‖ * (1 * (1 + ∑ k ∈ Finset.range N, (height σ J (g k) : ℝ) ^ N)),
    by simpa using hl, fun f hf _ hS => ?_⟩, hv⟩
  have hb : ∀ k, ‖wseq l f g k‖ ≤ 1 * (1 + ∑ k ∈ Finset.range N, (height σ J (g k) : ℝ) ^ N) :=
    norm_div_pow_le h1 (y := fun k => l.foldr lineDer f (g k)) (fun k => by
      rw [one_mul]; exact hS l (List.mem_singleton_self _) (g k))
  rw [hv f ⟨hf.smooth, _, hb⟩]
  exact norm_pair_le a hb
