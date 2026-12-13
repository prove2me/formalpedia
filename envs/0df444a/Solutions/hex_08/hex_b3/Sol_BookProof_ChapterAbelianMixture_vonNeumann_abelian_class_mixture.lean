-- Prove2me | solution 1 for BookProof.ChapterAbelianMixture.vonNeumann_abelian_class_mixture
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-13T14:21:12.869017+00:00
-- url     : https://prove2.me/submissions/1dde5360-fccd-4dc4-8920-19a02dd359b5

import Mathlib
import Definitions.hex_5e.hex_62.Def_ChapterAbelianMixture
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Theorems.hex_09.hex_c1.Thm_BookProof_ChapterLinftyMultiplication_memLp_top_one
import Theorems.hex_4a.hex_d4.Thm_BookProof_ChapterLinftyMultiplication_memLp_top_mul
import Theorems.hex_62.hex_aa.Thm_BookProof_ChapterLinftyMultiplication_memLp_top_conj
import Theorems.hex_97.hex_43.Thm_BookProof_ChapterLinftyMultiplication_multOp_one
import Theorems.hex_04.hex_d7.Thm_BookProof_ChapterLinftyMultiplication_multOp_comm
import Theorems.hex_43.hex_ad.Thm_BookProof_ChapterLinftyMultiplication_multOp_mul
import Theorems.hex_7e.hex_1e.Thm_BookProof_ChapterLinftyMultiplication_multOp_inner_adjoint
import Theorems.hex_0f.hex_ee.Thm_BookProof_ChapterLinftyMultiplication_multOp_eq_zero_iff
open BookProof.ChapterLinftyMultiplication
open BookProof.ChapterAbelianMixture

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

noncomputable section

open MeasureTheory ENNReal

theorem solution :
    (multOp (μ := mixtureMeasure) (fun _ : ℝ => (1 : ℂ)) memLp_top_one
        = ContinuousLinearMap.id ℂ (Lp ℂ 2 mixtureMeasure)) ∧
    (∀ (φ ψ : ℝ → ℂ) (hφ : MemLp φ ⊤ mixtureMeasure) (hψ : MemLp ψ ⊤ mixtureMeasure),
      (multOp φ hφ).comp (multOp ψ hψ) = (multOp ψ hψ).comp (multOp φ hφ)) ∧
    (∀ (φ ψ : ℝ → ℂ) (hφ : MemLp φ ⊤ mixtureMeasure) (hψ : MemLp ψ ⊤ mixtureMeasure),
      (multOp φ hφ).comp (multOp ψ hψ)
        = multOp (fun x => φ x * ψ x) (memLp_top_mul hφ hψ)) ∧
    (∀ (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ mixtureMeasure) (f g : Lp ℂ 2 mixtureMeasure),
      inner ℂ (multOp φ hφ f) g
        = inner ℂ f (multOp (fun x => (starRingEnd ℂ) (φ x)) (memLp_top_conj hφ) g)) ∧
    (∀ (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ mixtureMeasure), multOp φ hφ = 0 ↔ φ =ᵐ[mixtureMeasure] 0) :=
  ⟨multOp_one, multOp_comm, multOp_mul, multOp_inner_adjoint, multOp_eq_zero_iff⟩
