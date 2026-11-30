-- Prove2me | solution 1 for Auto.integrable_bigH_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:30:54.607985+00:00
-- url     : https://prove2.me/submissions/dd11fbb2-ffc3-4b1e-8726-efb98d35b9b0

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_de.hex_51.Thm_Auto_integrable_quadruple
public import Theorems.hex_9b.hex_46.Thm_Auto_bigH_ofReal_eq
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (i j : Fin N) :
    Integrable (fun x ↦ ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x))) μ := by
  have hx : ∀ x : α, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x))
      = ∑ a : Fin N, ∑ b : Fin N,
          (if a = b then 0 else f a x * f i x * conj (f b x * f j x)) := by
    intro x
    rw [bigH_ofReal_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with h
    · rw [zero_mul]
    · rw [map_mul]
      ring
  rw [funext hx]
  refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_
  by_cases h : a = b
  · simp only [if_pos h]
    exact integrable_zero α ℂ μ
  · simpa only [if_neg h] using integrable_quadruple hf a i b j
end Auto
