-- Prove2me | solution 1 for Auto.integrable_conj_bigU_mul_bigU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:50:46.808425+00:00
-- url     : https://prove2.me/submissions/27ed6c59-06b5-4f22-9c07-04b3d534fbc4

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_94.hex_b2.Thm_Auto_integrable_conj_bigU_mul

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable {M : ℕ} {μ : MeasureTheory.Measure α} {f : Fin M → α → ℂ}
namespace Auto
theorem _root_.solution (hf : ∀ n, MeasureTheory.MemLp (f n) 4 μ) (s : ℕ) :
    MeasureTheory.Integrable (fun x ↦ conj (bigU f s x) * bigU f s x) μ := by
  have hx : ∀ x : α, conj (bigU f s x) * bigU f s x
      = ∑ i : Fin M, ∑ j : Fin M,
          (psi (((2:ℝ)⁻¹) ^ s * ((j : ℤ) - (i : ℤ))) : ℂ) *
            (conj (bigU f s x) * (f i x * conj (f j x))) := by
    intro x
    rw [bigU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [funext hx]
  exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦
      (integrable_conj_bigU_mul hf s i j).const_mul _
end Auto
