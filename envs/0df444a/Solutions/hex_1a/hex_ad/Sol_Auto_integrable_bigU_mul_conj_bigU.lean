-- Prove2me | solution 1 for Auto.integrable_bigU_mul_conj_bigU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:37:01.07668+00:00
-- url     : https://prove2.me/submissions/cd92ae91-d3c1-4aa7-88e6-e33c6d95735b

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
open MeasureTheory
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
namespace Auto
theorem _root_.solution {M : ℕ} {μ : Measure α} {f : Fin M → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (s s' : ℕ) :
    Integrable (fun x ↦ bigU f s x * conj (bigU f s' x)) μ := by
  have hx : ∀ x : α, bigU f s x * conj (bigU f s' x)
      = ∑ i : Fin M, ∑ j : Fin M,
          (psi (((2:ℝ)⁻¹) ^ s * ((j : ℤ) - (i : ℤ))) : ℂ) *
            (conj (bigU f s' x) * (f i x * conj (f j x))) := by
    intro x
    rw [bigU, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [funext hx]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_conj_bigU_mul hf s' i j).const_mul _
end Auto
