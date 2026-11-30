-- Prove2me | solution 1 for Auto.integral_weight_bigVphase_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:26:05.906611+00:00
-- url     : https://prove2.me/submissions/5d3029ba-3453-4ab9-b6ed-727e0ae7aa80

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_12.hex_12.Thm_Auto_I_mul_bigVphase_eq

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
    (W : α → ℂ)
    (hint : ∀ i j : Fin N, Integrable (fun x ↦ W x * (f i x * conj (f j x))) μ) (θ : ℝ) :
    (∫ x, W x * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ)
      = ∑ i : Fin N, ∑ j : Fin N,
          (-((((i : ℤ) - (j : ℤ)).sign : ℝ) : ℂ) * eZ ((i : ℤ) - (j : ℤ)) θ) *
            ∫ x, W x * (f i x * conj (f j x)) ∂μ := by
  have hx : ∀ x : α, W x * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ))
      = ∑ i : Fin N, ∑ j : Fin N,
          (-((((i : ℤ) - (j : ℤ)).sign : ℝ) : ℂ) * eZ ((i : ℤ) - (j : ℤ)) θ) *
            (W x * (f i x * conj (f j x))) := by
    intro x
    rw [I_mul_bigVphase_eq, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hx),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ (hint i j).const_mul _)]
  exact Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
end Auto
