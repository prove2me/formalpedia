-- Prove2me | solution 1 for Auto.sq_bigH_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:58:37.80279+00:00
-- url     : https://prove2.me/submissions/f8b67029-6620-4587-84e8-ad1d5b6958e7

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_d5.hex_02.Thm_Auto_integral_kernel_mul_im
public import Theorems.hex_a2.hex_40.Thm_Auto_integral_kernel_bigVphase
public import Theorems.hex_38.hex_f2.Thm_Auto_bigH_mul_bigVphase_eq
public import Theorems.hex_1b.hex_ee.Thm_Auto_continuous_kernel_term
public import Theorems.hex_d0.hex_62.Thm_Auto_natAbs_sub_lt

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
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    bigH f x ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ((((i : ℤ) - (j : ℤ)).sign : ℝ)) ^ 2 *
      (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x))).re := by
  have h1 : (∫ θ in (0:ℝ)..1, hilbertKernel N θ * (bigH f x * bigVphase f θ x))
      = bigH f x ^ 2 := by
    have hswap : ∀ θ : ℝ, hilbertKernel N θ * (bigH f x * bigVphase f θ x)
        = bigH f x * (hilbertKernel N θ * bigVphase f θ x) := fun θ ↦ by ring
    rw [intervalIntegral.integral_congr (fun θ _ ↦ hswap θ),
      intervalIntegral.integral_const_mul, integral_kernel_bigVphase]
    unfold bigH
    ring
  rw [← h1]
  have h2 : ∀ θ : ℝ, hilbertKernel N θ * (bigH f x * bigVphase f θ x)
      = ∑ i : Fin N, ∑ j : Fin N, hilbertKernel N θ *
          (-(((i : ℤ) - (j : ℤ)).sign : ℝ) *
            (eZ ((i : ℤ) - (j : ℤ)) θ *
              (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)))).im) := by
    intro θ
    rw [bigH_mul_bigVphase_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [intervalIntegral.integral_congr (fun θ _ ↦ h2 θ),
    intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
      (f := fun (i : Fin N) (θ : ℝ) ↦ ∑ j : Fin N, hilbertKernel N θ *
        (-(((i : ℤ) - (j : ℤ)).sign : ℝ) *
          (eZ ((i : ℤ) - (j : ℤ)) θ *
            (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)))).im))
      (fun i _ ↦ (continuous_finsetSum _ fun j _ ↦
        continuous_kernel_term f x i j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (s := (Finset.univ : Finset (Fin N)))
    (f := fun (j : Fin N) (θ : ℝ) ↦ hilbertKernel N θ *
      (-(((i : ℤ) - (j : ℤ)).sign : ℝ) *
        (eZ ((i : ℤ) - (j : ℤ)) θ *
          (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)))).im))
    (fun j _ ↦ (continuous_kernel_term f x i j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull : ∀ θ : ℝ, hilbertKernel N θ *
      (-(((i : ℤ) - (j : ℤ)).sign : ℝ) *
        (eZ ((i : ℤ) - (j : ℤ)) θ *
          (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)))).im)
      = -(((i : ℤ) - (j : ℤ)).sign : ℝ) * (hilbertKernel N θ *
          (eZ ((i : ℤ) - (j : ℤ)) θ *
            (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)))).im) := fun θ ↦ by ring
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hpull θ),
    intervalIntegral.integral_const_mul,
    integral_kernel_mul_im N _ (natAbs_sub_lt i j)]
  ring
end Auto
