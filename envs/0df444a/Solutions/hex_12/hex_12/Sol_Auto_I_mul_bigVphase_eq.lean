-- Prove2me | solution 1 for Auto.I_mul_bigVphase_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:15:57.609683+00:00
-- url     : https://prove2.me/submissions/2d4bd03b-cfea-46d9-81e3-8a5b2c05321c

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_b5.hex_64.Thm_Auto_conj_eZ
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_b1.hex_47.Thm_Auto_sum_sum_symForm
public import Theorems.hex_0d.hex_67.Thm_Auto_symForm_phaseFamily
public import Theorems.hex_1a.hex_e0.Thm_Auto_I_mul_im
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
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (x : α) :
    Complex.I * ((bigVphase f θ x : ℝ) : ℂ)
      = -∑ i : Fin N, ∑ j : Fin N,
          (((((i : ℤ) - (j : ℤ)).sign : ℝ)) : ℂ) *
            (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))) := by
  set w : Fin N → Fin N → ℂ := fun i j ↦
    eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x)) with hw
  set sg : Fin N → Fin N → ℂ := fun i j ↦ ((((i : ℤ) - (j : ℤ)).sign : ℝ) : ℂ) with hsg
  set sr : Fin N → Fin N → ℝ := fun i j ↦ ((((i : ℤ) - (j : ℤ)).sign : ℝ)) with hsr
  have hcast : ∀ i j : Fin N, ((sr i j : ℝ) : ℂ) = sg i j := fun _ _ ↦ rfl
  have hconj : ∀ i j : Fin N, conj (w i j) = w j i := by
    intro i j
    rw [hw]
    simp only [map_mul, Complex.conj_conj, conj_eZ, neg_sub]
    ring
  have hanti : ∀ i j : Fin N, sg j i = -sg i j := by
    intro i j
    rw [hsg]
    simp only []
    rw [show ((j : ℤ) - (i : ℤ)) = -((i : ℤ) - (j : ℤ)) by ring, Int.sign_neg]
    push_cast
    ring
  -- expand `V(θ)` through the symmetric form
  have hV : ((bigVphase f θ x : ℝ) : ℂ)
      = ∑ i : Fin N, ∑ j : Fin N, ((-(sr i j) * (w i j).im : ℝ) : ℂ) := by
    rw [bigVphase, bigV, ← sum_sum_symForm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [symForm_phaseFamily]
  rw [hV, Finset.mul_sum]
  have hstep : ∀ i : Fin N, Complex.I * ∑ j : Fin N, ((-(sr i j) * (w i j).im : ℝ) : ℂ)
      = ∑ j : Fin N, -sg i j * ((w i j - w j i) / 2) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hIm : Complex.I * (((w i j).im : ℝ) : ℂ) = (w i j - w j i) / 2 := by
      rw [I_mul_im, hconj i j]
    rw [Complex.ofReal_mul, Complex.ofReal_neg, hcast i j]
    rw [show Complex.I * (-sg i j * (((w i j).im : ℝ) : ℂ))
        = -sg i j * (Complex.I * (((w i j).im : ℝ) : ℂ)) from by ring, hIm]
  rw [Finset.sum_congr rfl fun i _ ↦ hstep i]
  have hswap : (∑ i : Fin N, ∑ j : Fin N, sg i j * w j i)
      = -∑ i : Fin N, ∑ j : Fin N, sg i j * w i j := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hanti j i]
    ring
  have hsplit : (∑ i : Fin N, ∑ j : Fin N, -sg i j * ((w i j - w j i) / 2))
      = -(1/2) * (∑ i : Fin N, ∑ j : Fin N, sg i j * w i j)
        + (1/2) * (∑ i : Fin N, ∑ j : Fin N, sg i j * w j i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, hswap]
  ring
end Auto
