-- Prove2me | solution 1 for Auto.orderedSuperorthogonal_phaseChange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:56:50.292766+00:00
-- url     : https://prove2.me/submissions/531c284b-c98b-4caa-9a94-0d5c0de0ae8f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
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
    (hf : OrderedSuperorthogonal μ f) (c : Fin N → ℂ) :
    OrderedSuperorthogonal μ (phaseChange f c) where
  memLp := fun n ↦ (hf.memLp n).const_mul _
  vanishA := by
    intro i j k l hij hjk hkl
    have hx : ∀ x : α, phaseChange f c i x * phaseChange f c j x *
        conj (phaseChange f c k x) * conj (phaseChange f c l x)
        = (c i * c j * conj (c k) * conj (c l)) *
          (f i x * f j x * conj (f k x) * conj (f l x)) := by
      intro x
      unfold phaseChange
      simp only [map_mul]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hx),
      MeasureTheory.integral_const_mul, hf.vanishA i j k l hij hjk hkl, mul_zero]
  vanishB := by
    intro i j k l hij hjk hkl
    have hx : ∀ x : α, phaseChange f c i x * phaseChange f c l x *
        conj (phaseChange f c j x) * conj (phaseChange f c k x)
        = (c i * c l * conj (c j) * conj (c k)) *
          (f i x * f l x * conj (f j x) * conj (f k x)) := by
      intro x
      unfold phaseChange
      simp only [map_mul]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hx),
      MeasureTheory.integral_const_mul, hf.vanishB i j k l hij hjk hkl, mul_zero]
end Auto
