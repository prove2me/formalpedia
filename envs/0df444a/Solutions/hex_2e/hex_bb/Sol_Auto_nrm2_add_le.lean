-- Prove2me | solution 1 for Auto.nrm2_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:56:05.38212+00:00
-- url     : https://prove2.me/submissions/d42aa708-e53e-4678-bb2d-8b3ab6f023bd

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_dc.hex_10.Thm_Auto_nrm2_nonneg
public import Theorems.hex_c8.hex_6d.Thm_Auto_nrm2_sq
public import Theorems.hex_66.hex_f5.Thm_Auto_nrm2_le_of_sq_le
public import Theorems.hex_fe.hex_46.Thm_Auto_integral_mul_le_nrm2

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
theorem _root_.solution {μ : Measure α} {a b : α → ℝ}
    (ha : Integrable (fun x ↦ a x ^ 2) μ) (hb : Integrable (fun x ↦ b x ^ 2) μ)
    (hab : Integrable (fun x ↦ a x * b x) μ) :
    nrm2 μ (fun x ↦ a x + b x) ≤ nrm2 μ a + nrm2 μ b := by
  refine nrm2_le_of_sq_le (add_nonneg (nrm2_nonneg μ a) (nrm2_nonneg μ b)) ?_
  have hexp : (∫ x, (a x + b x) ^ 2 ∂μ)
      = (∫ x, a x ^ 2 ∂μ) + 2 * (∫ x, a x * b x ∂μ) + ∫ x, b x ^ 2 ∂μ := by
    have h1 : ∀ x : α, (a x + b x) ^ 2 = a x ^ 2 + 2 * (a x * b x) + b x ^ 2 :=
      fun x ↦ by ring
    have e0 : Integrable (fun x ↦ 2 * (a x * b x)) μ := hab.const_mul _
    have e1 : Integrable (fun x ↦ a x ^ 2 + 2 * (a x * b x)) μ := ha.add e0
    rw [integral_congr_ae (Filter.Eventually.of_forall h1),
      integral_add e1 hb, integral_add ha e0,
      MeasureTheory.integral_const_mul]
  rw [hexp, ← nrm2_sq μ a, ← nrm2_sq μ b]
  have := integral_mul_le_nrm2 ha hb hab
  nlinarith [this]
end Auto
