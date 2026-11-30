-- Prove2me | solution 1 for Auto.integral_im_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:42:55.454132+00:00
-- url     : https://prove2.me/submissions/754b514e-0f2c-4053-8032-845e709778b5

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW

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
theorem _root_.solution {μ : Measure α} {h : α → ℂ} (hint : Integrable h μ) (w : ℂ) :
    (∫ x, (w * h x).im ∂μ) = (w * ∫ x, h x ∂μ).im := by
  rw [show (∫ x, (w * h x).im ∂μ) = (∫ x, w * h x ∂μ).im from
    _root_.integral_im (hint.const_mul w), MeasureTheory.integral_const_mul]
end Auto
