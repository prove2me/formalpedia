-- Prove2me | solution 1 for Auto.nrmS_phaseChange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:54:33.64821+00:00
-- url     : https://prove2.me/submissions/eafc3125-5860-437b-aa6d-c79492585a14

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_d0.hex_d9.Thm_Auto_sqFun_phaseChange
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
theorem _root_.solution {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) (c : Fin N → ℂ)
    (hc : ∀ n, ‖c n‖ = 1) : nrmS μ (phaseChange f c) = nrmS μ f := by
  unfold nrmS pow4S
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only []
    rw [sqFun_phaseChange f c hc x])
end Auto
