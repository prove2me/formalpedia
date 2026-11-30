-- Prove2me | solution 1 for Auto.interchange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:06:13.396142+00:00
-- url     : https://prove2.me/submissions/7580d263-62a4-453c-983f-29a194fc349c

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_cb.hex_ac.Thm_Auto_interchange_left
public import Theorems.hex_48.hex_57.Thm_Auto_interchange_right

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
    (hf : ∀ n, MemLp (f n) 4 μ) :
    (∫ x, sqFun f x ^ 2 *
        (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) ∂μ)
      = ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| *
          ∫ x, sqFun f x ^ 2 * ‖phaseSum f θ x‖ ^ 2 ∂μ := by
  rw [interchange_left hf, interchange_right hf]
end Auto
