-- Prove2me | solution 1 for Auto.page9_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:13:13.313469+00:00
-- url     : https://prove2.me/submissions/add89219-d01e-450a-8b44-e7fa8f9303eb

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_df.hex_a4.Thm_Auto_page9_left
public import Theorems.hex_47.hex_dc.Thm_Auto_page9_right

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
    (∫ x, bigH f x ^ 2 ∂μ)
      = ∫ θ in (0:ℝ)..1, hilbertKernel N θ * ∫ x, bigH f x * bigVphase f θ x ∂μ :=
  (page9_left hf).trans (page9_right hf).symm
end Auto
