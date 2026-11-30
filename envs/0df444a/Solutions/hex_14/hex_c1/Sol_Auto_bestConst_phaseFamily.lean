-- Prove2me | solution 1 for Auto.bestConst_phaseFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:02:55.568319+00:00
-- url     : https://prove2.me/submissions/31abed89-5545-4036-a40e-1d885721e986

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_49.hex_8e.Thm_Auto_phaseNorms_phaseFamily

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
theorem _root_.solution {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) (θ : ℝ) :
    bestConst μ (phaseFamily f θ) = bestConst μ f := by
  unfold bestConst
  rw [phaseNorms_phaseFamily]
end Auto
