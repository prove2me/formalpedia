-- Prove2me | solution 1 for Auto.phaseNorms_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:26:51.38275+00:00
-- url     : https://prove2.me/submissions/857a7333-516a-4e60-85a5-b4758a7fece0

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
theorem _root_.solution {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) :
    (phaseNorms μ f).Nonempty :=
  ⟨nrm4 μ (fun x ↦ ∑ n, (1:ℂ) * f n x), fun _ ↦ (1:ℂ), fun _ ↦ norm_one, rfl⟩
end Auto
