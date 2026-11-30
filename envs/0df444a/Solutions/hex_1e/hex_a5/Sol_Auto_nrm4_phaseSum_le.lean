-- Prove2me | solution 1 for Auto.nrm4_phaseSum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:48:44.641124+00:00
-- url     : https://prove2.me/submissions/c07a93af-f657-4ca9-88ce-d7b4de2bfcc8

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_3a.hex_0e.Thm_Auto_norm_eZ
public import Theorems.hex_dd.hex_1c.Thm_Auto_le_bestConst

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
    (hf : ∀ n, MemLp (f n) 4 μ) (θ : ℝ) :
    nrm4 μ (phaseSum f θ) ≤ bestConst μ f :=
  le_bestConst hf (fun n ↦ eZ (n : ℤ) θ) fun _ ↦ norm_eZ _ _
end Auto
