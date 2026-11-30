-- Prove2me | solution 1 for Auto.eZ_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:58:30.450467+00:00
-- url     : https://prove2.me/submissions/e43f3838-89a3-4ddb-ba09-0f557f7b5ad6

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_86.hex_74.Thm_Auto_e_add

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (k k' : ℤ) (θ : ℝ) : eZ (k + k') θ = eZ k θ * eZ k' θ := by
  rw [eZ, eZ, eZ, ← e_add]
  congr 1
  push_cast
  ring
end Auto
