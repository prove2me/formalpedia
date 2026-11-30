-- Prove2me | solution 1 for Auto.imForm_phaseFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:39:01.812033+00:00
-- url     : https://prove2.me/submissions/e68f9ed8-d3f4-41f9-9587-1e8f5e368ccd

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0f.hex_87.Thm_Auto_eZ_add
public import Theorems.hex_b5.hex_64.Thm_Auto_conj_eZ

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
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (i j : Fin N) (x : α) :
    imForm (phaseFamily f θ) i j x
      = (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im := by
  unfold imForm phaseFamily
  rw [map_mul, conj_eZ, show ((i : ℤ) - (j : ℤ)) = (i : ℤ) + (-(j : ℤ)) by ring, eZ_add]
  congr 1
  ring
end Auto
