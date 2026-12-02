-- Prove2me | solution 1 for UnitaryProducts.Paper.ne_two_pi_mul_of_abs_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:17:56.948468+00:00
-- url     : https://prove2.me/submissions/2ebddc55-b9e3-4479-bc26-88fae7eb0873

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) (n : ℤ) (hn : n ≠ 0) :
    x ≠ 2 * π*n := by
  rintro rfl
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at hx
  exact hx.not_ge (le_mul_of_one_le_right Real.two_pi_pos.le h1)
end UnitaryProducts.Paper
