-- Prove2me | solution 1 for UnitaryProducts.Paper.rounded_clock_error_and_tie
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:53:53.181631+00:00
-- url     : https://prove2.me/submissions/24e6b371-ae09-434d-ae95-0dc2c59ae824

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (t : ℝ) :
    |(⌊t + 1 / 2⌋ : ℝ) - t| ≤ 1 / 2 ∧
      ∀ n : ℤ, ⌊(n : ℝ) + 1 / 2 + 1 / 2⌋ = n + 1 := by
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith [Int.lt_floor_add_one (t + 1 / 2)]
  · linarith [Int.floor_le (t + 1 / 2)]
  · intro n; rw [show (n : ℝ) + 1 / 2 + 1 / 2 = (n : ℝ) + 1 by ring]; simp
end UnitaryProducts.Paper
