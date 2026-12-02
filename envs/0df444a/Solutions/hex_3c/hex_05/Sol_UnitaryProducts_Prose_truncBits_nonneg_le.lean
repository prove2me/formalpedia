-- Prove2me | solution 1 for UnitaryProducts.Prose.truncBits_nonneg_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:43.576384+00:00
-- url     : https://prove2.me/submissions/78f5e8af-1f8c-4f9e-87ca-d42a93fc09f6

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ truncBits k x ∧ truncBits k x ≤ x := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  simp only [truncBits, level, if_pos hx]
  exact ⟨div_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr (mul_nonneg hp.le hx))) hp.le,
    (div_le_iff₀ hp).mpr (by simpa [mul_comm] using Int.floor_le ((2 : ℝ)^k*x))⟩
end UnitaryProducts.Prose
