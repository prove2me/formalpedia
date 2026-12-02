-- Prove2me | solution 1 for UnitaryProducts.Prose.crossing_diagonal_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:45.56329+00:00
-- url     : https://prove2.me/submissions/c418f20f-10fa-4088-bc7f-253d0b427ff0

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Definitions.hex_16.hex_cb.Def_UnitaryProducts_Prose_CellMotivation
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (s : ℝ) :
    spectrum ℂ (Matrix.diagonal (![(s : ℂ), -(s : ℂ)] : Fin 2 → ℂ)) =
      {(s : ℂ), -(s : ℂ)} := by
  rw [spectrum_diagonal]
  ext z
  simp [or_comm]
end UnitaryProducts.Prose
