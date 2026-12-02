-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_corrector_norm_LM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:05:26.358983+00:00
-- url     : https://prove2.me/submissions/f2ea67bd-01a1-4441-9325-f778b632b7cc

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_f8.hex_98.Thm_UnitaryProducts_PaperProof_all_grid_mem
public import Theorems.hex_86.hex_62.Thm_UnitaryProducts_PaperProof_canonical_cell_norm
public import Theorems.hex_4c.hex_7f.Thm_UnitaryProducts_Paper_UnitStepsProse_center_bound_nonneg
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {T : ℝ} (hT : 0 ≤ T)
    (N : ℕ) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    {L : ℝ}
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : AllSampleWidth T N H hH w) {j : ℤ} (hr : 0 ≤ j ∧ j ≤ (N : ℤ))
    (hbd : ‖Hd ((j : ℝ) / N)‖ ≤ L)
    {t : ℝ} :
    ‖allSampleCorrectorFamily T N H Hd hH j t‖ ≤
      (frameBound w - frameBound (w / 2) / 2 + t ^ 2 / 2) *
        (T / (N : ℝ) ^ 2) * L := by
  -- Taking equal eigenvalue indices in the width hypothesis gives 0 ≤ w.
  have hw₀ : 0 ≤ w := by simpa using hwidth 0 (by omega) 0 0
  let hΩ := Separation.isHermitian_real_smul (hH _ (all_grid_mem hr)) (T / N)
  have hb := canonical_cell_norm hw₀ hw hΩ (hwidth _ hr)
    ((T / (N : ℝ) ^ 2) • Hd ((j : ℝ) / N)) t
  simp only [allSampleCorrectorFamily, dif_pos hr]
  rw [norm_smul_of_nonneg (by positivity : 0 ≤ T / (N : ℝ) ^ 2), ← mul_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hbd
    (mul_nonneg (add_nonneg (center_bound_nonneg hw₀ hw) (by positivity)) (by positivity)))
end UnitaryProducts.PaperProof
