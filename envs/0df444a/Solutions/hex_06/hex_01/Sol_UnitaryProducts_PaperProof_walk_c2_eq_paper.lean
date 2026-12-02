-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_c2_eq_paper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:08:10.162462+00:00
-- url     : https://prove2.me/submissions/9bdd31d5-6632-4f20-b7b3-1da19e252cfb

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Theorems.hex_d6.hex_4c.Thm_UnitaryProducts_Paper_paper_series_eq
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_c5.hex_7d.Thm_UnitaryProducts_walkLogSlope_closed
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    let S : ℝ → ℝ := fun x ↦ if x = 0 then 1 else (x / 2) / Real.sin (x / 2)
    walkUniformSquare w = 1 / (24 * Real.cos (w / 4) ^ 2) +
      ((Nf w - Nf (w / 2) / 2) / 4 + 1 / 64) * S w ^ 2 +
      (1 + S w) / (2 * (π ^ 2 - w ^ 2 / 4) * Real.cos (w / 4)) := by
  intro Nf S
  have hS : S w = walkLogSlope w := walkLogSlope_closed hw0 hw
  dsimp only [Nf]
  rw [hS, (paper_series_eq hw0 hw).1,
    (paper_series_eq (show 0 ≤ w / 2 by positivity)
      (show w / 2 < 2 * π by linarith)).1]
  rfl
end UnitaryProducts.PaperProof
