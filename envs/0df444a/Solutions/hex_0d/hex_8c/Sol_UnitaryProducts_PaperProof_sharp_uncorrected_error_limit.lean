-- Prove2me | solution 1 for UnitaryProducts.PaperProof.sharp_uncorrected_error_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:20:11.995346+00:00
-- url     : https://prove2.me/submissions/5a332590-7996-4f41-b245-eee588c98ac6

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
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
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    Tendsto (fun T : ℕ ↦ 2 * Real.sin (1 / 4 - 1 / (12 * (T : ℝ))))
      atTop (𝓝 (2 * Real.sin (1 / 4))) := by
  have hinv : Tendsto (fun T : ℕ ↦ 1 / (12 * (T : ℝ))) atTop (𝓝 0) := by
    simpa only [div_mul_eq_div_div] using
      tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ)
  have harg : Tendsto (fun T : ℕ ↦ 1 / 4 - 1 / (12 * (T : ℝ)))
      atTop (𝓝 (1 / 4)) := by
    simpa using tendsto_const_nhds.sub hinv
  exact ((Real.continuous_sin.tendsto _).comp harg).const_mul 2
end UnitaryProducts.PaperProof
