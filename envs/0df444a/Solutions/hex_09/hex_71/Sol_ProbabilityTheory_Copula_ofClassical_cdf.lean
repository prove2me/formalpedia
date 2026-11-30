-- Prove2me | solution 1 for ProbabilityTheory.Copula.ofClassical_cdf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T19:01:25.814273+00:00
-- url     : https://prove2.me/submissions/c19d2e58-862e-42fb-9715-528fc888d8ea

module
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Definitions.hex_a3.hex_bc.Def_LeanPool_Copula_Classical_Approximation
public import Definitions.hex_08.hex_06.Def_LeanPool_Copula_Classical_Regularity
public import Definitions.hex_6e.hex_58.Def_LeanPool_Copula_Classical_Basic
public import Definitions.hex_60.hex_7f.Def_LeanPool_Copula_CDF_Extensionality
public import Definitions.hex_ba.hex_7c.Def_LeanPool_Copula_Classical_Characterization
public import Theorems.hex_46.hex_cd.Thm_ProbabilityTheory_Copula_cdf_ofClassical
public import Theorems.hex_8a.hex_b3.Thm_ProbabilityTheory_Copula_cdf_comonotonic
public import Theorems.hex_3f.hex_6d.Thm_ProbabilityTheory_Copula_cdf_dim_zero
public import Theorems.hex_5d.hex_fe.Thm_ProbabilityTheory_Copula_cdf_independence
public import Theorems.hex_fc.hex_eb.Thm_ProbabilityTheory_Copula_cdf_injective
public import Theorems.hex_c7.hex_db.Thm_ProbabilityTheory_Copula_cdf_one
public import Theorems.hex_1c.hex_42.Thm_ProbabilityTheory_Copula_cdf_update_one
public import Theorems.hex_0c.hex_72.Thm_ProbabilityTheory_Copula_cdf_zero
public import Theorems.hex_87.hex_93.Thm_ProbabilityTheory_Copula_corner_empty
public import Theorems.hex_b4.hex_42.Thm_ProbabilityTheory_Copula_isClassical_cdf
public import Theorems.hex_90.hex_bc.Thm_ProbabilityTheory_Copula_map_eval
public import Theorems.hex_2c.hex_e0.Thm_ProbabilityTheory_Copula_measureReal_eval_le
public import Theorems.hex_ea.hex_ed.Thm_ProbabilityTheory_Copula_measure_eval_le
public import Theorems.hex_a5.hex_0d.Thm_ProbabilityTheory_Copula_partialIncrement_empty
public import Theorems.hex_2a.hex_68.Thm_ProbabilityTheory_Copula_toMeasure_comonotonic
public import Theorems.hex_41.hex_b5.Thm_ProbabilityTheory_Copula_toMeasure_independence
public import Theorems.hex_cc.hex_a5.Thm_ProbabilityTheory_Copula_toMeasure_ofMap
attribute [local simp] ProbabilityTheory.Copula.cdf_comonotonic
attribute [local simp] ProbabilityTheory.Copula.cdf_dim_zero
attribute [local simp] ProbabilityTheory.Copula.cdf_independence
attribute [local simp] ProbabilityTheory.Copula.cdf_one
attribute [local simp] ProbabilityTheory.Copula.cdf_update_one
attribute [local simp] ProbabilityTheory.Copula.cdf_zero
attribute [local simp] ProbabilityTheory.Copula.corner_empty
attribute [local simp] ProbabilityTheory.Copula.map_eval
attribute [local simp] ProbabilityTheory.Copula.measureReal_eval_le
attribute [local simp] ProbabilityTheory.Copula.measure_eval_le
attribute [local simp] ProbabilityTheory.Copula.partialIncrement_empty
attribute [local simp] ProbabilityTheory.Copula.toMeasure_comonotonic
attribute [local simp] ProbabilityTheory.Copula.toMeasure_independence
attribute [local simp] ProbabilityTheory.Copula.toMeasure_ofMap


attribute [local simp] ProbabilityTheory.Copula.cdf_ofClassical

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Filter
open scoped unitInterval Topology ENNReal BigOperators
open ProbabilityTheory ProbabilityTheory.Copula
variable {d : ℕ} {F : (Fin d → I) → ℝ}
namespace ProbabilityTheory.Copula
theorem _root_.solution (C : Copula d) : ofClassical C.cdf C.isClassical_cdf = C := by
  apply cdf_injective
  exact cdf_ofClassical _ _
end ProbabilityTheory.Copula
