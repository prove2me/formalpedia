-- Prove2me | solution 1 for RMT.probability_ge_of_lower_tail_real_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:50.131614+00:00
-- url     : https://prove2.me/submissions/85825dd4-beac-48f1-bbc9-d083644f87e0

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_48.hex_bf.Thm_RMT_probability_compl_real_ge_one_sub
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {B δ : ℝ}
    (htail : (μ {ω | X ω < B}).toReal ≤ δ) :
    (μ {ω | B ≤ X ω}).toReal ≥ 1 - δ := by
  have hcompl := probability_compl_real_ge_one_sub (μ := μ) {ω | X ω < B}
  have hset : {ω | X ω < B}ᶜ = {ω | B ≤ X ω} := by
    ext ω
    simp [not_lt]
  rw [hset] at hcompl
  linarith
end RMT
