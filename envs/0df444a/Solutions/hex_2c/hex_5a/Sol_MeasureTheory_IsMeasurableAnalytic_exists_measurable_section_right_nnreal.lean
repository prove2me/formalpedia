-- Prove2me | solution 1 for MeasureTheory.IsMeasurableAnalytic.exists_measurable_section_right_nnreal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:35:46.857129+00:00
-- url     : https://prove2.me/submissions/5384be6d-ab02-441e-8f89-552e3ae50ec6

import Definitions.hex_8e.hex_ab.Def_BrownianMotion_Choquet_AnalyticSet_F002
import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003
import Theorems.hex_ea.hex_c1.Thm_MeasureTheory_IsMeasurableAnalytic_isPavingAnalytic
import Theorems.hex_53.hex_c3.Thm_MeasureTheory_IsPavingAnalytic_exists_measurable_section_right_nnreal
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}
open MeasureTheory
theorem solution
    {s : Set (Ω × ℝ≥0)} (hs : IsMeasurableAnalytic s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → (ω, (τ ω).untopA) ∈ s) ∧
      ∀ᵐ ω ∂μ, ω ∈ Prod.fst '' s ↔ τ ω ≠ ⊤ :=
  hs.isPavingAnalytic.exists_measurable_section_right_nnreal μ
