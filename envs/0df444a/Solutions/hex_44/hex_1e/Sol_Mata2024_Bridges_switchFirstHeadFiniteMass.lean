-- Prove2me | solution 1 for Mata2024.Bridges.switchFirstHeadFiniteMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:38.733511+00:00
-- url     : https://prove2.me/submissions/91e8f27e-58ad-47c1-b7a9-06baeb2f27fb

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (hij : i ≠ j) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let p := S.rate i j/exitRate S i
    let μ := (ENNReal.ofReal p • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    IsFiniteMeasure μ ∧ (μ univ).toReal = p := by
  dsimp only
  let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
  let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
  let p := S.rate i j/exitRate S i
  let μ := (ENNReal.ofReal p • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
  letI : IsProbabilityMeasure (S.Psingle i) := (hS.2.2.1 i).1
  letI : IsProbabilityMeasure (S.jumpLaw i j) := ((hS.2.2.1 i).2.2.2.2 j hij).2
  have hr := (hS.2.2.1 i).2.2.2.1
  letI : IsProbabilityMeasure (expMeasure (exitRate S i)) := isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure Tlaw := Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  have hX : Measurable (fun ω t => (S.single i).X t ω) := measurable_pi_lambda _ (fun t =>
    ((S.single i).adapted t).mono ((S.Fsingle i).le t) le_rfl)
  letI : IsProbabilityMeasure Dlaw := Measure.isProbabilityMeasure_map hX.aemeasurable
  letI : IsFiniteMeasure (ENNReal.ofReal p • Tlaw) := Measure.smul_finite Tlaw ENNReal.ofReal_ne_top
  change IsFiniteMeasure μ ∧ (μ univ).toReal = p
  refine ⟨inferInstance,?_⟩
  have hp : 0 ≤ p := div_nonneg (((hS.2.2.1 i).2.2.2.2 j hij).1) hr.le
  rw [show μ = ENNReal.ofReal p • (Tlaw.prod (Dlaw.prod (S.jumpLaw i j))) from Measure.prod_smul_left _]
  simp [ENNReal.toReal_ofReal hp]
