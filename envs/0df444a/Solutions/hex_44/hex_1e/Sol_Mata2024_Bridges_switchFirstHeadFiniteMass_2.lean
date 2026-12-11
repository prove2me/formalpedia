-- Prove2me | solution 2 for Mata2024.Bridges.switchFirstHeadFiniteMass
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:35:46.620711+00:00
-- url     : https://prove2.me/submissions/530b4dcc-c374-44c9-9b82-6337431c36a4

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
  intro Tlaw Dlaw p μ
  obtain ⟨-, -, h3, -⟩ := hS
  obtain ⟨hPs, -, -, hex, hr⟩ := h3 i
  obtain ⟨hrate, hJ⟩ := hr j hij
  haveI : IsProbabilityMeasure (expMeasure (exitRate S i)) := isProbabilityMeasure_expMeasure hex
  haveI : IsProbabilityMeasure Tlaw :=
    Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  have hmeas : Measurable (fun ω t => (S.single i).X t ω) := by
    apply measurable_pi_lambda
    intro t
    exact ((S.single i).adapted t).mono ((S.Fsingle i).le t) le_rfl
  haveI : IsProbabilityMeasure Dlaw := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hp : 0 ≤ p := div_nonneg hrate hex.le
  have huniv : μ univ = ENNReal.ofReal p := by
    simp only [μ, ← Set.univ_prod_univ, Measure.prod_prod, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
  refine ⟨⟨by rw [huniv]; exact ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [huniv, ENNReal.toReal_ofReal hp]
