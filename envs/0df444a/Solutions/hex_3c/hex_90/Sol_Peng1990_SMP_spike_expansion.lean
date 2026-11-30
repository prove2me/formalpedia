-- Prove2me | solution 1 for Peng1990.SMP.spike_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:32:16.458145+00:00
-- url     : https://prove2.me/submissions/ab5dd081-1b06-4b38-a2c2-127edbc2a891

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_11.hex_35.Thm_Peng1990_SMP_costLin_expansion
import Theorems.hex_b0.hex_44.Thm_Peng1990_SMP_cost_taylor
import Theorems.hex_07.hex_28.Thm_Peng1990_SMP_perturb_admissible
import Theorems.hex_8a.hex_d8.Thm_Peng1990_SMP_perturb_costIntegrable
import Theorems.hex_21.hex_24.Thm_Peng1990_SMP_state_exists
import Theorems.hex_df.hex_fd.Thm_Peng1990_SMP_variational_data

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : ControlProblem n k d}
  {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
  {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ}

theorem spike_expansion (hB : IsStdBrownian P B) (h3 : Assumption3 cp)
    (hu : IsAdmissible cp (brownianFiltration hB) P u)
    (hy : SolvesState cp (brownianFiltration hB) P B u y) (hc : CostIntegrable cp P y u)
    (hv0 : v0 ∈ cp.U) (hD : ProgSet (brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T)
    {p : ℝ≥0 → Ω → Fin n → ℝ} {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ}
    {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ} {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h1 : SolvesFirstAdjoint cp (brownianFiltration hB) P B y u p K)
    (h2 : SolvesSecondAdjoint cp (brownianFiltration hB) P B y u p K Pm Q)
    (hsym : ∀ t ≤ cp.T, ∀ ω, (Pm t ω).IsSymm) :
    ∃ xε : ℝ → ℝ≥0 → Ω → Fin n → ℝ,
      (∀ ε > 0, IsAdmissible cp (brownianFiltration hB) P (perturb u D τ ε v0) ∧
        SolvesState cp (brownianFiltration hB) P B (perturb u D τ ε v0) (xε ε) ∧
        CostIntegrable cp P (xε ε) (perturb u D τ ε v0)) ∧
      (fun ε => cost cp P (xε ε) (perturb u D τ ε v0) - cost cp P y u
        - ∫ s in Set.Icc (τ : ℝ) (τ + ε), ∫ ω, D.indicator (fun _ => (1 : ℝ)) (s.toNNReal, ω) *
          deltaH cp (y s.toNNReal ω) (u s.toNNReal ω) v0 (p s.toNNReal ω)
            (fun j => K j s.toNNReal ω) (Pm s.toNNReal ω) ∂P) =o[𝓝[>] 0] (fun ε => ε) := by
  have hadm : ∀ ε : ℝ, IsAdmissible cp (brownianFiltration hB) P (perturb u D τ ε v0) :=
    fun ε => perturb_admissible hu hv0 hD τ ε
  choose xε hxε using fun ε : ℝ => state_exists hB h3 (hadm ε)
  have hcε : ∀ ε > 0, CostIntegrable cp P (xε ε) (perturb u D τ ε v0) :=
    fun ε _ => perturb_costIntegrable hB h3 hu hy hc hv0 hD τ ε (hxε ε)
  obtain ⟨y1, y2, hV⟩ := variational_data hB h3 hu hy hv0 hD τ hτ xε (fun ε _ => hxε ε)
  refine ⟨xε, fun ε hε => ⟨hadm ε, hxε ε, hcε ε hε⟩, ?_⟩
  have hT := cost_taylor hB h3 hu hy hc hv0 hD τ hτ hV hcε
  have hL := costLin_expansion hB h3 hu hy hc hv0 hD τ hτ hV h1 h2 hsym
  refine (hT.add hL).congr_left ?_
  intro ε
  ring

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (h3 : Peng1990.SMP.Assumption3 cp) (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y)
  (hc : Peng1990.SMP.CostIntegrable cp P y u) (hv0 : v0 ∈ cp.U)
  (hD : Peng1990.SMP.ProgSet (Peng1990.SMP.brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T) {p : ℝ≥0 → Ω → Fin n → ℝ}
  {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ} {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  {Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
  (h1 : Peng1990.SMP.SolvesFirstAdjoint cp (Peng1990.SMP.brownianFiltration hB) P B y u p K)
  (h2 : Peng1990.SMP.SolvesSecondAdjoint cp (Peng1990.SMP.brownianFiltration hB) P B y u p K Pm Q)
  (hsym : ∀ t ≤ cp.T, ∀ (ω : Ω), (Pm t ω).IsSymm) :
    ∃ xε : ℝ → ℝ≥0 → Ω → Fin n → ℝ,
      (∀ ε > 0, IsAdmissible cp (brownianFiltration hB) P (perturb u D τ ε v0) ∧
        SolvesState cp (brownianFiltration hB) P B (perturb u D τ ε v0) (xε ε) ∧
        CostIntegrable cp P (xε ε) (perturb u D τ ε v0)) ∧
      (fun ε => cost cp P (xε ε) (perturb u D τ ε v0) - cost cp P y u
        - ∫ s in Set.Icc (τ : ℝ) (τ + ε), ∫ ω, D.indicator (fun _ => (1 : ℝ)) (s.toNNReal, ω) *
          deltaH cp (y s.toNNReal ω) (u s.toNNReal ω) v0 (p s.toNNReal ω)
            (fun j => K j s.toNNReal ω) (Pm s.toNNReal ω) ∂P) =o[𝓝[>] 0] (fun ε => ε) := by
  apply Peng1990.SMP.spike_expansion <;> assumption

