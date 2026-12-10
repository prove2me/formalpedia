-- Prove2me | solution 1 for Mata2024.barrier_comparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T12:45:00.320635+00:00
-- url     : https://prove2.me/submissions/26888c08-7bc2-498e-9fc6-e83609b83f5a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation

open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b c x : ℝ) (hb : Eligible M b) (hbc : b < c) :
  let π := barrier M b x;
    let ρ := barrier M c x;
    ∀ᵐ ω ∂P,
      Monotone (fun t => π.L t ω-ρ.L t ω) ∧ Monotone (fun t => π.R t ω-ρ.R t ω) ∧
      ∀ t, reserve M x ρ t ω-reserve M x π t ω ∈ Icc 0 (c-b) := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  exact Noba2021.barrier_perturbation P F N b c x hb hbc
