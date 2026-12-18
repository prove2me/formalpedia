-- Prove2me | solution 1 for PersuasionStopping.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:31:33.817+00:00
-- url     : https://prove2.me/submissions/1c9e4b1b-9871-40ea-b7fd-3de069adc920

import Mathlib
import Definitions.hex_ab.hex_db.Def_PersuasionStopping_TimeRisk
import Theorems.hex_2a.hex_48.Thm_PersuasionStopping_theorem_4_primal
import Theorems.hex_57.hex_ba.Thm_PersuasionStopping_solvesR_of_solvesD

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open PersuasionStopping

theorem solution {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h1 : M.Assumption1) (h2 : M.Assumption2) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, V2 μ t < 0 ∧ U2 μ t < 0)
    (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (hD : M.SolvesD f Λ) (hreg : Model.IsRegular f Λ)
    (htlow : 0 < Model.infTime f) :
    Model.supTime f ≤ max (M.JsupInv V1 (Model.Jinf V1 (Model.infTime f)))
      (M.JsupInv U1 (Model.Jinf U1 (Model.infTime f))) :=
  theorem_4_primal M hM h2 U1 U2 V1 V2 hU hV hcurv f (solvesR_of_solvesD M hM f Λ hD)
