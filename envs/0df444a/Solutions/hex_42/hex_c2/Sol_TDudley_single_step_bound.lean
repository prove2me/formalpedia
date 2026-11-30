-- Prove2me | solution 1 for TDudley.single_step_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:12.773164+00:00
-- url     : https://prove2.me/submissions/dc24f46b-116b-4d7c-8940-267db0814186

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*}
  {U : ℕ → Set α}
  (hU_finite : ∀ k, (U k).Finite)
  {pi_map : (k : ℕ) → U (k + 1) → U k}
  {X : α → ℝ}
  (gamma : ℕ → α)
  (k : ℕ)
  (h_chain_step : ∃ (h_succ : gamma (k + 2) ∈ U (k + 2)), gamma (k + 1) = pi_map (k + 1) ⟨gamma (k + 2), h_succ⟩)
  :
  |X (gamma (k + 2)) - X (gamma (k + 1))| ≤ ⨆ (u : U (k + 2)), |X u - X (pi_map (k + 1) u)| := by
    refine' le_trans _ ( le_ciSup _ ⟨ gamma ( k + 2 ), h_chain_step.choose ⟩ )
    · simp [h_chain_step.choose_spec]
    · exact Set.Finite.bddAbove <|
        Set.Finite.subset
          (Set.Finite.image (fun u : α × α => |X u.1 - X u.2|)
            (hU_finite (k + 2) |> Set.Finite.prod <| hU_finite (k + 1)))
          (by
            rintro x ⟨u, rfl⟩
            exact ⟨(u, pi_map (k + 1) u), ⟨u.2, (pi_map (k + 1) u).2⟩, rfl⟩)
end TDudley
