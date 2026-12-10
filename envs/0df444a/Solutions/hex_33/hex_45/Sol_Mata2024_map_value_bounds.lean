-- Prove2me | solution 1 for Mata2024.map_value_bounds
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:38:26.269582+00:00
-- url     : https://prove2.me/submissions/e2b334b7-2bf5-4f21-b353-9547894f8a70
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_00.hex_06.Thm_Mata2024_Bridges_switchOptimalValueFinite
import Theorems.hex_f9.hex_25.Thm_Mata2024_Bridges_switchOptimalValueSlopes
import Theorems.hex_d6.hex_f4.Thm_Mata2024_Bridges_switchBarrierValueSlopes
import Theorems.hex_1f.hex_b5.Thm_Mata2024_Bridges_monotoneLipschitzBspace
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
    Bspace (V S β) ∧
    (∀ x ≥ 0, ∀ i, switchOpt S β x i = (V S β x i : EReal)) ∧
    (∀ i x y, 0 ≤ x → x ≤ y → y-x ≤ V S β y i-V S β x i ∧
      V S β y i-V S β x i ≤ β*(y-x)) ∧
    ∀ b : E → ℝ, Barriers S b → Bspace (Vb S β b) := by
  have H := Mata2024.Bridges.switchOptimalValueSlopes S hS β hβ
  refine ⟨Mata2024.Bridges.monotoneLipschitzBspace (V S β) β (by linarith)
    (fun i x y hx hxy => ⟨(sub_nonneg.mpr hxy).trans (H i x y hx hxy).1,(H i x y hx hxy).2⟩),
    ?_,H,?_⟩
  · intro x hx i
    obtain ⟨_,h⟩ := Mata2024.Bridges.switchOptimalValueFinite S hS β hβ i
    exact (h x hx).1
  · intro b hb
    exact Mata2024.Bridges.monotoneLipschitzBspace (Vb S β b) (1+β) (by linarith)
      (fun i x y _ => Mata2024.Bridges.switchBarrierValueSlopes S hS β hβ b hb i x y)
