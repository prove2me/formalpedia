-- Prove2me | solution 1 for Mata2024.Bridges.mixedGExterior
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:42:37.379478+00:00
-- url     : https://prove2.me/submissions/682eb9d1-4747-4cc0-b198-34606eb475b2

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_eb.hex_02.Thm_Mata2024_Bridges_reflectedStartClipsAbove
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b α r β p : ℝ) (hb : 0 ≤ b) (w : ℝ→ℝ) :
    (∀ x < 0, mixedG M α r β b p w x=β) ∧
    ∀ x ≥ b, mixedG M α r β b p w x=mixedG M α r β b p w b := by
  constructor
  · intro x hx
    have H (ω : Ω) : upper M b x 0 ω=x := by
      have hh : 0 ≤ b-x := sub_nonneg.mpr (hx.le.trans hb)
      simp [upper,Kyprianou.Ch03.reflectedSup,LevyExtrema.SBA.runSup,
        congrFun M.levy.start_zero ω,max_eq_left hh]
    have hS (ω : Ω) : strictBelow (upper M b x) 0 ω=0 :=
      le_antisymm (sInf_le ⟨0,by rw [H]; exact hx,rfl⟩) bot_le
    have hW (ω : Ω) : weakBelow (upper M b x) 0 ω=0 :=
      le_antisymm (sInf_le ⟨0,by rw [H]; exact hx.le,rfl⟩) bot_le
    unfold mixedG occupation
    simp_rw [hS,hW]
    have hzero (t : ℝ) : ¬ ((t.toNNReal : WithTop ℝ≥0) < 0) := not_lt_of_ge zero_le
    simp only [hzero,if_false,integral_zero,mul_zero,add_zero,sub_zero]
  · intro x hx
    have H := Mata2024.Bridges.reflectedStartClipsAbove M b x hx
    have hEq (u : ℝ→ℝ) (weak : Bool) :
        occupation P α (upper M b x) (if weak then weakBelow (upper M b x) 0
            else strictBelow (upper M b x) 0) u =
        occupation P α (upper M b b) (if weak then weakBelow (upper M b b) 0
            else strictBelow (upper M b b) 0) u := by
      unfold occupation
      apply integral_congr_ae
      filter_upwards [H] with ω ho
      have hS : strictBelow (upper M b x) 0 ω = strictBelow (upper M b b) 0 ω := by
        unfold strictBelow
        simp_rw [ho]
      have hW : weakBelow (upper M b x) 0 ω = weakBelow (upper M b b) 0 ω := by
        unfold weakBelow
        simp_rw [ho]
      cases weak <;> simp only [Bool.false_eq_true,if_false,if_true,ho,hS,hW]
    have h1 := hEq (fun y => β*α-r*mixedSlope w p y) false
    have h2 := hEq (fun y => β*α-r*mixedSlope w p y) true
    simp only [Bool.false_eq_true,if_false] at h1
    simp only [if_true] at h2
    dsimp only [mixedG]
    rw [h1,h2]
