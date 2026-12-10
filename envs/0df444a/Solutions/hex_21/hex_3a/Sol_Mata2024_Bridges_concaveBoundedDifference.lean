-- Prove2me | solution 1 for Mata2024.Bridges.concaveBoundedDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:19:33.53094+00:00
-- url     : https://prove2.me/submissions/c197f267-a815-4baf-b888-9ee56936bcb2

import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f g : ℝ → ℝ) (β C lG : ℝ)
    (hc : ConcaveOn ℝ (Ici 0) f) (hd : ConcaveOn ℝ (Ici 0) g)
    (hb : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ f y-f x ∧ f y-f x ≤ β*(y-x))
    (hg : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ g y-g x ∧ g y-g x ≤ β*(y-x))
    (hDiff : ∀ x ≥ 0, |f x-g x| ≤ C) (hlG : lG ≤ 1) (hlimG : Tendsto (rightSlope g) atTop (𝓝 lG)) :
    rightSlope f 0 ≤ β ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ Tendsto (rightSlope f) atTop (𝓝 l) := by
  obtain ⟨_,hs,hsF,l,hl,hlim,hlow⟩ := Mata2024.Bridges.concaveRightSlopes f β hc hb
  obtain ⟨_,_,hsG,_⟩ := Mata2024.Bridges.concaveRightSlopes g β hd hg
  refine ⟨hs 0 le_rfl |>.2,l,hl.1,?_,hlim⟩
  have H (x : ℝ) (hx : 0 ≤ x) : l ≤ rightSlope g x := by
    by_contra! h
    let d := l - rightSlope g x
    have hd' : 0 < d := sub_pos.mpr h
    have hC : 0 ≤ C := (abs_nonneg _).trans (hDiff 0 le_rfl)
    let y := x + (2*C+1)/d
    have hy : x < y := lt_add_of_pos_right _ (div_pos (by linarith) hd')
    have df := ((hsF x hx y hy).1)
    have dg := ((hsG x hx y hy).2)
    have lf := hlow y (hx.trans hy.le)
    have D1 := (abs_le.mp (hDiff y (hx.trans hy.le))).2
    have D2 := (abs_le.mp (hDiff x hx)).1
    have Hd : (y-x)*d = 2*C+1 := by
      dsimp [y]
      rw [add_sub_cancel_left,div_mul_cancel₀ _ hd'.ne']
    have A := (le_div_iff₀ (sub_pos.mpr hy)).mp (lf.trans df)
    have B := (div_le_iff₀ (sub_pos.mpr hy)).mp dg
    have HD : (y-x)*(l-rightSlope g x) = 2*C+1 := Hd
    nlinarith
  exact (ge_of_tendsto hlimG (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact H x hx)).trans hlG
