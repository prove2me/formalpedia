-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.positive_bounded_logconvex_extension_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:20:14.517795+00:00
-- url     : https://prove2.me/submissions/f6c6f0a9-d2e9-42b7-a97c-b1ae9ab7d316

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Filter
open scoped Topology
set_option autoImplicit false

private theorem bounded_convex_antitoneOn (g : ℝ → ℝ) (C : ℝ)
    (hc : ConvexOn ℝ (Ioi 0) g) (hb : ∀ x > 0, g x ≤ C) :
    AntitoneOn g (Ioi 0) := by
  intro x hx y hy hxy
  apply le_of_not_gt
  intro hg
  have hxy' : x < y := lt_of_le_of_ne hxy (fun e => (ne_of_lt hg) (congrArg g e))
  let r := (g y - g x) / (y - x)
  have hr : 0 < r := div_pos (sub_pos.mpr hg) (sub_pos.mpr hxy')
  let z := y + (C - g y + 1) / r
  have hz : y < z := by
    apply lt_add_of_pos_right
    exact div_pos (by linarith [hb y hy]) hr
  have hz0 : 0 < z := hy.trans hz
  have h := hc.slope_mono_adjacent hx hz0 hxy' hz
  have h' : r * (z - y) ≤ g z - g y := (le_div_iff₀ (sub_pos.mpr hz)).mp h
  have hzid : r * (z - y) = C - g y + 1 := by
    dsimp [z]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ (ne_of_gt hr)]
  rw [hzid] at h'
  linarith [hb z hz0]

private theorem bounded_logconvex_antitoneOn (f : ℝ → ℝ) (M : ℝ)
    (hf : ∀ x > 0, 0 < f x) (hc : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hb : ∀ x > 0, f x ≤ M) :
    AntitoneOn f (Ioi 0) := by
  have hg := bounded_convex_antitoneOn (fun x => Real.log (f x)) (Real.log M) hc
    (fun x hx => Real.log_le_log (hf x hx) (hb x hx))
  intro x hx y hy hxy
  exact le_of_not_gt (fun h => (not_lt_of_ge (hg hx hy hxy)) (Real.log_lt_log (hf x hx) h))

theorem solution (f : ℝ → ℝ) (M : ℝ)
    (hf : ∀ x > 0, 0 < f x) (hc : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hb : ∀ x > 0, f x ≤ M) :
    ∃ g : ℝ → ℝ, EqOn g f (Ioi 0) ∧ ContinuousOn g (Ici 0) ∧
      ∀ x ≥ (0 : ℝ), 0 < g x ∧ g x ≤ M := by
  let fPlus : Ioi (0 : ℝ) → ℝ := fun x => f x
  let L : ℝ := ⨆ x, fPlus x
  let g : ℝ → ℝ := fun x => if 0 < x then f x else L
  have ha := bounded_logconvex_antitoneOn f M hf hc hb
  have haPlus : Antitone fPlus := fun x y h => ha x.property y.property h
  have hB : BddAbove (range fPlus) := ⟨M, by rintro _ ⟨x, rfl⟩; exact hb x x.property⟩
  letI : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩⟩
  have hLP : 0 < L := (hf 1 zero_lt_one).trans_le (le_ciSup hB ⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩)
  have hLM : L ≤ M := ciSup_le (fun x => hb x x.property)
  have hlimPlus : Tendsto fPlus atBot (𝓝 L) := tendsto_atBot_ciSup haPlus hB
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    rw [← map_coe_Ioi_atBot (0 : ℝ)]
    exact tendsto_map'_iff.mpr hlimPlus
  have heq : EqOn g f (Ioi 0) := fun x hx => if_pos hx
  have hgzero : g 0 = L := if_neg (lt_irrefl 0)
  have hfcont : ContinuousOn f (Ioi 0) := by
    have H := Real.continuous_exp.comp_continuousOn (hc.continuousOn isOpen_Ioi)
    apply H.congr
    intro x hx
    exact (Real.exp_log (hf x hx)).symm
  refine ⟨g, heq, ?_, ?_⟩
  · intro x hx
    rcases (show 0 ≤ x from hx).eq_or_lt with h | h
    · subst x
      have hI : insert (0 : ℝ) (Ioi 0) = Ici 0 := by ext t; simp [le_iff_eq_or_lt, eq_comm]
      rw [← hI, continuousWithinAt_insert_self]
      change Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0))
      rw [hgzero]
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx using (heq hx).symm
    · exact (((hfcont.congr heq) x h).continuousAt (Ioi_mem_nhds h)).continuousWithinAt
  · intro x hx
    by_cases h : 0 < x
    · rw [heq h]
      exact ⟨hf x h, hb x h⟩
    · simpa only [g, if_neg h] using And.intro hLP hLM
