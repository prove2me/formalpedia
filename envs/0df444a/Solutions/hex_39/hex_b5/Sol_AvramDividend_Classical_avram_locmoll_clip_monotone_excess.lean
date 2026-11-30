-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_clip_monotone_excess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T04:55:48.634481+00:00
-- url     : https://prove2.me/submissions/028eeeec-9dcc-49e0-ab5c-0e3339ccce1c

import Mathlib
import Theorems.hex_d8.hex_3f.Thm_AvramDividend_Classical_avram_locmoll_smooth_concave_clip
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Flatten the excess before the cap, including the case of a pre-existing plateau. -/
theorem solution
    (e : ℝ → ℝ) (b c : ℝ) (hb : 0 < b) (hbc : b < c)
    (he : Monotone e) (hn : ∀ y, 0 ≤ e y)
    (hs : ContDiffOn ℝ 2 e (Ioo 0 c))
    (hc : ContinuousAt e c) (hflat : ∀ y ≥ c, e y = e c) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧
      (∀ t, 0 ≤ deriv φ t ∧ deriv φ t ≤ 1) ∧
      (∀ t, iteratedDeriv 2 φ t ≤ 0) ∧
      (∀ u v, φ v - φ u ≤ deriv φ u * (v-u)) ∧
      ContDiffOn ℝ 2 (φ ∘ e) (Ioi 0) ∧
      (∀ y ≤ b, φ (e y) = e y) ∧
      (∀ y, 0 ≤ φ (e y) ∧ φ (e y) ≤ e y ∧
        e y - φ (e y) ≤ e c - e b) ∧
      (∃ d B : ℝ, b ≤ d ∧ d < c ∧ ∀ y ≥ d, φ (e y) = B) := by
  let ε : ℝ := if e b < e c then (e c-e b)/2 else 1
  have hε : 0 < ε := by
    dsimp [ε]
    split <;> linarith
  obtain ⟨φ,hφ,hφ0,hd,hdd,htan,hid,⟨B,hB⟩,hbound⟩ :=
    avram_locmoll_smooth_concave_clip (e b) ε (hn b) hε
  have hupper (y : ℝ) : e y ≤ e c := by
    rcases le_total y c with h|h
    · exact he h
    · rw [hflat y h]
  obtain ⟨d,B',hdb,hdc,hflat'⟩ : ∃ d B' : ℝ, b ≤ d ∧ d < c ∧
      ∀ y ≥ d, φ (e y) = B' := by
    by_cases h : e b < e c
    · have hlt : e b + ε < e c := by simp [ε,h]; linarith
      have hev : ∀ᶠ y in 𝓝 c, e b + ε < e y :=
        hc.eventually (lt_mem_nhds hlt)
      obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hev
      let d := c - min (r/2) ((c-b)/2)
      have hmin : 0 < min (r/2) ((c-b)/2) := lt_min (by linarith) (by linarith)
      have hdc : d < c := by dsimp [d]; linarith
      have hdb : b ≤ d := by dsimp [d]; linarith [min_le_right (r/2) ((c-b)/2)]
      have hdist : dist d c < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hdc)]
        dsimp [d]
        linarith [min_le_left (r/2) ((c-b)/2)]
      have hdE : e b + ε < e d := hball hdist
      exact ⟨d,B,hdb,hdc,fun y hy => hB (e y) (hdE.le.trans (he hy))⟩
    · have hbe : e b = e c := le_antisymm (he hbc.le) (le_of_not_gt h)
      refine ⟨b,φ (e b),le_rfl,hbc,?_⟩
      intro y hy
      rw [show e y = e b from le_antisymm (by rw [hbe]; exact hupper y) (he hy)]
  have hcomp : ContDiffOn ℝ 2 (φ ∘ e) (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := hy
    by_cases hyc : y < c
    · exact (hφ.contDiffAt.comp y
        (hs.contDiffAt (Ioo_mem_nhds hy0 hyc))).contDiffWithinAt
    · have hdy : d < y := hdc.trans_le (le_of_not_gt hyc)
      have hEq : φ ∘ e =ᶠ[𝓝 y] (fun _ => B') := by
        filter_upwards [Ioi_mem_nhds hdy] with t ht
        exact hflat' t ht.le
      exact (contDiffAt_const.congr_of_eventuallyEq hEq).contDiffWithinAt
  refine ⟨φ,hφ,hφ0,hd,hdd,htan,hcomp,?_,?_,d,B',hdb,hdc,hflat'⟩
  · intro y hy
    exact hid (e y) (he hy)
  · intro y
    obtain ⟨hl,hu⟩ := hbound (e y)
    refine ⟨(le_min (hn y) (hn b)).trans hl,hu.trans (min_le_left _ _),?_⟩
    rcases le_total (e y) (e b) with h|h
    · rw [min_eq_left h] at hl
      linarith [he hbc.le]
    · rw [min_eq_right h] at hl
      linarith [hupper y]
