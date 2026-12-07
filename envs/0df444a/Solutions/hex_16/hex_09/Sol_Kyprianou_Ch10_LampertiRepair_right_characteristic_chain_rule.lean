-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.right_characteristic_chain_rule
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:01:15.433936+00:00
-- url     : https://prove2.me/submissions/13cb3a7a-26c0-4b4c-9a0f-e365e4613ff1

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (F D : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (t a v : ℝ)
    (ht : HasDerivWithinAt (fun s => F s (p t)) a (Ici t) t)
    (hp : HasDerivWithinAt p v (Ici t) t)
    (hLocal : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ s in 𝓝[Ioi t] t,
      ∀ z : ℝ, ‖z-p t‖ < δ →
        HasDerivAt (F s) (D s z) z ∧ ‖D s z - D t (p t)‖ < ε) :
    HasDerivWithinAt (fun s => F s (p s)) (a + D t (p t) * v) (Ici t) t := by
  let L := 𝓝[Ioi t] t
  let d := D t (p t)
  let E (s : ℝ) := ((F s (p s) - F s (p t)) - d * (p s-p t))/(s-t)
  have hSet : Ici t \ {t} = Ioi t := by ext s; simp [lt_iff_le_and_ne,ne_comm]
  have hA := hasDerivWithinAt_iff_tendsto_slope.mp ht
  have hV := hasDerivWithinAt_iff_tendsto_slope.mp hp
  rw [hSet] at hA hV
  have hV' : Tendsto (fun s => (p s-p t)/(s-t)) L (𝓝 v) := by
    exact hV.congr (fun s => slope_def_field p t s)
  have hctrl : ∀ᶠ s in L, ‖(p s-p t)/(s-t)‖ < ‖v‖+1 :=
    hV'.norm.eventually_lt_const (lt_add_one _)
  have hp0 : Tendsto p L (𝓝 (p t)) :=
    hp.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hR : Tendsto E L (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε/(‖v‖+1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ,hδ,hd⟩ := hLocal η hη
    have hNear : ∀ᶠ s in L, p s ∈ Ioo (p t-δ) (p t+δ) := by
      exact hp0.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hctrl,hNear,hd] with s hS hs hD
    let U := Ioo (p t-δ) (p t+δ)
    let K (z : ℝ) := F s z - d*z
    have hAt (z : ℝ) (hz : z ∈ U) : HasDerivAt K (D s z-d) z := by
      have hb : ‖z-p t‖ < δ := by
        rw [Real.norm_eq_abs,abs_lt]
        exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
      exact (hD z hb).1.sub (by simpa only [mul_one,id_eq] using (hasDerivAt_id z).const_mul d)
    have hBd (z : ℝ) (hz : z ∈ U) : ‖deriv K z‖ ≤ η := by
      have hb : ‖z-p t‖ < δ := by
        rw [Real.norm_eq_abs,abs_lt]
        exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
      rw [(hAt z hz).deriv]
      exact (hD z hb).2.le
    have hpt : p t ∈ U := ⟨by linarith,by linarith⟩
    have hBound := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hAt z hz).differentiableAt) hBd (convex_Ioo _ _) hpt hs
    have hSame : K (p s) - K (p t) = (F s (p s)-F s (p t))-d*(p s-p t) := by
      dsimp [K]
      ring
    rw [hSame] at hBound
    rw [dist_zero_right]
    change ‖((F s (p s)-F s (p t))-d*(p s-p t))/(s-t)‖ < ε
    rw [norm_div]
    calc
      _ ≤ η * ‖p s-p t‖ / ‖s-t‖ := div_le_div_of_nonneg_right hBound (norm_nonneg _)
      _ = η * ‖(p s-p t)/(s-t)‖ := by rw [norm_div,mul_div_assoc]
      _ < η * (‖v‖+1) := mul_lt_mul_of_pos_left hS hη
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hD1 := hA.add (hV'.const_mul d)
  have h := hD1.add hR
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  rw [hSet]
  have H := h.congr (show ∀ s,
    (slope (fun r => F r (p t)) t s + d*((p s-p t)/(s-t))) + E s =
    slope (fun r => F r (p r)) t s by
      intro s
      simp only [slope_def_field,E]
      ring)
  simpa only [add_zero,d] using H
