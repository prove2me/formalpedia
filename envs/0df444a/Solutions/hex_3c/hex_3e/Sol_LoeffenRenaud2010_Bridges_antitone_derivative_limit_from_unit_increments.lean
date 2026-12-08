-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.antitone_derivative_limit_from_unit_increments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:54:52.477171+00:00
-- url     : https://prove2.me/submissions/68b79835-27e3-43a6-9ae5-dc51861a9843

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (L : ℝ)
    (hd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f x)
    (hm : AntitoneOn (deriv f) (Ioi 0))
    (hf : Tendsto (fun x : ℝ => f (x + 1) - f x) atTop (𝓝 L)) :
    Tendsto (deriv f) atTop (𝓝 L) := by
  have bounds : ∀ x : ℝ, 1 < x →
      f (x + 1) - f x ≤ deriv f x ∧ deriv f x ≤ f x - f (x - 1) := by
    intro x hx
    have slope : ∀ a : ℝ, 0 < a → ∃ c ∈ Ioo a (a + 1),
        deriv f c = f (a + 1) - f a := by
      intro a ha
      obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f (show a < a + 1 by linarith)
        (fun y hy => (hd y (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (ha.trans hy.1)).differentiableWithinAt)
      refine ⟨c, hc, ?_⟩
      rwa [show a + 1 - a = 1 by ring, div_one] at he
    obtain ⟨u, hu, hue⟩ := slope x (by linarith)
    obtain ⟨v, hv, hve⟩ := slope (x - 1) (by linarith)
    constructor
    · rw [← hue]
      exact hm (by show 0 < x; linarith) (by show 0 < u; linarith [hu.1]) hu.1.le
    · have he : x - 1 + 1 = x := by ring
      rw [he] at hve hv
      rw [← hve]
      exact hm (by show 0 < v; linarith [hv.1]) (by show 0 < x; linarith) hv.2.le
  have shift : Tendsto (fun x : ℝ => x - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a + 1)] with x hx
    linarith
  have back : Tendsto (fun x : ℝ => f x - f (x - 1)) atTop (𝓝 L) := by
    convert hf.comp shift using 1
    ext x
    simp
  apply tendsto_order.2
  constructor
  · intro l hl
    filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_order.1 hf).1 l hl]
      with x hx hz
    exact hz.trans_le (bounds x hx).1
  · intro l hl
    filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_order.1 back).2 l hl]
      with x hx hz
    exact (bounds x hx).2.trans_lt hz
