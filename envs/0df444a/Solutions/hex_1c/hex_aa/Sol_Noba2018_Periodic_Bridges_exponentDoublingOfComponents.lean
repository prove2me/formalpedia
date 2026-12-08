-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.exponentDoublingOfComponents
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:17:43.53277+00:00
-- url     : https://prove2.me/submissions/97ab9d81-ca20-43b5-bfe7-8bbc02ebb24e

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution (ψ J B : ℝ → ℝ) (c q : ℝ) (hq : 0 ≤ q)
    (hψ : ∀ t > 0, ψ t = c*t + J t + B t)
    (hJ : ∀ t > 0, J (2*t) ≤ 4*J t)
    (hB : ∀ t > 0, B t ≤ 0 ∧ B (2*t) ≤ 0)
    (hBbound : ∃ K : ℝ, ∀ t > 0, -K ≤ B t)
    (hGrowth : Tendsto (fun t : ℝ => ψ t / t) atTop atTop) :
    ∀ᶠ t : ℝ in atTop, ψ (2*t)-q ≤ 8*(ψ t-q) := by
  obtain ⟨K,hK⟩ := hBbound
  have ht : ∀ᶠ t : ℝ in atTop, max 1 (4*|K|+7*q) ≤ t :=
    eventually_ge_atTop _
  have hg := (tendsto_atTop.1 hGrowth) (2*|c|+1)
  filter_upwards [ht,hg] with t ht hg
  have htpos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hl := (le_div_iff₀ htpos).1 hg
  have hψt := hψ t htpos
  have hψ2 := hψ (2*t) (by linarith)
  have hj := hJ t htpos
  have hb := (hB t htpos).2
  have hk := hK t htpos
  have ha := mul_nonneg (abs_nonneg c) htpos.le
  have hc := mul_le_mul_of_nonneg_right (neg_abs_le c) htpos.le
  have hKq := (le_max_right (1:ℝ) (4*|K|+7*q)).trans ht
  nlinarith [le_abs_self K]
