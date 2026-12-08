-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_liminf_quotient_upper_semicontinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:24:08.511485+00:00
-- url     : https://prove2.me/submissions/f2161bf9-a43b-4429-aee0-ad9489630e0f

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Algebra.Order.Field

open Set Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem solution (N d : ℝ → ℝ)
    (hN : ContinuousWithinAt N (Ici 0) 0)
    (hD : 0 < liminf (fun x => (d x : EReal)) (𝓝[>] (0 : ℝ)))
    (hCase : 0 ≤ N 0 ∨
      Tendsto (fun x => (d x : EReal)) (𝓝[>] (0 : ℝ))
        (𝓝 (liminf (fun x => (d x : EReal)) (𝓝[>] (0 : ℝ))))) :
    UpperSemicontinuousWithinAt
      (fun x => divE (N x) (if x = 0 then
        liminf (fun y => (d y : EReal)) (𝓝[>] (0 : ℝ)) else (d x : EReal))) (Ici 0) 0 := by
  let D := liminf (fun x => (d x : EReal)) (𝓝[>] (0 : ℝ))
  have hD' : 0 < D := hD
  have hb : D ≠ ⊥ := ne_of_gt ((show (⊥ : EReal) ≤ 0 from bot_le).trans_lt hD')
  have hn : Tendsto N (𝓝[>] (0 : ℝ)) (𝓝 (N 0)) := hN.mono (show Ioi (0 : ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
  intro r hr
  have hr' : divE (N 0) D < r := by simpa [D] using hr
  change ∀ᶠ x in 𝓝[Ici (0 : ℝ)] 0, divE (N x) (if x = 0 then D else (d x : EReal)) < r
  have hsets : (Ici (0 : ℝ)) = {0} ∪ Ioi 0 := by
    ext x
    simp only [mem_Ici,mem_union,mem_singleton_iff,mem_Ioi]
    exact ⟨fun h => h.eq_or_lt.elim (fun h => Or.inl h.symm) Or.inr,
      fun h => h.elim (fun h => h.ge) le_of_lt⟩
  rw [hsets,nhdsWithin_union,eventually_sup]
  refine ⟨by simpa using hr',?_⟩
  suffices H : ∀ᶠ x in 𝓝[>] (0 : ℝ), N x / d x < r by
    filter_upwards [H,self_mem_nhdsWithin] with x hx hx'
    have hpos : 0 < x := hx'
    simpa [hpos.ne',divE] using hx
  rcases hCase with hN0|hd
  · have H (a : ℝ) (ha : 0 < a) (haD : (a : EReal) < D) (hr0 : 0 < r)
        (hNa : N 0 < r * a) : ∀ᶠ x in 𝓝[>] (0 : ℝ), N x / d x < r := by
      have hh := eventually_lt_of_lt_liminf (f := 𝓝[>] (0 : ℝ)) (u := fun x => (d x : EReal)) haD
      filter_upwards [hh,(tendsto_order.1 hn).2 (r*a) hNa] with x hx hx'
      have hax : a < d x := EReal.coe_lt_coe_iff.mp hx
      exact (div_lt_iff₀ (ha.trans hax)).2 (hx'.trans (mul_lt_mul_of_pos_left hax hr0))
    by_cases h : D = ⊤
    · have hrt : 0 < r := by simpa [divE,h] using hr'
      apply H (N 0/r+1) (by positivity) (h ▸ EReal.coe_lt_top _) hrt
      calc
        N 0 = (N 0/r)*r := (div_mul_cancel₀ _ hrt.ne').symm
        _ < (N 0/r+1)*r := mul_lt_mul_of_pos_right (lt_add_one _) hrt
        _ = r*(N 0/r+1) := mul_comm _ _
    · have hc := EReal.coe_toReal h hb
      have hpos : 0 < D.toReal := by
        exact EReal.coe_lt_coe_iff.mp (by simpa only [hc,EReal.coe_zero] using hD')
      have hr0 : N 0 / D.toReal < r := by simpa [divE,h] using hr'
      have hrt := (div_nonneg hN0 hpos.le).trans_lt hr0
      have ha : N 0/r < D.toReal := by
        apply (div_lt_iff₀ hrt).2
        rw [mul_comm]
        exact (div_lt_iff₀ hpos).1 hr0
      let a := (N 0/r+D.toReal)/2
      have hlow : N 0/r < a := by dsimp [a]; linarith
      have hhigh : a < D.toReal := by dsimp [a]; linarith
      refine H a ((div_nonneg hN0 hrt.le).trans_lt hlow) (hc ▸ EReal.coe_lt_coe_iff.mpr hhigh) hrt ?_
      rw [mul_comm]
      exact (div_lt_iff₀ hrt).1 hlow
  · change Tendsto (fun x => (d x : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 D) at hd
    by_cases h : D = ⊤
    · have H : Tendsto d (𝓝[>] (0 : ℝ)) atTop := by
        apply tendsto_atTop.2
        intro b
        rw [h] at hd
        filter_upwards [(tendsto_order.1 hd).1 (b : EReal) (EReal.coe_lt_top b)] with x hx
        exact (EReal.coe_lt_coe_iff.mp hx).le
      have hq : Tendsto (fun x => N x / d x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [div_eq_mul_inv] using hn.mul (tendsto_inv_atTop_zero.comp H)
      exact (tendsto_order.1 hq).2 r (by simpa [divE,h] using hr')
    · have H : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 D.toReal) := by
        simpa [Function.comp_def] using (EReal.tendsto_toReal h hb).comp hd
      have hne : D.toReal ≠ 0 := by
        intro he
        have hc := EReal.coe_toReal h hb
        rw [he,EReal.coe_zero] at hc
        exact hD'.ne hc
      exact (tendsto_order.1 (hn.div H hne)).2 r (by simpa [divE,h] using hr')
