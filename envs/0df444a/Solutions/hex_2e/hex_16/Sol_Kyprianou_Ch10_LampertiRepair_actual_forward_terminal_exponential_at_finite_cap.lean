-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_terminal_exponential_at_finite_cap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:29:49.094554+00:00
-- url     : https://prove2.me/submissions/3a1c549c-65af-4a8c-b867-34e36fe7a727

import Theorems.hex_e4.hex_7c.Thm_Kyprianou_Ch10_Bridges_first_strict_negative_contacts_zero
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hR : ∀ t : Time, ContinuousWithinAt (fun s : Time => X.path s w) (Ici t) t)
    (hx : 0 < X.path 0 w) (b u q : Time)
    (hCap : (b : Mass) = min (Clock.inverse (Clock.reciprocal X.path w) (u : Mass)) (kill w))
    (hB : Clock.inverse (Clock.reciprocal X.path w) (u : Mass) ≤ Levy.firstStrictNegative X.path w) :
    (if (b : Mass) < kill w then Real.exp (-((q : ℝ)*X.path b w)) else 0) =
      (expNegMass q (lampertiForward X kill w u)).toReal := by
  let θ := Clock.inverse (Clock.reciprocal X.path w) (u : Mass)
  let τ := Levy.firstStrictNegative X.path w
  have hτ0 : 0 < τ := by
    have H := (hR 0).tendsto.eventually (Ioi_mem_nhds hx)
    obtain ⟨ε,hε,hOn⟩ := Metric.mem_nhdsWithin_iff.mp H
    let a : Time := ⟨ε, hε.le⟩
    have ha : 0 < (a : Mass) := ENNReal.coe_pos.mpr hε
    refine ha.trans_le ?_
    apply le_sInf
    rintro z ⟨hz,hzx⟩
    refine le_of_not_gt fun h => ?_
    have hZ : z.toNNReal < a := ENNReal.coe_lt_coe.mp (by rwa [ENNReal.coe_toNNReal hz])
    have hBall : z.toNNReal ∈ Metric.ball (0 : Time) ε := by
      change (↑(nndist z.toNNReal (0 : Time)) : ℝ) < ε
      rw [NNReal.nndist_zero_eq_val']
      exact NNReal.coe_lt_coe.mpr hZ
    exact (hOn ⟨hBall,show (0 : Time) ≤ z.toNNReal from zero_le⟩).not_gt hzx
  by_cases hk : kill w ≤ θ
  · have hb : (b : Mass) = kill w := hCap.trans (min_eq_right hk)
    have hK : kill w ≠ ⊤ := hb ▸ ENNReal.coe_ne_top
    have hOut : lampertiForward X kill w u = ⊤ := by
      unfold lampertiForward
      exact if_pos ⟨hK,hk⟩
    rw [if_neg (not_lt_of_ge hb.ge),hOut]
    simp [expNegMass]
  · have hKθ : θ < kill w := lt_of_not_ge hk
    have hb : (b : Mass) = θ := hCap.trans (min_eq_left hKθ.le)
    have hFin : θ ≠ ⊤ := hb ▸ ENNReal.coe_ne_top
    have hL : (b : Mass) < kill w := hb ▸ hKθ
    change θ ≤ τ at hB
    rcases eq_or_lt_of_le hB with he | ht
    · have hτFin : τ ≠ ⊤ := he ▸ hFin
      have hX0 := Kyprianou.Ch10.Bridges.first_strict_negative_contacts_zero X w hR hτFin hτ0
      change X.path τ.toNNReal w = 0 at hX0
      rw [← he,← hb,ENNReal.toNNReal_coe] at hX0
      have hOut : lampertiForward X kill w u = 0 := by
        unfold lampertiForward
        change (if kill w ≠ ⊤ ∧ kill w ≤ θ then ⊤ else
          if τ ≠ ⊤ ∧ τ ≤ θ then 0 else if θ = ⊤ then ⊤ else ENNReal.ofReal (X.path θ.toNNReal w)) = 0
        rw [if_neg (fun h => hk h.2),if_pos ⟨hτFin,he.ge⟩]
      simp [hL,hOut,hX0,expNegMass]
    · have hOut : lampertiForward X kill w u = ENNReal.ofReal (X.path b w) := by
        unfold lampertiForward
        change (if kill w ≠ ⊤ ∧ kill w ≤ θ then ⊤ else
          if τ ≠ ⊤ ∧ τ ≤ θ then 0 else if θ = ⊤ then ⊤ else ENNReal.ofReal (X.path θ.toNNReal w)) = _
        rw [if_neg (fun h => hk h.2),if_neg (fun h => ht.not_ge h.2),if_neg hFin,
          ← hb,ENNReal.toNNReal_coe]
      have hNon : 0 ≤ X.path b w := by
        by_contra! h
        have hN : τ ≤ (b : Mass) := sInf_le ⟨ENNReal.coe_ne_top,by simpa using h⟩
        exact ht.not_ge (hN.trans_eq hb)
      simp [hL,hOut,expNegMass,ENNReal.toReal_ofReal hNon, Real.exp_nonneg]
