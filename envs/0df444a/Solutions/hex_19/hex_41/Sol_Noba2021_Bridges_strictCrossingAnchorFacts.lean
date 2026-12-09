-- Prove2me | solution 1 for Noba2021.Bridges.strictCrossingAnchorFacts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:41:03.26198+00:00
-- url     : https://prove2.me/submissions/ab316e02-8373-44f3-bd87-012e6b129006

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (b : ℝ)
    (hC : ∀ t, ContinuousWithinAt f (Ici t) t) :
    let τ := firstAbove (fun t (_ : Unit) => f t) b ()
    (∀ t : ℝ≥0, 0 < t → (t:WithTop ℝ≥0) < τ → f t ≤ b) ∧
    (∀ t : ℝ≥0, τ < (t:WithTop ℝ≥0) → ∃ s : ℝ≥0, 0 < s ∧ s < t ∧ b < f s) ∧
    (∀ t : ℝ≥0, τ = (t:WithTop ℝ≥0) → b ≤ f t) := by
  dsimp only
  let S : Set (WithTop ℝ≥0) := {u | ∃ t : ℝ≥0, 0 < t ∧ b < f t ∧ u = (t:WithTop ℝ≥0)}
  change (∀ t : ℝ≥0, 0 < t → (t:WithTop ℝ≥0) < sInf S → f t ≤ b) ∧
    (∀ t : ℝ≥0, sInf S < (t:WithTop ℝ≥0) → ∃ s : ℝ≥0, 0 < s ∧ s < t ∧ b < f s) ∧
    (∀ t : ℝ≥0, sInf S = (t:WithTop ℝ≥0) → b ≤ f t)
  have hBefore (t : ℝ≥0) (ht : 0 < t) (hτ : (t:WithTop ℝ≥0) < sInf S) : f t ≤ b := by
    by_contra! h
    exact hτ.not_ge (sInf_le (show (t:WithTop ℝ≥0) ∈ S from ⟨t,ht,h,rfl⟩))
  have hAfter (t : ℝ≥0) (hτ : sInf S < (t:WithTop ℝ≥0)) :
      ∃ s : ℝ≥0, 0 < s ∧ s < t ∧ b < f s := by
    obtain ⟨u,hu,hut⟩ := sInf_lt_iff.mp hτ
    obtain ⟨s,hs,hb,rfl⟩ := hu
    exact ⟨s,hs,WithTop.coe_lt_coe.mp hut,hb⟩
  refine ⟨hBefore,hAfter,?_⟩
  intro t ht
  by_contra! hb
  have H := (hC t).tendsto.eventually (gt_mem_nhds hb)
  obtain ⟨ε,hε,hE⟩ := Metric.mem_nhdsWithin_iff.mp H
  let h : ℝ≥0 := ⟨ε/2,by positivity⟩
  have hh : 0 < h := by change 0 < ε/2; positivity
  obtain ⟨s,hs,hst,hbs⟩ := hAfter (t+h) (ht.trans_lt
    (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right t hh)))
  have htS : t ≤ s :=
    WithTop.coe_le_coe.mp (ht ▸ sInf_le (show (s:WithTop ℝ≥0) ∈ S from ⟨s,hs,hbs,rfl⟩))
  have hBall : s ∈ Metric.ball t ε := by
    rw [Metric.mem_ball,NNReal.dist_eq]
    have hts : (t:ℝ) ≤ s := by exact_mod_cast htS
    have Hs : (s:ℝ) < t+h := by exact_mod_cast hst
    change (s:ℝ) < t+ε/2 at Hs
    rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    linarith
  exact hbs.not_gt (hE ⟨hBall,htS⟩)
