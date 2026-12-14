-- Prove2me | solution 1 for CurbEmissions.ExactStandard.nash_bargaining_reduction
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:18.682156+00:00
-- url     : https://prove2.me/submissions/2c755e68-113a-4004-90fb-54d911180091

import Mathlib
import Definitions.hex_9f.hex_32.Def_CurbEmissions_ExactStandard_Model

open CurbEmissions.ExactStandard

theorem solution (P : Params) (hP : Standing P) (D1 D2 : ℝ)
    (hgain : ∃ s, 0 ≤ s ∧ D1 + D2 < Th P s) :
    NBS P D1 D2 =
      {q | 0 ≤ q.1 ∧ (∀ s, 0 ≤ s → Th P s ≤ Th P q.1) ∧
           Pi1 P q.1 q.2 - D1 = Pi2 P q.1 q.2 - D2} ∧
    ∀ q ∈ NBS P D1 D2, D1 + D2 < Th P q.1 := by
  have sum_payoffs (s t : ℝ) : Pi1 P s t + Pi2 P s t = Th P s := by
    unfold Pi1 Pi2 Th
    ring
  have feasible {s t : ℝ} (hs : 0 ≤ s) (htotal : D1 + D2 ≤ Th P s)
      (heq : Pi1 P s t - D1 = Pi2 P s t - D2) :
      (s, t) ∈ BargFeasible P D1 D2 := by
    rw [← sum_payoffs s t] at htotal
    refine ⟨hs, ?_, ?_, heq⟩ <;> dsimp only <;> linarith only [htotal, heq]
  have compare {p q : ℝ × ℝ} (hp : p ∈ BargFeasible P D1 D2)
      (hq : q ∈ BargFeasible P D1 D2) :
      nashProduct P D1 D2 p ≤ nashProduct P D1 D2 q ↔ Th P p.1 ≤ Th P q.1 := by
    obtain ⟨_, hp1, _, ep⟩ := hp
    obtain ⟨_, hq1, _, eq⟩ := hq
    unfold nashProduct
    rw [← ep, ← eq, ← mul_self_le_mul_self_iff (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1),
        ← sum_payoffs p.1 p.2, ← sum_payoffs q.1 q.2]
    constructor <;> intro h <;> linarith only [ep, eq, h]
  have maximizes {q : ℝ × ℝ} (hq : q ∈ NBS P D1 D2) :
      ∀ s, 0 ≤ s → Th P s ≤ Th P q.1 := by
    intro s hs
    have hbase : D1 + D2 ≤ Th P q.1 := by
      rw [← sum_payoffs q.1 q.2]
      exact add_le_add hq.1.2.1 hq.1.2.2.1
    by_contra! hbetter
    let t := ((pi1 P s .U - D1) - (pi2 P s .U - D2)) / 2
    have hst : (s, t) ∈ BargFeasible P D1 D2 := by
      apply feasible hs (hbase.trans hbetter.le)
      unfold Pi1 Pi2
      dsimp [t]
      ring
    exact hbetter.not_ge ((compare hst hq.1).mp (hq.2 (s, t) hst))
  obtain ⟨s₀, hs₀, hg⟩ := hgain
  constructor
  · ext q
    constructor
    · intro hq
      exact ⟨hq.1.1, maximizes hq, hq.1.2.2.2⟩
    · rintro ⟨hs, hm, heq⟩
      have hq : q ∈ BargFeasible P D1 D2 := feasible hs (hg.le.trans (hm s₀ hs₀)) heq
      exact ⟨hq, fun p hp => (compare hp hq).mpr (hm p.1 hp.1)⟩
  · intro q hq
    exact hg.trans_le (maximizes hq s₀ hs₀)
