-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4GreedyGridClockLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:11:22.513225+00:00
-- url     : https://prove2.me/submissions/6ee1055d-e678-4b65-a26e-9ae0ff086602

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Delay a monotone requested cumulative payment to a dyadic grid and
pay as much as the raw reserve funds at each node, without exceeding the
request. The strict cumulative payment clock converges at every financed
level when each preceding paid level has an affordable witness. -/
theorem solution (A R : ℝ≥0 → ℝ)
    (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hR : ∀ t, ContinuousWithinAt R (Ici t) t)
    (hFinance : ∀ t y, 0 ≤ y → y < A t → ∃ s ≤ t, y < A s ∧ y < R s) :
    let g (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(2:ℝ≥0)^n
    let B (n : ℕ) : ℕ → ℝ := Nat.rec (max 0 (min (A 0) (R 0)))
      (fun k a => max a (min (A (g n (k+1))) (R (g n (k+1)))))
    (∀ n k, 0 ≤ B n k ∧ B n k ≤ A (g n k) ∧ min (A (g n k)) (R (g n k)) ≤ B n k) ∧
    ∀ y ≥ 0,
      Tendsto (fun n => ⨅ (k : ℕ) (_ : y < B n k), (g n k:ℝ≥0∞))
        atTop (𝓝 (⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞))) := by
  dsimp only
  let g (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(2:ℝ≥0)^n
  let B (n : ℕ) : ℕ → ℝ := Nat.rec (max 0 (min (A 0) (R 0)))
    (fun k a => max a (min (A (g n (k+1))) (R (g n (k+1)))))
  have hg (n : ℕ) : Monotone (g n) := by
    intro k j hj
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj) zero_le
  have hB (n k : ℕ) : 0 ≤ B n k ∧ B n k ≤ A (g n k) ∧ min (A (g n k)) (R (g n k)) ≤ B n k := by
    induction k with
    | zero =>
      have hg0 : g n 0 = 0 := by simp [g]
      rw [hg0]
      exact ⟨le_max_left _ _,max_le hA0 (min_le_left _ _),le_max_right _ _⟩
    | succ k ih =>
      change 0 ≤ max (B n k) (min (A (g n (k+1))) (R (g n (k+1)))) ∧
        max (B n k) (min (A (g n (k+1))) (R (g n (k+1)))) ≤ A (g n (k+1)) ∧ _
      exact ⟨ih.1.trans (le_max_left _ _),
        max_le (ih.2.1.trans (hA (hg n k.le_succ))) (min_le_left _ _),le_max_right _ _⟩
  refine ⟨hB,?_⟩
  intro y hy
  let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞)
  let Tn (n : ℕ) : ℝ≥0∞ := ⨅ (k : ℕ) (_ : y < B n k), (g n k:ℝ≥0∞)
  have hlo (n : ℕ) : T ≤ Tn n := by
    apply le_iInf; intro k; apply le_iInf; intro hk
    exact iInf_le_of_le (g n k) (iInf_le_of_le (hk.trans_le (hB n k).2.1) le_rfl)
  have hup (t : ℝ≥0) (ht : T < (t:ℝ≥0∞)) : ∀ᶠ n in atTop, Tn n < (t:ℝ≥0∞) := by
    obtain ⟨u,hu⟩ := iInf_lt_iff.mp ht
    obtain ⟨hAy,hu'⟩ := iInf_lt_iff.mp hu
    obtain ⟨s,hs,hsA,hsR⟩ := hFinance u y hy hAy
    let k (n : ℕ) := Nat.ceil ((s:ℝ)*(2:ℝ)^n)
    have hgs : Tendsto (fun n => g n (k n)) atTop (𝓝 s) :=
      dyadic_ceiling_nnreal_tendsto s
    have hgge (n : ℕ) : s ≤ g n (k n) := dyadic_ceiling_time_ge_nnreal s n
    have hgs' : Tendsto (fun n => g n (k n)) atTop (𝓝[Ici s] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hgs (Eventually.of_forall hgge)
    have hRt := (hR s).tendsto.comp hgs'
    have hst : s < t := hs.trans_lt (ENNReal.coe_lt_coe.mp hu')
    filter_upwards [hgs.eventually (Iio_mem_nhds hst),hRt.eventually (Ioi_mem_nhds hsR)] with n hn hnR
    have hnA : y < A (g n (k n)) := hsA.trans_le (hA (hgge n))
    have hnB : y < B n (k n) := (lt_min hnA hnR).trans_le (hB n (k n)).2.2
    exact (iInf_le_of_le (k n) (iInf_le_of_le hnB le_rfl)).trans_lt (ENNReal.coe_lt_coe.mpr hn)
  change Tendsto Tn atTop (𝓝 T)
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hlo n),?_⟩
  intro b hb
  by_cases h : b = ⊤
  · have hT : T ≠ ⊤ := (hb.trans_le le_top).ne
    let t := T.toNNReal+1
    have ht : T < (t:ℝ≥0∞) := by
      conv_lhs => rw [←ENNReal.coe_toNNReal hT]
      exact ENNReal.coe_lt_coe.mpr (by simp [t])
    exact (hup t ht).mono (fun n hn => hn.trans_le (h.symm ▸ le_top))
  · have hb' : (b.toNNReal:ℝ≥0∞) = b := ENNReal.coe_toNNReal h
    simpa only [hb'] using hup b.toNNReal (by rwa [hb'])
