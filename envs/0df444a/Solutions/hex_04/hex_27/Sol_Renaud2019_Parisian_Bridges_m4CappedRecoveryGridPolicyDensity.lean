-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4CappedRecoveryGridPolicyDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:05:50.632059+00:00
-- url     : https://prove2.me/submissions/8fac8b6a-527e-4fbc-a6b2-3ed99d68d138

import Theorems.hex_f4.hex_c2.Thm_Renaud2019_Parisian_Bridges_m4ActualGreedyOnStoppedGrid
import Theorems.hex_de.hex_a4.Thm_Renaud2019_Parisian_Bridges_m4NegativeRecoveryStopping
import Theorems.hex_8a.hex_f8.Thm_Renaud2019_Parisian_Bridges_m4CappedRecoveryGridStopping
import Theorems.hex_02.hex_75.Thm_Renaud2019_Parisian_Bridges_m4NoDividendBeforeRecovery
import Theorems.hex_f5.hex_a1.Thm_Renaud2019_Parisian_Bridges_m4RecoveredGridClockLimit
import Theorems.hex_3c.hex_99.Thm_Renaud2019_Parisian_Bridges_m4AffordableRecordWitness
import Theorems.hex_d4.hex_7f.Thm_Renaud2019_Parisian_Bridges_m4DyadicPhysicalGridHorizon
import Theorems.hex_fd.hex_9d.Thm_Renaud2019_Parisian_Bridges_m4DelayedPolicyValueFatou
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An arbitrary negative-start policy is approximated by funded
dividends at finite dyadic grids delayed by capped recovery. Payments
are switched off on unrecovered paths, and no policy determinism
or disintegration assumption is introduced. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x p q : ℝ) (hx : x ≤ 0) (hp : 0 ≤ p)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) :
    let T := firstUp L x 0
    let N (n : ℕ) := (n+1)*(2:ℕ)^n
    let s (n : ℕ) (ω : Ω) := (min (T ω) (n:ℝ≥0∞)).toNNReal
    let g (n k : ℕ) (ω : Ω) := s n ω+(k:ℝ≥0)/(2:ℝ≥0)^n
    let E (n : ℕ) : Set Ω := {ω | T ω ≤ (n:ℝ≥0∞)}
    ∃ (hG : ∀ n k, IsStoppingTime 𝓕 (fun ω => (g n k ω : WithTop ℝ≥0)))
      (Dg : ℕ → ℝ≥0 → Ω → ℝ),
      (∀ n, IsParisianPolicy L x (Dg n) ∧ MeasurableSet[(hG n 0).measurableSpace] (E n) ∧
        (∀ k, MeasurableSet[(hG n k).measurableSpace] (E n)) ∧
        ∃ d : Fin (N n) → Ω → ℝ,
          (∀ i : Fin (N n), Measurable[(hG n i).measurableSpace] (d i)) ∧
          (∀ (i : Fin (N n)) ω, 0 ≤ d i ω) ∧
          (∀ (i : Fin (N n)) ω, ω ∉ E n → d i ω = 0) ∧
          (∀ t ω, Dg n t ω = ∑ i : Fin (N n), if g n i ω < t then d i ω else 0)) ∧
      occupationPolicyValue L p q x D ≤ liminf (fun n => occupationPolicyValue L p q x (Dg n)) atTop := by
  dsimp only
  let T := firstUp L x 0
  let N (n : ℕ) := (n+1)*(2:ℕ)^n
  let s (n : ℕ) (ω : Ω) := (min (T ω) (n:ℝ≥0∞)).toNNReal
  let g (n k : ℕ) (ω : Ω) := s n ω+(k:ℝ≥0)/(2:ℝ≥0)^n
  let E (n : ℕ) : Set Ω := {ω | T ω ≤ (n:ℝ≥0∞)}
  let A := rightLimit D
  let R (t : ℝ≥0) (ω : Ω) := x+L.X t ω
  let B (n : ℕ) (ω : Ω) : ℕ → ℝ := Nat.rec (max 0 (min (A (g n 0 ω) ω) (R (g n 0 ω) ω)))
    (fun k a => max a (min (A (g n (k+1) ω) ω) (R (g n (k+1) ω) ω)))
  let d (n k : ℕ) (ω : Ω) := B n ω k-(if k = 0 then 0 else B n ω (k-1))
  let Dg (n : ℕ) (t : ℝ≥0) (ω : Ω) := ∑ i : Fin (N n), if g n i ω < t then (E n).indicator (d n i) ω else 0
  have hT := (Bridges.m4NegativeRecoveryStopping L hL x hx).1
  have hC (n k : ℕ) : ∃ hG : IsStoppingTime 𝓕 (fun ω => (g n k ω : WithTop ℝ≥0)),
      MeasurableSet[hG.measurableSpace] (E n) :=
    Bridges.m4CappedRecoveryGridStopping T hT n ((k:ℝ≥0)/(2:ℝ≥0)^n)
  have hg (n : ℕ) (ω : Ω) : StrictMono (fun k => g n k ω) := by
    intro k j hj
    exact add_lt_add_right (div_lt_div_of_pos_right (by exact_mod_cast hj) (by positivity)) _
  let hG (n k : ℕ) := (hC n k).choose
  have H (n : ℕ) := Bridges.m4ActualGreedyOnStoppedGrid L hL x D hD (g n)
    (hG n) (hg n) (N n) (E n) (fun k => (hC n k).choose_spec)
  have hBefore (ω : Ω) (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ T ω) : A t ω = 0 :=
    (Bridges.m4NoDividendBeforeRecovery L x hx D hD ω t ht).2.1
  have hMon (ω : Ω) : Monotone (fun t => A t ω) := by
    intro u v huv
    exact le_csInf (Set.range_nonempty _) (fun z ⟨r,hr⟩ =>
      hr ▸ csInf_le ⟨D u ω,fun y ⟨a,ha⟩ => ha ▸ hD.1.2.1 ω a.2.le⟩
        ⟨⟨r,huv.trans_lt r.2⟩,rfl⟩)
  have hR (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun u => R u ω) (Ici t) t :=
    continuousWithinAt_const.add (L.rightCont ω t)
  have hF (ω : Ω) (t : ℝ≥0) (y : ℝ) (hy : 0 ≤ y) (ht : y < A t ω) :
      ∃ u ≤ t, y < A u ω ∧ y < R u ω := by
    obtain ⟨u,hu,h1,h2⟩ := Bridges.m4AffordableRecordWitness L x D hD ω y hy t ht
    exact ⟨u,hu,h2,h1⟩
  have hLIM (ω : Ω) (y : ℝ) (hy : 0 < y) : Tendsto
      (fun n => ⨅ (t : ℝ≥0) (_ : y < rightLimit (Dg n) t ω), (t:ℝ≥0∞)) atTop
      (𝓝 (⨅ (t : ℝ≥0) (_ : y < A t ω), (t:ℝ≥0∞))) := by
    by_cases h : T ω < ⊤
    · have hZero (t : ℝ≥0) (ht : t < (T ω).toNNReal) : A t ω = 0 := by
        apply hBefore ω t
        rw [←ENNReal.coe_toNNReal h.ne]
        exact ENNReal.coe_le_coe.mpr ht.le
      have h0 : 0 ≤ A 0 ω := le_csInf (Set.range_nonempty _) (fun z ⟨u,hu⟩ => hu ▸ by
        rw [←hD.1.1 ω]; exact hD.1.2.1 ω zero_le)
      have hK := Bridges.m4RecoveredGridClockLimit (fun t => A t ω) (fun t => R t ω)
        (T ω).toNNReal (hMon ω) h0 (hR ω) hZero (hF ω) N Bridges.m4DyadicPhysicalGridHorizon y hy.le
      obtain ⟨j,hj⟩ := exists_nat_ge (T ω).toNNReal
      apply hK.congr'
      filter_upwards [eventually_ge_atTop j] with n hn
      have htn : T ω ≤ (n:ℝ≥0∞) := by
        rw [←ENNReal.coe_toNNReal h.ne]
        exact ENNReal.coe_le_coe.mpr (hj.trans (by exact_mod_cast hn))
      have hc := (H n).2.2.1 ω y hy.le
      have hE' : ω ∈ E n := htn
      simp only [if_pos hE'] at hc
      rw [show (⨅ (t : ℝ≥0) (_ : y < rightLimit (Dg n) t ω), (t:ℝ≥0∞)) =
          (⨅ (k : ℕ) (_ : k < N n ∧ y < B n ω k), (g n k ω:ℝ≥0∞)) from hc]
      simp only [g,s,B,min_eq_left htn,Nat.cast_zero,zero_div,add_zero]
    · have htop : T ω = ⊤ := le_antisymm le_top (le_of_not_gt h)
      have hc (n : ℕ) : (⨅ (t : ℝ≥0) (_ : y < rightLimit (Dg n) t ω), (t:ℝ≥0∞)) = ⊤ := by
        have hE' : ω ∉ E n := fun H => h ((show T ω ≤ (n:ℝ≥0∞) from H).trans_lt (ENNReal.natCast_lt_top n))
        simpa only [if_neg hE'] using (H n).2.2.1 ω y hy.le
      have hA0 (t : ℝ≥0) : A t ω = 0 := hBefore ω t (by rw [htop]; exact le_top)
      simpa only [hc,hA0,not_lt_of_ge hy.le,iInf_of_empty,iInf_const] using
        (tendsto_const_nhds (x := (⊤:ℝ≥0∞)) : Tendsto (fun _ : ℕ => ⊤) atTop (𝓝 ⊤))
  exact ⟨hG,Dg,fun n => ⟨(H n).1,(hC n 0).choose_spec,(fun k => (hC n k).choose_spec),
    (fun i => (E n).indicator (d n i)),(H n).2.2.2.1,(H n).2.2.2.2,
    (fun _ _ he => Set.indicator_of_notMem he _),fun _ _ => rfl⟩,
    Bridges.m4DelayedPolicyValueFatou L x p q hp D Dg hD (fun n => (H n).1)
      (fun n => (H n).2.1) hLIM⟩
