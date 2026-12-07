-- Prove2me | solution 1 for FlexibleNRM.lp_feasible_bounded
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:45:28.461431+00:00
-- url     : https://prove2.me/submissions/bd7d0451-32cd-43b1-bfc7-9c2ebe4202d8

import Mathlib
import Definitions.hex_09.hex_b7.Def_FlexibleNRM_zLP

open FlexibleNRM

/-- `LPFeasible` and `lpObjective` read `h` only on the periods and `y j p` only on `p ∈ R j`. -/
theorem flexNRM_lp_congr {n m r : ℕ} (N : Network n m r) {h h' : ℕ → Finset (Fin n) → ℝ}
    {y y' : Fin n → Fin r → ℝ} (hh : ∀ t ∈ Finset.Icc 1 N.T, ∀ S, h t S = h' t S)
    (hy : ∀ j, ∀ p ∈ N.R j, y j p = y' j p) (hf : LPFeasible N h y) :
    LPFeasible N h' y' ∧ lpObjective N h = lpObjective N h' := by
  refine ⟨⟨fun j => ?_, fun i => ?_, fun t ht => ?_, fun t ht S => ?_, fun j p hp => ?_⟩, ?_⟩
  · rw [← Finset.sum_congr rfl fun p hp => hy j p hp, ← hf.purchases j]
    exact Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun S _ => by rw [hh t ht S]
  · calc _ = ∑ j, ∑ p ∈ N.R j, (N.a i p : ℝ) * y j p :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p hp => by rw [hy j p hp]
      _ ≤ _ := hf.capacity i
  · rw [← Finset.sum_congr rfl fun S _ => hh t ht S]; exact hf.total t ht
  · rw [← hh t ht S]; exact hf.h_nonneg t ht S
  · rw [← hy j p hp]; exact hf.y_nonneg j p hp
  · unfold lpObjective
    exact Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun S _ =>
      Finset.sum_congr rfl fun j _ => by rw [hh t ht S]

/-- The finite-dimensional space of LP variables: `h` on periods `0, …, T` and `y`. -/
abbrev FlexNRMVars {n m r : ℕ} (N : Network n m r) :=
  (Fin (N.T + 1) → Finset (Fin n) → ℝ) × (Fin n → Fin r → ℝ)

theorem solution {n m r : ℕ} (N : FlexibleNRM.Network n m r) :
    IsGreatest (FlexibleNRM.lpValues N) (FlexibleNRM.zLP N) := by
  let H : FlexNRMVars N → ℕ → Finset (Fin n) → ℝ := fun e t S =>
    if ht : t < N.T + 1 then e.1 ⟨t, ht⟩ S else 0
  have hHc : ∀ t S, Continuous fun e : FlexNRMVars N => H e t S := by
    intro t S
    by_cases ht : t < N.T + 1
    · simp only [H, ht, dite_true]; fun_prop
    · simp only [H, ht, dite_false]; exact continuous_const
  let M : ℝ := max 1 (∑ i, (N.c i : ℝ))
  let K : Set (FlexNRMVars N) := Metric.closedBall 0 M ∩ {e | LPFeasible N (H e) e.2}
  have hclosed : IsClosed {e : FlexNRMVars N | LPFeasible N (H e) e.2} := by
    have hset : {e : FlexNRMVars N | LPFeasible N (H e) e.2} =
        (⋂ j, {e : FlexNRMVars N | ∑ t ∈ Finset.Icc 1 N.T, ∑ S : Finset (Fin n),
          (N.φ t).prob S j * H e t S = ∑ p ∈ N.R j, e.2 j p}) ∩
        (⋂ i, {e : FlexNRMVars N | ∑ j, ∑ p ∈ N.R j, (N.a i p : ℝ) * e.2 j p ≤ (N.c i : ℝ)}) ∩
        (⋂ t ∈ Finset.Icc 1 N.T, {e : FlexNRMVars N | ∑ S : Finset (Fin n), H e t S = 1}) ∩
        (⋂ t ∈ Finset.Icc 1 N.T, ⋂ S, {e : FlexNRMVars N | 0 ≤ H e t S}) ∩
        (⋂ j, ⋂ p ∈ N.R j, {e : FlexNRMVars N | 0 ≤ e.2 j p}) := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro hf
        exact ⟨⟨⟨⟨hf.purchases, hf.capacity⟩, hf.total⟩, hf.h_nonneg⟩, hf.y_nonneg⟩
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        exact ⟨h1, h2, h3, h4, h5⟩
    rw [hset]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
    · refine isClosed_iInter fun j => isClosed_eq ?_ (by fun_prop)
      exact continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun S _ =>
        continuous_const.mul (hHc t S)
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    · refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
      exact continuous_finsetSum _ fun S _ => hHc t S
    · exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun S =>
        isClosed_le continuous_const (hHc t S)
    · exact isClosed_iInter fun j => isClosed_iInter fun p => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
  have hK : IsCompact K := (isCompact_closedBall 0 M).inter_right hclosed
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hMc : ∀ i, (N.c i : ℝ) ≤ M := fun i =>
    (Finset.single_le_sum (fun k _ => Nat.cast_nonneg (N.c k)) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  have hball : ∀ e : FlexNRMVars N, (∀ k S, |e.1 k S| ≤ M) → (∀ j p, |e.2 j p| ≤ M) →
      e ∈ Metric.closedBall 0 M := by
    intro e h1 h2
    have hM0 : (0 : ℝ) ≤ M := zero_le_one.trans hM1
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg hM0).2 fun k => (pi_norm_le_iff_of_nonneg hM0).2 fun S => ?_,
      (pi_norm_le_iff_of_nonneg hM0).2 fun j => (pi_norm_le_iff_of_nonneg hM0).2 fun p => ?_⟩
    · rw [Real.norm_eq_abs]; exact h1 k S
    · rw [Real.norm_eq_abs]; exact h2 j p
  -- the feasible point offering `∅` in every period, with `y = 0`
  let e0 : FlexNRMVars N := (fun _ S => if S = ∅ then 1 else 0, 0)
  have he0 : e0 ∈ K := by
    refine ⟨hball e0 (fun k S => ?_) (fun j p => ?_), ?_⟩
    · simp only [e0]; split_ifs <;> simp [hM1, zero_le_one.trans hM1]
    · simp [e0, zero_le_one.trans hM1]
    refine ⟨fun j => ?_, fun i => ?_, fun t ht => ?_, fun t ht S => ?_, fun j p _ => ?_⟩
    · have : ∀ t ∈ Finset.Icc 1 N.T, ∀ S : Finset (Fin n), (N.φ t).prob S j * H e0 t S = 0 := by
        intro t _ S
        by_cases hS : S = ∅
        · subst hS; rw [(N.φ t).prob_eq_zero_of_not_mem ∅ j (Finset.notMem_empty j), zero_mul]
        · simp [H, e0, hS]
      rw [Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun S _ => this t ht S]
      simp [e0]
    · simp [e0]
    · simp [H, e0, (Finset.mem_Icc.mp ht).2]
    · simp only [H, e0]; split_ifs <;> norm_num
    · simp [e0]
  have hcont : ContinuousOn (fun e : FlexNRMVars N => lpObjective N (H e)) K := by
    refine Continuous.continuousOn ?_
    exact continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun S _ =>
      continuous_finsetSum _ fun j _ => continuous_const.mul (hHc t S)
  obtain ⟨x, hxK, hxmax⟩ := hK.exists_isMaxOn ⟨e0, he0⟩ hcont
  have hgr : IsGreatest (lpValues N) (lpObjective N (H x)) := by
    refine ⟨⟨H x, x.2, hxK.2, rfl⟩, ?_⟩
    rintro v ⟨h, y, hf, rfl⟩
    let e : FlexNRMVars N := (fun k S => if 1 ≤ (k : ℕ) then h k S else 0,
      fun j p => if p ∈ N.R j then y j p else 0)
    have hcg := flexNRM_lp_congr N (h' := H e) (y' := e.2)
      (fun t ht S => by
        have ht' := Finset.mem_Icc.mp ht
        simp [H, e, ht'.1, not_lt.mpr ht'.2])
      (fun j p hp => by simp [e, hp]) hf
    have heK : e ∈ K := by
      refine ⟨hball e (fun k S => ?_) (fun j p => ?_), hcg.1⟩
      · simp only [e]
        split_ifs with hk
        · have hkT : (k : ℕ) ∈ Finset.Icc 1 N.T :=
            Finset.mem_Icc.mpr ⟨hk, Nat.lt_succ_iff.mp k.2⟩
          have h0 := hf.h_nonneg k hkT S
          have hle : h k S ≤ 1 := by
            rw [← hf.total k hkT]
            exact Finset.single_le_sum (fun S' _ => hf.h_nonneg k hkT S') (Finset.mem_univ S)
          rw [abs_of_nonneg h0]; linarith
        · simp; linarith
      · simp only [e]
        split_ifs with hp
        · obtain ⟨i, hi⟩ := N.A_nonempty p
          have h0 := hf.y_nonneg j p hp
          have hle : y j p ≤ (N.c i : ℝ) := by
            refine le_trans ?_ (hf.capacity i)
            have hterm : y j p ≤ ∑ q ∈ N.R j, (N.a i q : ℝ) * y j q := by
              have := Finset.single_le_sum (f := fun q => (N.a i q : ℝ) * y j q)
                (fun q hq => mul_nonneg (Nat.cast_nonneg _) (hf.y_nonneg j q hq)) hp
              simpa [Network.a, hi] using this
            exact hterm.trans (Finset.single_le_sum (f := fun k => ∑ q ∈ N.R k,
              (N.a i q : ℝ) * y k q) (fun k _ => Finset.sum_nonneg fun q hq =>
                mul_nonneg (Nat.cast_nonneg _) (hf.y_nonneg k q hq)) (Finset.mem_univ j))
          rw [abs_of_nonneg h0]; linarith [hMc i]
        · simp; linarith
    rw [hcg.2]
    exact hxmax heK
  unfold zLP
  rw [hgr.csSup_eq]
  exact hgr
