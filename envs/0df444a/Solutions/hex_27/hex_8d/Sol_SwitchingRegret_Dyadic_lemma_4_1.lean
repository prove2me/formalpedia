-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:10:42.138937+00:00
-- url     : https://prove2.me/submissions/ebfb4559-6aa5-400d-a70b-39327ff1cf61

import Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants
import Theorems.hex_95.hex_1c.Thm_SwitchingRegret_Dyadic_sample_spec
import Theorems.hex_93.hex_b6.Thm_SwitchingRegret_Dyadic_pi_update_preserving
import Theorems.hex_11.hex_f2.Thm_SwitchingRegret_Dyadic_trajectory_measurable
import Theorems.hex_1d.hex_aa.Thm_SwitchingRegret_Dyadic_cont_measurable

open MeasureTheory

namespace SwitchingRegret.Dyadic.L41
open SwitchingRegret.Dyadic

lemma exp_neg_le_quad {z : ℝ} (hz : 0 ≤ z) : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have h1 : 1 + z + z ^ 2 / 2 + z ^ 3 / 6 ≤ Real.exp z := by
    have := Real.sum_le_exp_of_nonneg hz 4
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hpos : 0 < 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by positivity
  rw [Real.exp_neg]
  calc (Real.exp z)⁻¹ ≤ (1 + z + z ^ 2 / 2 + z ^ 3 / 6)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - z + z ^ 2 / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith [pow_nonneg hz 3, pow_nonneg hz 4, pow_nonneg hz 5]

lemma expUpdate_le_one {K : ℕ} (q y : Vec K) (r : ℝ) (hq : ∀ i, 0 < q i) (i : Fin K) :
    expUpdate q y r i ≤ 1 := by
  unfold expUpdate
  have hZ : 0 < ∑ k, q k * Real.exp (-r * y k) :=
    Finset.sum_pos (fun k _ => mul_pos (hq k) (Real.exp_pos _)) ⟨i, Finset.mem_univ _⟩
  rw [div_le_one hZ]
  exact Finset.single_le_sum (f := fun k => q k * Real.exp (-r * y k))
    (fun k _ => (mul_pos (hq k) (Real.exp_pos _)).le) (Finset.mem_univ i)

lemma expUpdate_pos {K : ℕ} (q y : Vec K) (r : ℝ) (hq : ∀ i, 0 < q i) (i : Fin K) :
    0 < expUpdate q y r i := by
  unfold expUpdate
  have hZ : 0 < ∑ k, q k * Real.exp (-r * y k) :=
    Finset.sum_pos (fun k _ => mul_pos (hq k) (Real.exp_pos _)) ⟨i, Finset.mem_univ _⟩
  exact div_pos (mul_pos (hq i) (Real.exp_pos _)) hZ

lemma mainUpdate_pos {K T : ℕ} (hK : 1 ≤ K) (hT : 2 ≤ T) (q y : Vec K) (r : ℝ)
    (hq : ∀ i, 0 < q i) (i : Fin K) : 0 < mainUpdate T q y r i := by
  unfold mainUpdate
  have h1 : (0:ℝ) ≤ 1 - 1 / (T : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ T)
  have h2 : (0:ℝ) < 1 / ((K : ℝ) * T) := by
    have : (0:ℝ) < K := by exact_mod_cast hK
    have : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    positivity
  nlinarith [expUpdate_pos q y r hq i]

lemma mainUpdate_le_one {K T : ℕ} (hK : 1 ≤ K) (hT : 2 ≤ T) (q y : Vec K) (r : ℝ)
    (hq : ∀ i, 0 < q i) (i : Fin K) : mainUpdate T q y r i ≤ 1 := by
  unfold mainUpdate
  have hTpos : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (0:ℝ) ≤ 1 - 1 / (T : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ T)
  have h2 : 1 / ((K : ℝ) * T) ≤ 1 / (T : ℝ) := by
    apply one_div_le_one_div_of_le hTpos; nlinarith
  nlinarith [expUpdate_le_one q y r hq i]

/-- Inequality (29) of the paper for one main round. -/
lemma step_ineq {K T : ℕ} (hK : 1 ≤ K) (hT : 2 ≤ T) (q y : Vec K) (r : ℝ) (hr : 0 < r)
    (hq : ∀ i, 0 < q i) (hqs : ∑ i, q i = 1) (hy : ∀ i, 0 ≤ y i) (i : Fin K) :
    r * (dot q y - y i) ≤ Real.log (mainUpdate T q y r i / q i) + Real.log (T / (T - 1)) +
      r ^ 2 / 2 * ∑ k, q k * y k ^ 2 := by
  set Z := ∑ k, q k * Real.exp (-r * y k) with hZdef
  have hZ : 0 < Z :=
    Finset.sum_pos (fun k _ => mul_pos (hq k) (Real.exp_pos _)) ⟨i, Finset.mem_univ _⟩
  have hlogZ : Real.log Z ≤ -r * dot q y + r ^ 2 / 2 * ∑ k, q k * y k ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos hZ
    have h2 : Z ≤ ∑ k, q k * (1 - r * y k + (r * y k) ^ 2 / 2) := by
      apply Finset.sum_le_sum; intro k _
      have := exp_neg_le_quad (mul_nonneg hr.le (hy k))
      rw [neg_mul]; exact mul_le_mul_of_nonneg_left this (hq k).le
    have h3 : ∑ k, q k * (1 - r * y k + (r * y k) ^ 2 / 2) =
        1 - r * dot q y + r ^ 2 / 2 * ∑ k, q k * y k ^ 2 := by
      unfold dot
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one, hqs,
        Finset.mul_sum]
      congr 1
      · congr 1; apply Finset.sum_congr rfl; intro k _; ring
      · apply Finset.sum_congr rfl; intro k _; ring
    linarith
  have hqt : expUpdate q y r i = q i * Real.exp (-r * y i) / Z := rfl
  have hqtpos := expUpdate_pos q y r hq i
  have hlogqt : Real.log (expUpdate q y r i / q i) = -r * y i - Real.log Z := by
    have : q i * Real.exp (-r * y i) / Z / q i = Real.exp (-r * y i) / Z := by
      have := (hq i).ne'; field_simp
    rw [hqt, this, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hTr : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hT1 : (0:ℝ) < T - 1 := by linarith
  have hmu := mainUpdate_pos hK hT q y r hq i
  have hge : expUpdate q y r i ≤ mainUpdate T q y r i * (T / (T - 1)) := by
    unfold mainUpdate
    have hK0 : (0:ℝ) < K := by exact_mod_cast hK
    have : (0:ℝ) ≤ 1 / ((K:ℝ) * T) := by positivity
    rw [mul_div_assoc', le_div_iff₀ hT1]
    have e : (1 - 1 / (T:ℝ)) * T = T - 1 := by field_simp
    nlinarith
  have hlog2 : Real.log (expUpdate q y r i / q i) ≤
      Real.log (mainUpdate T q y r i / q i) + Real.log (T / (T - 1)) := by
    rw [← Real.log_mul (div_pos hmu (hq i)).ne' (div_pos (by linarith) hT1).ne']
    apply Real.log_le_log (div_pos hqtpos (hq i))
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (hq i)]
    linarith
  linarith

end SwitchingRegret.Dyadic.L41
namespace SwitchingRegret.Dyadic.L41
open SwitchingRegret.Dyadic

variable {K T : ℕ} [NeZero K]

lemma sa_succ (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (n : ℕ) :
    stateAfter ell (fun _ => xi) false tau j (n + 1) =
      if n + 1 < tau then stateAfter ell (fun _ => xi) false tau j n else
        update false (n + 1) (cont ell j tau xi (n + 1)) (ell (n + 1) (cont ell j tau xi (n + 1)).arm) := by
  rfl

lemma sa_lt (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (n : ℕ) (h : n < tau) :
    stateAfter ell (fun _ => xi) false tau j n = initial K T j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sa_succ, if_pos h, ih (by omega)]

lemma sa_ge (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (t : ℕ) (h1 : 1 ≤ t) (h : tau ≤ t) :
    stateAfter ell (fun _ => xi) false tau j t =
        update false t (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [sa_succ, if_neg (by omega)]

lemma cont_state_q (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (t : ℕ) :
    (cont ell j tau xi (t + 1)).state.q = (stateAfter ell (fun _ => xi) false tau j t).q := rfl

lemma update_false_q (t : ℕ) (c : Choice K T) (obs : ℝ) :
    (update false t c obs).q = if c.main then mainUpdate T c.state.q (mainEstimate c obs)
      (eta K T c.state.epoch) else c.state.q := by
  unfold update
  simp

lemma q_next (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (t : ℕ) (h1 : 1 ≤ t) (h : tau ≤ t) :
    (cont ell j tau xi (t + 1)).state.q =
      if (cont ell j tau xi t).main then mainUpdate T (cont ell j tau xi t).state.q
        (mainEstimate (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm))
        (eta K T (cont ell j tau xi t).state.epoch) else (cont ell j tau xi t).state.q := by
  rw [cont_state_q, sa_ge ell j tau xi t h1 h, update_false_q]

lemma q_tau (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (h1 : 1 ≤ tau) :
    (cont ell j tau xi tau).state.q = fun _ => 1 / (K : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, tau = n + 1 := ⟨tau - 1, by omega⟩
  rw [cont_state_q, sa_lt ell j (n+1) xi n (by omega)]
  rfl

end SwitchingRegret.Dyadic.L41

namespace SwitchingRegret.Dyadic.L41
open SwitchingRegret.Dyadic

variable {K T : ℕ} [NeZero K]

/-- Main-round loss estimate, zero on challenge rounds. -/
noncomputable def lh (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (t : ℕ) : Vec K :=
  fun i => if (cont ell j tau xi t).main then
    mainEstimate (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) i else 0

lemma log_T_gt_one (hT : 3 ≤ T) : 1 < Real.log T := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have : (3:ℝ) ≤ T := by exact_mod_cast hT
  linarith

lemma L_ge (hT : 3 ≤ T) : 8 * Real.log T ≤ (L T : ℝ) := Nat.le_ceil _

lemma eta_pos (hK : 1 ≤ K) (hT : 3 ≤ T) (j : ℕ) : 0 < eta K T j := by
  unfold eta
  have hL : (0:ℝ) < L T := by
    have := L_ge hT; have := log_T_gt_one hT; linarith
  have : (0:ℝ) < Real.sqrt ((K * T : ℕ) : ℝ) := Real.sqrt_pos.mpr (by
    have : 0 < K * T := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this)
  positivity

section inv
variable (hK : 2 ≤ K) (hT : K < T) (ell : LossTable K) (hell : validLoss T ell)
  (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) (xi : EpochSeed T)
include hK hT hell hj htau

lemma inv_q (t : ℕ) (ht : t ∈ Finset.Icc tau T) :
    (cont ell j tau xi t).state.epoch = j ∧ simplex (cont ell j tau xi t).state.q ∧
      (∀ i, 1 / ((K : ℝ) * T) ≤ (cont ell j tau xi t).state.q i) := by
  have H := cont_invariants hK hT ell hell j tau hj htau xi t ht
  dsimp only at H
  exact ⟨H.1, H.2.2.1, H.2.2.2.1⟩

lemma q_pos (t : ℕ) (ht : t ∈ Finset.Icc tau T) (i : Fin K) : 0 < (cont ell j tau xi t).state.q i := by
  have := (inv_q hK hT ell hell j tau hj htau xi t ht).2.2 i
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hT0 : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have : (0:ℝ) < 1 / ((K:ℝ) * T) := by positivity
  linarith

lemma lh_nonneg (t : ℕ) (ht : t ∈ Finset.Icc tau T) (i : Fin K) : 0 ≤ lh ell j tau xi t i := by
  unfold lh mainEstimate
  have ht1 : t ∈ Finset.Icc 1 T := by
    simp only [Finset.mem_Icc] at ht htau ⊢; omega
  split_ifs
  · have := (hell t ht1 (cont ell j tau xi t).arm).1
    have := q_pos hK hT ell hell j tau hj htau xi t ht (cont ell j tau xi t).arm
    positivity
  · exact le_refl _
  · exact le_refl _

/-- The next main distribution. -/
lemma qn_eq (t : ℕ) (ht : t ∈ Finset.Icc tau T) :
    (cont ell j tau xi (t + 1)).state.q =
      if (cont ell j tau xi t).main then
        mainUpdate T (cont ell j tau xi t).state.q (lh ell j tau xi t) (eta K T j)
      else (cont ell j tau xi t).state.q := by
  have ht' := ht
  have htau' := htau
  simp only [Finset.mem_Icc] at ht' htau'
  rw [q_next ell j tau xi t (by omega) ht'.1, (inv_q hK hT ell hell j tau hj htau xi t ht).1]
  split_ifs with hm
  · congr 1; funext i; simp [lh, hm]
  · rfl

lemma qn_bounds (t : ℕ) (ht : t ∈ Finset.Icc tau T) (i : Fin K) :
    0 < (cont ell j tau xi (t + 1)).state.q i ∧ (cont ell j tau xi (t + 1)).state.q i ≤ 1 := by
  rw [qn_eq hK hT ell hell j tau hj htau xi t ht]
  have hqp := q_pos hK hT ell hell j tau hj htau xi t ht
  split_ifs
  · exact ⟨mainUpdate_pos (by omega) (by omega) _ _ _ hqp i,
      mainUpdate_le_one (by omega) (by omega) _ _ _ hqp i⟩
  · refine ⟨hqp i, ?_⟩
    have hs := (inv_q hK hT ell hell j tau hj htau xi t ht).2.1
    rw [← hs.2]
    exact Finset.single_le_sum (fun k _ => hs.1 k) (Finset.mem_univ i)

/-- Per-round potential inequality (29), uniform in the routing bit. -/
lemma round_ineq (t : ℕ) (ht : t ∈ Finset.Icc tau T) (a : Fin K) :
    eta K T j * (dot (cont ell j tau xi t).state.q (lh ell j tau xi t) - lh ell j tau xi t a) ≤
      Real.log ((cont ell j tau xi (t + 1)).state.q a / (cont ell j tau xi t).state.q a) +
      (if (cont ell j tau xi t).main then Real.log (T / (T - 1)) else 0) +
      eta K T j ^ 2 / 2 * ∑ k, (cont ell j tau xi t).state.q k * lh ell j tau xi t k ^ 2 := by
  have hqp := q_pos hK hT ell hell j tau hj htau xi t ht
  have hs := (inv_q hK hT ell hell j tau hj htau xi t ht).2.1
  rw [qn_eq hK hT ell hell j tau hj htau xi t ht]
  by_cases hm : (cont ell j tau xi t).main = true
  · rw [if_pos hm, if_pos hm]
    have heta : 0 < eta K T j := eta_pos (by omega) (by omega) j
    exact step_ineq (by omega) (by omega) _ _ _ heta hqp hs.2
      (lh_nonneg hK hT ell hell j tau hj htau xi t ht) a
  · rw [if_neg hm, if_neg hm]
    have h0 : lh ell j tau xi t = fun _ => 0 := by funext i; simp [lh, hm]
    rw [h0, div_self (hqp a).ne']
    simp [dot]

end inv

end SwitchingRegret.Dyadic.L41

namespace SwitchingRegret.Dyadic.L41
open SwitchingRegret.Dyadic

variable {K T : ℕ} [NeZero K]

section path
variable (hK : 2 ≤ K) (hT : K < T) (ell : LossTable K) (hell : validLoss T ell)
  (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) (xi : EpochSeed T)
  (u : ℕ → Fin K)
include hK hT hell hj htau

lemma telescope (n : ℕ) (hn : n ∈ Finset.Icc tau T) :
    ∑ t ∈ Finset.Icc tau n, Real.log ((cont ell j tau xi (t + 1)).state.q (u t) /
        (cont ell j tau xi t).state.q (u t)) ≤
      Real.log K + 2 * Real.log T * ∑ t ∈ Finset.Icc (tau + 1) n, (if u t ≠ u (t - 1) then (1:ℝ) else 0) +
        Real.log ((cont ell j tau xi (n + 1)).state.q (u n)) := by
  have htau' := htau
  simp only [Finset.mem_Icc] at htau' hn
  obtain ⟨hn1, hn2⟩ := hn
  induction n, hn1 using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      q_tau ell j tau xi htau'.1]
    have hq := (qn_bounds hK hT ell hell j tau hj htau xi tau (by simp [Finset.mem_Icc]; omega) (u tau)).1
    have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    rw [div_eq_mul_inv, one_div, inv_inv, Real.log_mul hq.ne' hK0.ne']
    linarith
  | succ n hn ih =>
    have ih := ih (by omega)
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hmem : n + 1 ∈ Finset.Icc tau T := by simp [Finset.mem_Icc]; omega
    have hmemn : n ∈ Finset.Icc tau T := by simp [Finset.mem_Icc]; omega
    have hb1 := qn_bounds hK hT ell hell j tau hj htau xi (n + 1) hmem (u (n + 1))
    have hb0 := qn_bounds hK hT ell hell j tau hj htau xi n hmemn
    have hlow := (inv_q hK hT ell hell j tau hj htau xi (n + 1) hmem).2.2 (u (n + 1))
    have hqpos := q_pos hK hT ell hell j tau hj htau xi (n + 1) hmem (u (n + 1))
    rw [Real.log_div hb1.1.ne' hqpos.ne']
    simp only [Nat.add_sub_cancel]
    have hkey : Real.log ((cont ell j tau xi (n + 1)).state.q (u n)) -
        Real.log ((cont ell j tau xi (n + 1)).state.q (u (n + 1))) ≤
        2 * Real.log T * (if u (n + 1) ≠ u n then (1:ℝ) else 0) := by
      by_cases he : u (n + 1) = u n
      · rw [he]; simp
      · rw [if_pos he, mul_one]
        have h1 : Real.log ((cont ell j tau xi (n + 1)).state.q (u n)) ≤ 0 :=
          Real.log_nonpos (hb0 (u n)).1.le (hb0 (u n)).2
        have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
        have hT0 : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
        have h2 : Real.log (1 / ((K:ℝ) * T)) ≤ Real.log ((cont ell j tau xi (n + 1)).state.q (u (n + 1))) :=
          Real.log_le_log (by positivity) hlow
        have h3 : Real.log ((K:ℝ) * T) ≤ 2 * Real.log T := by
          rw [Real.log_mul hK0.ne' hT0.ne']
          have : Real.log K ≤ Real.log T := Real.log_le_log hK0 (by exact_mod_cast hT.le)
          linarith
        rw [one_div, Real.log_inv] at h2
        linarith
    linarith

lemma pathwise (S : ℕ) (hu : switches T u ≤ S) (n : ℕ) (hn : n ∈ Finset.Icc tau T) :
    ∑ t ∈ Finset.Icc tau n, (dot (cont ell j tau xi t).state.q (lh ell j tau xi t) -
        lh ell j tau xi t (u t)) ≤
      3 * ((S + 1 : ℕ) : ℝ) * Real.log T / eta K T j +
        eta K T j / 2 * ∑ t ∈ Finset.Icc tau n, ∑ k, (cont ell j tau xi t).state.q k *
          lh ell j tau xi t k ^ 2 := by
  have htau' := htau
  have hn' := hn
  simp only [Finset.mem_Icc] at htau' hn'
  have hsub : ∀ t ∈ Finset.Icc tau n, t ∈ Finset.Icc tau T := by
    intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
  set η := eta K T j with hη
  have heta : 0 < η := eta_pos (by omega) (by omega) j
  set Q := ∑ t ∈ Finset.Icc tau n, ∑ k, (cont ell j tau xi t).state.q k * lh ell j tau xi t k ^ 2
  set c := Real.log ((T:ℝ) / (T - 1))
  have hT3 : (3:ℝ) ≤ T := by exact_mod_cast (by omega : 3 ≤ T)
  -- sum of per-round inequalities
  have hsum : η * ∑ t ∈ Finset.Icc tau n, (dot (cont ell j tau xi t).state.q (lh ell j tau xi t) -
        lh ell j tau xi t (u t)) ≤
      ∑ t ∈ Finset.Icc tau n, Real.log ((cont ell j tau xi (t + 1)).state.q (u t) /
        (cont ell j tau xi t).state.q (u t)) +
      ∑ t ∈ Finset.Icc tau n, (if (cont ell j tau xi t).main then c else 0) + η ^ 2 / 2 * Q := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    exact round_ineq hK hT ell hell j tau hj htau xi t (hsub t ht) (u t)
  -- telescoping part
  have htel := telescope hK hT ell hell j tau hj htau xi u n hn
  have hcount : ∑ t ∈ Finset.Icc (tau + 1) n, (if u t ≠ u (t - 1) then (1:ℝ) else 0) ≤ S := by
    rw [Finset.sum_boole]
    have : ((Finset.Icc (tau + 1) n).filter fun t => u t ≠ u (t - 1)).card ≤ switches T u := by
      unfold switches
      apply Finset.card_le_card
      intro t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    exact_mod_cast this.trans hu
  have hlast : Real.log ((cont ell j tau xi (n + 1)).state.q (u n)) ≤ 0 := by
    have := qn_bounds hK hT ell hell j tau hj htau xi n hn (u n)
    exact Real.log_nonpos this.1.le this.2
  have hlogK : Real.log K ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) (by exact_mod_cast hT.le)
  -- main-round mixing cost
  have hc0 : 0 ≤ c := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hc1 : c ≤ 1 / ((T:ℝ) - 1) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < T / (T - 1) by
      apply div_pos <;> linarith)
    have hT1 : (T:ℝ) - 1 ≠ 0 := by linarith
    have e : (T:ℝ) / (T - 1) - 1 = 1 / (T - 1) := by field_simp; ring
    linarith
  have hmain : ∑ t ∈ Finset.Icc tau n, (if (cont ell j tau xi t).main then c else 0) ≤ 3 / 2 := by
    calc ∑ t ∈ Finset.Icc tau n, (if (cont ell j tau xi t).main then c else 0)
        ≤ ∑ t ∈ Finset.Icc tau n, c := Finset.sum_le_sum (fun t _ => by split_ifs <;> linarith)
      _ = ((Finset.Icc tau n).card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * (1 / ((T:ℝ) - 1)) := by
          apply mul_le_mul _ hc1 hc0 (by positivity)
          rw [Nat.card_Icc]; exact_mod_cast (by omega : n + 1 - tau ≤ T)
      _ ≤ 3 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have hlogT := log_T_gt_one (T := T) (by omega)
  have hS0 : (0:ℝ) ≤ S := by positivity
  have hX : Real.log K + 2 * Real.log T * (S:ℝ) + 3 / 2 ≤ 3 * ((S + 1 : ℕ) : ℝ) * Real.log T := by
    push_cast; nlinarith
  have hcnt2 : 2 * Real.log T * ∑ t ∈ Finset.Icc (tau + 1) n, (if u t ≠ u (t - 1) then (1:ℝ) else 0)
      ≤ 2 * Real.log T * S := by
    apply mul_le_mul_of_nonneg_left hcount; linarith
  have hkey : η * ∑ t ∈ Finset.Icc tau n, (dot (cont ell j tau xi t).state.q (lh ell j tau xi t) -
        lh ell j tau xi t (u t)) ≤ 3 * ((S + 1 : ℕ) : ℝ) * Real.log T + η ^ 2 / 2 * Q := by
    linarith
  rw [← div_le_div_iff_of_pos_right heta, mul_div_cancel_left₀ _ heta.ne'] at hkey
  calc _ ≤ (3 * ((S + 1 : ℕ) : ℝ) * Real.log T + η ^ 2 / 2 * Q) / η := hkey
    _ = _ := by field_simp

end path

end SwitchingRegret.Dyadic.L41

namespace SwitchingRegret.Dyadic.L41
open SwitchingRegret.Dyadic

instance : IsProbabilityMeasure uniform01 := by
  constructor
  simp [uniform01]

lemma half_integral (A : ℝ) : ∫ x, (if x < 1 / 2 then A else 0) ∂uniform01 = A / 2 := by
  have : (fun x : ℝ => if x < 1 / 2 then A else 0) = (Set.Iio (1/2 : ℝ)).indicator (fun _ => A) := by
    funext x; simp [Set.indicator, Set.mem_Iio]
  rw [this, integral_indicator_const _ measurableSet_Iio]
  have hs : uniform01 (Set.Iio (1/2 : ℝ)) = ENNReal.ofReal (1/2) := by
    rw [uniform01, Measure.restrict_apply measurableSet_Iio]
    have : Set.Iio (1/2 : ℝ) ∩ Set.Ioo 0 1 = Set.Ioo 0 (1/2) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [this, Real.volume_Ioo]; norm_num
  rw [Measure.real, hs, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring

lemma sample_integral {K : ℕ} [NeZero K] (q : Vec K) (hq : simplex q) (G : Fin K → ℝ) :
    ∫ y, G (sample q y) ∂uniform01 = ∑ a, q a * G a := by
  have hm : Measurable fun y : ℝ => sample q y :=
    sample_spec.1.comp (measurable_const.prodMk measurable_id)
  have hset : ∀ a, MeasurableSet {y : ℝ | sample q y = a} := fun a => hm (measurableSet_singleton a)
  have : (fun y => G (sample q y)) = fun y => ∑ a, ({y | sample q y = a}.indicator (fun _ => G a)) y := by
    funext y
    rw [Finset.sum_eq_single (sample q y)]
    · simp [Set.indicator]
    · intro b _ hb; simp [Set.indicator, Ne.symm hb]
    · simp
  rw [this, integral_finsetSum _ (fun a _ => (integrable_const _).indicator (hset a))]
  apply Finset.sum_congr rfl; intro a _
  rw [integral_indicator_const _ (hset a), Measure.real, sample_spec.2 q hq a,
    ENNReal.toReal_ofReal (hq.1 a), smul_eq_mul]

lemma resample1 {T : ℕ} (k : SeedKey T) (Φ : EpochSeed T → ℝ) (hΦ : Integrable Φ (epochLaw T)) :
    Integrable (fun xi => ∫ y, Φ (Function.update xi k y) ∂uniform01) (epochLaw T) ∧
      ∫ xi, Φ xi ∂epochLaw T = ∫ xi, ∫ y, Φ (Function.update xi k y) ∂uniform01 ∂epochLaw T := by
  have mp := pi_update_preserving (fun _ : SeedKey T => uniform01) uniform01 k Prod.snd
    measurePreserving_snd
  have hE : epochLaw T = Measure.pi (fun _ : SeedKey T => uniform01) := rfl
  rw [hE] at hΦ ⊢
  have hint : Integrable (fun p : EpochSeed T × ℝ => Φ (Function.update p.1 k p.2))
      ((Measure.pi fun _ : SeedKey T => uniform01).prod uniform01) :=
    mp.integrable_comp_of_integrable hΦ
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [← integral_prod _ hint]
  conv_lhs => rw [← mp.map_eq]
  rw [integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact hΦ.aestronglyMeasurable)]

lemma resample2 {T : ℕ} (k1 k2 : SeedKey T) (Φ : EpochSeed T → ℝ) (hΦ : Integrable Φ (epochLaw T)) :
    Integrable (fun xi => ∫ x, ∫ y, Φ (Function.update (Function.update xi k1 x) k2 y) ∂uniform01
        ∂uniform01) (epochLaw T) ∧
      ∫ xi, Φ xi ∂epochLaw T = ∫ xi, ∫ x, ∫ y, Φ (Function.update (Function.update xi k1 x) k2 y)
        ∂uniform01 ∂uniform01 ∂epochLaw T := by
  obtain ⟨h1, h2⟩ := resample1 k2 Φ hΦ
  obtain ⟨h3, h4⟩ := resample1 k1 _ h1
  exact ⟨h3, h2.trans h4⟩

end SwitchingRegret.Dyadic.L41

namespace SwitchingRegret.Dyadic.L41
open SwitchingRegret.Dyadic

variable {K T : ℕ} [NeZero K]

lemma timeKey_inj {s t : ℕ} (hs : s ≤ T) (ht : t ≤ T) (h : timeKey T s = timeKey T t) : s = t := by
  simp only [timeKey, Fin.mk.injEq] at h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h

section loc
variable (ell : LossTable K) (j tau t : ℕ) (xi xi' : EpochSeed T)
  (hag : ∀ k : SeedKey T, k ≠ .inl (timeKey T t) → k ≠ .inr (.inl (timeKey T t)) → xi k = xi' k)
include hag

lemma launch_eq (s : State K T) (r : ℕ) : launch s r xi = launch s r xi' := by
  have h4 : ∀ J : Dyad T, xi (.inr (.inr (.inr J))) = xi' (.inr (.inr (.inr J))) :=
    fun J => hag _ (by simp) (by simp)
  simp only [launch, intervalRate, rateSeed, h4]

lemma choose_eq (st : State K T) (s : ℕ) (hs : s ≤ T) (htT : t ≤ T) (hst : s ≠ t) :
    choose st s xi = choose st s xi' := by
  have hk : timeKey T s ≠ timeKey T t := fun h => hst (timeKey_inj hs htT h)
  have h1 : xi (.inl (timeKey T s)) = xi' (.inl (timeKey T s)) :=
    hag _ (by simp [hk]) (by simp)
  have h2 : xi (.inr (.inl (timeKey T s))) = xi' (.inr (.inl (timeKey T s))) :=
    hag _ (by simp) (by simp [hk])
  have h3 : xi (.inr (.inr (.inl (timeKey T s)))) = xi' (.inr (.inr (.inl (timeKey T s)))) :=
    hag _ (by simp) (by simp)
  have hl := launch_eq (t := t) (xi := xi) (xi' := xi') hag st s
  unfold choose mainRound mainSeed chalSeed
  rw [h1, h2, h3, hl]

lemma sa_eq (htT : t ≤ T) (n : ℕ) (hn : n < t) :
    stateAfter ell (fun _ => xi) false tau j n = stateAfter ell (fun _ => xi') false tau j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sa_succ, sa_succ, ih (by omega)]
    have hc : cont ell j tau xi (n + 1) = cont ell j tau xi' (n + 1) := by
      show choose (stateAfter ell (fun _ => xi) false tau j n) (n + 1) xi =
        choose (stateAfter ell (fun _ => xi') false tau j n) (n + 1) xi'
      rw [ih (by omega)]
      exact choose_eq (t := t) (xi := xi) (xi' := xi') hag _ _ (by omega) htT (by omega)
    rw [hc]

lemma cont_eq_lt (htT : t ≤ T) (s : ℕ) (hs : s < t) : cont ell j tau xi s = cont ell j tau xi' s := by
  show choose (stateAfter ell (fun _ => xi) false tau j (s - 1)) s xi =
    choose (stateAfter ell (fun _ => xi') false tau j (s - 1)) s xi'
  rw [sa_eq ell j tau t xi xi' hag htT (s - 1) (by omega)]
  exact choose_eq (t := t) (xi := xi) (xi' := xi') hag _ _ (by omega) htT (by omega)

lemma cont_at (htT : t ≤ T) (ht1 : 1 ≤ t) :
    cont ell j tau xi' t = choose (stateAfter ell (fun _ => xi) false tau j (t - 1)) t xi' := by
  show choose (stateAfter ell (fun _ => xi') false tau j (t - 1)) t xi' = _
  rw [sa_eq ell j tau t xi xi' hag htT (t - 1) (by omega)]

lemma credit_eq (htT : t ≤ T) (n : ℕ) (hn : n < t) :
    continuationCredit ell j tau xi n = continuationCredit ell j tau xi' n := by
  unfold continuationCredit
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_Icc] at hs
  rw [cont_eq_lt ell j tau t xi xi' hag htT s (by omega)]

end loc

lemma le_rho_iff (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (t : ℕ) (htau : 1 ≤ tau)
    (ht : t ∈ Finset.Icc tau T) :
    t ≤ rho ell j tau xi ↔ ∀ n ∈ Finset.Icc tau (t - 1),
      ¬ (4 * (K : ℝ) * T * eta K T j ≤ continuationCredit ell j tau xi n) := by
  simp only [Finset.mem_Icc] at ht
  unfold rho
  simp only
  split_ifs with h
  · constructor
    · intro hle n hn hcr
      have : n ∈ (Finset.Icc tau T).filter fun n =>
          4 * (K : ℝ) * T * eta K T j ≤ continuationCredit ell j tau xi n := by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨hn.1, by omega⟩, hcr⟩
      have := Finset.min'_le _ _ this
      simp only [Finset.mem_Icc] at hn; omega
    · intro hall
      by_contra hlt
      push Not at hlt
      have hm := Finset.min'_mem _ h
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      exact hall _ (by simp only [Finset.mem_Icc]; omega) hm.2
  · constructor
    · intro _ n hn hcr
      apply h
      refine ⟨n, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨hn.1, by omega⟩, hcr⟩
    · intro _; exact ht.2

lemma rho_mem (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (htau : tau ≤ T) :
    tau ≤ rho ell j tau xi ∧ rho ell j tau xi ≤ T := by
  unfold rho
  simp only
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    exact hm.1
  · exact ⟨htau, le_refl _⟩

end SwitchingRegret.Dyadic.L41

namespace SwitchingRegret.Dyadic.L41
open SwitchingRegret.Dyadic

variable {K T : ℕ} [NeZero K]

/-- Single-coordinate estimator with arm `a`. -/
noncomputable def Mv (q l : Vec K) (a : Fin K) : Vec K := fun i => if i = a then 2 * l a / q a else 0

lemma M_sum1 (q l : Vec K) (hq : ∀ i, 0 < q i) (b : Fin K) :
    ∑ a, q a * (dot q (Mv q l a) - Mv q l a b) = 2 * (dot q l - l b) := by
  have h1 : ∀ a, dot q (Mv q l a) = 2 * l a := by
    intro a; unfold dot Mv
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := (hq a).ne'; field_simp
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  unfold Mv dot
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  have := (hq b).ne'
  have e : q b * (2 * l b / q b) = 2 * l b := by field_simp
  rw [e]; congr 1; apply Finset.sum_congr rfl; intro a _; ring

lemma M_sum2 (q l : Vec K) (hq : ∀ i, 0 < q i) :
    ∑ a, q a * ∑ i, q i * Mv q l a i ^ 2 = 4 * ∑ a, l a ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  unfold Mv
  simp only [ite_pow, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp
  have := (hq a).ne'; field_simp; ring

section rs
variable (hK : 2 ≤ K) (hT : K < T) (ell : LossTable K) (hell : validLoss T ell)
  (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) (u : ℕ → Fin K)
  (t : ℕ) (ht : t ∈ Finset.Icc tau T)
include hK hT hell hj htau ht

/-- Facts about the resampled round `t`. -/
lemma rs_facts (xi : EpochSeed T) (x y : ℝ) :
    let xi' := Function.update (Function.update xi (.inl (timeKey T t)) x) (.inr (.inl (timeKey T t))) y
    (cont ell j tau xi' t).state = (cont ell j tau xi t).state ∧
      (cont ell j tau xi' t).main = decide (x < 1 / 2) ∧
      ((cont ell j tau xi' t).main = true → (cont ell j tau xi' t).arm = sample (cont ell j tau xi t).state.q y) ∧
      (t ≤ rho ell j tau xi' ↔ t ≤ rho ell j tau xi) := by
  intro xi'
  have ht' := ht; have htau' := htau
  simp only [Finset.mem_Icc] at ht' htau'
  have hag : ∀ k : SeedKey T, k ≠ .inl (timeKey T t) → k ≠ .inr (.inl (timeKey T t)) → xi k = xi' k := by
    intro k h1 h2; simp [xi', Function.update_of_ne h1, Function.update_of_ne h2]
  have hk1 : xi' (.inl (timeKey T t)) = x := by simp [xi']
  have hk2 : xi' (.inr (.inl (timeKey T t))) = y := by simp [xi']
  set S := stateAfter ell (fun _ => xi) false tau j (t - 1)
  have e : cont ell j tau xi' t = choose S t xi' := cont_at ell j tau t xi xi' hag ht'.2 (by omega)
  have e0 : cont ell j tau xi t = choose S t xi := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e, e0]; exact (launch_eq (t := t) (xi := xi) (xi' := xi') hag S t).symm
  · rw [e]; unfold choose mainRound; rw [hk1]
  · rw [e, e0]; intro hm
    unfold choose at hm ⊢
    simp only at hm ⊢
    rw [if_pos hm, if_pos hm]; unfold mainSeed; rw [hk2]; rfl
  · rw [le_rho_iff ell j tau xi' t htau'.1 ht, le_rho_iff ell j tau xi t htau'.1 ht]
    constructor
    · intro h n hn; rw [credit_eq ell j tau t xi xi' hag ht'.2 n (by simp [Finset.mem_Icc] at hn; omega)]
      exact h n hn
    · intro h n hn; rw [← credit_eq ell j tau t xi xi' hag ht'.2 n (by simp [Finset.mem_Icc] at hn; omega)]
      exact h n hn

lemma lh_rs (xi : EpochSeed T) (x y : ℝ) :
    let xi' := Function.update (Function.update xi (.inl (timeKey T t)) x) (.inr (.inl (timeKey T t))) y
    lh ell j tau xi' t = if x < 1 / 2 then
      Mv (cont ell j tau xi t).state.q (ell t) (sample (cont ell j tau xi t).state.q y) else fun _ => 0 := by
  intro xi'
  obtain ⟨hs, hm, ha, -⟩ := rs_facts hK hT ell hell j tau hj htau t ht xi x y
  funext i
  unfold lh
  by_cases hx : x < 1 / 2
  · have hm' : (cont ell j tau xi' t).main = true := by rw [hm]; simpa using hx
    rw [if_pos hm', if_pos hx]
    unfold mainEstimate Mv
    rw [ha hm', hs]
  · have hm' : (cont ell j tau xi' t).main = false := by rw [hm]; simpa using hx
    rw [if_neg (by simp [hm']), if_neg hx]

end rs

end SwitchingRegret.Dyadic.L41

namespace SwitchingRegret.Dyadic.L41
open SwitchingRegret.Dyadic

variable {K T : ℕ} [NeZero K]

noncomputable def Af (ell : LossTable K) (u : ℕ → Fin K) (j tau t : ℕ) (xi : EpochSeed T) : ℝ :=
  if t ≤ rho ell j tau xi then dot (cont ell j tau xi t).state.q (ell t) - ell t (u t) else 0
noncomputable def Bf (ell : LossTable K) (u : ℕ → Fin K) (j tau t : ℕ) (xi : EpochSeed T) : ℝ :=
  if t ≤ rho ell j tau xi then
    dot (cont ell j tau xi t).state.q (lh ell j tau xi t) - lh ell j tau xi t (u t) else 0
noncomputable def Cf (ell : LossTable K) (j tau t : ℕ) (xi : EpochSeed T) : ℝ :=
  if t ≤ rho ell j tau xi then
    ∑ k, (cont ell j tau xi t).state.q k * lh ell j tau xi t k ^ 2 else 0
noncomputable def Gf (ell : LossTable K) (j tau t : ℕ) (xi : EpochSeed T) : ℝ :=
  if t ≤ rho ell j tau xi then 1 else 0

section meas
variable (ell : LossTable K) (u : ℕ → Fin K) (j tau t : ℕ)

lemma meas_q (i : Fin K) : Measurable fun xi : EpochSeed T => (cont ell j tau xi t).state.q i :=
  (trajectory_measurable (Θ := EpochSeed T) ell (fun θ _ => θ)
    (fun _ k => measurable_pi_apply k) false tau j t).2.1 i
lemma meas_arm : Measurable fun xi : EpochSeed T => (cont ell j tau xi t).arm :=
  (trajectory_measurable (Θ := EpochSeed T) ell (fun θ _ => θ)
    (fun _ k => measurable_pi_apply k) false tau j t).2.2.2.2.2.1
lemma meas_main : Measurable fun xi : EpochSeed T => (cont ell j tau xi t).main :=
  (trajectory_measurable (Θ := EpochSeed T) ell (fun θ _ => θ)
    (fun _ k => measurable_pi_apply k) false tau j t).2.2.2.2.2.2.1

lemma gate_set : MeasurableSet {xi : EpochSeed T | t ≤ rho ell j tau xi} :=
  (cont_measurable ell (fun _ => (0 : Fin K)) j tau).2.1 measurableSet_Ici

lemma lh_alt (xi : EpochSeed T) (i : Fin K) : lh ell j tau xi t i =
    if (cont ell j tau xi t).main = true then
      (if (cont ell j tau xi t).arm = i then 2 * ell t i / (cont ell j tau xi t).state.q i else 0) else 0 := by
  unfold lh mainEstimate
  by_cases h : (cont ell j tau xi t).arm = i
  · subst h; simp
  · simp [h, Ne.symm h]

lemma meas_lh (i : Fin K) : Measurable fun xi : EpochSeed T => lh ell j tau xi t i := by
  simp_rw [lh_alt]
  refine Measurable.ite ((meas_main ell j tau t) (measurableSet_singleton true))
    (Measurable.ite ((meas_arm ell j tau t) (measurableSet_singleton i))
      (measurable_const.div (meas_q ell j tau t i)) measurable_const) measurable_const

lemma meas_Af : Measurable (Af ell u j tau t : EpochSeed T → ℝ) := by
  unfold Af
  refine Measurable.ite (gate_set ell j tau t) ?_ measurable_const
  unfold dot
  exact (Finset.measurable_sum _ fun i _ => (meas_q ell j tau t i).mul measurable_const).sub measurable_const

lemma meas_Bf : Measurable (Bf ell u j tau t : EpochSeed T → ℝ) := by
  unfold Bf
  refine Measurable.ite (gate_set ell j tau t) ?_ measurable_const
  unfold dot
  exact (Finset.measurable_sum _ fun i _ => (meas_q ell j tau t i).mul (meas_lh ell j tau t i)).sub
    (meas_lh ell j tau t (u t))

lemma meas_Cf : Measurable (Cf ell j tau t : EpochSeed T → ℝ) := by
  unfold Cf
  refine Measurable.ite (gate_set ell j tau t) ?_ measurable_const
  exact Finset.measurable_sum _ fun i _ => (meas_q ell j tau t i).mul ((meas_lh ell j tau t i).pow_const 2)

lemma meas_Gf : Measurable (Gf ell j tau t : EpochSeed T → ℝ) := by
  unfold Gf
  exact Measurable.ite (gate_set ell j tau t) measurable_const measurable_const

end meas

end SwitchingRegret.Dyadic.L41

namespace SwitchingRegret.Dyadic.L41
open SwitchingRegret.Dyadic

variable {K T : ℕ} [NeZero K]

instance (T : ℕ) : IsProbabilityMeasure (epochLaw T) := by
  unfold epochLaw; infer_instance

omit [NeZero K] in
lemma int_of_abs (f : EpochSeed T → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ xi, |f xi| ≤ C) :
    Integrable f (epochLaw T) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun xi => by rw [Real.norm_eq_abs]; exact h xi)

section expect
variable (hK : 2 ≤ K) (hT : K < T) (ell : LossTable K) (hell : validLoss T ell)
  (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) (u : ℕ → Fin K)
  (t : ℕ) (ht : t ∈ Finset.Icc tau T)
include hK hT hell hj htau ht

lemma lh_le (xi : EpochSeed T) (i : Fin K) : lh ell j tau xi t i ≤ 2 * K * T := by
  rw [lh_alt]
  have ht1 : t ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc] at ht htau ⊢; omega
  have hKT : (0:ℝ) ≤ 2 * K * T := by positivity
  split_ifs with h1 h2
  · have hq := (inv_q hK hT ell hell j tau hj htau xi t ht).2.2 i
    have hqp := q_pos hK hT ell hell j tau hj htau xi t ht i
    have hl := hell t ht1 i
    have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hT0 : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    rw [div_le_iff₀ hqp]
    have : 1 ≤ (K:ℝ) * T * (cont ell j tau xi t).state.q i := by
      rw [div_le_iff₀ (by positivity)] at hq; linarith
    nlinarith [hl.1, hl.2]
  · exact hKT
  · exact hKT

lemma Bf_abs (xi : EpochSeed T) : |Bf ell u j tau t xi| ≤ 2 * K * T := by
  unfold Bf
  split_ifs
  · have hs := (inv_q hK hT ell hell j tau hj htau xi t ht).2.1
    have h0 : ∀ i, 0 ≤ lh ell j tau xi t i := lh_nonneg hK hT ell hell j tau hj htau xi t ht
    have h1 : ∀ i, lh ell j tau xi t i ≤ 2 * K * T := lh_le hK hT ell hell j tau hj htau t ht xi
    have hd0 : 0 ≤ dot (cont ell j tau xi t).state.q (lh ell j tau xi t) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs.1 i) (h0 i)
    have hd1 : dot (cont ell j tau xi t).state.q (lh ell j tau xi t) ≤ 2 * K * T := by
      unfold dot
      calc ∑ i, (cont ell j tau xi t).state.q i * lh ell j tau xi t i
          ≤ ∑ i, (cont ell j tau xi t).state.q i * (2 * K * T) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hs.1 i)
        _ = 2 * K * T := by rw [← Finset.sum_mul, hs.2, one_mul]
    rw [abs_le]; constructor <;> linarith [h0 (u t), h1 (u t)]
  · simp; positivity

lemma Cf_abs (xi : EpochSeed T) : |Cf ell j tau t xi| ≤ (2 * K * T) ^ 2 := by
  unfold Cf
  split_ifs
  · have hs := (inv_q hK hT ell hell j tau hj htau xi t ht).2.1
    have h0 : ∀ i, 0 ≤ lh ell j tau xi t i := lh_nonneg hK hT ell hell j tau hj htau xi t ht
    have h1 : ∀ i, lh ell j tau xi t i ≤ 2 * K * T := lh_le hK hT ell hell j tau hj htau t ht xi
    have hn : 0 ≤ ∑ k, (cont ell j tau xi t).state.q k * lh ell j tau xi t k ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs.1 i) (sq_nonneg _)
    rw [abs_of_nonneg hn]
    calc ∑ k, (cont ell j tau xi t).state.q k * lh ell j tau xi t k ^ 2
        ≤ ∑ k, (cont ell j tau xi t).state.q k * (2 * K * T) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (h0 i) (h1 i) 2) (hs.1 i)
      _ = (2 * K * T) ^ 2 := by rw [← Finset.sum_mul, hs.2, one_mul]
  · simp; positivity

lemma Af_abs (xi : EpochSeed T) : |Af ell u j tau t xi| ≤ 1 := by
  unfold Af
  have ht1 : t ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc] at ht htau ⊢; omega
  split_ifs
  · have hs := (inv_q hK hT ell hell j tau hj htau xi t ht).2.1
    have hd0 : 0 ≤ dot (cont ell j tau xi t).state.q (ell t) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs.1 i) (hell t ht1 i).1
    have hd1 : dot (cont ell j tau xi t).state.q (ell t) ≤ 1 := by
      unfold dot
      calc ∑ i, (cont ell j tau xi t).state.q i * ell t i
          ≤ ∑ i, (cont ell j tau xi t).state.q i * 1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hell t ht1 i).2 (hs.1 i)
        _ = 1 := by rw [← Finset.sum_mul, hs.2, one_mul]
    have := hell t ht1 (u t)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · simp

lemma inner_B (xi : EpochSeed T) (x : ℝ) :
    ∫ y, Bf ell u j tau t (Function.update (Function.update xi (.inl (timeKey T t)) x)
        (.inr (.inl (timeKey T t))) y) ∂uniform01 =
      if x < 1 / 2 then (if t ≤ rho ell j tau xi then
        2 * (dot (cont ell j tau xi t).state.q (ell t) - ell t (u t)) else 0) else 0 := by
  set q := (cont ell j tau xi t).state.q
  have hq : ∀ i, 0 < q i := q_pos hK hT ell hell j tau hj htau xi t ht
  have hs : simplex q := (inv_q hK hT ell hell j tau hj htau xi t ht).2.1
  have hpt : ∀ y, Bf ell u j tau t (Function.update (Function.update xi (.inl (timeKey T t)) x)
      (.inr (.inl (timeKey T t))) y) =
      if x < 1 / 2 then (fun a => if t ≤ rho ell j tau xi then dot q (Mv q (ell t) a) - Mv q (ell t) a (u t)
        else 0) (sample q y) else 0 := by
    intro y
    obtain ⟨hst, -, -, hr⟩ := rs_facts hK hT ell hell j tau hj htau t ht xi x y
    have hl := lh_rs hK hT ell hell j tau hj htau t ht xi x y
    simp only at hst hr hl
    unfold Bf
    rw [hl, hst, if_congr hr rfl rfl]
    split_ifs <;> (try simp [dot]) <;> rfl
  simp_rw [hpt]
  split_ifs with hx hg
  · have := sample_integral q hs (fun a => dot q (Mv q (ell t) a) - Mv q (ell t) a (u t))
    rw [this, M_sum1 q (ell t) hq]
  · simp
  · simp

lemma inner_C (xi : EpochSeed T) (x : ℝ) :
    ∫ y, Cf ell j tau t (Function.update (Function.update xi (.inl (timeKey T t)) x)
        (.inr (.inl (timeKey T t))) y) ∂uniform01 =
      if x < 1 / 2 then (if t ≤ rho ell j tau xi then 4 * ∑ a, ell t a ^ 2 else 0) else 0 := by
  set q := (cont ell j tau xi t).state.q
  have hq : ∀ i, 0 < q i := q_pos hK hT ell hell j tau hj htau xi t ht
  have hs : simplex q := (inv_q hK hT ell hell j tau hj htau xi t ht).2.1
  have hpt : ∀ y, Cf ell j tau t (Function.update (Function.update xi (.inl (timeKey T t)) x)
      (.inr (.inl (timeKey T t))) y) =
      if x < 1 / 2 then (fun a => if t ≤ rho ell j tau xi then ∑ i, q i * Mv q (ell t) a i ^ 2
        else 0) (sample q y) else 0 := by
    intro y
    obtain ⟨hst, -, -, hr⟩ := rs_facts hK hT ell hell j tau hj htau t ht xi x y
    have hl := lh_rs hK hT ell hell j tau hj htau t ht xi x y
    simp only at hst hr hl
    unfold Cf
    rw [hl, hst, if_congr hr rfl rfl]
    split_ifs <;> (try simp) <;> rfl
  simp_rw [hpt]
  split_ifs with hx hg
  · have := sample_integral q hs (fun a => ∑ i, q i * Mv q (ell t) a i ^ 2)
    rw [this, M_sum2 q (ell t) hq]
  · simp
  · simp

lemma E1 : ∫ xi, Bf ell u j tau t xi ∂epochLaw T = ∫ xi, Af ell u j tau t xi ∂epochLaw T := by
  have hB := int_of_abs (Bf ell u j tau t) (meas_Bf ell u j tau t) _
    (Bf_abs hK hT ell hell j tau hj htau u t ht)
  rw [(resample2 (.inl (timeKey T t)) (.inr (.inl (timeKey T t))) _ hB).2]
  apply integral_congr_ae; apply ae_of_all; intro xi
  simp_rw [inner_B hK hT ell hell j tau hj htau u t ht xi]
  rw [half_integral]
  unfold Af; split_ifs <;> ring

lemma E2 : ∫ xi, Cf ell j tau t xi ∂epochLaw T ≤ 2 * K * ∫ xi, Gf ell j tau t xi ∂epochLaw T := by
  have hC := int_of_abs (Cf ell j tau t) (meas_Cf ell j tau t) _
    (Cf_abs hK hT ell hell j tau hj htau t ht)
  have hG := int_of_abs (Gf ell j tau t) (meas_Gf ell j tau t) 1 (fun (xi : EpochSeed T) => by unfold Gf; split_ifs <;> simp)
  obtain ⟨hint, heq⟩ := resample2 (.inl (timeKey T t)) (.inr (.inl (timeKey T t))) _ hC
  rw [heq, ← integral_const_mul]
  apply integral_mono hint (hG.const_mul _)
  intro xi
  simp only
  simp_rw [inner_C hK hT ell hell j tau hj htau t ht xi]
  rw [half_integral]
  have ht1 : t ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc] at ht htau ⊢; omega
  have hsq : ∑ a, ell t a ^ 2 ≤ K := by
    calc ∑ a, ell t a ^ 2 ≤ ∑ _a : Fin K, (1:ℝ) := Finset.sum_le_sum fun a _ => by
          have := hell t ht1 a; nlinarith [this.1, this.2]
      _ = K := by simp
  unfold Gf; split_ifs <;> linarith

end expect

end SwitchingRegret.Dyadic.L41

namespace SwitchingRegret.Dyadic.L41
open SwitchingRegret.Dyadic

variable {K T : ℕ} [NeZero K]

lemma sum_filter_rho (ell : LossTable K) (j tau : ℕ) (htau : tau ≤ T) (f : ℕ → ℝ) (xi : EpochSeed T) :
    ∑ t ∈ Finset.Icc tau (rho ell j tau xi), f t =
      ∑ t ∈ Finset.Icc tau T, if t ≤ rho ell j tau xi then f t else 0 := by
  rw [← Finset.sum_filter]
  have h := rho_mem ell j tau xi htau
  congr 1; ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; omega

theorem main_bound (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (S : ℕ) (u : ℕ → Fin K) (hu : switches T u ≤ S)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) :
    Integrable (stoppedRegret ell u j tau) (epochLaw T) ∧
    Integrable (stoppedLength ell j tau) (epochLaw T) ∧
      (∫ xi, stoppedRegret ell u j tau xi ∂epochLaw T) ≤
        3 * (S + 1 : ℕ) * Real.log T / eta K T j +
          eta K T j * K * ∫ xi, stoppedLength ell j tau xi ∂epochLaw T := by
  have htT : tau ≤ T := (Finset.mem_Icc.mp htau).2
  have hA : ∀ t ∈ Finset.Icc tau T, Integrable (Af ell u j tau t) (epochLaw T) := fun t ht =>
    int_of_abs _ (meas_Af ell u j tau t) 1 (Af_abs hK hT ell hell j tau hj htau u t ht)
  have hB : ∀ t ∈ Finset.Icc tau T, Integrable (Bf ell u j tau t) (epochLaw T) := fun t ht =>
    int_of_abs _ (meas_Bf ell u j tau t) _ (Bf_abs hK hT ell hell j tau hj htau u t ht)
  have hC : ∀ t ∈ Finset.Icc tau T, Integrable (Cf ell j tau t) (epochLaw T) := fun t ht =>
    int_of_abs _ (meas_Cf ell j tau t) _ (Cf_abs hK hT ell hell j tau hj htau t ht)
  have hG : ∀ t ∈ Finset.Icc tau T, Integrable (Gf ell j tau t) (epochLaw T) := fun t _ =>
    int_of_abs _ (meas_Gf ell j tau t) 1 (fun (xi : EpochSeed T) => by unfold Gf; split_ifs <;> simp)
  have hsR : stoppedRegret ell u j tau = fun xi : EpochSeed T => ∑ t ∈ Finset.Icc tau T, Af ell u j tau t xi := by
    funext xi
    unfold stoppedRegret regretOn
    rw [sum_filter_rho ell j tau htT]
    apply Finset.sum_congr rfl; intro t _; unfold Af; simp
  have hsL : stoppedLength ell j tau = fun xi : EpochSeed T => ∑ t ∈ Finset.Icc tau T, Gf ell j tau t xi := by
    funext xi
    unfold stoppedLength
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter_rho ell j tau htT]
    rfl
  have hpath : ∀ xi : EpochSeed T, ∑ t ∈ Finset.Icc tau T, Bf ell u j tau t xi ≤
      3 * ((S + 1 : ℕ) : ℝ) * Real.log T / eta K T j +
        eta K T j / 2 * ∑ t ∈ Finset.Icc tau T, Cf ell j tau t xi := by
    intro xi
    have := pathwise hK hT ell hell j tau hj htau xi u S hu (rho ell j tau xi)
      (by have := rho_mem ell j tau xi htT; simp only [Finset.mem_Icc]; omega)
    rw [sum_filter_rho ell j tau htT, sum_filter_rho ell j tau htT] at this
    exact this
  have heta : 0 < eta K T j := eta_pos (by omega) (by omega) j
  refine ⟨?_, ?_, ?_⟩
  · rw [hsR]; exact integrable_finset_sum _ hA
  · rw [hsL]; exact integrable_finset_sum _ hG
  · calc ∫ xi, stoppedRegret ell u j tau xi ∂epochLaw T
        = ∑ t ∈ Finset.Icc tau T, ∫ xi, Af ell u j tau t xi ∂epochLaw T := by
          rw [hsR, integral_finsetSum _ hA]
      _ = ∑ t ∈ Finset.Icc tau T, ∫ xi, Bf ell u j tau t xi ∂epochLaw T :=
          Finset.sum_congr rfl fun t ht => (E1 hK hT ell hell j tau hj htau u t ht).symm
      _ = ∫ xi, ∑ t ∈ Finset.Icc tau T, Bf ell u j tau t xi ∂epochLaw T :=
          (integral_finsetSum _ hB).symm
      _ ≤ ∫ xi, (3 * ((S + 1 : ℕ) : ℝ) * Real.log T / eta K T j +
            eta K T j / 2 * ∑ t ∈ Finset.Icc tau T, Cf ell j tau t xi) ∂epochLaw T :=
          integral_mono (integrable_finset_sum _ hB)
            ((integrable_const _).add ((integrable_finset_sum _ hC).const_mul _)) hpath
      _ = 3 * ((S + 1 : ℕ) : ℝ) * Real.log T / eta K T j +
            eta K T j / 2 * ∑ t ∈ Finset.Icc tau T, ∫ xi, Cf ell j tau t xi ∂epochLaw T := by
          rw [integral_add (integrable_const _) ((integrable_finset_sum _ hC).const_mul _),
            integral_const_mul, integral_finsetSum _ hC]
          simp
      _ ≤ 3 * ((S + 1 : ℕ) : ℝ) * Real.log T / eta K T j +
            eta K T j / 2 * ∑ t ∈ Finset.Icc tau T, 2 * K * ∫ xi, Gf ell j tau t xi ∂epochLaw T := by
          gcongr with t ht
          exact E2 hK hT ell hell j tau hj htau t ht
      _ = 3 * ((S + 1 : ℕ) : ℝ) * Real.log T / eta K T j +
            eta K T j * K * ∫ xi, stoppedLength ell j tau xi ∂epochLaw T := by
          rw [hsL, integral_finsetSum _ hG, ← Finset.mul_sum]; ring

end SwitchingRegret.Dyadic.L41

open SwitchingRegret.Dyadic MeasureTheory in
theorem solution
    {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (S : ℕ) (hS : S < T) (u : ℕ → Fin K) (hu : switches T u ≤ S)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) :
    Integrable (stoppedRegret ell u j tau) (epochLaw T) ∧
    Integrable (stoppedLength ell j tau) (epochLaw T) ∧
      (∫ xi, stoppedRegret ell u j tau xi ∂epochLaw T) ≤
        3 * (S + 1 : ℕ) * Real.log T / eta K T j +
          eta K T j * K * ∫ xi, stoppedLength ell j tau xi ∂epochLaw T :=
  SwitchingRegret.Dyadic.L41.main_bound hK hT ell hell S u hu j tau hj htau
