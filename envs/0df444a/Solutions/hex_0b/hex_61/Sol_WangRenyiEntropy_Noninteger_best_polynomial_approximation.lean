-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.best_polynomial_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:57:35.800058+00:00
-- url     : https://prove2.me/submissions/d67b7bea-9752-4500-82cc-f91384a74f01

import Theorems.hex_4f.hex_9e.Thm_WangRenyiEntropy_Noninteger_jackson_rate
import Theorems.hex_09.hex_bf.Thm_WangRenyiEntropy_Noninteger_coeff_sum_le
import Definitions.hex_22.hex_30.Def_WangRenyiEntropy_Noninteger_Approximation
import Definitions.hex_cf.hex_e8.Def_WangRenyiEntropy_Noninteger_SamplingExperiment
open Polynomial Finset
open WangRenyiEntropy.Noninteger
namespace BPAmain
lemma cont_err (α : ℝ) (hα : 0 < α) (Q : ℝ[X]) :
    Continuous (fun x : ℝ => |Q.eval x - Real.rpow x α|) := by
  have h1 : Continuous (fun x : ℝ => Real.rpow x α) := Real.continuous_rpow_const hα.le
  exact (Q.continuous.sub h1).abs
lemma set_eq (α : ℝ) (Q : ℝ[X]) :
    {r | ∃ x ∈ Set.Icc (0 : ℝ) 1, r = |Q.eval x - Real.rpow x α|} =
      (fun x : ℝ => |Q.eval x - Real.rpow x α|) '' Set.Icc 0 1 := by
  ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
lemma bdd (α : ℝ) (hα : 0 < α) (Q : ℝ[X]) :
    BddAbove {r | ∃ x ∈ Set.Icc (0 : ℝ) 1, r = |Q.eval x - Real.rpow x α|} := by
  rw [set_eq]
  exact (isCompact_Icc.image (cont_err α hα Q)).bddAbove
lemma le_err (α : ℝ) (hα : 0 < α) (Q : ℝ[X]) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Q.eval x - Real.rpow x α| ≤ approximationError α Q :=
  le_csSup (bdd α hα Q) ⟨x, hx, rfl⟩
lemma err_le (α : ℝ) (Q : ℝ[X]) (M : ℝ)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Q.eval x - Real.rpow x α| ≤ M) :
    approximationError α Q ≤ M :=
  csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (by rintro r ⟨x, hx, rfl⟩; exact h x hx)
lemma rpow_le_one' (α : ℝ) (hα : 0 < α) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ Real.rpow x α ∧ Real.rpow x α ≤ 1 :=
  ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 hα.le⟩
lemma err_zero_le (α : ℝ) (hα : 0 < α) : approximationError α 0 ≤ 1 := by
  apply err_le
  intro x hx
  have := rpow_le_one' α hα x hx
  rw [eval_zero, zero_sub, abs_neg, abs_of_nonneg this.1]; exact this.2
noncomputable def P (k : ℕ) (a : Fin (k + 1) → ℝ) : ℝ[X] := ∑ j : Fin (k + 1), C (a j) * X ^ (j : ℕ)
lemma P_natDegree (k : ℕ) (a : Fin (k + 1) → ℝ) : (P k a).natDegree ≤ k := by
  unfold P
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact le_trans (natDegree_C_mul_X_pow_le _ _) (Nat.lt_succ_iff.mp j.2)
lemma P_eval (k : ℕ) (a : Fin (k + 1) → ℝ) (x : ℝ) :
    (P k a).eval x = ∑ j : Fin (k + 1), a j * x ^ (j : ℕ) := by
  unfold P; simp [eval_finsetSum]
lemma P_coeff (k : ℕ) (a : Fin (k + 1) → ℝ) (j : Fin (k + 1)) : (P k a).coeff j = a j := by
  unfold P
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h.symm)
  · simp
lemma eval_eq_P (k : ℕ) (Q : ℝ[X]) (hQ : Q.natDegree ≤ k) (x : ℝ) :
    Q.eval x = (P k (fun j => Q.coeff j)).eval x := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hQ), P_eval, ← Fin.sum_univ_eq_sum_range
    (fun i => Q.coeff i * x ^ i)]
lemma err_congr (α : ℝ) (Q R : ℝ[X]) (h : ∀ x, Q.eval x = R.eval x) :
    approximationError α Q = approximationError α R := by
  unfold approximationError; simp_rw [h]
lemma err_lip (α : ℝ) (hα : 0 < α) (k : ℕ) (a b : Fin (k + 1) → ℝ) :
    approximationError α (P k a) ≤ approximationError α (P k b) + (k + 1) * dist a b := by
  apply err_le
  intro x hx
  have h1 := le_err α hα (P k b) x hx
  have h2 : |(P k a).eval x - (P k b).eval x| ≤ (k + 1) * dist a b := by
    rw [P_eval, P_eval, ← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have : ∀ j ∈ (univ : Finset (Fin (k + 1))), |a j * x ^ (j : ℕ) - b j * x ^ (j : ℕ)| ≤ dist a b := by
      intro j _
      rw [← sub_mul, abs_mul]
      have hxj : |x ^ (j : ℕ)| ≤ 1 := by
        rw [abs_pow, abs_of_nonneg hx.1]; exact pow_le_one₀ hx.1 hx.2
      have hd : |a j - b j| ≤ dist a b := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist a b j
      calc |a j - b j| * |x ^ (j : ℕ)| ≤ dist a b * 1 :=
            mul_le_mul hd hxj (abs_nonneg _) dist_nonneg
        _ = dist a b := mul_one _
    refine le_trans (sum_le_sum this) ?_
    simp
  calc |(P k a).eval x - Real.rpow x α|
      ≤ |(P k b).eval x - Real.rpow x α| + |(P k a).eval x - (P k b).eval x| := by
        have := abs_sub_le ((P k a).eval x) ((P k b).eval x) (Real.rpow x α)
        linarith [abs_sub_comm ((P k a).eval x) ((P k b).eval x)]
    _ ≤ _ := add_le_add h1 h2
lemma err_cont (α : ℝ) (hα : 0 < α) (k : ℕ) :
    Continuous (fun a : Fin (k + 1) → ℝ => approximationError α (P k a)) := by
  have : LipschitzWith (Real.toNNReal (k + 1)) (fun a : Fin (k + 1) → ℝ => approximationError α (P k a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, abs_le]
    have h1 := err_lip α hα k a b
    have h2 := err_lip α hα k b a
    rw [dist_comm] at h2
    rw [Real.coe_toNNReal _ (by positivity)]
    constructor <;> linarith
  exact this.continuous
lemma exists_best (α : ℝ) (hα : 0 < α) (k : ℕ) : ∃ Q : ℝ[X], IsBestApproximation α k Q := by
  set F := fun a : Fin (k + 1) → ℝ => approximationError α (P k a)
  set e0 := approximationError α (P k 0)
  set R : ℝ := (8 : ℝ) ^ k * (|e0| + 2)
  have hK : IsCompact (Metric.closedBall (0 : Fin (k + 1) → ℝ) R) := isCompact_closedBall _ _
  have hR : 0 ≤ R := by positivity
  obtain ⟨a0, ha0mem, ha0⟩ := hK.exists_isMinOn ⟨0, Metric.mem_closedBall_self hR⟩
    (err_cont α hα k).continuousOn
  refine ⟨P k a0, P_natDegree k a0, ?_⟩
  intro Q hQ
  set a := fun j : Fin (k + 1) => Q.coeff j
  rw [err_congr α Q (P k a) (eval_eq_P k Q hQ)]
  by_cases ha : a ∈ Metric.closedBall (0 : Fin (k + 1) → ℝ) R
  · exact ha0 ha
  · 
    have hmin : F a0 ≤ e0 := ha0 (Metric.mem_closedBall_self hR)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at ha
    obtain ⟨j, hj⟩ : ∃ j, R < |a j| := by
      by_contra hcon
      push Not at hcon
      have : ‖a‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr (fun j => by
        rw [Real.norm_eq_abs]; exact hcon j)
      linarith
    have hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(P k a).eval x| ≤ approximationError α (P k a) + 1 := by
      intro x hx
      have h1 := le_err α hα (P k a) x hx
      have h2 := rpow_le_one' α hα x hx
      have := abs_sub_abs_le_abs_sub ((P k a).eval x) (Real.rpow x α)
      rw [abs_of_nonneg h2.1] at this
      linarith
    have hcs := WangRenyiEntropy.Noninteger.coeff_sum_le k (P k a) (P_natDegree k a) _ hB
    have hj' : |a j| ≤ ∑ i ∈ range (k + 1), |(P k a).coeff i| := by
      have := single_le_sum (f := fun i => |(P k a).coeff i|) (fun i _ => abs_nonneg _)
        (mem_range.mpr j.2)
      rw [P_coeff] at this
      exact this
    have h8 : (0 : ℝ) < 8 ^ k := by positivity
    have : (8 : ℝ) ^ k * (|e0| + 2) < 8 ^ k * (approximationError α (P k a) + 1) := by linarith
    have := lt_of_mul_lt_mul_left this h8.le
    show F a0 ≤ F a
    have : e0 ≤ |e0| := le_abs_self _
    simp only [F] at hmin ⊢
    linarith
end BPAmain
open BPAmain in
theorem solution (α : ℝ) (hα : NonintegerOrder α) :
    (∀ k : ℕ, 1 ≤ k → ∃ Q : Polynomial ℝ, IsBestApproximation α k Q) ∧
    ∃ c : ℝ, ApproximationConstant α c := by
  have hα0 := hα.1
  refine ⟨fun k _ => exists_best α hα0 k, ?_⟩
  obtain ⟨C, hC, hJ⟩ := WangRenyiEntropy.Noninteger.jackson_rate α hα0
  refine ⟨max (max C 2) 1, le_max_right _ _, ?_⟩
  intro k hk Q hQ
  obtain ⟨Pk, hPk, hPkx⟩ := hJ k hk
  have hrp : 0 ≤ Real.rpow k (-2 * α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have herrQ : approximationError α Q ≤ C * Real.rpow k (-2 * α) :=
    le_trans (hQ.2 Pk hPk) (err_le α Pk _ hPkx)
  have hc1 : C ≤ max (max C 2) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc2 : (2 : ℝ) ≤ max (max C 2) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨le_trans herrQ (mul_le_mul_of_nonneg_right hc1 hrp), ?_⟩
  have hE : approximationError α Q ≤ 1 :=
    le_trans (hQ.2 0 (by simp)) (err_zero_le α hα0)
  have hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Q.eval x| ≤ 2 := by
    intro x hx
    have h1 := le_err α hα0 Q x hx
    have h2 := rpow_le_one' α hα0 x hx
    have := abs_sub_abs_le_abs_sub (Q.eval x) (Real.rpow x α)
    rw [abs_of_nonneg h2.1] at this
    linarith
  have hcs := WangRenyiEntropy.Noninteger.coeff_sum_le k Q hQ.1 2 hB
  calc _ ≤ (8 : ℝ) ^ k * 2 := hcs
    _ = 2 * 8 ^ k := by ring
    _ ≤ max (max C 2) 1 * 8 ^ k := by gcongr
