-- Prove2me | solution 1 for QCatCVQC.claim_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:17:06.773235+00:00
-- url     : https://prove2.me/submissions/cb2b6abb-f87e-4a7c-9d4c-33685b3d883c

import Mathlib
import Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC
open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Claim7Aux

variable {E : Type} [Fintype E] [Inhabited E]

open Classical in
/-- The one-round kernel: the fair branch coin times the conditional law of the outcome. -/
noncomputable def qk (g : RepGame E) (τ : List (HStep E)) (st : HStep E) : ℝ :=
  (1 / 2 : ℝ) *
    if abortedH τ then (if st.2.1 = false ∧ st.2.2 = default then 1 else 0)
    else if st.1 then g.kC τ st.2 else g.kT τ st.2

lemma prob_eq (g : RepGame E) {N : ℕ} (h : Fin N → HStep E) :
    g.prob h = ∏ i : Fin N, qk g (pre h i.val) (h i) := rfl

open Classical in
/-- The martingale increment `X_i - E[X_i | τ_{i-1}]` as a function of the history and the round. -/
noncomputable def dk (g : RepGame E) (τ : List (HStep E)) (st : HStep E) : ℝ :=
  (if st.1 = true ∧ st.2.1 = true ∧ ¬ abortedH τ then 1 else 0) -
    (if abortedH τ then 0 else g.pC τ / 2)

lemma D_eq (g : RepGame E) {N : ℕ} (h : Fin N → HStep E) :
    ∑ i, Xi h i - ∑ i, g.condX h i = ∑ i : Fin N, dk g (pre h i.val) (h i) := by
  rw [← Finset.sum_sub_distrib]
  rfl

lemma sum_step (f : HStep E → ℝ) :
    ∑ st, f st = ∑ e, (f (true, true, e) + f (true, false, e) + f (false, true, e) +
      f (false, false, e)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  ring

lemma valid_sums (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) :
    ∑ e, g.kT τ (true, e) + ∑ e, g.kT τ (false, e) = 1 ∧
    ∑ e, g.kC τ (true, e) + ∑ e, g.kC τ (false, e) = 1 := by
  obtain ⟨-, -, hT, hC⟩ := hg τ
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at hT hC
  exact ⟨hT, hC⟩

lemma pC_bounds (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) :
    0 ≤ g.pC τ ∧ g.pC τ ≤ 1 := by
  obtain ⟨-, hCn, -, -⟩ := hg τ
  have h1 := (valid_sums g hg τ).2
  have h0 : 0 ≤ ∑ e, g.kC τ (false, e) := Finset.sum_nonneg fun e _ => hCn _
  have h2 : 0 ≤ ∑ e, g.kC τ (true, e) := Finset.sum_nonneg fun e _ => hCn _
  unfold RepGame.pC
  constructor <;> linarith

lemma qk_nonneg (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) (st : HStep E) :
    0 ≤ qk g τ st := by
  obtain ⟨hTn, hCn, -, -⟩ := hg τ
  unfold qk
  apply mul_nonneg (by norm_num)
  split_ifs
  · norm_num
  · norm_num
  · exact hCn _
  · exact hTn _

lemma qk_sum (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) : ∑ st, qk g τ st = 1 := by
  obtain ⟨hT, hC⟩ := valid_sums g hg τ
  rw [sum_step]
  unfold qk
  by_cases ha : abortedH τ
  · simp only [ha, if_true]
    rw [Finset.sum_eq_single (default : E)]
    · split_ifs <;> simp_all <;> norm_num
    · intro x _ hx
      split_ifs <;> simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ha, if_false]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    linarith

lemma qk_mean (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) :
    ∑ st, qk g τ st * dk g τ st = 0 := by
  obtain ⟨hT, hC⟩ := valid_sums g hg τ
  rw [sum_step]
  unfold qk dk
  by_cases ha : abortedH τ
  · simp [ha]
  · simp only [ha, if_false, not_false_eq_true, and_true, true_and, if_true,
      Bool.false_eq_true, false_and, and_false]
    have key : ∀ e, (1 / 2 : ℝ) * g.kC τ (true, e) * (1 - g.pC τ / 2) +
        (1 / 2 : ℝ) * g.kC τ (false, e) * (0 - g.pC τ / 2) +
        (1 / 2 : ℝ) * g.kT τ (true, e) * (0 - g.pC τ / 2) +
        (1 / 2 : ℝ) * g.kT τ (false, e) * (0 - g.pC τ / 2) =
        (1 / 2 : ℝ) * g.kC τ (true, e) - g.pC τ / 4 *
          (g.kC τ (true, e) + g.kC τ (false, e) + g.kT τ (true, e) + g.kT τ (false, e)) := by
      intro e; ring
    rw [Finset.sum_congr rfl fun e _ => key e, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib]
    have hp : g.pC τ = ∑ e, g.kC τ (true, e) := rfl
    rw [← hp]
    have hsum : g.pC τ + ∑ x, g.kC τ (false, x) + ∑ x, g.kT τ (true, x) + ∑ x, g.kT τ (false, x) = 2 := by
      rw [hp]; linarith
    rw [hsum]; ring

lemma dk_bounds (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) (st : HStep E) :
    -1 ≤ dk g τ st ∧ dk g τ st ≤ 1 := by
  obtain ⟨h0, h1⟩ := pC_bounds g hg τ
  unfold dk
  split_ifs <;> constructor <;> linarith

lemma exp_le_chord (s d : ℝ) (hd1 : -1 ≤ d) (hd2 : d ≤ 1) :
    Real.exp (s * d) ≤ Real.cosh s + d * Real.sinh s := by
  have h := convexOn_exp.2 (Set.mem_univ s) (Set.mem_univ (-s))
    (show (0 : ℝ) ≤ (1 + d) / 2 by linarith) (show (0 : ℝ) ≤ (1 - d) / 2 by linarith)
    (by ring)
  simp only [smul_eq_mul] at h
  have e1 : (1 + d) / 2 * s + (1 - d) / 2 * -s = s * d := by ring
  rw [e1] at h
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith

lemma one_step (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) (s : ℝ) :
    ∑ st, qk g τ st * Real.exp (s * dk g τ st) ≤ Real.exp (s ^ 2 / 2) := by
  calc ∑ st, qk g τ st * Real.exp (s * dk g τ st)
      ≤ ∑ st, qk g τ st * (Real.cosh s + dk g τ st * Real.sinh s) := by
        apply Finset.sum_le_sum
        intro st _
        obtain ⟨h1, h2⟩ := dk_bounds g hg τ st
        exact mul_le_mul_of_nonneg_left (exp_le_chord s _ h1 h2) (qk_nonneg g hg τ st)
    _ = Real.cosh s * ∑ st, qk g τ st + Real.sinh s * ∑ st, qk g τ st * dk g τ st := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro st _
        ring
    _ = Real.cosh s := by rw [qk_sum g hg, qk_mean g hg]; ring
    _ ≤ Real.exp (s ^ 2 / 2) := Real.cosh_le_exp_half_sq s

lemma sum_snoc {N : ℕ} (f : (Fin (N + 1) → HStep E) → ℝ) :
    ∑ h, f h = ∑ h' : Fin N → HStep E, ∑ a : HStep E, f (Fin.snoc h' a) := by
  rw [← (Fin.snocEquiv (fun _ => HStep E)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma ofFn_snoc {N : ℕ} (h' : Fin N → HStep E) (a : HStep E) :
    List.ofFn (Fin.snoc h' a : Fin (N + 1) → HStep E) = List.ofFn h' ++ [a] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma pre_snoc {N : ℕ} (h' : Fin N → HStep E) (a : HStep E) (j : ℕ) (hj : j ≤ N) :
    pre (Fin.snoc h' a : Fin (N + 1) → HStep E) j = pre h' j := by
  unfold pre
  rw [ofFn_snoc, List.take_append_of_le_length (by simpa using hj)]

lemma pre_snoc_last {N : ℕ} (h' : Fin N → HStep E) (a : HStep E) :
    pre (Fin.snoc h' a : Fin (N + 1) → HStep E) N = List.ofFn h' := by
  rw [pre_snoc h' a N le_rfl]
  unfold pre
  rw [List.take_of_length_le (by simp)]

lemma prob_snoc (g : RepGame E) {N : ℕ} (h' : Fin N → HStep E) (a : HStep E) :
    g.prob (Fin.snoc h' a : Fin (N + 1) → HStep E) = g.prob h' * qk g (List.ofFn h') a := by
  rw [prob_eq, prob_eq, Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.val_castSucc, pre_snoc h' a i.val (le_of_lt i.isLt), Fin.snoc_castSucc]
  · rw [Fin.val_last, pre_snoc_last, Fin.snoc_last]

lemma S_snoc (g : RepGame E) {N : ℕ} (h' : Fin N → HStep E) (a : HStep E) :
    ∑ i : Fin (N + 1), dk g (pre (Fin.snoc h' a : Fin (N + 1) → HStep E) i.val)
      ((Fin.snoc h' a : Fin (N + 1) → HStep E) i) =
      ∑ i : Fin N, dk g (pre h' i.val) (h' i) + dk g (List.ofFn h') a := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_castSucc, pre_snoc h' a i.val (le_of_lt i.isLt), Fin.snoc_castSucc]
  · rw [Fin.val_last, pre_snoc_last, Fin.snoc_last]

lemma prob_nonneg (g : RepGame E) (hg : g.Valid) {N : ℕ} (h : Fin N → HStep E) :
    0 ≤ g.prob h := by
  rw [prob_eq]
  exact Finset.prod_nonneg fun i _ => qk_nonneg g hg _ _

lemma mgf_bound (g : RepGame E) (hg : g.Valid) (s : ℝ) (N : ℕ) :
    ∑ h : Fin N → HStep E, g.prob h * Real.exp (s * ∑ i : Fin N, dk g (pre h i.val) (h i)) ≤
      Real.exp (N * (s ^ 2 / 2)) := by
  induction N with
  | zero => simp [prob_eq]
  | succ N ih =>
    rw [sum_snoc]
    calc ∑ h' : Fin N → HStep E, ∑ a : HStep E,
          g.prob (Fin.snoc h' a : Fin (N + 1) → HStep E) *
            Real.exp (s * ∑ i : Fin (N + 1), dk g (pre (Fin.snoc h' a : Fin (N + 1) → HStep E) i.val)
              ((Fin.snoc h' a : Fin (N + 1) → HStep E) i))
        = ∑ h' : Fin N → HStep E, g.prob h' *
            Real.exp (s * ∑ i : Fin N, dk g (pre h' i.val) (h' i)) *
            ∑ a : HStep E, qk g (List.ofFn h') a * Real.exp (s * dk g (List.ofFn h') a) := by
          apply Finset.sum_congr rfl
          intro h' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [prob_snoc, S_snoc, mul_add, Real.exp_add]
          ring
      _ ≤ ∑ h' : Fin N → HStep E, g.prob h' *
            Real.exp (s * ∑ i : Fin N, dk g (pre h' i.val) (h' i)) * Real.exp (s ^ 2 / 2) := by
          apply Finset.sum_le_sum
          intro h' _
          exact mul_le_mul_of_nonneg_left (one_step g hg _ s)
            (mul_nonneg (prob_nonneg g hg h') (Real.exp_pos _).le)
      _ = (∑ h' : Fin N → HStep E, g.prob h' *
            Real.exp (s * ∑ i : Fin N, dk g (pre h' i.val) (h' i))) * Real.exp (s ^ 2 / 2) := by
          rw [Finset.sum_mul]
      _ ≤ Real.exp (N * (s ^ 2 / 2)) * Real.exp (s ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (((N + 1 : ℕ) : ℝ) * (s ^ 2 / 2)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring


lemma phi_snoc (φ : List (HStep E) → HStep E → ℝ) {N : ℕ} (h' : Fin N → HStep E) (a : HStep E) :
    ∑ i : Fin (N + 1), φ (pre (Fin.snoc h' a : Fin (N + 1) → HStep E) i.val)
      ((Fin.snoc h' a : Fin (N + 1) → HStep E) i) =
      ∑ i : Fin N, φ (pre h' i.val) (h' i) + φ (List.ofFn h') a := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_castSucc, pre_snoc h' a i.val (le_of_lt i.isLt), Fin.snoc_castSucc]
  · rw [Fin.val_last, pre_snoc_last, Fin.snoc_last]

/-- The exponential moment of a sum of per-round increments, from a one-round bound. -/
lemma mgf_general (g : RepGame E) (hg : g.Valid) (φ : List (HStep E) → HStep E → ℝ) (c : ℝ)
    (hφ : ∀ τ, ∑ st, qk g τ st * Real.exp (φ τ st) ≤ Real.exp c) (N : ℕ) :
    ∑ h : Fin N → HStep E, g.prob h * Real.exp (∑ i : Fin N, φ (pre h i.val) (h i)) ≤
      Real.exp (N * c) := by
  induction N with
  | zero => simp [prob_eq]
  | succ N ih =>
    rw [sum_snoc]
    calc ∑ h' : Fin N → HStep E, ∑ a : HStep E,
          g.prob (Fin.snoc h' a : Fin (N + 1) → HStep E) *
            Real.exp (∑ i : Fin (N + 1), φ (pre (Fin.snoc h' a : Fin (N + 1) → HStep E) i.val)
              ((Fin.snoc h' a : Fin (N + 1) → HStep E) i))
        = ∑ h' : Fin N → HStep E, g.prob h' *
            Real.exp (∑ i : Fin N, φ (pre h' i.val) (h' i)) *
            ∑ a : HStep E, qk g (List.ofFn h') a * Real.exp (φ (List.ofFn h') a) := by
          apply Finset.sum_congr rfl
          intro h' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [prob_snoc, phi_snoc, Real.exp_add]
          ring
      _ ≤ ∑ h' : Fin N → HStep E, g.prob h' *
            Real.exp (∑ i : Fin N, φ (pre h' i.val) (h' i)) * Real.exp c := by
          apply Finset.sum_le_sum
          intro h' _
          exact mul_le_mul_of_nonneg_left (hφ _)
            (mul_nonneg (prob_nonneg g hg h') (Real.exp_pos _).le)
      _ = (∑ h' : Fin N → HStep E, g.prob h' *
            Real.exp (∑ i : Fin N, φ (pre h' i.val) (h' i))) * Real.exp c := by
          rw [Finset.sum_mul]
      _ ≤ Real.exp (N * c) * Real.exp c :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (((N + 1 : ℕ) : ℝ) * c) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Claim 6, eq. (8). -/
lemma azuma (g : RepGame E) (hg : g.Valid) (N : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    g.P N (fun h => γ * N ≤ ∑ i, Xi h i - ∑ i, g.condX h i) ≤ Real.exp (-(γ ^ 2 * N / 2)) := by
  classical
  unfold RepGame.P
  calc _ ≤ ∑ h : Fin N → HStep E, g.prob h *
          Real.exp (γ * (∑ i : Fin N, dk g (pre h i.val) (h i) - γ * N)) := by
        apply Finset.sum_le_sum
        intro h _
        beta_reduce
        rw [D_eq]
        split_ifs with hev
        · have h1 : 1 ≤ Real.exp (γ * (∑ i : Fin N, dk g (pre h i.val) (h i) - γ * N)) :=
            Real.one_le_exp (mul_nonneg hγ.le (by linarith))
          nlinarith [prob_nonneg g hg h]
        · exact mul_nonneg (prob_nonneg g hg h) (Real.exp_pos _).le
    _ = Real.exp (-(γ * (γ * N))) * ∑ h : Fin N → HStep E, g.prob h *
          Real.exp (∑ i : Fin N, γ * dk g (pre h i.val) (h i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        rw [← Finset.mul_sum, mul_sub, sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ Real.exp (-(γ * (γ * N))) * Real.exp (N * (γ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left
          (mgf_general g hg (fun τ st => γ * dk g τ st) (γ ^ 2 / 2) (fun τ => one_step g hg τ γ) N)
          (Real.exp_pos _).le
    _ = Real.exp (-(γ ^ 2 * N / 2)) := by
        rw [← Real.exp_add]; congr 1; ring

/-! ### The branch coins are fair -/

lemma qk_true_half (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) :
    ∑ e, (qk g τ (true, true, e) + qk g τ (true, false, e)) = 1 / 2 := by
  obtain ⟨hT, hC⟩ := valid_sums g hg τ
  unfold qk
  by_cases ha : abortedH τ
  · simp only [ha, if_true]
    rw [Finset.sum_eq_single (default : E)]
    · split_ifs <;> simp_all
    · intro x _ hx
      split_ifs <;> simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ha, if_false, if_true]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, hC]
    norm_num

lemma qk_false_half (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) :
    ∑ e, (qk g τ (false, true, e) + qk g τ (false, false, e)) = 1 / 2 := by
  obtain ⟨hT, hC⟩ := valid_sums g hg τ
  unfold qk
  by_cases ha : abortedH τ
  · simp only [ha, if_true]
    rw [Finset.sum_eq_single (default : E)]
    · split_ifs <;> simp_all
    · intro x _ hx
      split_ifs <;> simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ha, if_false, Bool.false_eq_true]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, hT]
    norm_num

lemma one_step_branch (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) (σ : ℝ) :
    ∑ st, qk g τ st * Real.exp (-σ * ((if st.1 = true then 1 else 0) - 1 / 2)) ≤
      Real.exp (σ ^ 2 / 8) := by
  rw [sum_step]
  simp only [if_true, Bool.false_eq_true, if_false]
  have key : ∀ e, qk g τ (true, true, e) * Real.exp (-σ * (1 - 1 / 2)) +
      qk g τ (true, false, e) * Real.exp (-σ * (1 - 1 / 2)) +
      qk g τ (false, true, e) * Real.exp (-σ * (0 - 1 / 2)) +
      qk g τ (false, false, e) * Real.exp (-σ * (0 - 1 / 2)) =
      (qk g τ (true, true, e) + qk g τ (true, false, e)) * Real.exp (-(σ / 2)) +
      (qk g τ (false, true, e) + qk g τ (false, false, e)) * Real.exp (σ / 2) := by
    intro e
    have e1 : -σ * (1 - 1 / 2 : ℝ) = -(σ / 2) := by ring
    have e2 : -σ * (0 - 1 / 2 : ℝ) = σ / 2 := by ring
    rw [e1, e2]; ring
  rw [Finset.sum_congr rfl fun e _ => key e, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, qk_true_half g hg, qk_false_half g hg]
  have hc := Real.cosh_le_exp_half_sq (σ / 2)
  rw [Real.cosh_eq] at hc
  have : (σ / 2) ^ 2 / 2 = σ ^ 2 / 8 := by ring
  rw [this] at hc
  have e3 : -(σ / 2) = -(σ / 2) := rfl
  linarith

open Classical in
/-- Chernoff–Hoeffding for the number of check choices. -/
lemma chernoff (g : RepGame E) (hg : g.Valid) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    g.P N (fun h => ((Finset.univ.filter fun i => (h i).1 = true).card : ℝ) < N / 2 - t * N) ≤
      Real.exp (-(2 * t ^ 2 * N)) := by
  unfold RepGame.P
  set σ : ℝ := 4 * t with hσ
  have hσ0 : 0 ≤ σ := by rw [hσ]; linarith
  have hsum : ∀ h : Fin N → HStep E,
      ∑ i : Fin N, -σ * ((if (h i).1 = true then 1 else 0) - 1 / 2) =
        -σ * (((Finset.univ.filter fun i => (h i).1 = true).card : ℝ) - N / 2) := by
    intro h
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc _ ≤ ∑ h : Fin N → HStep E, g.prob h *
          Real.exp (∑ i : Fin N, -σ * ((if (h i).1 = true then 1 else 0) - 1 / 2) - σ * t * N) := by
        apply Finset.sum_le_sum
        intro h _
        beta_reduce
        rw [hsum]
        split_ifs with hev
        · have h1 : 1 ≤ Real.exp (-σ * (((Finset.univ.filter fun i => (h i).1 = true).card : ℝ) -
              N / 2) - σ * t * N) := by
            apply Real.one_le_exp
            nlinarith
          nlinarith [prob_nonneg g hg h]
        · exact mul_nonneg (prob_nonneg g hg h) (Real.exp_pos _).le
    _ = Real.exp (-(σ * t * N)) * ∑ h : Fin N → HStep E, g.prob h *
          Real.exp (∑ i : Fin N, -σ * ((if (h i).1 = true then 1 else 0) - 1 / 2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        rw [sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ Real.exp (-(σ * t * N)) * Real.exp (N * (σ ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left
          (mgf_general g hg (fun τ st => -σ * ((if st.1 = true then 1 else 0) - 1 / 2))
            (σ ^ 2 / 8) (fun τ => one_step_branch g hg τ σ) N)
          (Real.exp_pos _).le
    _ = Real.exp (-(2 * t ^ 2 * N)) := by
        rw [← Real.exp_add]; congr 1; rw [hσ]; ring

/-! ### The counting argument -/

open Classical in
lemma condX_le (g : RepGame E) (hg : g.Valid) {N : ℕ} (c s η : ℝ) (hs : 0 ≤ s) (hΔ : 0 < c - s)
    (h : Fin N → HStep E) (i : Fin N) :
    g.condX h i ≤ (s + (c - s) / 4) / 2 +
      (1 / 2) * (if g.pT (pre h i.val) < 1 - η then 1 else 0) +
      (1 / 2) * (if ¬ abortedH (pre h i.val) ∧ 1 - η ≤ g.pT (pre h i.val) ∧
        s + (c - s) / 4 < g.pC (pre h i.val) then 1 else 0) := by
  obtain ⟨h0, h1⟩ := pC_bounds g hg (pre h i.val)
  have e1 : (0 : ℝ) ≤ (if g.pT (pre h i.val) < 1 - η then 1 else 0) := by
    split_ifs <;> norm_num
  have e2 : (0 : ℝ) ≤ (if ¬ abortedH (pre h i.val) ∧ 1 - η ≤ g.pT (pre h i.val) ∧
      s + (c - s) / 4 < g.pC (pre h i.val) then 1 else 0) := by
    split_ifs <;> norm_num
  unfold RepGame.condX
  by_cases ha : abortedH (pre h i.val)
  · rw [if_pos ha]
    linarith
  · rw [if_neg ha]
    by_cases hT : g.pT (pre h i.val) < 1 - η
    · rw [if_pos hT]
      linarith
    · rw [if_neg hT]
      by_cases hC : s + (c - s) / 4 < g.pC (pre h i.val)
      · rw [if_pos ⟨ha, le_of_not_gt hT, hC⟩]
        linarith
      · rw [if_neg (fun hh => hC hh.2.2)]
        linarith [le_of_not_gt hC]

end Claim7Aux

open Claim7Aux in
/-- **Claim 7** (proof of Theorem 14; arXiv:2602.09282v2, p. 53, PDF 56). In the unconditioned experiment,
`Pr[τ ∈ Good and J < ΔN/12] ≤ e^{−Δ²N/2048} + e^{−Δ²N/512}`, `J` the number of qualifying rounds (9).
(Thresholds `c, s` with `0 ≤ s`, `Δ = c − s > 0`, `(c + s)/2 ≤ 1`.) -/
theorem solution {E : Type} [Fintype E] [Inhabited E] (g : RepGame E) (hg : g.Valid) (N : ℕ) (c s η : ℝ) (hη : 0 < η ∧ η ≤ 1) (hΔ : 0 < c - s) (hs : 0 ≤ s)
    (hcs : s + (c - s) / 2 ≤ 1) :
    g.P N (fun h => g.Good c s η h ∧ (g.J c s η h : ℝ) < (c - s) * N / 12) ≤
      Real.exp (-((c - s) ^ 2 * N / 2048)) + Real.exp (-((c - s) ^ 2 * N / 512)) := by
  classical
  set Δ := c - s with hΔdef
  have hA := azuma g hg N (Δ / 32) (by positivity)
  have hB := chernoff g hg N (Δ / 32) (by positivity)
  have eA : -((Δ / 32) ^ 2 * N / 2) = -(Δ ^ 2 * N / 2048) := by ring
  have eB : -(2 * (Δ / 32) ^ 2 * N) = -(Δ ^ 2 * N / 512) := by ring
  rw [eA] at hA
  rw [eB] at hB
  refine le_trans ?_ (add_le_add hA hB)
  unfold RepGame.P
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h _
  have hp := prob_nonneg g hg h
  by_cases hev : g.Good c s η h ∧ (g.J c s η h : ℝ) < Δ * N / 12
  · rw [if_pos hev]
    by_cases ha : Δ / 32 * N ≤ ∑ i, Xi h i - ∑ i, g.condX h i
    · rw [if_pos ha]
      split_ifs <;> linarith
    · by_cases hb : ((Finset.univ.filter fun i => (h i).1 = true).card : ℝ) < N / 2 - Δ / 32 * N
      · rw [if_pos hb]
        split_ifs <;> linarith
      · exfalso
        obtain ⟨⟨⟨hna, hratio⟩, hgood⟩, hJ⟩ := hev
        push Not at ha hb
        -- the conditional expectations
        set K : ℕ := ⌊Δ * N / 24⌋₊ with hK
        have hKle : (K : ℝ) ≤ Δ * N / 24 := Nat.floor_le (by positivity)
        have hcond : ∑ i, g.condX h i ≤ N * ((s + Δ / 4) / 2) +
            (1 / 2) * ((Finset.univ.filter fun i : Fin N => g.pT (pre h i.val) < 1 - η).card : ℝ) +
            (1 / 2) * (g.J c s η h : ℝ) := by
          calc ∑ i, g.condX h i ≤ ∑ i : Fin N, ((s + Δ / 4) / 2 +
                (1 / 2) * (if g.pT (pre h i.val) < 1 - η then 1 else 0) +
                (1 / 2) * (if ¬ abortedH (pre h i.val) ∧ 1 - η ≤ g.pT (pre h i.val) ∧
                  s + Δ / 4 < g.pC (pre h i.val) then 1 else 0)) :=
                Finset.sum_le_sum fun i _ => condX_le g hg c s η hs hΔ h i
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                  ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                unfold RepGame.J
                rfl
        -- few rounds with low test probability
        have hbad : ((Finset.univ.filter fun i : Fin N => g.pT (pre h i.val) < 1 - η).card : ℝ)
            ≤ K := by
          have hc : (Finset.univ.filter fun i : Fin N => 1 - η ≤ g.pT (pre h i.val)).card +
              (Finset.univ.filter fun i : Fin N => g.pT (pre h i.val) < 1 - η).card = N := by
            rw [add_comm, ← Finset.card_union_of_disjoint]
            · rw [Finset.filter_union_right]
              have : (Finset.univ.filter fun i : Fin N =>
                  g.pT (pre h i.val) < 1 - η ∨ 1 - η ≤ g.pT (pre h i.val)) = Finset.univ := by
                apply Finset.filter_true_of_mem
                intro i _
                exact lt_or_ge _ _
              rw [this, Finset.card_univ, Fintype.card_fin]
            · rw [Finset.disjoint_filter]
              intro i _ h1 h2
              linarith
          have hc' : ((Finset.univ.filter fun i : Fin N => 1 - η ≤ g.pT (pre h i.val)).card : ℝ) +
              ((Finset.univ.filter fun i : Fin N => g.pT (pre h i.val) < 1 - η).card : ℝ) = N := by
            exact_mod_cast hc
          linarith
        -- on an accepted history the `X_i` count accepted checks
        have hX : ∑ i, Xi h i =
            ((Finset.univ.filter fun i : Fin N => (h i).1 = true ∧ (h i).2.1 = true).card : ℝ) := by
          rw [← Finset.sum_boole]
          apply Finset.sum_congr rfl
          intro i _
          unfold Xi
          have hnp : ¬ abortedH (pre h i.val) := by
            rintro ⟨st, hst, h1⟩
            exact hna ⟨st, List.mem_of_mem_take hst, h1⟩
          by_cases hi : (h i).1 = true ∧ (h i).2.1 = true
          · rw [if_pos ⟨hi.1, hi.2, hnp⟩, if_pos hi]
          · rw [if_neg (fun hh => hi ⟨hh.1, hh.2.1⟩), if_neg hi]
        have hcs' : (c + s) / 2 = s + Δ / 2 := by rw [hΔdef]; ring
        rw [hcs'] at hratio
        rw [hX] at ha
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have hsd : 0 ≤ s + Δ / 2 := by linarith
        have p1 : (s + Δ / 2) * (N / 2 - Δ / 32 * N) ≤ (s + Δ / 2) *
            ((Finset.univ.filter fun i => (h i).1 = true).card : ℝ) :=
          mul_le_mul_of_nonneg_left hb hsd
        have p2 : (s + Δ / 2) * (Δ / 32 * N) ≤ Δ / 32 * N :=
          mul_le_of_le_one_left (by positivity) hcs
        nlinarith
  · rw [if_neg hev]
    split_ifs <;> linarith
