-- Prove2me | solution 1 for SparseWinLose.theorem_5_corrected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:55:29.414641+00:00
-- url     : https://prove2.me/submissions/0a558998-6d43-4de9-8f3f-81825695e218

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_39.hex_1d.Def_SparseWinLose_TypeTwoSim

set_option autoImplicit false




open Finset

namespace SparseWinLose.T5Pf

lemma sum3 (f : ℕ → ℝ) (k t : ℕ) : ∑ c ∈ range (3*k+t), f c =
    ∑ j ∈ range k, (f (3*j) + f (3*j+1) + f (3*j+2)) + ∑ s ∈ range t, f (3*k+s) := by
  rw [sum_range_add]; congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3*(k+1) = 3*k+1+1+1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    rw [show 3*k+1+1 = 3*k+2 by ring]; ring

lemma sum4 (f : ℕ → ℝ) (k n : ℕ) : ∑ r ∈ range (4*k+n), f r =
    ∑ i ∈ range k, (f (4*i) + f (4*i+1) + f (4*i+2) + f (4*i+3)) + ∑ r ∈ range n, f (4*k+r) := by
  rw [sum_range_add]; congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4*(k+1) = 4*k+1+1+1+1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    rw [show 4*k+1+1 = 4*k+2 by ring, show 4*k+2+1 = 4*k+3 by ring]; ring

lemma pigeon (f : ℕ → ℝ) (k : ℕ) (c : ℝ) (hc : 0 < c) (hs : c ≤ ∑ j ∈ range k, f j) :
    ∃ j < k, c ≤ k * f j := by
  by_contra hcon; push Not at hcon
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hs; linarith
    · exact h0
  have : ∑ j ∈ range k, (k:ℝ) * f j < ∑ j ∈ range k, c :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun j hj => hcon j (mem_range.1 hj)
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at this
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  nlinarith

lemma exists_pos_of_sum (f : ℕ → ℝ) (n : ℕ) (h : 0 < ∑ i ∈ range n, f i) : ∃ i < n, 0 < f i := by
  by_contra hc; push Not at hc
  have : ∑ i ∈ range n, f i ≤ 0 := sum_nonpos fun i hi => hc i (mem_range.1 hi)
  linarith

/-- the hypotheses of the corrected type two argument, all indices natural numbers -/
structure Hyp (n k t N : ℕ) (ε : ℝ) (a b : ℕ → ℕ → ℝ) (e : ℕ → ℕ → ℕ → ℝ)
    (X Y u v : ℕ → ℝ) : Prop where
  hN : n ≤ N
  hN2 : k + t ≤ N
  ha : ∀ i < n, ∀ j < k + t, a i j = 0 ∨ a i j = 1 ∨ a i j = 2
  he : ∀ i < n, ∀ j < k, (a i j = 0 ∧ e i j 0 = 0 ∧ e i j 1 = 0 ∧ e i j 2 = 0) ∨
      (a i j = 1 ∧ ((e i j 0 = 1 ∧ e i j 1 = 0 ∧ e i j 2 = 0) ∨
        (e i j 0 = 0 ∧ e i j 1 = 1 ∧ e i j 2 = 0) ∨ (e i j 0 = 0 ∧ e i j 1 = 0 ∧ e i j 2 = 1))) ∨
      (a i j = 2 ∧ e i j 0 = 0 ∧ e i j 1 = 1 ∧ e i j 2 = 1)
  hacol : ∀ j < k, ∃ i < n, a i j = 2
  hb0 : ∀ i < n, ∀ j < k + t, 0 ≤ b i j
  hb2 : ∀ i < n, ∀ j < k + t, b i j ≤ 2
  hbrow : ∀ i < n, 1 ≤ ∑ j ∈ range (k + t), b i j
  hX0 : ∀ r, 0 ≤ X r
  hY0 : ∀ c, 0 ≤ Y c
  hXs : ∑ j ∈ range k, (X (3*j) + X (3*j+1) + X (3*j+2)) + ∑ i ∈ range n, X (3*k+i) = 1
  hYs : ∑ j ∈ range k, (Y (4*j) + Y (4*j+1) + Y (4*j+2) + Y (4*j+3)) +
      ∑ s ∈ range t, Y (4*k+s) = 1
  hε0 : 0 ≤ ε
  hε : ε * (N:ℝ) ^ 2 * 200 < 1
  hu0 : ∀ j < k, u (3*j) = Y (4*j) + Y (4*j+3)
  hu1 : ∀ j < k, u (3*j+1) = Y (4*j+1) + Y (4*j+3)
  hu2 : ∀ j < k, u (3*j+2) = Y (4*j+2) + Y (4*j+3)
  hue : ∀ i < n, u (3*k+i) = ∑ j ∈ range k, (e i j 0 * Y (4*j) + e i j 1 * Y (4*j+1) +
      e i j 2 * Y (4*j+2)) + ∑ s ∈ range t, a i (k+s) * Y (4*k+s)
  hv0 : ∀ j < k, v (4*j) = X (3*j+2)
  hv1 : ∀ j < k, v (4*j+1) = X (3*j)
  hv2 : ∀ j < k, v (4*j+2) = X (3*j+1)
  hv3 : ∀ j < k, v (4*j+3) = ∑ i ∈ range n, X (3*k+i) * b i j
  hve : ∀ s < t, v (4*k+s) = ∑ i ∈ range n, X (3*k+i) * b i (k+s)
  hR : ∀ r < 3*k+n, 0 < X r → ∀ r' < 3*k+n, u r' ≤ u r + ε
  hC : ∀ c < 4*k+t, 0 < Y c → ∀ c' < 4*k+t, v c' ≤ v c + ε

/-- the kept part of `y′` (blocks with `P(CB^j_1) ≥ 18ε`) -/
noncomputable def yp (ε : ℝ) (Y : ℕ → ℝ) (j : ℕ) : ℝ :=
  if 18 * ε ≤ Y (4*j) + Y (4*j+1) + Y (4*j+2) then Y (4*j) else 0

/-- `y′` as a function of a natural index -/
noncomputable def ypre (ε : ℝ) (k : ℕ) (Y : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < k then yp ε Y j else Y (4*k + (j - k))

namespace Hyp

variable {n k t N : ℕ} {ε : ℝ} {a b : ℕ → ℕ → ℝ} {e : ℕ → ℕ → ℕ → ℝ} {X Y u v : ℕ → ℝ}
variable (h : Hyp n k t N ε a b e X Y u v)
include h

lemma kt_pos : 1 ≤ k + t := by
  by_contra hc; push Not at hc
  have hk : k = 0 := by omega
  have ht : t = 0 := by omega
  have := h.hYs; simp [hk, ht] at this

lemma one_le_N : (1:ℝ) ≤ N := by
  have := h.kt_pos; have := h.hN2
  exact_mod_cast (show 1 ≤ N by omega)

lemma epsN : ε * N * 200 < 1 := by
  have h1 := h.one_le_N; have := h.hε; have := h.hε0
  nlinarith

lemma eps_le : ε ≤ ε * N := by
  have h1 := h.one_le_N; have := h.hε0; nlinarith

lemma kN : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by have := h.hN2; omega)

lemma sum_v : 1 ≤ ∑ c ∈ range (4*k+t), v c := by
  rw [sum4]
  have e1 : ∑ j ∈ range k, (v (4*j) + v (4*j+1) + v (4*j+2) + v (4*j+3)) =
      ∑ j ∈ range k, (X (3*j) + X (3*j+1) + X (3*j+2))
      + ∑ j ∈ range k, ∑ i ∈ range n, X (3*k+i) * b i j := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [h.hv0 j hj, h.hv1 j hj, h.hv2 j hj, h.hv3 j hj]; ring
  have e2 : ∑ s ∈ range t, v (4*k+s) = ∑ s ∈ range t, ∑ i ∈ range n, X (3*k+i) * b i (k+s) :=
    sum_congr rfl fun s hs => h.hve s (mem_range.1 hs)
  have e3 : ∑ j ∈ range k, ∑ i ∈ range n, X (3*k+i) * b i j +
      ∑ s ∈ range t, ∑ i ∈ range n, X (3*k+i) * b i (k+s) =
      ∑ i ∈ range n, X (3*k+i) * ∑ j ∈ range (k+t), b i j := by
    rw [Finset.sum_comm (s := range k), Finset.sum_comm (s := range t), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_add, mul_add, mul_sum, mul_sum]
  have e4 : ∑ i ∈ range n, X (3*k+i) ≤ ∑ i ∈ range n, X (3*k+i) * ∑ j ∈ range (k+t), b i j :=
    sum_le_sum fun i hi => by
      have := h.hbrow i (mem_range.1 hi); have := h.hX0 (3*k+i); nlinarith
  rw [e1, e2]; linarith [h.hXs]

lemma vlow : ∃ c < 4*k+t, 1 ≤ 4 * N * v c := by
  by_contra hc; push Not at hc
  have hkt := h.kt_pos
  have hL : ((4*k+t : ℕ) : ℝ) ≤ 4 * N := by
    have := h.hN2; exact_mod_cast (show 4*k+t ≤ 4*N by omega)
  have : ∑ c ∈ range (4*k+t), 4 * (N:ℝ) * v c < ∑ c ∈ range (4*k+t), 1 :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun c hc' => hc c (mem_range.1 hc')
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at this
  have := h.sum_v; have := h.one_le_N
  nlinarith

lemma vsupp (c : ℕ) (hc : c < 4*k+t) (hY : 0 < Y c) : 1 ≤ 4 * N * v c + 4 * (ε * N) := by
  obtain ⟨c0, hc0, h0⟩ := h.vlow
  have := h.hC c hc hY c0 hc0
  have := h.one_le_N
  nlinarith

lemma y_zero (c : ℕ) (hc : c < 4*k+t) (hv : v c = 0) : Y c = 0 := by
  by_contra hy
  have hy' : 0 < Y c := lt_of_le_of_ne (h.hY0 _) (Ne.symm hy)
  have := h.vsupp c hc hy'; rw [hv] at this
  have := h.epsN; have := h.hε0; nlinarith

lemma x_zero (r r' : ℕ) (hr : r < 3*k+n) (hr' : r' < 3*k+n) (hu : u r + ε < u r') : X r = 0 := by
  by_contra hx
  have hx' : 0 < X r := lt_of_le_of_ne (h.hX0 _) (Ne.symm hx)
  have := h.hR r hr hx' r' hr'; linarith

/-! The cyclic argument: within a block the three probabilities differ by at most `ε`. -/

lemma c02 {j : ℕ} (hj : j < k) : Y (4*j) ≤ Y (4*j+2) + ε := by
  by_contra hc; push Not at hc
  have hx := h.x_zero (3*j+2) (3*j) (by omega) (by omega) (by rw [h.hu0 j hj, h.hu2 j hj]; linarith)
  have hy := h.y_zero (4*j) (by omega) (by rw [h.hv0 j hj, hx])
  have := h.hY0 (4*j+2); have := h.hε0; linarith

lemma c10 {j : ℕ} (hj : j < k) : Y (4*j+1) ≤ Y (4*j) + ε := by
  by_contra hc; push Not at hc
  have hx := h.x_zero (3*j) (3*j+1) (by omega) (by omega) (by rw [h.hu0 j hj, h.hu1 j hj]; linarith)
  have hy := h.y_zero (4*j+1) (by omega) (by rw [h.hv1 j hj, hx])
  have := h.hY0 (4*j); have := h.hε0; linarith

lemma c21 {j : ℕ} (hj : j < k) : Y (4*j+2) ≤ Y (4*j+1) + ε := by
  by_contra hc; push Not at hc
  have hx := h.x_zero (3*j+1) (3*j+2) (by omega) (by omega) (by rw [h.hu1 j hj, h.hu2 j hj]; linarith)
  have hy := h.y_zero (4*j+2) (by omega) (by rw [h.hv2 j hj, hx])
  have := h.hY0 (4*j+1); have := h.hε0; linarith

lemma c01 {j : ℕ} (hj : j < k) : Y (4*j) ≤ Y (4*j+1) + ε := by
  by_contra hc; push Not at hc
  have hx := h.x_zero (3*j+1) (3*j) (by omega) (by omega) (by rw [h.hu0 j hj, h.hu1 j hj]; linarith)
  have hy := h.y_zero (4*j+2) (by omega) (by rw [h.hv2 j hj, hx])
  have := h.c02 hj; have := h.hY0 (4*j+1); have := h.hε0; linarith

lemma c12 {j : ℕ} (hj : j < k) : Y (4*j+1) ≤ Y (4*j+2) + ε := by
  by_contra hc; push Not at hc
  have hx := h.x_zero (3*j+2) (3*j+1) (by omega) (by omega) (by rw [h.hu1 j hj, h.hu2 j hj]; linarith)
  have hy := h.y_zero (4*j) (by omega) (by rw [h.hv0 j hj, hx])
  have := h.c10 hj; have := h.hY0 (4*j+2); have := h.hε0; linarith

lemma c20 {j : ℕ} (hj : j < k) : Y (4*j+2) ≤ Y (4*j) + ε := by
  by_contra hc; push Not at hc
  have hx := h.x_zero (3*j) (3*j+2) (by omega) (by omega) (by rw [h.hu0 j hj, h.hu2 j hj]; linarith)
  have hy := h.y_zero (4*j+1) (by omega) (by rw [h.hv1 j hj, hx])
  have := h.c21 hj; have := h.hY0 (4*j); have := h.hε0; linarith

/-- Lemma 21 -/
lemma L21 {j : ℕ} (hj : j < k) (hP : 0 < Y (4*j) + Y (4*j+1) + Y (4*j+2)) :
    0 < X (3*j) + X (3*j+1) + X (3*j+2) := by
  by_contra hc; push Not at hc
  have h0 := h.hX0 (3*j); have h1 := h.hX0 (3*j+1); have h2 := h.hX0 (3*j+2)
  have y0 := h.y_zero (4*j) (by omega) (by rw [h.hv0 j hj]; linarith)
  have y1 := h.y_zero (4*j+1) (by omega) (by rw [h.hv1 j hj]; linarith)
  have y2 := h.y_zero (4*j+2) (by omega) (by rw [h.hv2 j hj]; linarith)
  linarith

lemma a_nonneg (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < k + t) : 0 ≤ a i j := by
  rcases h.ha i hi j hj with e | e | e <;> rw [e] <;> norm_num

lemma a_le (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < k + t) : a i j ≤ 2 := by
  rcases h.ha i hi j hj with e | e | e <;> rw [e] <;> norm_num

lemma eterm_bd (i : ℕ) (hi : i < n) {j : ℕ} (hj : j < k) :
    0 ≤ e i j 0 * Y (4*j) + e i j 1 * Y (4*j+1) + e i j 2 * Y (4*j+2) ∧
    e i j 0 * Y (4*j) + e i j 1 * Y (4*j+1) + e i j 2 * Y (4*j+2) ≤
      Y (4*j) + Y (4*j+1) + Y (4*j+2) := by
  have y0 := h.hY0 (4*j); have y1 := h.hY0 (4*j+1); have y2 := h.hY0 (4*j+2)
  rcases h.he i hi j hj with ⟨-, e0, e1, e2⟩ | ⟨-, ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩⟩ |
    ⟨-, e0, e1, e2⟩ <;> rw [e0, e1, e2] <;> constructor <;> linarith

lemma ue_ge (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < k) :
    e i j 0 * Y (4*j) + e i j 1 * Y (4*j+1) + e i j 2 * Y (4*j+2) ≤ u (3*k+i) := by
  rw [h.hue i hi]
  have h1 : e i j 0 * Y (4*j) + e i j 1 * Y (4*j+1) + e i j 2 * Y (4*j+2) ≤
      ∑ j' ∈ range k, (e i j' 0 * Y (4*j') + e i j' 1 * Y (4*j'+1) + e i j' 2 * Y (4*j'+2)) :=
    single_le_sum (f := fun j' => e i j' 0 * Y (4*j') + e i j' 1 * Y (4*j'+1) +
      e i j' 2 * Y (4*j'+2))
      (fun j' hj' => (h.eterm_bd i hi (mem_range.1 hj')).1) (mem_range.2 hj)
  have h2 : 0 ≤ ∑ s ∈ range t, a i (k+s) * Y (4*k+s) :=
    sum_nonneg fun s hs => mul_nonneg (h.a_nonneg i hi (k+s) (by have := mem_range.1 hs; omega))
      (h.hY0 _)
  linarith

/-- Lemma 23 (corrected: the simulated column contains a 2) -/
lemma L23 {j : ℕ} (hj : j < k) (hP : 0 < Y (4*j) + Y (4*j+1) + Y (4*j+2))
    (h18 : 18 * ε ≤ Y (4*j) + Y (4*j+1) + Y (4*j+2)) : 0 < Y (4*j+3) := by
  by_contra hc; push Not at hc
  have hd : Y (4*j+3) = 0 := le_antisymm hc (h.hY0 _)
  have hQ := h.L21 hj hP
  obtain ⟨i, hi, hai⟩ := h.hacol j hj
  have hue := h.ue_ge i hi j hj
  have he2 : e i j 0 = 0 ∧ e i j 1 = 1 ∧ e i j 2 = 1 := by
    rcases h.he i hi j hj with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h0⟩
    · rw [hai] at h0; norm_num at h0
    · rw [hai] at h0; norm_num at h0
    · exact h0
  rw [he2.1, he2.2.1, he2.2.2] at hue
  have a1 := h.c01 hj; have a2 := h.c02 hj; have a3 := h.c10 hj
  have a4 := h.c12 hj; have a5 := h.c20 hj; have a6 := h.c21 hj
  have := h.hε0
  have x0 := h.x_zero (3*j) (3*k+i) (by omega) (by omega) (by rw [h.hu0 j hj]; linarith)
  have x1 := h.x_zero (3*j+1) (3*k+i) (by omega) (by omega) (by rw [h.hu1 j hj]; linarith)
  have x2 := h.x_zero (3*j+2) (3*k+i) (by omega) (by omega) (by rw [h.hu2 j hj]; linarith)
  linarith

lemma vB_le (j : ℕ) (hj : j < k + t) :
    ∑ i ∈ range n, X (3*k+i) * b i j ≤ 2 * ∑ i ∈ range n, X (3*k+i) := by
  rw [mul_sum]; refine sum_le_sum fun i hi => ?_
  have := h.hb2 i (mem_range.1 hi) j hj; have := h.hX0 (3*k+i); nlinarith

/-- Lemma 24 -/
lemma L24 {j : ℕ} (hj : j < k) (hd : 0 < Y (4*j+3)) :
    1 ≤ 16 * N * ∑ i ∈ range n, X (3*k+i) := by
  have := h.vsupp (4*j+3) (by omega) hd
  rw [h.hv3 j hj] at this
  have hb := h.vB_le j (by omega)
  have e := h.epsN; have hN := h.one_le_N
  nlinarith

/-- Lemma 25 -/
lemma L25 : 1 ≤ 16 * N * ∑ i ∈ range n, X (3*k+i) := by
  by_contra hc; push Not at hc
  have e := h.epsN; have hN := h.one_le_N; have := h.hε0
  have hD : ∀ s < t, Y (4*k+s) = 0 := by
    intro s hs; by_contra hy
    have hy' : 0 < Y (4*k+s) := lt_of_le_of_ne (h.hY0 _) (Ne.symm hy)
    have := h.vsupp (4*k+s) (by omega) hy'
    rw [h.hve s hs] at this
    have hb := h.vB_le (k+s) (by omega)
    nlinarith
  have hP3 : ∀ j < k, Y (4*j+3) = 0 := by
    intro j hj; by_contra hy
    have hy' : 0 < Y (4*j+3) := lt_of_le_of_ne (h.hY0 _) (Ne.symm hy)
    have := h.L24 hj hy'; linarith
  have hs : ∑ j ∈ range k, (Y (4*j) + Y (4*j+1) + Y (4*j+2)) = 1 := by
    have := h.hYs
    rw [sum_eq_zero (fun s hs => hD s (mem_range.1 hs)), add_zero] at this
    rw [← this]; refine sum_congr rfl fun j hj => ?_; rw [hP3 j (mem_range.1 hj)]; ring
  obtain ⟨j, hj, hjP⟩ := pigeon (fun j => Y (4*j) + Y (4*j+1) + Y (4*j+2)) k 1 one_pos hs.ge
  have hkN := h.kN
  have hP0 : 0 ≤ Y (4*j) + Y (4*j+1) + Y (4*j+2) := by
    linarith [h.hY0 (4*j), h.hY0 (4*j+1), h.hY0 (4*j+2)]
  have hNP : 1 ≤ N * (Y (4*j) + Y (4*j+1) + Y (4*j+2)) := by nlinarith
  have hPpos : 0 < Y (4*j) + Y (4*j+1) + Y (4*j+2) := by
    by_contra hz; push Not at hz; nlinarith
  have h18 : 18 * ε ≤ Y (4*j) + Y (4*j+1) + Y (4*j+2) := by nlinarith
  have := h.L23 hj hPpos h18
  rw [hP3 j hj] at this; exact lt_irrefl _ this

lemma E_pos : 0 < ∑ i ∈ range n, X (3*k+i) := by
  have := h.L25
  by_contra hc; push Not at hc
  have : 0 ≤ (N:ℝ) := by linarith [h.one_le_N]
  nlinarith

lemma ue_le (i : ℕ) (hi : i < n) :
    u (3*k+i) ≤ 2 * (∑ j ∈ range k, (Y (4*j) + Y (4*j+1) + Y (4*j+2)) +
      ∑ s ∈ range t, Y (4*k+s)) := by
  rw [h.hue i hi, mul_add, mul_sum, mul_sum]
  refine add_le_add (sum_le_sum fun j hj => ?_) (sum_le_sum fun s hs => ?_)
  · have := (h.eterm_bd i hi (mem_range.1 hj)).2
    have := h.hY0 (4*j); have := h.hY0 (4*j+1); have := h.hY0 (4*j+2)
    linarith
  · have hs' := mem_range.1 hs
    have := h.a_le i hi (k+s) (by omega)
    have := h.a_nonneg i hi (k+s) (by omega); have := h.hY0 (4*k+s)
    nlinarith

/-- Lemma 26: `S := ∑_{j<k} P(CB^j_1) + ∑_{s<t} y*_{4k+s}` -/
lemma L26 : 1 ≤ 4 * N * (∑ j ∈ range k, (Y (4*j) + Y (4*j+1) + Y (4*j+2)) +
    ∑ s ∈ range t, Y (4*k+s)) := by
  set S := ∑ j ∈ range k, (Y (4*j) + Y (4*j+1) + Y (4*j+2)) + ∑ s ∈ range t, Y (4*k+s) with hS
  by_contra hc; push Not at hc
  have e := h.epsN; have hN := h.one_le_N; have := h.hε0
  have hS0 : 0 ≤ S := add_nonneg (sum_nonneg fun j _ => add_nonneg (add_nonneg (h.hY0 _)
    (h.hY0 _)) (h.hY0 _)) (sum_nonneg fun s _ => h.hY0 _)
  have hS1 : S ≤ N * S := by nlinarith
  have hP3 : ∑ j ∈ range k, Y (4*j+3) = 1 - S := by
    have := h.hYs
    have e1 : ∑ j ∈ range k, (Y (4*j) + Y (4*j+1) + Y (4*j+2) + Y (4*j+3)) =
        ∑ j ∈ range k, (Y (4*j) + Y (4*j+1) + Y (4*j+2)) + ∑ j ∈ range k, Y (4*j+3) := by
      rw [← sum_add_distrib]
    rw [hS]; linarith
  have hU : (1 - S) ≤ ∑ j ∈ range k, u (3*j) := by
    rw [← hP3]; refine sum_le_sum fun j hj => ?_
    rw [h.hu0 j (mem_range.1 hj)]
    linarith [h.hY0 (4*j)]
  obtain ⟨j, hj, hjU⟩ := pigeon (fun j => u (3*j)) k (1 - S) (by nlinarith) hU
  obtain ⟨i, hi, hX⟩ := exists_pos_of_sum (fun i => X (3*k+i)) n h.E_pos
  have r0 := h.hR (3*k+i) (by omega) hX (3*j) (by omega)
  have hue := h.ue_le i hi
  have hkN := h.kN
  have hU0 : 0 ≤ u (3*j) := by
    rw [h.hu0 j hj]; linarith [h.hY0 (4*j), h.hY0 (4*j+3)]
  have m1 : (k:ℝ) * u (3*j) ≤ N * u (3*j) := mul_le_mul_of_nonneg_right hkN hU0
  have m2 : (N:ℝ) * u (3*j) ≤ N * (2 * S + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

lemma yp_nonneg (j : ℕ) : 0 ≤ yp ε Y j := by
  unfold yp; split_ifs
  · exact h.hY0 _
  · exact le_rfl

lemma yp_ge {j : ℕ} (hj : j < k) :
    Y (4*j) + Y (4*j+1) + Y (4*j+2) - 18 * ε ≤ 3 * yp ε Y j := by
  unfold yp; split_ifs with hk
  · have := h.c10 hj; have := h.c20 hj; have := h.hε0; linarith
  · push Not at hk; linarith

/-- Lemma 27: `T := ∑ y′` -/
lemma L27 : 1 ≤ 24 * N * (∑ j ∈ range k, yp ε Y j + ∑ s ∈ range t, Y (4*k+s)) := by
  have h26 := h.L26
  have e2 := h.hε; have hN := h.one_le_N; have := h.hε0
  have hkN := h.kN
  set S := ∑ j ∈ range k, (Y (4*j) + Y (4*j+1) + Y (4*j+2)) + ∑ s ∈ range t, Y (4*k+s)
  set T := ∑ j ∈ range k, yp ε Y j + ∑ s ∈ range t, Y (4*k+s)
  have h1 : S - 18 * k * ε ≤ 3 * T := by
    have : ∑ j ∈ range k, (Y (4*j) + Y (4*j+1) + Y (4*j+2) - 18 * ε) ≤
        ∑ j ∈ range k, 3 * yp ε Y j :=
      sum_le_sum fun j hj => h.yp_ge (mem_range.1 hj)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at this
    have : 0 ≤ ∑ s ∈ range t, Y (4*k+s) := sum_nonneg fun s _ => h.hY0 _
    simp only [S, T]; nlinarith
  have h2 : (k:ℝ) * ε ≤ N * ε := mul_le_mul_of_nonneg_right hkN this
  have h3 : (N:ℝ) * (S - 18 * k * ε) ≤ N * (3 * T) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : (N:ℝ) * (k * ε) ≤ N * (N * ε) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

lemma T_pos : 0 < ∑ j ∈ range k, yp ε Y j + ∑ s ∈ range t, Y (4*k+s) := by
  have := h.L27; have hN := h.one_le_N
  by_contra hc; push Not at hc; nlinarith

omit h in
lemma ypre_lt {j : ℕ} (hj : j < k) : ypre ε k Y j = yp ε Y j := by
  unfold ypre; rw [if_pos hj]

omit h in
lemma ypre_ge (s : ℕ) : ypre ε k Y (k + s) = Y (4*k+s) := by
  unfold ypre; rw [if_neg (by omega)]; congr 2; omega

lemma ypre_sum : ∑ j ∈ range (k+t), ypre ε k Y j =
    ∑ j ∈ range k, yp ε Y j + ∑ s ∈ range t, Y (4*k+s) := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun j hj => Hyp.ypre_lt (mem_range.1 hj)
  · exact sum_congr rfl fun s _ => Hyp.ypre_ge (k := k) s

/-- Lemma 28 (before dividing by `P(RB_e)`) -/
lemma L28 {j : ℕ} (hj : j < k + t) (hy : 0 < ypre ε k Y j) {j' : ℕ} (hj' : j' < k + t) :
    ∑ i ∈ range n, X (3*k+i) * b i j' ≤ ∑ i ∈ range n, X (3*k+i) * b i j + ε := by
  have hcol : ∀ j < k + t, ∃ c < 4*k+t, v c = ∑ i ∈ range n, X (3*k+i) * b i j ∧
      (0 < ypre ε k Y j → 0 < Y c) := by
    intro j hj
    by_cases hjk : j < k
    · refine ⟨4*j+3, by omega, h.hv3 j hjk, fun hy => ?_⟩
      rw [Hyp.ypre_lt hjk] at hy
      unfold yp at hy
      split_ifs at hy with h18
      · have hP : 0 < Y (4*j) + Y (4*j+1) + Y (4*j+2) := by
          linarith [h.hY0 (4*j+1), h.hY0 (4*j+2)]
        exact h.L23 hjk hP h18
      · exact absurd hy (lt_irrefl _)
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjk)
      refine ⟨4*k+s, by omega, h.hve s (by omega), fun hy => ?_⟩
      rwa [Hyp.ypre_ge (k := k) s] at hy
  obtain ⟨c, hc, hvc, hyc⟩ := hcol j hj
  obtain ⟨c', hc', hvc', -⟩ := hcol j' hj'
  have := h.hC c hc (hyc hy) c' hc'
  rw [hvc, hvc'] at this; exact this

lemma d_bd (i : ℕ) (hi : i < n) {j : ℕ} (hj : j < k) :
    |e i j 0 * Y (4*j) + e i j 1 * Y (4*j+1) + e i j 2 * Y (4*j+2) - a i j * yp ε Y j| ≤
      18 * ε := by
  have := h.hε0
  have y0 := h.hY0 (4*j); have y1 := h.hY0 (4*j+1); have y2 := h.hY0 (4*j+2)
  rw [abs_le]
  unfold yp; split_ifs with h18
  · have a1 := h.c01 hj; have a2 := h.c02 hj; have a3 := h.c10 hj
    have a4 := h.c12 hj; have a5 := h.c20 hj; have a6 := h.c21 hj
    rcases h.he i hi j hj with ⟨ea, e0, e1, e2⟩ | ⟨ea, ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩⟩ |
      ⟨ea, e0, e1, e2⟩ <;> rw [ea, e0, e1, e2] <;> constructor <;> linarith
  · push Not at h18
    have := h.eterm_bd i hi hj
    rw [mul_zero, sub_zero]
    constructor <;> linarith [this.1, this.2]

lemma ue_rowA (i : ℕ) (hi : i < n) :
    |u (3*k+i) - ∑ j ∈ range (k+t), a i j * ypre ε k Y j| ≤ 18 * N * ε := by
  rw [h.hue i hi, sum_range_add]
  have e1 : ∑ s ∈ range t, a i (k + s) * ypre ε k Y (k + s) =
      ∑ s ∈ range t, a i (k+s) * Y (4*k+s) :=
    sum_congr rfl fun s _ => by rw [Hyp.ypre_ge (k := k) s]
  have e2 : ∑ j ∈ range k, a i j * ypre ε k Y j = ∑ j ∈ range k, a i j * yp ε Y j :=
    sum_congr rfl fun j hj => by rw [Hyp.ypre_lt (mem_range.1 hj)]
  rw [e1, e2]
  have : ∑ j ∈ range k, (e i j 0 * Y (4*j) + e i j 1 * Y (4*j+1) + e i j 2 * Y (4*j+2)) +
      ∑ s ∈ range t, a i (k+s) * Y (4*k+s) -
      (∑ j ∈ range k, a i j * yp ε Y j + ∑ s ∈ range t, a i (k+s) * Y (4*k+s)) =
      ∑ j ∈ range k, (e i j 0 * Y (4*j) + e i j 1 * Y (4*j+1) + e i j 2 * Y (4*j+2) -
        a i j * yp ε Y j) := by
    rw [sum_sub_distrib]; ring
  rw [this]
  calc _ ≤ ∑ j ∈ range k, |e i j 0 * Y (4*j) + e i j 1 * Y (4*j+1) + e i j 2 * Y (4*j+2) -
        a i j * yp ε Y j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range k, 18 * ε := sum_le_sum fun j hj => h.d_bd i hi (mem_range.1 hj)
    _ = 18 * k * ε := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ 18 * N * ε := by
      have hkN := h.kN
      have := h.hε0; nlinarith

/-- Lemma 29 (before dividing by `∑ y′`) -/
lemma L29 {i : ℕ} (hi : i < n) (hx : 0 < X (3*k+i)) {i' : ℕ} (hi' : i' < n) :
    ∑ j ∈ range (k+t), a i' j * ypre ε k Y j ≤
      ∑ j ∈ range (k+t), a i j * ypre ε k Y j + 37 * N * ε := by
  have h1 := h.ue_rowA i hi; have h2 := h.ue_rowA i' hi'
  have := h.hR (3*k+i) (by omega) hx (3*k+i') (by omega)
  rw [abs_le] at h1 h2
  have := h.eps_le
  linarith [h1.1, h1.2, h2.1, h2.2]

end Hyp

end SparseWinLose.T5Pf




open Finset

namespace SparseWinLose.T5Pf

open TypeTwo

/-- `simA` with natural-number indices -/
noncomputable def sA (k : ℕ) (a : ℕ → ℕ → ℝ) (e : ℕ → ℕ → ℕ → ℝ) (r c : ℕ) : ℝ :=
  if r < 3 * k then
    (if c < 4 * k ∧ c / 4 = r / 3 then
      (if c % 4 = 3 then 1 else S (r % 3) (c % 4))
    else 0)
  else if c < 4 * k then
    (if c % 4 = 3 then 0 else e (r - 3 * k) (c / 4) (c % 4))
  else a (r - 3 * k) (k + (c - 4 * k))

/-- `simB` with natural-number indices -/
noncomputable def sB (k : ℕ) (b : ℕ → ℕ → ℝ) (r c : ℕ) : ℝ :=
  if r < 3 * k then
    (if c < 4 * k ∧ c / 4 = r / 3 ∧ c % 4 ≠ 3 then T (r % 3) (c % 4)
    else 0)
  else if c < 4 * k then
    (if c % 4 = 3 then b (r - 3 * k) (c / 4) else 0)
  else b (r - 3 * k) (k + (c - 4 * k))

lemma simA_eq {n m : ℕ} (k : ℕ) (A : Fin n → Fin m → ℝ) (r : Fin (3*k+n))
    (c : Fin (4*k+(m-k))) : simA k A r c = sA k (getE A) (enc A) r c := rfl

lemma simB_eq {n m : ℕ} (k : ℕ) (B : Fin n → Fin m → ℝ) (r : Fin (3*k+n))
    (c : Fin (4*k+(m-k))) : simB k B r c = sB k (getE B) r c := rfl

section pointwise
variable (k : ℕ) (a : ℕ → ℕ → ℝ) (e : ℕ → ℕ → ℕ → ℝ)

lemma sA_blk {j' g j f : ℕ} (hj' : j' < k) (hg : g < 3) (hj : j < k) (hf : f < 4) :
    sA k a e (3*j'+g) (4*j+f) = if j = j' then (if f = 3 then 1 else S g f) else 0 := by
  unfold sA
  have h1 : 3*j'+g < 3*k := by omega
  have h2 : 4*j+f < 4*k := by omega
  have h3 : (4*j+f)/4 = j := by omega
  have h4 : (3*j'+g)/3 = j' := by omega
  have h5 : (4*j+f)%4 = f := by omega
  have h6 : (3*j'+g)%3 = g := by omega
  rw [if_pos h1, h3, h4, h5, h6]
  by_cases hjj : j = j'
  · rw [if_pos ⟨h2, hjj⟩, if_pos hjj]
  · rw [if_neg (fun h => hjj h.2), if_neg hjj]

lemma sA_blk_e {j' g s : ℕ} (hj' : j' < k) (hg : g < 3) :
    sA k a e (3*j'+g) (4*k+s) = 0 := by
  unfold sA
  rw [if_pos (by omega), if_neg (by omega)]

lemma sA_e_blk {i j f : ℕ} (hj : j < k) (hf : f < 4) :
    sA k a e (3*k+i) (4*j+f) = if f = 3 then 0 else e i j f := by
  unfold sA
  rw [if_neg (by omega), if_pos (by omega)]
  have h3 : (4*j+f)/4 = j := by omega
  have h5 : (4*j+f)%4 = f := by omega
  have h7 : 3*k+i-3*k = i := by omega
  rw [h3, h5, h7]

lemma sA_e_e (i s : ℕ) : sA k a e (3*k+i) (4*k+s) = a i (k+s) := by
  unfold sA
  rw [if_neg (by omega), if_neg (by omega)]
  have h7 : 3*k+i-3*k = i := by omega
  have h8 : 4*k+s-4*k = s := by omega
  rw [h7, h8]

lemma sB_blk {j' g j f : ℕ} (hj' : j' < k) (hg : g < 3) (hj : j < k) (hf : f < 4) :
    sB k a (3*j'+g) (4*j+f) = if j = j' ∧ f ≠ 3 then T g f else 0 := by
  unfold sB
  have h1 : 3*j'+g < 3*k := by omega
  have h2 : 4*j+f < 4*k := by omega
  have h3 : (4*j+f)/4 = j := by omega
  have h4 : (3*j'+g)/3 = j' := by omega
  have h5 : (4*j+f)%4 = f := by omega
  have h6 : (3*j'+g)%3 = g := by omega
  rw [if_pos h1, h3, h4, h5, h6]
  by_cases hjj : j = j' ∧ f ≠ 3
  · rw [if_pos ⟨h2, hjj.1, hjj.2⟩, if_pos hjj]
  · rw [if_neg (fun h => hjj ⟨h.2.1, h.2.2⟩), if_neg hjj]

lemma sB_blk_e {j' g s : ℕ} (hj' : j' < k) (hg : g < 3) :
    sB k a (3*j'+g) (4*k+s) = 0 := by
  unfold sB
  rw [if_pos (by omega), if_neg (by omega)]

lemma sB_e_blk {i j f : ℕ} (hj : j < k) (hf : f < 4) :
    sB k a (3*k+i) (4*j+f) = if f = 3 then a i j else 0 := by
  unfold sB
  rw [if_neg (by omega), if_pos (by omega)]
  have h3 : (4*j+f)/4 = j := by omega
  have h5 : (4*j+f)%4 = f := by omega
  have h7 : 3*k+i-3*k = i := by omega
  rw [h3, h5, h7]

lemma sB_e_e (i s : ℕ) : sB k a (3*k+i) (4*k+s) = a i (k+s) := by
  unfold sB
  rw [if_neg (by omega), if_neg (by omega)]
  have h7 : 3*k+i-3*k = i := by omega
  have h8 : 4*k+s-4*k = s := by omega
  rw [h7, h8]

end pointwise

section closed
variable (k n t : ℕ) (a b : ℕ → ℕ → ℝ) (e : ℕ → ℕ → ℕ → ℝ) (X Y : ℕ → ℝ)

/-- row payoff of `A′` against `y*` -/
noncomputable def uF (r : ℕ) : ℝ := ∑ c ∈ range (4*k+t), sA k a e r c * Y c

/-- column payoff of `B′` against `x*` -/
noncomputable def vF (c : ℕ) : ℝ := ∑ r ∈ range (3*k+n), X r * sB k b r c

lemma uF_blk {j' g : ℕ} (hj' : j' < k) (hg : g < 3) :
    uF k t a e Y (3*j'+g) = S g 0 * Y (4*j') + S g 1 * Y (4*j'+1) + S g 2 * Y (4*j'+2) +
      Y (4*j'+3) := by
  unfold uF; rw [sum4]
  rw [sum_eq_zero (s := range t) (fun s _ => by rw [sA_blk_e k a e hj' hg, zero_mul]), add_zero]
  rw [sum_congr rfl (g := fun j => if j' = j then
      (S g 0 * Y (4*j') + S g 1 * Y (4*j'+1) + S g 2 * Y (4*j'+2) + Y (4*j'+3)) else 0)]
  · rw [sum_ite_eq, if_pos (mem_range.2 hj')]
  · intro j hj
    have hj := mem_range.1 hj
    have e0 := sA_blk k a e hj' hg hj (show 0 < 4 by norm_num)
    have e1 := sA_blk k a e hj' hg hj (show 1 < 4 by norm_num)
    have e2 := sA_blk k a e hj' hg hj (show 2 < 4 by norm_num)
    have e3 := sA_blk k a e hj' hg hj (show 3 < 4 by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2, e3]
    by_cases hjj : j = j'
    · subst hjj; simp
    · rw [if_neg hjj, if_neg hjj, if_neg hjj, if_neg hjj, if_neg (Ne.symm hjj)]; ring

lemma uF_e {i : ℕ} : uF k t a e Y (3*k+i) = ∑ j ∈ range k, (e i j 0 * Y (4*j) +
      e i j 1 * Y (4*j+1) + e i j 2 * Y (4*j+2)) + ∑ s ∈ range t, a i (k+s) * Y (4*k+s) := by
  unfold uF; rw [sum4]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have e0 := sA_e_blk k a e (i := i) hj (show 0 < 4 by norm_num)
    have e1 := sA_e_blk k a e (i := i) hj (show 1 < 4 by norm_num)
    have e2 := sA_e_blk k a e (i := i) hj (show 2 < 4 by norm_num)
    have e3 := sA_e_blk k a e (i := i) hj (show 3 < 4 by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2, e3]; simp
  · exact sum_congr rfl fun s _ => by rw [sA_e_e]

lemma vF_blk {j f : ℕ} (hj : j < k) (hf : f < 3) :
    vF k n b X (4*j+f) = X (3*j) * T 0 f + X (3*j+1) * T 1 f + X (3*j+2) * T 2 f := by
  unfold vF; rw [sum3]
  rw [sum_eq_zero (s := range n) (fun i _ => by
    rw [sB_e_blk k b hj (by omega), if_neg (by omega), mul_zero]), add_zero]
  rw [sum_congr rfl (g := fun j' => if j = j' then
    (X (3*j) * T 0 f + X (3*j+1) * T 1 f + X (3*j+2) * T 2 f) else 0)]
  · rw [sum_ite_eq, if_pos (mem_range.2 hj)]
  · intro j' hj'
    have hj' := mem_range.1 hj'
    have e0 := sB_blk k b hj' (show 0 < 3 by norm_num) hj (show f < 4 by omega)
    have e1 := sB_blk k b hj' (show 1 < 3 by norm_num) hj (show f < 4 by omega)
    have e2 := sB_blk k b hj' (show 2 < 3 by norm_num) hj (show f < 4 by omega)
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2]
    by_cases hjj : j = j'
    · subst hjj
      rw [if_pos ⟨rfl, by omega⟩, if_pos ⟨rfl, by omega⟩, if_pos ⟨rfl, by omega⟩, if_pos rfl]
    · rw [if_neg (fun h => hjj h.1), if_neg (fun h => hjj h.1), if_neg (fun h => hjj h.1),
        if_neg hjj]; ring

lemma vF_blk3 {j : ℕ} (hj : j < k) :
    vF k n b X (4*j+3) = ∑ i ∈ range n, X (3*k+i) * b i j := by
  unfold vF; rw [sum3]
  rw [sum_eq_zero (s := range k) (fun j' hj' => by
    have hj' := mem_range.1 hj'
    have e0 := sB_blk k b hj' (show 0 < 3 by norm_num) hj (show 3 < 4 by norm_num)
    have e1 := sB_blk k b hj' (show 1 < 3 by norm_num) hj (show 3 < 4 by norm_num)
    have e2 := sB_blk k b hj' (show 2 < 3 by norm_num) hj (show 3 < 4 by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2, if_neg (fun h => h.2 rfl), if_neg (fun h => h.2 rfl),
      if_neg (fun h => h.2 rfl)]
    ring), zero_add]
  exact sum_congr rfl fun i _ => by rw [sB_e_blk k b hj (by norm_num), if_pos rfl]

lemma vF_e {s : ℕ} :
    vF k n b X (4*k+s) = ∑ i ∈ range n, X (3*k+i) * b i (k+s) := by
  unfold vF; rw [sum3]
  rw [sum_eq_zero (s := range k) (fun j' hj' => by
    have hj' := mem_range.1 hj'
    have e0 := sB_blk_e k b (s := s) hj' (show 0 < 3 by norm_num)
    have e1 := sB_blk_e k b (s := s) hj' (show 1 < 3 by norm_num)
    have e2 := sB_blk_e k b (s := s) hj' (show 2 < 3 by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2]; ring), zero_add]
  exact sum_congr rfl fun i _ => by rw [sB_e_e]

end closed

section main

lemma payoff_row' {n m : ℕ} (M : Fin n → Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    payoff M x y = ∑ i, x i * ∑ j, M i j * y j := by
  unfold payoff; refine sum_congr rfl fun i _ => ?_; rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_; ring

lemma payoff_col' {n m : ℕ} (M : Fin n → Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    payoff M x y = ∑ j, y j * ∑ i, x i * M i j := by
  unfold payoff; rw [sum_comm]; refine sum_congr rfl fun j _ => ?_; rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_; ring

lemma sum_single_mul' {L : ℕ} (i : Fin L) (f : Fin L → ℝ) :
    ∑ i', (Pi.single i (1:ℝ) : Fin L → ℝ) i' * f i' = f i := by
  rw [sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp

lemma avg_le' {L : ℕ} (x' : Fin L → ℝ) (hx' : x' ∈ stdSimplex ℝ (Fin L)) (f : Fin L → ℝ) (c : ℝ)
    (h : ∀ i, f i ≤ c) : ∑ i, x' i * f i ≤ c := by
  calc ∑ i, x' i * f i ≤ ∑ i, x' i * c :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx'.1 i)
    _ = c := by rw [← sum_mul, hx'.2, one_mul]

lemma getV_fin {L : ℕ} (v : Fin L → ℝ) (i : Fin L) : getV v i.val = v i := by
  unfold getV; rw [dif_pos i.isLt]

lemma getE_fin {n m : ℕ} (M : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) :
    getE M i.val j.val = M i j := by
  unfold getE; rw [dif_pos ⟨i.isLt, j.isLt⟩]

lemma sum_fin_range {L : ℕ} (v : Fin L → ℝ) : ∑ i, v i = ∑ i ∈ range L, getV v i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => getV v i)]
  exact sum_congr rfl fun i _ => (getV_fin v i).symm

lemma getV_nonneg {L : ℕ} (v : Fin L → ℝ) (h : ∀ i, 0 ≤ v i) (i : ℕ) : 0 ≤ getV v i := by
  unfold getV; split_ifs
  · exact h _
  · exact le_rfl

lemma renorm_mem' {L : ℕ} (v : Fin L → ℝ) (h0 : ∀ i, 0 ≤ v i) (hs : 0 < ∑ i, v i) :
    renorm v ∈ stdSimplex ℝ (Fin L) := by
  refine ⟨fun i => div_nonneg (h0 i) hs.le, ?_⟩
  unfold renorm; rw [← sum_div, div_self hs.ne']

lemma enc_cases {n m : ℕ} (A : Fin n → Fin m → ℝ) (r j : ℕ)
    (hv : getE A r j = 0 ∨ getE A r j = 1 ∨ getE A r j = 2) :
    (getE A r j = 0 ∧ enc A r j 0 = 0 ∧ enc A r j 1 = 0 ∧ enc A r j 2 = 0) ∨
      (getE A r j = 1 ∧ ((enc A r j 0 = 1 ∧ enc A r j 1 = 0 ∧ enc A r j 2 = 0) ∨
        (enc A r j 0 = 0 ∧ enc A r j 1 = 1 ∧ enc A r j 2 = 0) ∨
        (enc A r j 0 = 0 ∧ enc A r j 1 = 0 ∧ enc A r j 2 = 1))) ∨
      (getE A r j = 2 ∧ enc A r j 0 = 0 ∧ enc A r j 1 = 1 ∧ enc A r j 2 = 1) := by
  rcases hv with h | h | h
  · left; refine ⟨h, ?_, ?_, ?_⟩ <;> simp [enc, h]
  · right; left; refine ⟨h, ?_⟩
    simp only [enc, h, show (1:ℝ) ≠ 2 by norm_num, if_false, if_true]
    split_ifs <;> simp_all
  · right; right; refine ⟨h, ?_, ?_, ?_⟩ <;> simp [enc, h]

theorem main : ∀ (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (3 * k + n) → ℝ) (ys : Fin (4 * k + (m - k)) → ℝ),
      (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = 2) →
      (∀ i j, B i j = 0 ∨ (1 ≤ B i j ∧ B i j ≤ 2)) →
      TypeTwo.NonSimpleFirst k A →
      (∀ j : Fin m, j.val < k → ∃ i, A i j = 2) →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (200 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (TypeTwo.simA k A) (TypeTwo.simB k B) xs ys →
      0 < ∑ i, TypeTwo.transXpre k xs i ∧ 0 < ∑ j, TypeTwo.transYpre ε k ys j ∧
        IsEpsWSNE (900 * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (TypeTwo.transX k xs)
          (TypeTwo.transY ε k ys) := by
  intro n m k A B ε xs ys hA hBv hkc h2col hB hε hw
  obtain ⟨hk, -⟩ := hkc
  have ht : k + (m - k) = m := Nat.add_sub_cancel' hk
  set N := max n m with hNdef
  set X : ℕ → ℝ := getV xs with hXdef
  set Y : ℕ → ℝ := getV ys with hYdef
  have hε0 : 0 ≤ ε := by
    obtain ⟨r, hr⟩ : ∃ r, 0 < xs r := by
      by_contra hc; push Not at hc
      have : ∑ r, xs r ≤ 0 := sum_nonpos fun r _ => hc r
      rw [hw.1.2] at this; linarith
    have := hw.2.2.1 r hr (Pi.single r 1) (single_mem_stdSimplex ℝ r); linarith
  have hN1 : (1:ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0] at hε; simp at hε; linarith
    · exact_mod_cast h0
  have hε' : ε * (N:ℝ) ^ 2 * 200 < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hε; linarith
  have hpayR : ∀ r : Fin (3*k+n), payoff (simA k A) (Pi.single r 1) ys =
      uF k (m-k) (getE A) (enc A) Y r.val := by
    intro r
    rw [payoff_row', sum_single_mul']; unfold uF
    rw [← Fin.sum_univ_eq_sum_range (fun c => sA k (getE A) (enc A) r c * Y c)]
    exact sum_congr rfl fun c _ => by rw [hYdef, getV_fin, simA_eq]
  have hpayC : ∀ c : Fin (4*k+(m-k)), payoff (simB k B) xs (Pi.single c 1) =
      vF k n (getE B) X c.val := by
    intro c
    rw [payoff_col', sum_single_mul']; unfold vF
    rw [← Fin.sum_univ_eq_sum_range (fun r => X r * sB k (getE B) r c)]
    exact sum_congr rfl fun r _ => by rw [hXdef, getV_fin, simB_eq]
  have hBval : ∀ r < n, ∀ j < k + (m - k), 0 ≤ getE B r j ∧ getE B r j ≤ 2 := by
    intro r hr j hj
    rw [show r = (⟨r, hr⟩ : Fin n).val from rfl, show j = (⟨j, by omega⟩ : Fin m).val from rfl,
      getE_fin]
    rcases hBv ⟨r, hr⟩ ⟨j, by omega⟩ with e | e
    · rw [e]; norm_num
    · exact ⟨by linarith [e.1], e.2⟩
  have hAval : ∀ i < n, ∀ j < k + (m - k),
      getE A i j = 0 ∨ getE A i j = 1 ∨ getE A i j = 2 := by
    intro i hi j hj
    have := hA ⟨i, hi⟩ ⟨j, by omega⟩; rw [← getE_fin A ⟨i, hi⟩ ⟨j, by omega⟩] at this; exact this
  have hH : Hyp n k (m-k) N ε (getE A) (getE B) (enc A) X Y (uF k (m-k) (getE A) (enc A) Y)
      (vF k n (getE B) X) := {
    hN := le_max_left _ _
    hN2 := by rw [ht]; exact le_max_right _ _
    ha := hAval
    he := fun i hi j hj => enc_cases A i j (hAval i hi j (by omega))
    hacol := fun j hj => by
      obtain ⟨i, hi⟩ := h2col ⟨j, by omega⟩ hj
      exact ⟨i.val, i.isLt, by rw [show j = (⟨j, by omega⟩ : Fin m).val from rfl, getE_fin]; exact hi⟩
    hb0 := fun r hr j hj => (hBval r hr j hj).1
    hb2 := fun r hr j hj => (hBval r hr j hj).2
    hbrow := fun r hr => by
      obtain ⟨j, hj⟩ := hB ⟨r, hr⟩
      rw [ht]
      have hnn : ∀ j' ∈ range m, 0 ≤ getE B r j' := fun j' hj' =>
        (hBval r hr j' (by rw [ht]; exact mem_range.1 hj')).1
      have h1 : getE B r j ≤ ∑ j' ∈ range m, getE B r j' :=
        single_le_sum hnn (mem_range.2 j.isLt)
      have h2 : 1 ≤ getE B r j := by
        rw [show r = (⟨r, hr⟩ : Fin n).val from rfl, getE_fin]
        rcases hBv ⟨r, hr⟩ j with e | e
        · exact absurd e hj
        · exact e.1
      linarith
    hX0 := getV_nonneg xs hw.1.1
    hY0 := getV_nonneg ys hw.2.1.1
    hXs := by rw [← sum3, ← sum_fin_range, hw.1.2]
    hYs := by rw [← sum4, ← sum_fin_range, hw.2.1.2]
    hε0 := hε0
    hε := hε'
    hu0 := fun j hj => by
      have := uF_blk k (m-k) (getE A) (enc A) Y hj (show 0 < 3 by norm_num)
      simp only [Nat.add_zero] at this; rw [this]; simp [S]
    hu1 := fun j hj => by
      rw [uF_blk k (m-k) (getE A) (enc A) Y hj (show 1 < 3 by norm_num)]; simp [S]
    hu2 := fun j hj => by
      rw [uF_blk k (m-k) (getE A) (enc A) Y hj (show 2 < 3 by norm_num)]; simp [S]
    hue := fun i _ => uF_e k (m-k) (getE A) (enc A) Y
    hv0 := fun j hj => by
      have := vF_blk k n (getE B) X hj (show 0 < 3 by norm_num)
      simp only [Nat.add_zero] at this; rw [this]; simp [T]
    hv1 := fun j hj => by
      rw [vF_blk k n (getE B) X hj (show 1 < 3 by norm_num)]; simp [T]
    hv2 := fun j hj => by
      rw [vF_blk k n (getE B) X hj (show 2 < 3 by norm_num)]; simp [T]
    hv3 := fun j hj => vF_blk3 k n (getE B) X hj
    hve := fun s _ => vF_e k n (getE B) X
    hR := fun r hr hx r' hr' => by
      have h1 := hw.2.2.1 ⟨r, hr⟩ (by rw [← getV_fin xs ⟨r, hr⟩]; exact hx) (Pi.single ⟨r', hr'⟩ 1)
        (single_mem_stdSimplex ℝ _)
      rw [hpayR, hpayR] at h1
      exact h1
    hC := fun c hc hy c' hc' => by
      have h1 := hw.2.2.2 ⟨c, hc⟩ (by rw [← getV_fin ys ⟨c, hc⟩]; exact hy) (Pi.single ⟨c', hc'⟩ 1)
        (single_mem_stdSimplex ℝ _)
      rw [hpayC, hpayC] at h1
      exact h1 }
  have sumX : ∑ i, transXpre k xs i = ∑ i ∈ range n, X (3*k+i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => X (3*k+i))]
    refine sum_congr rfl fun i _ => ?_
    unfold transXpre; rw [hXdef]; unfold getV; rw [dif_pos (by omega)]
  have sumY : ∑ j, transYpre ε k ys j = ∑ j ∈ range (k + (m-k)), ypre ε k Y j := by
    rw [ht, ← Fin.sum_univ_eq_sum_range (fun j => ypre ε k Y j)]
    rfl
  have hE := hH.E_pos
  have hE16 := hH.L25
  have hT := hH.T_pos
  have hT24 := hH.L27
  rw [← hH.ypre_sum, ← sumY] at hT hT24
  rw [← sumX] at hE hE16
  refine ⟨hE, hT, renorm_mem' _ (fun i => hw.1.1 _) hE,
    renorm_mem' _ (fun j => ?_) hT, ?_, ?_⟩
  · show 0 ≤ ypre ε k Y j.val
    unfold ypre yp; split_ifs
    · exact getV_nonneg ys hw.2.1.1 _
    · exact le_rfl
    · exact getV_nonneg ys hw.2.1.1 _
  · -- the row player
    intro i hi x' hx'
    have hi' : 0 < X (3*k+i) := by
      have := (div_pos_iff_of_pos_right hE).1 hi
      unfold transXpre at this; rw [hXdef]; unfold getV; rwa [dif_pos (by omega)]
    set Tsum := ∑ j, transYpre ε k ys j
    have hf : ∀ i' : Fin n, ∑ j, A i' j * transY ε k ys j =
        (∑ j ∈ range (k + (m-k)), getE A i' j * ypre ε k Y j) / Tsum := by
      intro i'
      unfold transY renorm
      rw [ht, sum_div, ← Fin.sum_univ_eq_sum_range (fun j => getE A i' j * ypre ε k Y j / Tsum)]
      refine sum_congr rfl fun j _ => ?_
      rw [getE_fin, mul_div_assoc]; rfl
    rw [payoff_row', payoff_row', sum_single_mul']
    refine avg_le' x' hx' _ _ fun i' => ?_
    rw [hf, hf]
    have h29 := hH.L29 i.isLt hi' i'.isLt
    set R' := ∑ j ∈ range (k + (m-k)), getE A i' j * ypre ε k Y j
    set R := ∑ j ∈ range (k + (m-k)), getE A i j * ypre ε k Y j
    have hNε : 0 ≤ 37 * (N:ℝ) * ε := by positivity
    have key : R' ≤ R + 900 * (N:ℝ) ^ 2 * ε * Tsum := by
      have := mul_nonneg hNε (show 0 ≤ 24 * (N:ℝ) * Tsum - 1 by linarith)
      have : 0 ≤ (N:ℝ) ^ 2 * ε * Tsum := by positivity
      nlinarith
    calc R' / Tsum ≤ (R + 900 * (N:ℝ) ^ 2 * ε * Tsum) / Tsum :=
          div_le_div_of_nonneg_right key hT.le
      _ = R / Tsum + 900 * (N:ℝ) ^ 2 * ε := by field_simp
  · -- the column player
    intro j hj y' hy'
    have hj' : 0 < ypre ε k Y j.val := (div_pos_iff_of_pos_right hT).1 hj
    set Esum := ∑ i, transXpre k xs i
    have hg : ∀ j' : Fin m, ∑ i, transX k xs i * B i j' =
        (∑ i ∈ range n, X (3*k+i) * getE B i j') / Esum := by
      intro j'
      unfold transX renorm
      rw [sum_div, ← Fin.sum_univ_eq_sum_range (fun i => X (3*k+i) * getE B i j' / Esum)]
      refine sum_congr rfl fun i _ => ?_
      rw [getE_fin, div_mul_eq_mul_div]
      congr 2
      unfold transXpre; rw [hXdef]; unfold getV; rw [dif_pos (by omega)]
    rw [payoff_col', payoff_col', sum_single_mul']
    refine avg_le' y' hy' _ _ fun j'' => ?_
    rw [hg, hg]
    have h28 := hH.L28 (j := j.val) (by rw [ht]; exact j.isLt) hj' (j' := j''.val)
      (by rw [ht]; exact j''.isLt)
    set R' := ∑ i ∈ range n, X (3*k+i) * getE B i j''
    set R := ∑ i ∈ range n, X (3*k+i) * getE B i j
    have h1 : 1 ≤ 900 * (N:ℝ) ^ 2 * Esum := by nlinarith
    have key : R' ≤ R + 900 * (N:ℝ) ^ 2 * ε * Esum := by
      have := mul_nonneg hε0 (show 0 ≤ 900 * (N:ℝ) ^ 2 * Esum - 1 by linarith)
      nlinarith
    calc R' / Esum ≤ (R + 900 * (N:ℝ) ^ 2 * ε * Esum) / Esum :=
          div_le_div_of_nonneg_right key hE.le
      _ = R / Esum + 900 * (N:ℝ) ^ 2 * ε := by field_simp

end main

end SparseWinLose.T5Pf


open SparseWinLose in
theorem solution : ∀ (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (3 * k + n) → ℝ) (ys : Fin (4 * k + (m - k)) → ℝ),
      (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = 2) →
      (∀ i j, B i j = 0 ∨ (1 ≤ B i j ∧ B i j ≤ 2)) →
      TypeTwo.NonSimpleFirst k A →
      (∀ j : Fin m, j.val < k → ∃ i, A i j = 2) →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (200 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (TypeTwo.simA k A) (TypeTwo.simB k B) xs ys →
      0 < ∑ i, TypeTwo.transXpre k xs i ∧ 0 < ∑ j, TypeTwo.transYpre ε k ys j ∧
        IsEpsWSNE (900 * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (TypeTwo.transX k xs)
          (TypeTwo.transY ε k ys) := SparseWinLose.T5Pf.main
