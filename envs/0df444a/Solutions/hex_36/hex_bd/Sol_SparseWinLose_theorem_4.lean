-- Prove2me | solution 1 for SparseWinLose.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:34:03.814863+00:00
-- url     : https://prove2.me/submissions/8d8a6e88-996b-4f4b-a1cd-77fa30ad40da

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_8e.hex_3a.Def_SparseWinLose_DualSim

set_option autoImplicit false


open Finset

namespace SparseWinLose.T4Pf

lemma sum5 (f : ℕ → ℝ) (k t : ℕ) : ∑ c ∈ range (5*k+t), f c =
    ∑ i ∈ range k, (f (5*i) + f (5*i+1) + f (5*i+2) + f (5*i+3) + f (5*i+4)) +
      ∑ s ∈ range t, f (5*k+s) := by
  rw [sum_range_add]; congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 5*(k+1) = 5*k+1+1+1+1+1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, ih, sum_range_succ]
    rw [show 5*k+1+1 = 5*k+2 by ring, show 5*k+2+1 = 5*k+3 by ring,
      show 5*k+3+1 = 5*k+4 by ring]; ring

lemma sum4 (f : ℕ → ℝ) (k n : ℕ) : ∑ r ∈ range (4*k+n), f r =
    ∑ i ∈ range k, (f (4*i) + f (4*i+1) + f (4*i+2) + f (4*i+3)) + ∑ r ∈ range n, f (4*k+r) := by
  rw [sum_range_add]; congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4*(k+1) = 4*k+1+1+1+1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    rw [show 4*k+1+1 = 4*k+2 by ring, show 4*k+2+1 = 4*k+3 by ring]; ring

lemma sum2 (f : ℕ → ℝ) (k n : ℕ) : ∑ r ∈ range (2*k+n), f r =
    ∑ j ∈ range k, (f (2*j) + f (2*j+1)) + ∑ i ∈ range n, f (2*k+i) := by
  rw [sum_range_add]; congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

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

/-- the three encoded entries of row `r` in block `i` -/
noncomputable def e0 (a : ℕ → ℕ → ℝ) (r i : ℕ) : ℝ := if a r (2*i) = 2 then 2 else 0
noncomputable def e1 (a : ℕ → ℕ → ℝ) (r i : ℕ) : ℝ := if a r (2*i) = 1 then 1 else 0
noncomputable def e2 (a : ℕ → ℕ → ℝ) (r i : ℕ) : ℝ := if a r (2*i+1) = 1 then 1 else 0

/-- the hypotheses of the core argument (Appendix F), with natural-number indices -/
structure Hyp (n k t N : ℕ) (ε : ℝ) (a b : ℕ → ℕ → ℝ) (X Y u v : ℕ → ℝ) : Prop where
  hN : n ≤ N
  hN2 : 2*k + t ≤ N
  hkn : k ≤ n
  ha : ∀ r < n, ∀ j < 2*k + t, a r j = 0 ∨ a r j = 1 ∨ a r j = 2
  ha2 : ∀ i < k, a i (2*i) = 2 ∧ a i (2*i+1) = 2
  ha2u : ∀ r < n, ∀ i < k, r ≠ i → a r (2*i) ≠ 2 ∧ a r (2*i+1) ≠ 2
  hb0 : ∀ r < n, ∀ j < 2*k + t, 0 ≤ b r j
  hb2 : ∀ r < n, ∀ j < 2*k + t, b r j ≤ 2
  hbrow : ∀ r < n, 1 ≤ ∑ j ∈ range (2*k + t), b r j
  hX0 : ∀ r, 0 ≤ X r
  hY0 : ∀ c, 0 ≤ Y c
  hXs : ∑ i ∈ range k, (X (4*i) + X (4*i+1) + X (4*i+2) + X (4*i+3)) +
      ∑ r ∈ range n, X (4*k+r) = 1
  hYs : ∑ i ∈ range k, (Y (5*i) + Y (5*i+1) + Y (5*i+2) + Y (5*i+3) + Y (5*i+4)) +
      ∑ s ∈ range t, Y (5*k+s) = 1
  hε0 : 0 ≤ ε
  hε : ε * (N:ℝ) ^ 2 * 600 < 1
  hu0 : ∀ i < k, u (4*i) = Y (5*i) + Y (5*i+3)
  hu1 : ∀ i < k, u (4*i+1) = Y (5*i+1) + Y (5*i+2) + Y (5*i+3)
  hu2 : ∀ i < k, u (4*i+2) = Y (5*i) + Y (5*i+4)
  hu3 : ∀ i < k, u (4*i+3) = Y (5*i+1) + Y (5*i+2) + Y (5*i+4)
  hue : ∀ r < n, u (4*k+r) = ∑ i ∈ range k, (e0 a r i * Y (5*i) + e1 a r i * Y (5*i+1) +
      e2 a r i * Y (5*i+2)) + ∑ s ∈ range t, a r (2*k+s) * Y (5*k+s)
  hv0 : ∀ i < k, v (5*i) = X (4*i+1) + X (4*i+3)
  hv1 : ∀ i < k, v (5*i+1) = X (4*i)
  hv2 : ∀ i < k, v (5*i+2) = X (4*i+2)
  hv3 : ∀ i < k, v (5*i+3) = ∑ r ∈ range n, X (4*k+r) * b r (2*i)
  hv4 : ∀ i < k, v (5*i+4) = ∑ r ∈ range n, X (4*k+r) * b r (2*i+1)
  hve : ∀ s < t, v (5*k+s) = ∑ r ∈ range n, X (4*k+r) * b r (2*k+s)
  hR : ∀ r < 4*k+n, 0 < X r → ∀ r' < 4*k+n, u r' ≤ u r + ε
  hC : ∀ c < 5*k+t, 0 < Y c → ∀ c' < 5*k+t, v c' ≤ v c + ε

/-- `y″` with natural-number indices -/
noncomputable def ypre (ε : ℝ) (k : ℕ) (Y : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j / 2 < k then
    (let y' := if j % 2 = 0 then Y (5 * (j / 2) + 1) else Y (5 * (j / 2) + 2)
     if y' < 3 * ε then 0 else y')
  else Y (5 * k + (j - 2 * k))

lemma ypre_even (ε : ℝ) (k : ℕ) (Y : ℕ → ℝ) {i : ℕ} (hi : i < k) :
    ypre ε k Y (2*i) = if Y (5*i+1) < 3 * ε then 0 else Y (5*i+1) := by
  unfold ypre
  rw [show 2*i/2 = i by omega, if_pos hi, show 2*i % 2 = 0 by omega, if_pos rfl]

lemma ypre_odd (ε : ℝ) (k : ℕ) (Y : ℕ → ℝ) {i : ℕ} (hi : i < k) :
    ypre ε k Y (2*i+1) = if Y (5*i+2) < 3 * ε then 0 else Y (5*i+2) := by
  unfold ypre
  rw [show (2*i+1)/2 = i by omega, if_pos hi, show (2*i+1) % 2 = 1 by omega,
    if_neg (show ¬ (1:ℕ) = 0 by norm_num)]

lemma ypre_copy (ε : ℝ) (k : ℕ) (Y : ℕ → ℝ) (s : ℕ) :
    ypre ε k Y (2*k+s) = Y (5*k+s) := by
  unfold ypre
  rw [if_neg (by omega), show 2*k+s-2*k = s by omega]

namespace Hyp

variable {n k t N : ℕ} {ε : ℝ} {a b : ℕ → ℕ → ℝ} {X Y u v : ℕ → ℝ}
variable (h : Hyp n k t N ε a b X Y u v)
include h

lemma kt_pos : 1 ≤ k + t := by
  by_contra hc; push Not at hc
  have hk : k = 0 := by omega
  have ht : t = 0 := by omega
  have := h.hYs; simp [hk, ht] at this

lemma one_le_N : (1:ℝ) ≤ N := by
  have := h.kt_pos; have := h.hN2
  exact_mod_cast (show 1 ≤ N by omega)

lemma epsN : ε * N * 600 < 1 := by
  have h1 := h.one_le_N; have := h.hε; have := h.hε0
  nlinarith

lemma eps_le : ε ≤ ε * N := by
  have h1 := h.one_le_N; have := h.hε0; nlinarith

lemma kN : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by have := h.hN2; omega)
lemma k2N : 2 * (k:ℝ) ≤ N := by exact_mod_cast (show 2*k ≤ N by have := h.hN2; omega)

lemma sum_v : 1 ≤ ∑ c ∈ range (5*k+t), v c := by
  rw [sum5]
  have e1 : ∑ i ∈ range k, (v (5*i) + v (5*i+1) + v (5*i+2) + v (5*i+3) + v (5*i+4)) =
      ∑ i ∈ range k, (X (4*i) + X (4*i+1) + X (4*i+2) + X (4*i+3)) +
      ∑ i ∈ range k, (∑ r ∈ range n, X (4*k+r) * b r (2*i) +
        ∑ r ∈ range n, X (4*k+r) * b r (2*i+1)) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [h.hv0 i hi, h.hv1 i hi, h.hv2 i hi, h.hv3 i hi, h.hv4 i hi]; ring
  have e2 : ∑ s ∈ range t, v (5*k+s) = ∑ s ∈ range t, ∑ r ∈ range n, X (4*k+r) * b r (2*k+s) :=
    sum_congr rfl fun s hs => h.hve s (mem_range.1 hs)
  have e3 : ∑ i ∈ range k, (∑ r ∈ range n, X (4*k+r) * b r (2*i) +
        ∑ r ∈ range n, X (4*k+r) * b r (2*i+1)) +
      ∑ s ∈ range t, ∑ r ∈ range n, X (4*k+r) * b r (2*k+s) =
      ∑ r ∈ range n, X (4*k+r) * ∑ j ∈ range (2*k+t), b r j := by
    simp_rw [← sum_add_distrib]
    rw [Finset.sum_comm (s := range k), Finset.sum_comm (s := range t), ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [sum2, mul_add, mul_sum, mul_sum]
    congr 1; refine sum_congr rfl fun i _ => ?_; ring
  have e4 : ∑ r ∈ range n, X (4*k+r) ≤ ∑ r ∈ range n, X (4*k+r) * ∑ j ∈ range (2*k+t), b r j :=
    sum_le_sum fun r hr => by
      have := h.hbrow r (mem_range.1 hr); have := h.hX0 (4*k+r); nlinarith
  rw [e1, e2]; linarith [h.hXs]

lemma vlow : ∃ c < 5*k+t, 1 ≤ 3 * N * v c := by
  by_contra hc; push Not at hc
  have hkt := h.kt_pos
  have hL : ((5*k+t : ℕ) : ℝ) ≤ 3 * N := by
    have := h.hN2; exact_mod_cast (show 5*k+t ≤ 3*N by omega)
  have : ∑ c ∈ range (5*k+t), 3 * (N:ℝ) * v c < ∑ c ∈ range (5*k+t), 1 :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun c hc' => hc c (mem_range.1 hc')
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at this
  have := h.sum_v; have := h.one_le_N
  nlinarith

lemma vsupp (c : ℕ) (hc : c < 5*k+t) (hY : 0 < Y c) : 1 ≤ 3 * N * v c + 3 * (ε * N) := by
  obtain ⟨c0, hc0, h0⟩ := h.vlow
  have := h.hC c hc hY c0 hc0
  have := h.one_le_N
  nlinarith

/-- a played column never has payoff `0` -/
lemma vzero (c : ℕ) (hc : c < 5*k+t) (hv : v c = 0) : Y c = 0 := by
  by_contra hy
  have := h.vsupp c hc (lt_of_le_of_ne (h.hY0 c) (Ne.symm hy))
  rw [hv] at this; have := h.epsN; linarith

lemma xzero_of_gap (r : ℕ) (hr : r < 4*k+n) (r' : ℕ) (hr' : r' < 4*k+n) (hg : u r + ε < u r') :
    X r = 0 := by
  by_contra hx
  have := h.hR r hr (lt_of_le_of_ne (h.hX0 r) (Ne.symm hx)) r' hr'
  linarith

/-- Lemma 31 (upper half) -/
lemma L31a {i : ℕ} (hi : i < k) : Y (5*i) ≤ Y (5*i+1) + Y (5*i+2) + ε := by
  by_contra hc; push Not at hc
  have := h.hε0
  have x1 : X (4*i+1) = 0 := h.xzero_of_gap (4*i+1) (by omega) (4*i) (by omega) (by
    rw [h.hu0 i hi, h.hu1 i hi]; linarith)
  have x3 : X (4*i+3) = 0 := h.xzero_of_gap (4*i+3) (by omega) (4*i+2) (by omega) (by
    rw [h.hu2 i hi, h.hu3 i hi]; linarith)
  have := h.vzero (5*i) (by omega) (by rw [h.hv0 i hi, x1, x3]; ring)
  linarith [h.hY0 (5*i+1), h.hY0 (5*i+2)]

/-- Lemma 31 (lower half) -/
lemma L31b {i : ℕ} (hi : i < k) : Y (5*i+1) + Y (5*i+2) ≤ Y (5*i) + ε := by
  by_contra hc; push Not at hc
  have := h.hε0
  have x0 : X (4*i) = 0 := h.xzero_of_gap (4*i) (by omega) (4*i+1) (by omega) (by
    rw [h.hu0 i hi, h.hu1 i hi]; linarith)
  have x2 : X (4*i+2) = 0 := h.xzero_of_gap (4*i+2) (by omega) (4*i+3) (by omega) (by
    rw [h.hu2 i hi, h.hu3 i hi]; linarith)
  have y1 := h.vzero (5*i+1) (by omega) (by rw [h.hv1 i hi, x0])
  have y2 := h.vzero (5*i+2) (by omega) (by rw [h.hv2 i hi, x2])
  linarith [h.hY0 (5*i)]

omit h in
lemma e_nonneg (r i : ℕ) : 0 ≤ e0 a r i ∧ 0 ≤ e1 a r i ∧ 0 ≤ e2 a r i := by
  unfold e0 e1 e2; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> norm_num

omit h in
lemma e_le (r i : ℕ) : e0 a r i ≤ 2 ∧ e1 a r i ≤ 1 ∧ e2 a r i ≤ 1 := by
  unfold e0 e1 e2; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> norm_num

lemma a_nonneg (r : ℕ) (hr : r < n) (j : ℕ) (hj : j < 2*k + t) : 0 ≤ a r j ∧ a r j ≤ 2 := by
  rcases h.ha r hr j hj with e | e | e <;> rw [e] <;> norm_num

lemma term_nonneg (r i : ℕ) :
    0 ≤ e0 a r i * Y (5*i) + e1 a r i * Y (5*i+1) + e2 a r i * Y (5*i+2) := by
  obtain ⟨h0, h1, h2⟩ := Hyp.e_nonneg r i
  have := h.hY0 (5*i); have := h.hY0 (5*i+1); have := h.hY0 (5*i+2); positivity

lemma ue_ge {i : ℕ} (hi : i < k) : 2 * Y (5*i) ≤ u (4*k+i) := by
  have hin : i < n := lt_of_lt_of_le hi h.hkn
  rw [h.hue i hin]
  have he : e0 a i i = 2 := by unfold e0; rw [if_pos (h.ha2 i hi).1]
  have h1 : e0 a i i * Y (5*i) + e1 a i i * Y (5*i+1) + e2 a i i * Y (5*i+2) ≤
      ∑ i' ∈ range k, (e0 a i i' * Y (5*i') + e1 a i i' * Y (5*i'+1) + e2 a i i' * Y (5*i'+2)) :=
    single_le_sum (f := fun i' => e0 a i i' * Y (5*i') + e1 a i i' * Y (5*i'+1) +
      e2 a i i' * Y (5*i'+2)) (fun i' _ => h.term_nonneg i i') (mem_range.2 hi)
  have h2 : 0 ≤ ∑ s ∈ range t, a i (2*k+s) * Y (5*k+s) :=
    sum_nonneg fun s hs => mul_nonneg (h.a_nonneg i hin (2*k+s) (by
      have := mem_range.1 hs; omega)).1 (h.hY0 _)
  obtain ⟨-, h3, h4⟩ := Hyp.e_nonneg (a := a) i i
  have := h.hY0 (5*i+1); have := h.hY0 (5*i+2)
  rw [he] at h1
  nlinarith

lemma x0_pos {i : ℕ} (hi : i < k) (hy : 0 < Y (5*i+1)) : 0 < X (4*i) := by
  by_contra hx; push Not at hx
  have hx0 : X (4*i) = 0 := le_antisymm hx (h.hX0 _)
  have := h.vzero (5*i+1) (by omega) (by rw [h.hv1 i hi, hx0])
  linarith

lemma x2_pos {i : ℕ} (hi : i < k) (hy : 0 < Y (5*i+2)) : 0 < X (4*i+2) := by
  by_contra hx; push Not at hx
  have hx0 : X (4*i+2) = 0 := le_antisymm hx (h.hX0 _)
  have := h.vzero (5*i+2) (by omega) (by rw [h.hv2 i hi, hx0])
  linarith

/-- Lemma 32, first claim -/
lemma L32a {i : ℕ} (hi : i < k) (hy : 0 < Y (5*i+1)) (h3 : 3 * ε ≤ Y (5*i+1)) :
    0 < Y (5*i+3) := by
  by_contra hc; push Not at hc
  have hc3 : Y (5*i+3) = 0 := le_antisymm hc (h.hY0 _)
  have hx := h.x0_pos hi hy
  have := h.hR (4*i) (by omega) hx (4*k+i) (by have := h.hkn; omega)
  rw [h.hu0 i hi, hc3] at this
  have := h.ue_ge hi
  have := h.L31b hi; have := h.hY0 (5*i+2); have := h.hε0
  linarith

/-- Lemma 32, second claim -/
lemma L32b {i : ℕ} (hi : i < k) (hy : 0 < Y (5*i+2)) (h3 : 3 * ε ≤ Y (5*i+2)) :
    0 < Y (5*i+4) := by
  by_contra hc; push Not at hc
  have hc4 : Y (5*i+4) = 0 := le_antisymm hc (h.hY0 _)
  have hx := h.x2_pos hi hy
  have := h.hR (4*i+2) (by omega) hx (4*k+i) (by have := h.hkn; omega)
  rw [h.hu2 i hi, hc4] at this
  have := h.ue_ge hi
  have := h.L31b hi; have := h.hY0 (5*i+1); have := h.hε0
  linarith

lemma vB_le (j : ℕ) (hj : j < 2*k + t) :
    ∑ r ∈ range n, X (4*k+r) * b r j ≤ 2 * ∑ r ∈ range n, X (4*k+r) := by
  rw [mul_sum]; refine sum_le_sum fun r hr => ?_
  have := h.hb2 r (mem_range.1 hr) j hj; have := h.hX0 (4*k+r); nlinarith

/-- Lemma 35: `P(RB_e) ≥ 1/(8N)` -/
lemma L35 : 1 ≤ 8 * N * ∑ r ∈ range n, X (4*k+r) := by
  by_contra hc; push Not at hc
  have e := h.epsN; have hN := h.one_le_N; have := h.hε0
  set E := ∑ r ∈ range n, X (4*k+r)
  have hdead : ∀ c < 5*k+t, v c ≤ 2 * E → Y c = 0 := by
    intro c hc hv; by_contra hy
    have := h.vsupp c hc (lt_of_le_of_ne (h.hY0 c) (Ne.symm hy))
    nlinarith
  have hD : ∀ s < t, Y (5*k+s) = 0 := fun s hs =>
    hdead _ (by omega) (by rw [h.hve s hs]; exact h.vB_le _ (by omega))
  have h3 : ∀ i < k, Y (5*i+3) = 0 := fun i hi =>
    hdead _ (by omega) (by rw [h.hv3 i hi]; exact h.vB_le _ (by omega))
  have h4 : ∀ i < k, Y (5*i+4) = 0 := fun i hi =>
    hdead _ (by omega) (by rw [h.hv4 i hi]; exact h.vB_le _ (by omega))
  have hs : ∑ i ∈ range k, (Y (5*i) + Y (5*i+1) + Y (5*i+2)) = 1 := by
    have := h.hYs
    rw [sum_eq_zero (fun s hs => hD s (mem_range.1 hs)), add_zero] at this
    rw [← this]; refine sum_congr rfl fun i hi => ?_
    rw [h3 i (mem_range.1 hi), h4 i (mem_range.1 hi)]; ring
  obtain ⟨i, hi, hiP⟩ := pigeon (fun i => Y (5*i) + Y (5*i+1) + Y (5*i+2)) k 1 one_pos hs.ge
  have hkN := h.kN
  have hP0 : 0 ≤ Y (5*i) + Y (5*i+1) + Y (5*i+2) := by
    linarith [h.hY0 (5*i), h.hY0 (5*i+1), h.hY0 (5*i+2)]
  have hNP : 1 ≤ N * (Y (5*i) + Y (5*i+1) + Y (5*i+2)) := by nlinarith
  have la := h.L31a hi
  have y1 := h.hY0 (5*i+1); have y2 := h.hY0 (5*i+2)
  rcases le_total (Y (5*i+2)) (Y (5*i+1)) with hle | hle
  · have hb : 1 ≤ 4 * N * Y (5*i+1) + N * ε := by nlinarith
    have hpos : 0 < Y (5*i+1) := by nlinarith
    have h3e : 3 * ε ≤ Y (5*i+1) := by nlinarith
    have := h.L32a hi hpos h3e; rw [h3 i hi] at this; exact lt_irrefl _ this
  · have hb : 1 ≤ 4 * N * Y (5*i+2) + N * ε := by nlinarith
    have hpos : 0 < Y (5*i+2) := by nlinarith
    have h3e : 3 * ε ≤ Y (5*i+2) := by nlinarith
    have := h.L32b hi hpos h3e; rw [h4 i hi] at this; exact lt_irrefl _ this

lemma E_pos : 0 < ∑ r ∈ range n, X (4*k+r) := by
  have := h.L35
  by_contra hc; push Not at hc
  have : 0 ≤ (N:ℝ) := by linarith [h.one_le_N]
  nlinarith

lemma ue_le (r : ℕ) (hr : r < n) :
    u (4*k+r) ≤ 2 * (∑ i ∈ range k, (Y (5*i) + Y (5*i+1) + Y (5*i+2)) + ∑ s ∈ range t, Y (5*k+s)) := by
  rw [h.hue r hr, mul_add, mul_sum, mul_sum]
  refine add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun s hs => ?_)
  · obtain ⟨h0, h1, h2⟩ := Hyp.e_nonneg (a := a) r i
    obtain ⟨h0', h1', h2'⟩ := Hyp.e_le (a := a) r i
    have := h.hY0 (5*i); have := h.hY0 (5*i+1); have := h.hY0 (5*i+2)
    nlinarith
  · have := h.a_nonneg r hr (2*k+s) (by have := mem_range.1 hs; omega)
    have := h.hY0 (5*k+s)
    nlinarith

/-- Lemma 33 (strengthened): `S′ = ∑ y′ ≥ 1/(16N)` -/
lemma L33 : 1 ≤ 16 * N * (∑ i ∈ range k, (Y (5*i+1) + Y (5*i+2)) + ∑ s ∈ range t, Y (5*k+s)) := by
  set S := ∑ i ∈ range k, (Y (5*i+1) + Y (5*i+2)) + ∑ s ∈ range t, Y (5*k+s) with hS
  by_contra hc; push Not at hc
  have e := h.epsN; have hN := h.one_le_N; have := h.hε0; have hkN := h.kN
  have hS0 : 0 ≤ S := add_nonneg (sum_nonneg fun i _ => add_nonneg (h.hY0 _) (h.hY0 _))
    (sum_nonneg fun s _ => h.hY0 _)
  set P := ∑ i ∈ range k, (Y (5*i) + Y (5*i+1) + Y (5*i+2)) + ∑ s ∈ range t, Y (5*k+s) with hP
  have hPS : P ≤ 2 * S + k * ε := by
    have : ∑ i ∈ range k, (Y (5*i) + Y (5*i+1) + Y (5*i+2)) ≤
        2 * ∑ i ∈ range k, (Y (5*i+1) + Y (5*i+2)) + k * ε := by
      calc _ ≤ ∑ i ∈ range k, (2 * (Y (5*i+1) + Y (5*i+2)) + ε) :=
            sum_le_sum fun i hi => by have := h.L31a (mem_range.1 hi); linarith
        _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
    have : 0 ≤ ∑ s ∈ range t, Y (5*k+s) := sum_nonneg fun s _ => h.hY0 _
    simp only [hP, hS]; nlinarith
  have hM : ∑ i ∈ range k, (Y (5*i+3) + Y (5*i+4)) = 1 - P := by
    have := h.hYs
    have e1 : ∑ i ∈ range k, (Y (5*i) + Y (5*i+1) + Y (5*i+2) + Y (5*i+3) + Y (5*i+4)) =
        ∑ i ∈ range k, (Y (5*i) + Y (5*i+1) + Y (5*i+2)) + ∑ i ∈ range k, (Y (5*i+3) + Y (5*i+4)) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_; ring
    simp only [hP]; linarith
  have hkε : (k:ℝ) * ε ≤ N * ε := mul_le_mul_of_nonneg_right hkN this
  have hP1 : P < 1 / 4 := by nlinarith
  -- some column of `CB_2` or `CB_3` is played, so `RB_e` is played
  obtain ⟨i0, hi0, hi0p⟩ := exists_pos_of_sum (fun i => Y (5*i+3) + Y (5*i+4)) k
    (show 0 < ∑ i ∈ range k, (Y (5*i+3) + Y (5*i+4)) by rw [hM]; linarith)
  have hEpos : 0 < ∑ r ∈ range n, X (4*k+r) := h.E_pos
  obtain ⟨r, hr, hX⟩ := exists_pos_of_sum (fun r => X (4*k+r)) n hEpos
  have hue := h.ue_le r hr
  -- the rows of `RB^i` are good
  have hU : 2 * (1 - P) ≤ ∑ i ∈ range k, (u (4*i) + u (4*i+1) + u (4*i+2) + u (4*i+3)) := by
    rw [← hM, mul_sum]; refine sum_le_sum fun i hi => ?_
    have hi := mem_range.1 hi
    rw [h.hu0 i hi, h.hu1 i hi, h.hu2 i hi, h.hu3 i hi]
    linarith [h.hY0 (5*i), h.hY0 (5*i+1), h.hY0 (5*i+2)]
  obtain ⟨i, hi, hiU⟩ := pigeon (fun i => u (4*i) + u (4*i+1) + u (4*i+2) + u (4*i+3)) k
    (2 * (1 - P)) (by linarith) hU

  have r0 := h.hR (4*k+r) (by omega) hX (4*i) (by omega)
  have r1 := h.hR (4*k+r) (by omega) hX (4*i+1) (by omega)
  have r2 := h.hR (4*k+r) (by omega) hX (4*i+2) (by omega)
  have r3 := h.hR (4*k+r) (by omega) hX (4*i+3) (by omega)
  have hU0 : 0 ≤ u (4*i) + u (4*i+1) + u (4*i+2) + u (4*i+3) := by
    rw [h.hu0 i hi, h.hu1 i hi, h.hu2 i hi, h.hu3 i hi]
    linarith [h.hY0 (5*i), h.hY0 (5*i+1), h.hY0 (5*i+2), h.hY0 (5*i+3), h.hY0 (5*i+4)]
  have m1 : (k:ℝ) * (u (4*i) + u (4*i+1) + u (4*i+2) + u (4*i+3)) ≤
      N * (u (4*i) + u (4*i+1) + u (4*i+2) + u (4*i+3)) := mul_le_mul_of_nonneg_right hkN hU0
  have m2 : (N:ℝ) * (u (4*i) + u (4*i+1) + u (4*i+2) + u (4*i+3)) ≤ N * (4 * (2 * P + ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have m3 : (N:ℝ) * P ≤ N * (2 * S + N * ε) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e2 := h.hε
  nlinarith

lemma ypre_ge_even {i : ℕ} (hi : i < k) : Y (5*i+1) - 3 * ε ≤ ypre ε k Y (2*i) ∧
    ypre ε k Y (2*i) ≤ Y (5*i+1) ∧ 0 ≤ ypre ε k Y (2*i) := by
  rw [ypre_even ε k Y hi]; have := h.hY0 (5*i+1); split_ifs with hc
  · refine ⟨by linarith, this, le_rfl⟩
  · exact ⟨by linarith [h.hε0], le_rfl, this⟩

lemma ypre_ge_odd {i : ℕ} (hi : i < k) : Y (5*i+2) - 3 * ε ≤ ypre ε k Y (2*i+1) ∧
    ypre ε k Y (2*i+1) ≤ Y (5*i+2) ∧ 0 ≤ ypre ε k Y (2*i+1) := by
  rw [ypre_odd ε k Y hi]; have := h.hY0 (5*i+2); split_ifs with hc
  · refine ⟨by linarith, this, le_rfl⟩
  · exact ⟨by linarith [h.hε0], le_rfl, this⟩

lemma ypre_nonneg (j : ℕ) : 0 ≤ ypre ε k Y j := by
  unfold ypre; dsimp only; split_ifs <;> first | exact le_rfl | exact h.hY0 _

omit h in
lemma ypre_sum : ∑ j ∈ range (2*k+t), ypre ε k Y j =
    ∑ i ∈ range k, (ypre ε k Y (2*i) + ypre ε k Y (2*i+1)) + ∑ s ∈ range t, Y (5*k+s) := by
  rw [sum2]; congr 1; exact sum_congr rfl fun s _ => ypre_copy ε k Y s

/-- Lemma 34: `∑ y″ ≥ 1/(20N)` -/
lemma L34 : 1 ≤ 20 * N * ∑ j ∈ range (2*k+t), ypre ε k Y j := by
  rw [Hyp.ypre_sum]
  have h33 := h.L33
  have e2 := h.hε; have hN := h.one_le_N; have := h.hε0; have hkN := h.k2N
  set S := ∑ i ∈ range k, (Y (5*i+1) + Y (5*i+2)) + ∑ s ∈ range t, Y (5*k+s)
  set T := ∑ i ∈ range k, (ypre ε k Y (2*i) + ypre ε k Y (2*i+1)) + ∑ s ∈ range t, Y (5*k+s)
  have h1 : S - 6 * k * ε ≤ T := by
    have : ∑ i ∈ range k, (Y (5*i+1) + Y (5*i+2) - 6 * ε) ≤
        ∑ i ∈ range k, (ypre ε k Y (2*i) + ypre ε k Y (2*i+1)) :=
      sum_le_sum fun i hi => by
        have := (h.ypre_ge_even (mem_range.1 hi)).1; have := (h.ypre_ge_odd (mem_range.1 hi)).1
        linarith
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at this
    simp only [S, T]; nlinarith
  have h2 : 2 * (k:ℝ) * ε ≤ N * ε := mul_le_mul_of_nonneg_right hkN this
  have h3 : (N:ℝ) * (S - 6 * k * ε) ≤ N * T := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : (N:ℝ) * (2 * k * ε) ≤ N * (N * ε) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

lemma T_pos : 0 < ∑ j ∈ range (2*k+t), ypre ε k Y j := by
  have := h.L34; have hN := h.one_le_N
  by_contra hc; push Not at hc; nlinarith

/-- Lemma 36 (before dividing by `P(RB_e)`) -/
lemma L36 {j : ℕ} (hj : j < 2*k + t) (hy : 0 < ypre ε k Y j) {j' : ℕ} (hj' : j' < 2*k + t) :
    ∑ r ∈ range n, X (4*k+r) * b r j' ≤ ∑ r ∈ range n, X (4*k+r) * b r j + ε := by
  have hcol : ∀ j < 2*k + t, ∃ c < 5*k+t, v c = ∑ r ∈ range n, X (4*k+r) * b r j ∧
      (0 < ypre ε k Y j → 0 < Y c) := by
    intro j hj
    by_cases hjk : j < 2*k
    · obtain ⟨i, e | e⟩ : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2, by omega⟩
      · subst e
        have hi : i < k := by omega
        refine ⟨5*i+3, by omega, h.hv3 i hi, fun hy => ?_⟩
        rw [ypre_even ε k Y hi] at hy
        split_ifs at hy with hc
        · exact absurd hy (lt_irrefl _)
        · push Not at hc; exact h.L32a hi hy hc
      · subst e
        have hi : i < k := by omega
        refine ⟨5*i+4, by omega, h.hv4 i hi, fun hy => ?_⟩
        rw [ypre_odd ε k Y hi] at hy
        split_ifs at hy with hc
        · exact absurd hy (lt_irrefl _)
        · push Not at hc; exact h.L32b hi hy hc
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjk)
      refine ⟨5*k+s, by omega, h.hve s (by omega), fun hy => ?_⟩
      rwa [ypre_copy] at hy
  obtain ⟨c, hc, hvc, hyc⟩ := hcol j hj
  obtain ⟨c', hc', hvc', -⟩ := hcol j' hj'
  have := h.hC c hc (hyc hy) c' hc'
  rw [hvc, hvc'] at this; exact this

lemma d_bd (r : ℕ) (hr : r < n) {i : ℕ} (hi : i < k) :
    |e0 a r i * Y (5*i) + e1 a r i * Y (5*i+1) + e2 a r i * Y (5*i+2) -
      (a r (2*i) * ypre ε k Y (2*i) + a r (2*i+1) * ypre ε k Y (2*i+1))| ≤ 14 * ε := by
  obtain ⟨p1, p2, p3⟩ := h.ypre_ge_even hi
  obtain ⟨q1, q2, q3⟩ := h.ypre_ge_odd hi
  have la := h.L31a hi; have lb := h.L31b hi; have := h.hε0
  rw [abs_le]
  by_cases hri : r = i
  · subst hri
    obtain ⟨h1, h2⟩ := h.ha2 r hi
    have : e0 a r r = 2 := by unfold e0; rw [if_pos h1]
    have : e1 a r r = 0 := by unfold e1; rw [if_neg (by rw [h1]; norm_num)]
    have : e2 a r r = 0 := by unfold e2; rw [if_neg (by rw [h2]; norm_num)]
    simp only [*]
    constructor <;> linarith
  · obtain ⟨n1, n2⟩ := h.ha2u r hr i hi hri
    have e0z : e0 a r i = 0 := by unfold e0; rw [if_neg n1]
    have c1 : a r (2*i) = 0 ∨ a r (2*i) = 1 := by
      rcases h.ha r hr (2*i) (by omega) with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd e n1
    have c2 : a r (2*i+1) = 0 ∨ a r (2*i+1) = 1 := by
      rcases h.ha r hr (2*i+1) (by omega) with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd e n2
    rw [e0z]
    unfold e1 e2
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rw [c1, c2] <;> refine ⟨?_, ?_⟩ <;>
      norm_num <;> linarith

lemma ue_rowA (r : ℕ) (hr : r < n) :
    |u (4*k+r) - ∑ j ∈ range (2*k+t), a r j * ypre ε k Y j| ≤ 14 * N * ε := by
  rw [h.hue r hr, sum2]
  have eq1 : ∑ s ∈ range t, a r (2*k+s) * ypre ε k Y (2*k+s) =
      ∑ s ∈ range t, a r (2*k+s) * Y (5*k+s) :=
    sum_congr rfl fun s _ => by rw [ypre_copy]
  rw [eq1]
  have : ∑ i ∈ range k, (e0 a r i * Y (5*i) + e1 a r i * Y (5*i+1) + e2 a r i * Y (5*i+2)) +
      ∑ s ∈ range t, a r (2*k+s) * Y (5*k+s) -
      (∑ i ∈ range k, (a r (2*i) * ypre ε k Y (2*i) + a r (2*i+1) * ypre ε k Y (2*i+1)) +
        ∑ s ∈ range t, a r (2*k+s) * Y (5*k+s)) =
      ∑ i ∈ range k, (e0 a r i * Y (5*i) + e1 a r i * Y (5*i+1) + e2 a r i * Y (5*i+2) -
        (a r (2*i) * ypre ε k Y (2*i) + a r (2*i+1) * ypre ε k Y (2*i+1))) := by
    rw [sum_sub_distrib]; ring
  rw [this]
  calc _ ≤ ∑ i ∈ range k, |e0 a r i * Y (5*i) + e1 a r i * Y (5*i+1) + e2 a r i * Y (5*i+2) -
        (a r (2*i) * ypre ε k Y (2*i) + a r (2*i+1) * ypre ε k Y (2*i+1))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range k, 14 * ε := sum_le_sum fun i hi => h.d_bd r hr (mem_range.1 hi)
    _ = 14 * k * ε := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ 14 * N * ε := by
      have hkN := h.kN; have := h.hε0; nlinarith

/-- Lemma 37 (before dividing by `∑ y″`) -/
lemma L37 {r : ℕ} (hr : r < n) (hx : 0 < X (4*k+r)) {r' : ℕ} (hr' : r' < n) :
    ∑ j ∈ range (2*k+t), a r' j * ypre ε k Y j ≤
      ∑ j ∈ range (2*k+t), a r j * ypre ε k Y j + 29 * N * ε := by
  have h1 := h.ue_rowA r hr; have h2 := h.ue_rowA r' hr'
  have := h.hR (4*k+r) (by omega) hx (4*k+r') (by omega)
  rw [abs_le] at h1 h2
  have := h.eps_le
  linarith [h1.1, h1.2, h2.1, h2.2]

end Hyp

end SparseWinLose.T4Pf



open Finset

namespace SparseWinLose.T4Pf

open Dual

/-- `Dual.simA` with natural-number indices -/
noncomputable def sA (k : ℕ) (a : ℕ → ℕ → ℝ) (r c : ℕ) : ℝ :=
  if r < 4 * k then
    (if c < 5 * k ∧ c / 5 = r / 4 then
      (if c % 5 < 3 then S (r % 2) (c % 5)
       else if c % 5 = 3 then (if r % 4 < 2 then 1 else 0)
       else (if 2 ≤ r % 4 then 1 else 0))
    else 0)
  else if c < 5 * k then
    (if c % 5 = 0 then (if a (r - 4 * k) (2 * (c / 5)) = 2 then 2 else 0)
     else if c % 5 = 1 then (if a (r - 4 * k) (2 * (c / 5)) = 1 then 1 else 0)
     else if c % 5 = 2 then
       (if a (r - 4 * k) (2 * (c / 5) + 1) = 1 then 1 else 0)
     else 0)
  else a (r - 4 * k) (2 * k + (c - 5 * k))

/-- `Dual.simB` with natural-number indices -/
noncomputable def sB (k : ℕ) (b : ℕ → ℕ → ℝ) (r c : ℕ) : ℝ :=
  if r < 4 * k then
    (if c < 5 * k ∧ c / 5 = r / 4 ∧ c % 5 < 3 then
      (if r % 4 < 2 then T1 (r % 2) (c % 5) else T2 (r % 2) (c % 5))
    else 0)
  else if c < 5 * k then
    (if c % 5 = 3 then b (r - 4 * k) (2 * (c / 5))
     else if c % 5 = 4 then b (r - 4 * k) (2 * (c / 5) + 1)
     else 0)
  else b (r - 4 * k) (2 * k + (c - 5 * k))

lemma simA_eq {n m : ℕ} (k : ℕ) (A : Fin n → Fin m → ℝ) (r : Fin (4*k+n))
    (c : Fin (5*k+(m-2*k))) : simA k A r c = sA k (getE A) r c := rfl

lemma simB_eq {n m : ℕ} (k : ℕ) (B : Fin n → Fin m → ℝ) (r : Fin (4*k+n))
    (c : Fin (5*k+(m-2*k))) : simB k B r c = sB k (getE B) r c := rfl

/-- entries of `A′` in the gadget block -/
noncomputable def entA (e f : ℕ) : ℝ :=
  if f < 3 then S (e % 2) f else if f = 3 then (if e < 2 then 1 else 0) else (if 2 ≤ e then 1 else 0)

/-- entries of `B′` in the gadget block -/
noncomputable def entB (e f : ℕ) : ℝ :=
  if f < 3 then (if e < 2 then T1 (e % 2) f else T2 (e % 2) f) else 0

section pointwise
variable (k : ℕ) (a : ℕ → ℕ → ℝ)

lemma sA_blk {i' e i f : ℕ} (hi' : i' < k) (he : e < 4) (hi : i < k) (hf : f < 5) :
    sA k a (4*i'+e) (5*i+f) = if i = i' then entA e f else 0 := by
  unfold sA entA
  rw [if_pos (show 4*i'+e < 4*k by omega), show (5*i+f)/5 = i by omega,
    show (4*i'+e)/4 = i' by omega, show (5*i+f)%5 = f by omega, show (4*i'+e)%2 = e%2 by omega,
    show (4*i'+e)%4 = e by omega]
  by_cases hii : i = i'
  · rw [if_pos ⟨by omega, hii⟩, if_pos hii]
  · rw [if_neg (fun h => hii h.2), if_neg hii]

lemma sA_blk_e {i' e s : ℕ} (hi' : i' < k) (he : e < 4) : sA k a (4*i'+e) (5*k+s) = 0 := by
  unfold sA; rw [if_pos (by omega), if_neg (by omega)]

lemma sA_e_blk {r i f : ℕ} (hi : i < k) (hf : f < 5) :
    sA k a (4*k+r) (5*i+f) = if f = 0 then e0 a r i else if f = 1 then e1 a r i
      else if f = 2 then e2 a r i else 0 := by
  unfold sA e0 e1 e2
  rw [if_neg (by omega), if_pos (by omega), show (5*i+f)/5 = i by omega,
    show (5*i+f)%5 = f by omega, show 4*k+r-4*k = r by omega]

lemma sA_e_e (r s : ℕ) : sA k a (4*k+r) (5*k+s) = a r (2*k+s) := by
  unfold sA; rw [if_neg (by omega), if_neg (by omega), show 4*k+r-4*k = r by omega,
    show 5*k+s-5*k = s by omega]

lemma sB_blk {i' e i f : ℕ} (hi' : i' < k) (he : e < 4) (hi : i < k) (hf : f < 5) :
    sB k a (4*i'+e) (5*i+f) = if i = i' then entB e f else 0 := by
  unfold sB entB
  rw [if_pos (show 4*i'+e < 4*k by omega), show (5*i+f)/5 = i by omega,
    show (4*i'+e)/4 = i' by omega, show (5*i+f)%5 = f by omega, show (4*i'+e)%2 = e%2 by omega,
    show (4*i'+e)%4 = e by omega]
  by_cases hii : i = i'
  · by_cases hf3 : f < 3
    · rw [if_pos ⟨by omega, hii, hf3⟩, if_pos hii, if_pos hf3]
    · rw [if_neg (fun h => hf3 h.2.2), if_pos hii, if_neg hf3]
  · rw [if_neg (fun h => hii h.2.1), if_neg hii]

lemma sB_blk_e {i' e s : ℕ} (hi' : i' < k) (he : e < 4) : sB k a (4*i'+e) (5*k+s) = 0 := by
  unfold sB; rw [if_pos (by omega), if_neg (by omega)]

lemma sB_e_blk {r i f : ℕ} (hi : i < k) (hf : f < 5) :
    sB k a (4*k+r) (5*i+f) = if f = 3 then a r (2*i) else if f = 4 then a r (2*i+1) else 0 := by
  unfold sB
  rw [if_neg (by omega), if_pos (by omega), show (5*i+f)/5 = i by omega,
    show (5*i+f)%5 = f by omega, show 4*k+r-4*k = r by omega]

lemma sB_e_e (r s : ℕ) : sB k a (4*k+r) (5*k+s) = a r (2*k+s) := by
  unfold sB; rw [if_neg (by omega), if_neg (by omega), show 4*k+r-4*k = r by omega,
    show 5*k+s-5*k = s by omega]

end pointwise

section closed
variable (k n t : ℕ) (a b : ℕ → ℕ → ℝ) (X Y : ℕ → ℝ)

/-- row payoff of `A′` against `y*` -/
noncomputable def uF (r : ℕ) : ℝ := ∑ c ∈ range (5*k+t), sA k a r c * Y c

/-- column payoff of `B′` against `x*` -/
noncomputable def vF (c : ℕ) : ℝ := ∑ r ∈ range (4*k+n), X r * sB k b r c

lemma uF_blk {i' e : ℕ} (hi' : i' < k) (he : e < 4) :
    uF k t a Y (4*i'+e) = entA e 0 * Y (5*i') + entA e 1 * Y (5*i'+1) + entA e 2 * Y (5*i'+2) +
      entA e 3 * Y (5*i'+3) + entA e 4 * Y (5*i'+4) := by
  unfold uF; rw [sum5]
  rw [sum_eq_zero (s := range t) (fun s _ => by rw [sA_blk_e k a hi' he, zero_mul]), add_zero]
  rw [sum_congr rfl (g := fun i => if i' = i then (entA e 0 * Y (5*i') + entA e 1 * Y (5*i'+1) +
      entA e 2 * Y (5*i'+2) + entA e 3 * Y (5*i'+3) + entA e 4 * Y (5*i'+4)) else 0)]
  · rw [sum_ite_eq, if_pos (mem_range.2 hi')]
  · intro i hi
    have hi := mem_range.1 hi
    have q0 := sA_blk k a hi' he hi (show 0 < 5 by norm_num)
    simp only [Nat.add_zero] at q0
    rw [q0, sA_blk k a hi' he hi (show 1 < 5 by norm_num), sA_blk k a hi' he hi (show 2 < 5 by norm_num),
      sA_blk k a hi' he hi (show 3 < 5 by norm_num), sA_blk k a hi' he hi (show 4 < 5 by norm_num)]
    by_cases hii : i = i'
    · subst hii; simp
    · simp only [if_neg hii, if_neg (Ne.symm hii)]; ring

lemma uF_e {r : ℕ} : uF k t a Y (4*k+r) = ∑ i ∈ range k, (e0 a r i * Y (5*i) + e1 a r i * Y (5*i+1) +
      e2 a r i * Y (5*i+2)) + ∑ s ∈ range t, a r (2*k+s) * Y (5*k+s) := by
  unfold uF; rw [sum5]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have q0 := sA_e_blk k a (r := r) hi (show 0 < 5 by norm_num)
    simp only [Nat.add_zero] at q0
    rw [q0, sA_e_blk k a hi (show 1 < 5 by norm_num), sA_e_blk k a hi (show 2 < 5 by norm_num),
      sA_e_blk k a hi (show 3 < 5 by norm_num), sA_e_blk k a hi (show 4 < 5 by norm_num)]
    simp
  · exact sum_congr rfl fun s _ => by rw [sA_e_e]

lemma vF_blk {i f : ℕ} (hi : i < k) (hf : f < 3) :
    vF k n b X (5*i+f) = X (4*i) * entB 0 f + X (4*i+1) * entB 1 f + X (4*i+2) * entB 2 f +
      X (4*i+3) * entB 3 f := by
  unfold vF; rw [sum4]
  rw [sum_eq_zero (s := range n) (fun r _ => by
    rw [sB_e_blk k b hi (by omega), if_neg (by omega), if_neg (by omega), mul_zero]), add_zero]
  rw [sum_congr rfl (g := fun i' => if i = i' then (X (4*i) * entB 0 f + X (4*i+1) * entB 1 f +
      X (4*i+2) * entB 2 f + X (4*i+3) * entB 3 f) else 0)]
  · rw [sum_ite_eq, if_pos (mem_range.2 hi)]
  · intro i' hi'
    have hi' := mem_range.1 hi'
    have q0 := sB_blk k b hi' (show 0 < 4 by norm_num) hi (show f < 5 by omega)
    simp only [Nat.add_zero] at q0
    rw [q0, sB_blk k b hi' (show 1 < 4 by norm_num) hi (show f < 5 by omega),
      sB_blk k b hi' (show 2 < 4 by norm_num) hi (show f < 5 by omega),
      sB_blk k b hi' (show 3 < 4 by norm_num) hi (show f < 5 by omega)]
    by_cases hii : i = i'
    · subst hii; simp
    · simp only [if_neg hii, if_neg hii]; ring

lemma vF_blk34 {i f : ℕ} (hi : i < k) (hf3 : 3 ≤ f) (hf : f < 5) :
    vF k n b X (5*i+f) = ∑ r ∈ range n, X (4*k+r) * (if f = 3 then b r (2*i) else b r (2*i+1)) := by
  unfold vF; rw [sum4]
  rw [sum_eq_zero (s := range k) (fun i' hi' => by
    have hi' := mem_range.1 hi'
    have q0 := sB_blk k b hi' (show 0 < 4 by norm_num) hi hf
    simp only [Nat.add_zero] at q0
    rw [q0, sB_blk k b hi' (show 1 < 4 by norm_num) hi hf, sB_blk k b hi' (show 2 < 4 by norm_num) hi hf,
      sB_blk k b hi' (show 3 < 4 by norm_num) hi hf]
    unfold entB; simp only [if_neg (show ¬ f < 3 by omega)]; simp), zero_add]
  refine sum_congr rfl fun r _ => ?_
  rw [sB_e_blk k b hi hf]
  by_cases h3 : f = 3
  · rw [if_pos h3, if_pos h3]
  · rw [if_neg h3, if_neg h3, if_pos (by omega)]

lemma vF_e {s : ℕ} :
    vF k n b X (5*k+s) = ∑ r ∈ range n, X (4*k+r) * b r (2*k+s) := by
  unfold vF; rw [sum4]
  rw [sum_eq_zero (s := range k) (fun i' hi' => by
    have hi' := mem_range.1 hi'
    have q0 := sB_blk_e k b (s := s) hi' (show 0 < 4 by norm_num)
    simp only [Nat.add_zero] at q0
    rw [q0, sB_blk_e k b hi' (show 1 < 4 by norm_num), sB_blk_e k b hi' (show 2 < 4 by norm_num),
      sB_blk_e k b hi' (show 3 < 4 by norm_num)]; ring), zero_add]
  exact sum_congr rfl fun r _ => by rw [sB_e_e]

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

lemma cnt_unique {L : ℕ} (v : Fin L → ℝ) (S : Set ℝ) (h : cnt v S ≤ 1) {i j : Fin L}
    (hi : v i ∈ S) (hj : v j ∈ S) : i = j := by
  by_contra hij
  unfold cnt at h
  classical
  have : ({i, j} : Finset (Fin L)) ⊆ univ.filter (fun r => v r ∈ S) := by
    intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [hi, hj]
  have := card_le_card this
  rw [card_pair hij] at this
  have h' : (univ.filter (fun r => v r ∈ S)).card ≤ 1 := by convert h
  omega

theorem main : ∃ C : ℝ, ∀ (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (4 * k + n) → ℝ) (ys : Fin (5 * k + (m - 2 * k)) → ℝ),
      IsStage2Game A B →
      Dual.TwoTwosFirst k A →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (600 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (Dual.simA k A) (Dual.simB k B) xs ys →
      0 < ∑ i, Dual.transXpre k xs i ∧ 0 < ∑ j, Dual.transYpre ε k ys j ∧
        IsEpsWSNE (C * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (Dual.transX k xs)
          (Dual.transY ε k ys) := by
  refine ⟨600, ?_⟩
  intro n m k A B ε xs ys hst htt hB hε hw
  have hA : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = 2 := by
    intro i j; have := (hst.1.1 j).1 i; simpa using this
  have hBv : ∀ i j, B i j = 0 ∨ B i j = 1 ∨ B i j = 2 := by
    intro i j; have := (hst.2.1 i).1 j; simpa [tr] using this
  obtain ⟨hkn, h2k, -, h22⟩ := htt
  have ht : 2 * k + (m - 2 * k) = m := Nat.add_sub_cancel' h2k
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
  have hε' : ε * (N:ℝ) ^ 2 * 600 < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hε; linarith
  have hpayR : ∀ r : Fin (4*k+n), payoff (simA k A) (Pi.single r 1) ys =
      uF k (m-2*k) (getE A) Y r.val := by
    intro r
    rw [payoff_row', sum_single_mul']; unfold uF
    rw [← Fin.sum_univ_eq_sum_range (fun c => sA k (getE A) r c * Y c)]
    exact sum_congr rfl fun c _ => by rw [hYdef, getV_fin, simA_eq]
  have hpayC : ∀ c : Fin (5*k+(m-2*k)), payoff (simB k B) xs (Pi.single c 1) =
      vF k n (getE B) X c.val := by
    intro c
    rw [payoff_col', sum_single_mul']; unfold vF
    rw [← Fin.sum_univ_eq_sum_range (fun r => X r * sB k (getE B) r c)]
    exact sum_congr rfl fun r _ => by rw [hXdef, getV_fin, simB_eq]
  have hBval : ∀ r < n, ∀ j < 2 * k + (m - 2 * k), 0 ≤ getE B r j ∧ getE B r j ≤ 2 := by
    intro r hr j hj
    rw [show r = (⟨r, hr⟩ : Fin n).val from rfl, show j = (⟨j, by omega⟩ : Fin m).val from rfl,
      getE_fin]
    rcases hBv ⟨r, hr⟩ ⟨j, by omega⟩ with e | e | e <;> rw [e] <;> norm_num
  have hH : Hyp n k (m-2*k) N ε (getE A) (getE B) X Y (uF k (m-2*k) (getE A) Y)
      (vF k n (getE B) X) := {
    hN := le_max_left _ _
    hN2 := by rw [ht]; exact le_max_right _ _
    hkn := hkn
    ha := fun r hr j hj => by
      have := hA ⟨r, hr⟩ ⟨j, by omega⟩; rw [← getE_fin A ⟨r, hr⟩ ⟨j, by omega⟩] at this; exact this
    ha2 := fun i hi => h22 ⟨i, by omega⟩ hi
    ha2u := fun r hr i hi hri => by
      obtain ⟨g1, g2⟩ := h22 ⟨i, by omega⟩ hi
      have c1 := (hst.1.1 ⟨2*i, by omega⟩).2.2
      have c2 := (hst.1.1 ⟨2*i+1, by omega⟩).2.2
      constructor
      · intro hr2
        have hu := cnt_unique _ _ c1 (i := ⟨r, hr⟩) (j := ⟨i, by omega⟩)
          (by rw [← getE_fin A ⟨r, hr⟩ ⟨2*i, by omega⟩] at *; simpa using hr2)
          (by rw [← getE_fin A ⟨i, by omega⟩ ⟨2*i, by omega⟩]; simpa using g1)
        exact hri (congrArg Fin.val hu)
      · intro hr2
        have hu := cnt_unique _ _ c2 (i := ⟨r, hr⟩) (j := ⟨i, by omega⟩)
          (by rw [← getE_fin A ⟨r, hr⟩ ⟨2*i+1, by omega⟩] at *; simpa using hr2)
          (by rw [← getE_fin A ⟨i, by omega⟩ ⟨2*i+1, by omega⟩]; simpa using g2)
        exact hri (congrArg Fin.val hu)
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
        rcases hBv ⟨r, hr⟩ j with e | e | e <;> rw [e] at hj ⊢ <;> first | exact absurd rfl hj | norm_num
      linarith
    hX0 := getV_nonneg xs hw.1.1
    hY0 := getV_nonneg ys hw.2.1.1
    hXs := by rw [← sum4, ← sum_fin_range, hw.1.2]
    hYs := by rw [← sum5, ← sum_fin_range, hw.2.1.2]
    hε0 := hε0
    hε := hε'
    hu0 := fun i hi => by
      have := uF_blk k (m-2*k) (getE A) Y hi (show 0 < 4 by norm_num)
      simp only [Nat.add_zero] at this; rw [this]; simp [entA, S]
    hu1 := fun i hi => by
      rw [uF_blk k (m-2*k) (getE A) Y hi (show 1 < 4 by norm_num)]; simp [entA, S]
    hu2 := fun i hi => by
      rw [uF_blk k (m-2*k) (getE A) Y hi (show 2 < 4 by norm_num)]; simp [entA, S]
    hu3 := fun i hi => by
      rw [uF_blk k (m-2*k) (getE A) Y hi (show 3 < 4 by norm_num)]; simp [entA, S]
    hue := fun r _ => uF_e k (m-2*k) (getE A) Y
    hv0 := fun i hi => by
      have := vF_blk k n (getE B) X hi (show 0 < 3 by norm_num)
      simp only [Nat.add_zero] at this; rw [this]; simp [entB, T1, T2]
    hv1 := fun i hi => by
      rw [vF_blk k n (getE B) X hi (show 1 < 3 by norm_num)]; simp [entB, T1, T2]
    hv2 := fun i hi => by
      rw [vF_blk k n (getE B) X hi (show 2 < 3 by norm_num)]; simp [entB, T1, T2]
    hv3 := fun i hi => by
      rw [vF_blk34 k n (getE B) X hi (by norm_num) (by norm_num)]; simp
    hv4 := fun i hi => by
      rw [vF_blk34 k n (getE B) X hi (by norm_num) (by norm_num)]; simp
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
  have sumX : ∑ i, transXpre k xs i = ∑ i ∈ range n, X (4*k+i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => X (4*k+i))]
    refine sum_congr rfl fun i _ => ?_
    unfold transXpre; rw [hXdef]; unfold getV; rw [dif_pos (by omega)]
  have sumY : ∑ j, transYpre ε k ys j = ∑ j ∈ range (2 * k + (m-2*k)), ypre ε k Y j := by
    rw [ht, ← Fin.sum_univ_eq_sum_range (fun j => ypre ε k Y j)]
    rfl
  have hE := hH.E_pos
  have hE8 := hH.L35
  have hT := hH.T_pos
  have hT20 := hH.L34
  rw [← sumY] at hT hT20
  rw [← sumX] at hE hE8
  refine ⟨hE, hT, renorm_mem' _ (fun i => hw.1.1 _) hE,
    renorm_mem' _ (fun j => hH.ypre_nonneg j.val) hT, ?_, ?_⟩
  · intro i hi x' hx'
    have hi' : 0 < X (4*k+i) := by
      have := (div_pos_iff_of_pos_right hE).1 hi
      unfold transXpre at this; rw [hXdef]; unfold getV; rwa [dif_pos (by omega)]
    set Tsum := ∑ j, transYpre ε k ys j
    have hf : ∀ i' : Fin n, ∑ j, A i' j * transY ε k ys j =
        (∑ j ∈ range (2 * k + (m-2*k)), getE A i' j * ypre ε k Y j) / Tsum := by
      intro i'
      unfold transY renorm
      rw [ht, sum_div, ← Fin.sum_univ_eq_sum_range (fun j => getE A i' j * ypre ε k Y j / Tsum)]
      refine sum_congr rfl fun j _ => ?_
      rw [getE_fin, mul_div_assoc]; rfl
    rw [payoff_row', payoff_row', sum_single_mul']
    refine avg_le' x' hx' _ _ fun i' => ?_
    rw [hf, hf]
    have h37 := hH.L37 i.isLt hi' i'.isLt
    set R' := ∑ j ∈ range (2 * k + (m-2*k)), getE A i' j * ypre ε k Y j
    set R := ∑ j ∈ range (2 * k + (m-2*k)), getE A i j * ypre ε k Y j
    have hNε : 0 ≤ 29 * (N:ℝ) * ε := by positivity
    have key : R' ≤ R + 600 * (N:ℝ) ^ 2 * ε * Tsum := by
      have := mul_nonneg hNε (show 0 ≤ 20 * (N:ℝ) * Tsum - 1 by linarith)
      nlinarith
    calc R' / Tsum ≤ (R + 600 * (N:ℝ) ^ 2 * ε * Tsum) / Tsum :=
          div_le_div_of_nonneg_right key hT.le
      _ = R / Tsum + 600 * (N:ℝ) ^ 2 * ε := by field_simp
  · intro j hj y' hy'
    have hj' : 0 < ypre ε k Y j.val := (div_pos_iff_of_pos_right hT).1 hj
    set Esum := ∑ i, transXpre k xs i
    have hg : ∀ j' : Fin m, ∑ i, transX k xs i * B i j' =
        (∑ i ∈ range n, X (4*k+i) * getE B i j') / Esum := by
      intro j'
      unfold transX renorm
      rw [sum_div, ← Fin.sum_univ_eq_sum_range (fun i => X (4*k+i) * getE B i j' / Esum)]
      refine sum_congr rfl fun i _ => ?_
      rw [getE_fin, div_mul_eq_mul_div]
      congr 2
      unfold transXpre; rw [hXdef]; unfold getV; rw [dif_pos (by omega)]
    rw [payoff_col', payoff_col', sum_single_mul']
    refine avg_le' y' hy' _ _ fun j'' => ?_
    rw [hg, hg]
    have h36 := hH.L36 (j := j.val) (by rw [ht]; exact j.isLt) hj' (j' := j''.val)
      (by rw [ht]; exact j''.isLt)
    set R' := ∑ i ∈ range n, X (4*k+i) * getE B i j''
    set R := ∑ i ∈ range n, X (4*k+i) * getE B i j
    have h1 : 1 ≤ 600 * (N:ℝ) ^ 2 * Esum := by nlinarith
    have key : R' ≤ R + 600 * (N:ℝ) ^ 2 * ε * Esum := by
      have := mul_nonneg hε0 (show 0 ≤ 600 * (N:ℝ) ^ 2 * Esum - 1 by linarith)
      nlinarith
    calc R' / Esum ≤ (R + 600 * (N:ℝ) ^ 2 * ε * Esum) / Esum :=
          div_le_div_of_nonneg_right key hE.le
      _ = R / Esum + 600 * (N:ℝ) ^ 2 * ε := by field_simp

end main

end SparseWinLose.T4Pf

open SparseWinLose in
theorem solution :
    ∃ C : ℝ, ∀ (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (4 * k + n) → ℝ) (ys : Fin (5 * k + (m - 2 * k)) → ℝ),
      IsStage2Game A B →
      Dual.TwoTwosFirst k A →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (600 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (Dual.simA k A) (Dual.simB k B) xs ys →
      0 < ∑ i, Dual.transXpre k xs i ∧ 0 < ∑ j, Dual.transYpre ε k ys j ∧
        IsEpsWSNE (C * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (Dual.transX k xs)
          (Dual.transY ε k ys) := SparseWinLose.T4Pf.main
