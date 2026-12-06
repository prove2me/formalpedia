-- Prove2me | Definitions.hex_9e.hex_56.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Lemmas
-- name    : RNotes_PartI_Chapter07_Entry_7_4_1_Lemmas
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:20:37.984326+00:00
-- url     : https://prove2.me/theorems/9e560cc6-c938-565b-9824-83f262c56114
-- title:
--   Lost Notebook formalization support module PartI.Chapter07.Entry_7_4_1_Lemmas
-- statement:
--   Support module `RNotes.PartI.Chapter07.Entry_7_4_1_Lemmas` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter07.Entry_7_4_1_Lemmas of the rnote repository at 70aab5fc.

import Definitions.hex_22.hex_c7.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Components

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 7.4.1: Additional lemmas for the cubic approximation proof

This file contains additional lemmas needed for the Entry 7.4.1 proof.
-/

namespace RNotes.PartI.Chapter07.Entry_7_4_1_Lemmas

open RNotes.PartI.Chapter07.Entry_7_4_1
open RNotes.PartI.Chapter07.Entry_7_4_1_Components
open Filter Topology

/-- The kth partial numerator in the continued fraction. -/
noncomputable def cfc741 (a x : ℝ) (k : ℕ) : ℝ :=
  a * Real.exp (-(k + 1 : ℕ) * x)

/-- The increment majorant for successive approximant differences. -/
noncomputable def incrementMajorant741 (a x : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (n + 1), cfc741 a x i

/-- Lemma 3 from Q8474: every finite tail is at most one plus its
first partial numerator. -/
lemma tail_le_one_add_cfc
    (a x : ℝ) (ha : 0 < a) (n k : ℕ) :
    tail a x n k ≤ 1 + cfc741 a x k := by
  cases n with
  | zero =>
      have hc : 0 ≤ cfc741 a x k := by
        unfold cfc741
        positivity
      simp only [tail]
      linarith
  | succ n =>
      simp only [tail]
      have hden : 1 ≤ tail a x n (k + 1) :=
        tail_ge_one a x ha n (k + 1)
      have hnum :
          0 ≤ a * Real.exp (-(k + 1 : ℕ) * x) := by
        positivity
      have hdiv :
          a * Real.exp (-(k + 1 : ℕ) * x) /
                tail a x n (k + 1)
            ≤ a * Real.exp (-(k + 1 : ℕ) * x) :=
        div_le_self hnum hden
      simpa [cfc741] using add_le_add_left hdiv 1

/-- The nth finite reciprocal approximant. -/
noncomputable def approx741 (a x : ℝ) (n : ℕ) : ℝ :=
  1 / tail a x n 0

/-- Lemma 4 from Q8474: finite approximants stay in the basic corridor. -/
lemma approx741_bounds
    (a x : ℝ) (ha : 0 < a) (n : ℕ) :
    1 / (1 + a * Real.exp (-x)) ≤ approx741 a x n ∧
      approx741 a x n ≤ 1 := by
  have htail_ge : 1 ≤ tail a x n 0 :=
    tail_ge_one a x ha n 0
  have htail_pos : 0 < tail a x n 0 :=
    lt_of_lt_of_le zero_lt_one htail_ge
  have htail_le :
      tail a x n 0 ≤ 1 + a * Real.exp (-x) := by
    simpa [cfc741] using tail_le_one_add_cfc a x ha n 0
  constructor
  · unfold approx741
    exact one_div_le_one_div_of_le htail_pos htail_le
  · unfold approx741
    simpa using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) htail_ge)

/-- Lemma 5 from Q8474: the finite reciprocal approximants satisfy
the shifted continued-fraction recurrence. -/
lemma approx741_succ
    (a x : ℝ) (n : ℕ) :
    approx741 a x (n + 1) =
      1 / (1 + a * Real.exp (-x) *
        approx741 (a * Real.exp (-x)) x n) := by
  unfold approx741
  rw [tail_recurrence a x n 0]
  rw [tail_shift_param a x n 0]
  simp [div_eq_mul_inv]

/-- Lemma 6 from Q8474: successive-tail difference bound using cfc741. -/
lemma tail_diff_le_new
    (a x : ℝ) (ha : 0 < a) (n : ℕ) :
    ∀ k : ℕ,
      |tail a x (n + 1) k - tail a x n k| ≤
        ∏ i ∈ Finset.range (n + 1), cfc741 a x (k + i) := by
  intro k
  simpa [cfc741, RNotes.PartI.Chapter07.Entry_7_4_1_Components.cfc] using
    (RNotes.PartI.Chapter07.Entry_7_4_1_Components.tail_diff_le a x ha n k)

/-- Lemma 7 from Q8474: successive reciprocal-approximant distance bound. -/
lemma approx741_dist_succ_le
    (a x : ℝ) (ha : 0 < a) (n : ℕ) :
    dist (approx741 a x n) (approx741 a x (n + 1)) ≤
      incrementMajorant741 a x n := by
  unfold approx741 incrementMajorant741
  have htail_n : 1 ≤ tail a x n 0 :=
    tail_ge_one a x ha n 0
  have htail_n1 : 1 ≤ tail a x (n + 1) 0 :=
    tail_ge_one a x ha (n + 1) 0
  have htail_n_pos : 0 < tail a x n 0 :=
    lt_of_lt_of_le zero_lt_one htail_n
  have htail_n1_pos : 0 < tail a x (n + 1) 0 :=
    lt_of_lt_of_le zero_lt_one htail_n1
  have hden_ge_one :
      1 ≤ tail a x n 0 * tail a x (n + 1) 0 := by
    nlinarith
  have hdist :
      dist (approx741 a x n) (approx741 a x (n + 1)) =
        |(1 / tail a x n 0) - (1 / tail a x (n + 1) 0)| := by
    dsimp only [approx741]
    rw [Real.dist_eq]
  have hsub :
      |(1 / tail a x n 0) - (1 / tail a x (n + 1) 0)| =
        |tail a x (n + 1) 0 - tail a x n 0| /
          (tail a x n 0 * tail a x (n + 1) 0) := by
    calc
      |(1 / tail a x n 0) - (1 / tail a x (n + 1) 0)| =
          |((tail a x (n + 1) 0) - (tail a x n 0)) /
            (tail a x n 0 * tail a x (n + 1) 0)| := by
        field_simp [htail_n_pos.ne', htail_n1_pos.ne']
      _ = |tail a x (n + 1) 0 - tail a x n 0| /
            (tail a x n 0 * tail a x (n + 1) 0) := by
        rw [abs_div]
        simp [abs_of_pos htail_n_pos, abs_of_pos htail_n1_pos]
  have hbound :
      |tail a x (n + 1) 0 - tail a x n 0| /
        (tail a x n 0 * tail a x (n + 1) 0) ≤
        |tail a x (n + 1) 0 - tail a x n 0| := by
    apply div_le_self (by positivity)
    linarith
  calc
    dist (approx741 a x n) (approx741 a x (n + 1)) =
        |(1 / tail a x n 0) - (1 / tail a x (n + 1) 0)| := by
      exact hdist
    _ = |tail a x (n + 1) 0 - tail a x n 0| /
          (tail a x n 0 * tail a x (n + 1) 0) := by
      exact hsub
    _ ≤ |tail a x (n + 1) 0 - tail a x n 0| := by
      exact hbound
    _ ≤ ∏ i ∈ Finset.range (n + 1), cfc741 a x i := by
      simpa using tail_diff_le_new a x ha n 0

/-- Lemma 10 from Q8474: the products of the partial numerators are summable. -/
lemma incrementMajorant741_summable
    (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    Summable (incrementMajorant741 a x) := by
  have hcpos : ∀ i : ℕ, 0 < cfc741 a x i := fun i => by
    unfold cfc741
    positivity

  have hdpos : ∀ n : ℕ, 0 < incrementMajorant741 a x n := fun n => by
    unfold incrementMajorant741
    exact Finset.prod_pos fun i _ => hcpos i

  refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
    (Eventually.of_forall fun n => (hdpos n).ne') ?_

  have hr : ∀ n : ℕ,
      ‖incrementMajorant741 a x (n + 1)‖ /
          ‖incrementMajorant741 a x n‖ =
        cfc741 a x (n + 1) := by
    intro n
    rw [Real.norm_of_nonneg (hdpos _).le,
      Real.norm_of_nonneg (hdpos _).le]
    unfold incrementMajorant741
    rw [Finset.prod_range_succ]
    have hne :
        (∏ i ∈ Finset.range (n + 1), cfc741 a x i) ≠ 0 := by
      exact (Finset.prod_pos fun i _ => hcpos i).ne'
    field_simp

  simp_rw [hr]
  unfold cfc741

  have h0 :
      Tendsto
        (fun n : ℕ => -((n + 1 + 1 : ℕ) : ℝ) * x)
        atTop atBot := by
    have hn :
        Tendsto
          (fun n : ℕ => ((n + 1 + 1 : ℕ) : ℝ))
          atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    exact
      (tendsto_neg_atTop_atBot.comp (hn.atTop_mul_const hx)).congr
        (fun n => by
          simp only [Function.comp]
          ring)

  simpa using (Real.tendsto_exp_atBot.comp h0).const_mul a

end RNotes.PartI.Chapter07.Entry_7_4_1_Lemmas


