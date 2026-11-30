-- Prove2me | Definitions.hex_8c.hex_a3.Def_CB_75
-- name    : CB_75
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:53:58.904581+00:00
-- url     : https://prove2.me/theorems/8ca32ca5-c32a-5f85-96f1-8b02cbb6c561
-- title:
--   Coordinating Boundaries library, part 75
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Prob1` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_71`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_8f.hex_e8.Def_CB_71

section
open Classical
namespace CoordBoundaries.Throughput.CC
open Alg Smp
theorem idealSeq_mono (wt : List ℕ → List ℕ) (h1 h2 : List ℕ → ℝ) (hle : ∀ l, h1 l ≤ h2 l) :
    ∀ T hist, idealSeq wt h1 T hist ≤ idealSeq wt h2 T hist := by
  intro T
  induction T with
  | zero => intro hist; exact hle hist
  | succ T ih =>
    intro hist
    simp only [idealSeq]
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left (ih _)
    apply div_nonneg <;> exact_mod_cast Nat.zero_le _
theorem wtC_getD (k i : ℕ) (hk : 1 ≤ k) (hi : i < k) (hist : List ℕ) : (wtC k hist).getD i 0 = 1 := by
  unfold wtC
  rw [max_eq_left hk, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp
theorem wtC_sum (k : ℕ) (hk : 1 ≤ k) (hist : List ℕ) : (wtC k hist).sum = k := by
  unfold wtC; rw [max_eq_left hk]; simp
theorem wtC_len (k : ℕ) (hk : 1 ≤ k) (hist : List ℕ) : (wtC k hist).length = k := by
  unfold wtC; rw [max_eq_left hk]; simp
theorem idealSeq_unif (k : ℕ) (hk : 1 ≤ k) (h : List ℕ → ℝ) :
    ∀ T hist, idealSeq (wtC k) h T hist =
      (∑ c : Fin T → Fin k, h (hist ++ List.ofFn (fun i => (c i : ℕ)))) / (k : ℝ) ^ T := by
  intro T
  induction T with
  | zero => intro hist; simp [idealSeq]
  | succ T ih =>
    intro hist
    simp only [idealSeq, wtC_len k hk, wtC_sum k hk]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => Fin k)).sum_comp, Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((wtC k hist).getD i 0 : ℝ) / (k : ℝ) *
      idealSeq (wtC k) h T (hist ++ [i])) k]
    rw [pow_succ, ← div_div, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wtC_getD k i hk i.2, ih]
    simp only [Nat.cast_one]
    have hsum : (∑ y : Fin T → Fin k, h (hist ++ List.ofFn fun j =>
        (((Fin.consEquiv fun _ : Fin (T + 1) => Fin k) (i, y)) j : ℕ))) =
        ∑ c : Fin T → Fin k, h (hist ++ [(i : ℕ)] ++ List.ofFn fun j => (c j : ℕ)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have : List.ofFn (fun j => (((Fin.consEquiv fun _ : Fin (T + 1) => Fin k) (i, c)) j : ℕ)) =
          (i : ℕ) :: List.ofFn (fun j => (c j : ℕ)) := by
        rw [List.ofFn_succ]; rfl
      rw [this]; simp
    rw [hsum]
    field_simp
end CoordBoundaries.Throughput.CC
end


