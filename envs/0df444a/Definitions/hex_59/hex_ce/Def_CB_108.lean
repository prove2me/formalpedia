-- Prove2me | Definitions.hex_59.hex_ce.Def_CB_108
-- name    : CB_108
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:59:50.218218+00:00
-- url     : https://prove2.me/theorems/59ce2236-6c64-533f-bc3d-d6b0b39c47ff
-- title:
--   Coordinating Boundaries library, part 108
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R3.Seq` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ea.hex_46.Def_CB_17

section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Smp
noncomputable def wn (wt : List ℕ → List ℕ) (hist : List ℕ) (i : ℕ) : ℝ :=
  ((wt hist).getD i 0 : ℝ) / ((wt hist).sum : ℝ)
noncomputable def probFrom (wt : List ℕ → List ℕ) : List ℕ → List ℕ → ℝ
  | _, [] => 1
  | hist, i :: l => wn wt hist i * probFrom wt (hist ++ [i]) l
def seqs (Lm : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | T + 1 => (List.range Lm).flatMap fun i => (seqs Lm T).map (i :: ·)
theorem wn_nonneg (wt : List ℕ → List ℕ) (hist : List ℕ) (i : ℕ) : 0 ≤ wn wt hist i := by
  unfold wn; positivity
theorem probFrom_nonneg (wt : List ℕ → List ℕ) : ∀ l hist, 0 ≤ probFrom wt hist l
  | [], _ => by simp [probFrom]
  | i :: l, hist => mul_nonneg (wn_nonneg _ _ _) (probFrom_nonneg wt l _)
theorem probFrom_append (wt : List ℕ → List ℕ) : ∀ (l1 l2 hist : List ℕ),
    probFrom wt hist (l1 ++ l2) = probFrom wt hist l1 * probFrom wt (hist ++ l1) l2
  | [], l2, hist => by simp [probFrom]
  | i :: l1, l2, hist => by
    simp only [List.cons_append, probFrom]
    rw [probFrom_append wt l1 l2 (hist ++ [i])]
    simp [mul_assoc]
theorem mem_seqs {Lm : ℕ} : ∀ {T : ℕ} {l : List ℕ}, l ∈ seqs Lm T ↔ l.length = T ∧ ∀ i ∈ l, i < Lm
  | 0, l => by simp [seqs]; rintro rfl; simp
  | T + 1, l => by
    cases l with
    | nil => simp [seqs]
    | cons a l =>
      simp only [seqs, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨i, hi, l', hl', rfl, rfl⟩
        have := (mem_seqs (T := T)).1 hl'
        exact ⟨by omega, hi, this.2⟩
      · rintro ⟨hlen, ha, hl⟩
        exact ⟨a, ha, l, (mem_seqs (T := T)).2 ⟨by omega, hl⟩, rfl, rfl⟩
theorem seqs_nodup (Lm : ℕ) : ∀ T, (seqs Lm T).Nodup
  | 0 => by simp [seqs]
  | T + 1 => by
    simp only [seqs]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (seqs_nodup Lm T).map (fun a b h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
    intro a b _ _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro x ⟨l, _, rfl⟩ ⟨l', _, h⟩
    simp at h; exact hab h.1.symm
theorem list_sum_range (f : ℕ → ℝ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
      Finset.sum_range_succ]; simp
theorem sum_flatMap' {β : Type*} (L : List β) (f : β → List ℝ) :
    (L.flatMap f).sum = (L.map fun b => (f b).sum).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [List.flatMap_cons, ih]
theorem idealSeq_eq_sum (wt : List ℕ → List ℕ) (h : List ℕ → ℝ) (Lm : ℕ)
    (hL : ∀ hist, (wt hist).length ≤ Lm) :
    ∀ (T : ℕ) (hist : List ℕ), idealSeq wt h T hist =
      ((seqs Lm T).map fun l => probFrom wt hist l * h (hist ++ l)).sum
  | 0, hist => by simp [idealSeq, seqs, probFrom]
  | T + 1, hist => by
    have hR : ((seqs Lm (T + 1)).map fun l => probFrom wt hist l * h (hist ++ l)).sum =
        ∑ i ∈ Finset.range Lm, wn wt hist i * idealSeq wt h T (hist ++ [i]) := by
      simp only [seqs, List.map_flatMap, sum_flatMap', List.map_map]
      rw [list_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [idealSeq_eq_sum wt h Lm hL T (hist ++ [i]), ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro l _
      simp [probFrom, mul_assoc]
    rw [hR]
    simp only [idealSeq]
    apply Finset.sum_subset (Finset.range_mono (hL hist))
    intro i hi hi'
    simp only [Finset.mem_range, not_lt] at hi hi'
    rw [List.getD_eq_default _ _ hi']; simp
end R3
end CoordBoundaries.Throughput
end


