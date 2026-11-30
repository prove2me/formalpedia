-- Prove2me | Definitions.hex_0b.hex_dc.Def_CB_36
-- name    : CB_36
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:23:39.76349+00:00
-- url     : https://prove2.me/theorems/0bdc3264-ab5f-5dd9-bd95-cc3988828a40
-- title:
--   Coordinating Boundaries library, part 36
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.LM3.Lists` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib

section
namespace CoordBoundaries.Throughput.LM3
def wOf {α : Type} [BEq α] (E : List α) (x : List ℚ) (e : α) : ℚ := x.getD (E.idxOf e) 0
theorem getD_idxOf_map {α β : Type} [BEq α] [LawfulBEq α] (E : List α) (f : α → β) (d : β) {e : α}
    (he : e ∈ E) : (E.map f).getD (E.idxOf e) d = f e := by
  have hi : E.idxOf e < E.length := List.idxOf_lt_length_iff.mpr he
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_idxOf]
theorem zipWith_eq_map_wOf {α : Type} [BEq α] [LawfulBEq α] (E : List α) (hE : E.Nodup) (x : List ℚ)
    (hx : x.length = E.length) (g : α → ℚ) :
    List.zipWith (· * ·) (E.map g) x = E.map (fun e => g e * wOf E x e) := by
  apply List.ext_getElem
  · simp [hx]
  · intro i h1 h2
    simp only [List.getElem_zipWith, List.getElem_map, wOf]
    congr 1
    rw [List.Nodup.idxOf_getElem hE, List.getD_eq_getElem]
theorem sum_filter_map {α : Type} (E : List α) (P : α → Bool) (w : α → ℚ) :
    ((E.filter P).map w).sum = (E.map fun e => (if P e then (1 : ℚ) else 0) * w e).sum := by
  induction E with
  | nil => simp
  | cons a E ih => by_cases h : P a <;> simp [List.filter_cons, h, ih]
theorem sum_map_le {α : Type} (E : List α) (f g : α → ℚ) (h : ∀ e ∈ E, f e ≤ g e) :
    (E.map f).sum ≤ (E.map g).sum := List.sum_le_sum (by simpa using h)
theorem sum_by_key {α : Type} (E : List α) (key : α → ℕ) (n : ℕ) (hk : ∀ e ∈ E, key e < n)
    (w : α → ℚ) :
    (E.map w).sum = ∑ j ∈ Finset.range n, ((E.filter fun e => key e = j).map w).sum := by
  induction E with
  | nil => simp
  | cons a E ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih (fun e he => hk e (by simp [he]))]
    have hka := hk a (by simp)
    rw [show (∑ j ∈ Finset.range n, (List.map w (if decide (key a = j) = true then a :: List.filter
        (fun e => decide (key e = j)) E else List.filter (fun e => decide (key e = j)) E)).sum) =
        ∑ j ∈ Finset.range n, ((if key a = j then w a else 0) +
          (List.map w (List.filter (fun e => decide (key e = j)) E)).sum) from
      Finset.sum_congr rfl fun j _ => by by_cases h : key a = j <;> simp [h]]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr hka]
theorem length_le_one_of_key {α : Type} (l S : List α) (key : α → ℕ) (j : ℕ) (hl : l.Nodup)
    (hS : (S.map key).Nodup) (hsub : ∀ e ∈ l, e ∈ S ∧ key e = j) : l.length ≤ 1 := by
  match l, hl, hsub with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: t, hl, hsub =>
    exfalso
    have ha := hsub a (by simp)
    have hb := hsub b (by simp)
    have hab : a ≠ b := by
      intro h; subst h; simp at hl
    exact hab (List.inj_on_of_nodup_map hS ha.1 hb.1 (ha.2.trans hb.2.symm))
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] (l l' : List α) (hl : l.Nodup)
    (h : ∀ e ∈ l, e ∈ l') : l.length ≤ l'.length :=
  (hl.subperm h).length_le
end CoordBoundaries.Throughput.LM3
end


