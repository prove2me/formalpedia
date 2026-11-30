-- Prove2me | Definitions.hex_6b.hex_32.Def_KCF_Enc
-- name    : KCF_Enc
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T19:31:07.42716+00:00
-- url     : https://prove2.me/theorems/6b324909-f3de-43ba-994c-40cebedf572f
-- title:
--   Decoding lemmas for the list-instance encoding
-- statement:
--   Index-level description of the encoding $\mathrm{encList}(G, L)$ of a list-coloring instance: the length is $\mathrm{off}(n)$, entry $0$ is $n$, the adjacency bit of $(i, j)$ sits at index $1 + i n + j$, and the list of vertex $v$ starts at offset
--
--   $$\mathrm{off}(v) = 1 + n^2 + \sum_{u < v} \big(1 + |L(u)|\big),$$
--
--   where it stores $|L(v)|$ followed by the elements of $L(v)$ in increasing order.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances

open Classical

namespace KColoringFaster.ListBootstrap.Enc
open KColoringFaster.ListBootstrap

theorem flatMap_finRange {β : Type*} (n : ℕ) (g : ℕ → List β) :
    (List.finRange n).flatMap (fun v => g v.val) = (List.range n).flatMap g := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem length_flatMap_range {β : Type*} (g : ℕ → List β) (n : ℕ) :
    ((List.range n).flatMap g).length = ∑ u ∈ Finset.range n, (g u).length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      Finset.sum_range_succ]; simp

theorem getD_flatMap_range {β : Type*} (g : ℕ → List β) (d : β) : ∀ (n v k : ℕ), v < n →
    k < (g v).length →
    ((List.range n).flatMap g).getD ((∑ u ∈ Finset.range v, (g u).length) + k) d = (g v).getD k d
  | 0, v, k, hv, _ => absurd hv (Nat.not_lt_zero _)
  | n + 1, v, k, hv, hk => by
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge v n with h | h
    · have hlen : (∑ u ∈ Finset.range v, (g u).length) + k < ((List.range n).flatMap g).length := by
        rw [length_flatMap_range]
        have := Finset.sum_le_sum_of_subset (f := fun u => (g u).length)
          (Finset.range_subset_range.mpr (show v + 1 ≤ n by omega))
        rw [Finset.sum_range_succ] at this; omega
      rw [List.getD_append _ _ _ _ hlen]
      exact getD_flatMap_range g d n v k h hk
    · have hvn : v = n := by omega
      subst hvn
      rw [List.getD_append_right _ _ _ _ (by rw [length_flatMap_range]; omega),
        length_flatMap_range, Nat.add_sub_cancel_left]
      simp

/-- ℕ-indexed view of the lists. -/
def LN (I : ListInstance) (v : ℕ) : Finset ℕ := if h : v < I.n then I.L ⟨v, h⟩ else ∅

def szN (I : ListInstance) (v : ℕ) : ℕ := (LN I v).card

def offN (I : ListInstance) (v : ℕ) : ℕ := 1 + I.n * I.n + ∑ u ∈ Finset.range v, (1 + szN I u)

def colN (I : ListInstance) (v k : ℕ) : ℕ := ((LN I v).sort (· ≤ ·)).getD k 0

def adjN (I : ListInstance) (i j : ℕ) : Prop := ∃ (hi : i < I.n) (hj : j < I.n), I.G.Adj ⟨i, hi⟩ ⟨j, hj⟩

theorem encList_eq (I : ListInstance) :
    encList I = ((I.n : ℤ) :: adjBits I.G) ++ (List.range I.n).flatMap fun v => encFinset (LN I v) := by
  unfold encList
  congr 1
  rw [← flatMap_finRange]
  congr 1; funext v; simp [LN, v.isLt]

theorem length_encFinset (s : Finset ℕ) : (encFinset s).length = 1 + s.card := by
  simp [encFinset, Nat.add_comm]

noncomputable def rowN {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) : List ℤ :=
  if h : i < n then (List.finRange n).map (fun j => if G.Adj ⟨i, h⟩ j then (1:ℤ) else 0) else []

theorem adjBits_eq {n : ℕ} (G : SimpleGraph (Fin n)) : adjBits G = (List.range n).flatMap (rowN G) := by
  unfold adjBits
  rw [← flatMap_finRange]
  congr 1; funext i; simp [rowN, i.isLt]

theorem length_rowN {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) (h : i < n) : (rowN G i).length = n := by
  simp [rowN, h]

theorem sum_rowN {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) (h : i ≤ n) :
    ∑ u ∈ Finset.range i, (rowN G u).length = i * n := by
  rw [Finset.sum_congr rfl (fun u hu => length_rowN G u (by simp at hu; omega))]
  simp

theorem length_adjBits {n : ℕ} (G : SimpleGraph (Fin n)) : (adjBits G).length = n * n := by
  rw [adjBits_eq, length_flatMap_range, sum_rowN G n le_rfl]

theorem adjBits_getD {n : ℕ} (G : SimpleGraph (Fin n)) (i j : ℕ) (hi : i < n) (hj : j < n) :
    (adjBits G).getD (i * n + j) 0 = if G.Adj ⟨i, hi⟩ ⟨j, hj⟩ then 1 else 0 := by
  rw [adjBits_eq, ← sum_rowN G i hi.le, getD_flatMap_range _ _ n i j hi (by rw [length_rowN G i hi]; exact hj)]
  simp [rowN, hi, hj]

theorem sum_encFinset (I : ListInstance) (v : ℕ) :
    ∑ u ∈ Finset.range v, (encFinset (LN I u)).length = ∑ u ∈ Finset.range v, (1 + szN I u) := by
  simp [length_encFinset, szN]

theorem encList_length (I : ListInstance) : (encList I).length = offN I I.n := by
  rw [encList_eq, List.length_append, List.length_cons, length_adjBits, length_flatMap_range,
    sum_encFinset, offN]; ring

theorem encList_getD_zero (I : ListInstance) : (encList I).getD 0 0 = I.n := by
  rw [encList_eq]; simp

theorem encList_adj (I : ListInstance) (i j : ℕ) (hi : i < I.n) (hj : j < I.n) :
    (encList I).getD (1 + i * I.n + j) 0 = if I.G.Adj ⟨i, hi⟩ ⟨j, hj⟩ then 1 else 0 := by
  rw [encList_eq, List.getD_append _ _ _ _ (by
    simp only [List.length_cons, length_adjBits]; nlinarith)]
  rw [show 1 + i * I.n + j = (i * I.n + j) + 1 by ring, List.getD_cons_succ, adjBits_getD I.G i j hi hj]

theorem encList_list (I : ListInstance) (v k : ℕ) (hv : v < I.n) (hk : k < 1 + szN I v) :
    (encList I).getD (offN I v + k) 0 = (encFinset (LN I v)).getD k 0 := by
  rw [encList_eq, List.getD_append_right _ _ _ _ (by
    simp only [List.length_cons, length_adjBits, offN]; omega)]
  simp only [List.length_cons, length_adjBits]
  rw [show offN I v + k - (I.n * I.n + 1) = (∑ u ∈ Finset.range v, (encFinset (LN I u)).length) + k by
    rw [sum_encFinset, offN]; omega]
  exact getD_flatMap_range _ _ I.n v k hv (by rw [length_encFinset]; exact hk)

theorem encList_size (I : ListInstance) (v : ℕ) (hv : v < I.n) :
    (encList I).getD (offN I v) 0 = szN I v := by
  have := encList_list I v 0 hv (by omega)
  rw [Nat.add_zero] at this; rw [this]; simp [encFinset, szN]

theorem encList_col (I : ListInstance) (v k : ℕ) (hv : v < I.n) (hk : k < szN I v) :
    (encList I).getD (offN I v + 1 + k) 0 = colN I v k := by
  rw [Nat.add_assoc, encList_list I v (1 + k) hv (by omega)]
  rw [Nat.add_comm]
  simp only [encFinset, List.getD_cons_succ, colN]
  have hk' : k < ((LN I v).sort (· ≤ ·)).length := by simpa [szN] using hk
  have fm : ∀ l : List ℕ, l.flatMap (fun a : ℕ => [(Nat.cast a : ℤ)]) = l.map (fun a : ℕ => (Nat.cast a : ℤ)) := by
    intro l; induction l <;> simp_all
  simp only [List.getD_eq_getElem?_getD]
  simp [fm, List.getElem?_map, List.getElem?_eq_getElem hk']

theorem offN_succ (I : ListInstance) (v : ℕ) : offN I (v + 1) = offN I v + 1 + szN I v := by
  simp [offN, Finset.sum_range_succ]; ring

end KColoringFaster.ListBootstrap.Enc


