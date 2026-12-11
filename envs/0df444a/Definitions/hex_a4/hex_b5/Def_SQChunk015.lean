-- Prove2me | Definitions.hex_a4.hex_b5.Def_SQChunk015
-- name    : SQChunk015
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:21:39.528909+00:00
-- url     : https://prove2.me/theorems/a4b5a7b4-bc08-5f5b-983e-6b2455518d12
-- title:
--   Square exponentiation chunk 15
-- statement:
--   Chunk 15 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk014.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_15.metadata.json.

import Definitions.hex_fc.hex_07.Def_SQChunk000
import Definitions.hex_ec.hex_b3.Def_SQChunk001
import Definitions.hex_62.hex_98.Def_SQChunk002
import Definitions.hex_7a.hex_b2.Def_SQChunk003
import Definitions.hex_97.hex_2a.Def_SQChunk012
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_da.hex_47.Def_SQChunk014
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Prod.Lex
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Order.Preorder.Finite

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Lookup.Scan -/
section
/-! # Grouping the queries gives a sorted permutation of the input rows -/

namespace OAI.LinearAlgebra.MatrixExponent.Lookup

private theorem flatten_queries (a : Wire) (l : ℕ) (x : Val (tree l a)) :
    flatten l (queries a l x) = (flatten l x).map (query a) := by
  induction l with
  | zero => rfl
  | succ l ih => simp [flatten, queries, ih]

private theorem dict_keys (a : Wire) (l : ℕ) (z : Val (tree l a))
    (c : Val (tree l (count a))) :
    (flatten l (dict a l z c)).map Prod.fst = flatten l z := by
  induction l with
  | zero => rfl
  | succ l ih => simp [flatten, dict, ih]

private theorem dict_marker (a : Wire) (l : ℕ) (z : Val (tree l a))
    (c : Val (tree l (count a))) (r : Val (row a))
    (hr : r ∈ flatten l (dict a l z c)) : r.2.1 = true := by
  induction l with
  | zero => rw [List.mem_singleton.mp hr]; rfl
  | succ l ih =>
    rcases List.mem_append.mp hr with hr | hr
    · exact ih _ _ hr
    · exact ih _ _ hr

private theorem perm_repeats (a : Wire) (xs zs : List (Val a)) (hn : zs.Nodup)
    (hall : ∀ y, y ∈ zs) :
    (zs.flatMap fun y => List.replicate (xs.count y) y).Perm xs := by
  apply List.perm_iff_count.mpr
  intro y
  rw [List.count_flatMap, ← List.sum_toFinset _ hn]
  simp [List.count_replicate, hall]

theorem group_perm (a : Wire) (l : ℕ) (x z : Val (tree l a)) (c : Val (tree l (count a)))
    (hn : (flatten l z).Nodup) (hall : ∀ y : Val a, y ∈ flatten l z) :
    ((flatten l (dict a l z c)).flatMap (group a (flatten l x))).Perm
      (flatten (l + 1) (a := row a) (queries a l x, dict a l z c)) := by
  let rs := flatten l (dict a l z c)
  let xs := flatten l x
  have h := (perm_repeats a xs (flatten l z) hn hall).map (query a)
  rw [← dict_keys a l z c, List.map_flatMap, List.flatMap_map] at h
  simp only [List.map_replicate] at h
  have p := List.flatMap_append_perm rs (fun r => List.replicate (xs.count r.1) (query a r.1))
    (fun r => [r])
  rw [flatten, flatten_queries]
  exact p.symm.trans (h.append (by simp [rs]))

private theorem key_eq (a : Wire) {xs : List (Val a)} {r q : Val (row a)}
    (h : q ∈ group a xs r) : q.1 = r.1 := by
  rcases List.mem_append.mp h with h | h
  · rw [List.eq_of_mem_replicate h]; rfl
  · rw [List.mem_singleton.mp h]

theorem group_sorted (a : Wire) [LinearOrder (Val a)] (l : ℕ) (x z : Val (tree l a))
    (c : Val (tree l (count a))) (R : Val (row a) → Val (row a) → Prop)
    (hr : ∀ i, R i i) (hq : ∀ y u, R (query a y) (y, true, u))
    (hkey : ∀ i j, i.1 < j.1 → R i j) (hs : (flatten l z).Pairwise (· < ·)) :
    ((flatten l (dict a l z c)).flatMap (group a (flatten l x))).Pairwise R := by
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro r hm
    have he := dict_marker a l z c r hm
    refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr (hr _)), by simp, ?_⟩
    intro q hq' d hd
    rw [List.eq_of_mem_replicate hq', List.mem_singleton.mp hd]
    simpa only [← he, Prod.eta] using hq r.1 r.2.2
  · rw [← dict_keys a l z c, List.pairwise_map] at hs
    refine hs.imp fun h i hi j hj => hkey i j ?_
    rw [key_eq a hi, key_eq a hj]
    exact h

end OAI.LinearAlgebra.MatrixExponent.Lookup
end

section
/-!
# Scanning dictionary rows

Two adjacent blocks share only a counter and a validity bit. Joining their
networks along those wires avoids copying either block of rows.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Lookup

variable (F : Type) [Field F]

theorem const_net (a : Wire) (x : Val a) : DNet F .unit a (fun _ => x) (wd a) := by
  induction a with
  | unit => exact DNet.id F .unit
  | bit => exact DNet.table F _ _ _ (by decide)
  | pair a b ha hb => exact ((ha x.1).par (hb x.2)).pre (.unit' .unit)

theorem eq_net (n : ℕ) :
    DNet F (.pair (word n) (word n)) .bit (fun x => decide (x.1 = x.2)) (2 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    have head := DNet.table F (.pair .bit .bit) .bit (fun x => decide (x.1 = x.2)) (by decide)
    have both := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide)
    have h := ((head.par ih).pre (.middle .bit (word n) .bit (word n))).comp both
    convert h.mono (n := 2 * (n + 1) + 1) (by omega) using 1
    funext ⟨x, y⟩
    simp [Prod.ext_iff]

private theorem step_net (a : Wire) :
    DNet F (.pair (state a) (row a)) (state a) (fun x => step a x.1 x.2)
      (500 * (1 + wd a)) := by
  have old := DNet.fst F (state a) (row a)
  have payload := (DNet.snd F (state a) (row a)).comp (DNet.snd F a (state a))
  have flag := DNet.fst F .bit (count a)
  have counter := DNet.snd F .bit (count a)
  have check := ((old.comp counter).pair (payload.comp counter)).comp (eq_net F (wd a + 1))
  have both := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide)
  have reset := (DNet.discard F (.pair (state a) (row a))).comp
    (const_net F (count a) (zero _))
  have yes := (((old.comp flag).pair check).comp both).pair reset
  have no := old.comp ((DNet.id F .bit).par (inc_net F (wd a + 1)))
  have h := ((yes.pair no).pair (payload.comp flag)).comp (selectWord F (wd a + 2))
  exact h.mono (by simp only [wd, wd_word]; omega)

theorem fold_net {a s : Wire} {f : Val s → Val a → Val s} {m : ℕ}
    (h : DNet F (.pair s a) s (fun x => f x.1 x.2) m) (l : ℕ) :
    DNet F (.pair s (tree l a)) s (fun x => (flatten l x.2).foldl f x.1) (2 ^ l * m) := by
  induction l with
  | zero => simpa [flatten] using h
  | succ l ih =>
    have left := ih.post ((Rewire.unit' s).comp (.swap _ _))
    have h' := ((left.plug ih).pre (.assoc' _ _ _)).post ((Rewire.swap _ _).comp (.unit _))
    simpa only [flatten, List.foldl_append, pow_succ, mul_two, add_mul] using h'

theorem scan_net (a : Wire) (l : ℕ) :
    DNet F (tree l (row a)) .bit (scan a l) (1000 * 2 ^ l * (1 + wd a)) := by
  have start := const_net F (state a) (true, zero _)
  have seed := (start.par (DNet.id F (tree l (row a)))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  have h := (seed.comp (fold_net F (step_net F a) l)).comp (DNet.fst F .bit (count a))
  apply h.mono
  simp only [wd_tree, wd, wd_word]
  have hp : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by decide)
  nlinarith [Nat.mul_le_mul_right (wd a) hp]

end OAI.LinearAlgebra.MatrixExponent.Lookup
end

/-!
# Ordering the dictionary and query rows

Read a key's wire positions in a fixed order. After the key comes the
dictionary marker, then the count payload. The marker places every query
before the dictionary row for that same key.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Lookup

private theorem key_encoding (a : Wire) :
    ∃ f, Rewire a (word (wd a)) f ∧ Function.Injective f :=
  Rewire.exists_of_width (wd_word _).symm

abbrev keyOrder (a : Wire) : LinearOrder (Val a) :=
  LinearOrder.lift' (key_encoding a).choose (key_encoding a).choose_spec.2

abbrev rowOrder (a : Wire) : LinearOrder (Val (row a)) :=
  @Prod.Lex.instLinearOrder _ _ (keyOrder a) (wordOrder (wd a + 2))

theorem row_key (a : Wire) (i j : Val (row a)) (h : (keyOrder a).lt i.1 j.1) :
    (rowOrder a).le i j := by
  exact (@Prod.Lex.toLex_le_toLex _ _ (keyOrder a).toLT (wordOrder (wd a + 2)).toLE i j).mpr (.inl h)

theorem row_query (a : Wire) (y : Val a) (u : Val (count a)) :
    (rowOrder a).le (query a y) (y, true, u) := by
  refine (@Prod.Lex.toLex_le_toLex _ _ (keyOrder a).toLT (wordOrder (wd a + 2)).toLE
    (query a y) (y, true, u)).mpr (.inr ⟨rfl, ?_⟩)
  exact (@Prod.Lex.toLex_le_toLex _ _ _ (wordOrder (wd a + 1)).toLE
    (false, zero (wd a + 1)) (true, u)).mpr (.inl (show false < true by decide))

theorem row_compare (F : Type) [Field F] (a : Wire) :
    letI := rowOrder a
    DNet F (.pair (row a) (row a)) .bit (fun x => decide (x.1 < x.2))
      (10000 * (wd a + 1)) := by
  let _ := keyOrder a
  let _ := wordOrder (wd a + 2)
  have h := (key_encoding a).choose_spec.1
  have keys : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) (100 * (wd a + 1)) :=
    (compare_lt F (wd a)).pre (h.par h)
  exact (Tagged.lex_compare keys (compare_lt F (wd a + 2))).mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Lookup
end

section
/-!
# From tagged permutations to sorting dictionary and query rows

At height `w=t+1` the payload has exactly `2w` bits. A sort on whole
rows suffices since the query payloads are all zero and the dictionary
has only one row for each address.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Lookup

private theorem card_val (a : Wire) : Fintype.card (Val a) = 2 ^ wd a := by
  induction a with
  | bit => exact Fintype.card_bool
  | unit => exact Fintype.card_unit
  | pair a b ha hb => simp [Val, wd, pow_add, ha, hb]

theorem as_tree {a : Wire} (l : ℕ) (xs : List (Val a)) (h : xs.length = 2 ^ l) :
    ∃ x : Val (tree l a), flatten l x = xs := by
  induction l generalizing xs with
  | zero =>
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp h
    exact ⟨y, rfl⟩
  | succ l ih =>
    rw [pow_succ] at h
    obtain ⟨x, hx⟩ := ih (xs.take (2 ^ l)) (by rw [List.length_take, h]; omega)
    obtain ⟨y, hy⟩ := ih (xs.drop (2 ^ l)) (by rw [List.length_drop, h]; omega)
    exact ⟨(x, y), by simp [flatten, hx, hy]⟩

theorem ordered_keys (a : Wire) [LinearOrder (Val a)] :
    ∃ z : Val (tree (wd a) a), (flatten (wd a) z).Nodup ∧
      (∀ y : Val a, y ∈ flatten (wd a) z) ∧ (flatten (wd a) z).Pairwise (· < ·) := by
  let s : Finset (Val a) := Finset.univ
  obtain ⟨z, hz⟩ := as_tree (wd a) (s.sort (· ≤ ·)) (by simp [s, card_val])
  refine ⟨z, ?_⟩
  rw [hz]
  exact ⟨s.sort_nodup _, by simp [s], s.sortedLT_sort.pairwise⟩

theorem sort_dict (a : Wire) [LinearOrder (Val a)] [L : LinearOrder (Val (row a))]
    (hq : ∀ y u, L.le (query a y) (y, true, u)) (hk : ∀ i j : Val (row a), i.1 < j.1 → L.le i j) :
    ∃ z : Val (tree (wd a) a), (flatten (wd a) z).Nodup ∧
      (∀ y : Val a, y ∈ flatten (wd a) z) ∧ ∀ x c,
      flatten (wd a + 1) (sortTree (a := row a) (wd a + 1) (queries a (wd a) x, dict a (wd a) z c)) =
        (flatten (wd a) (dict a (wd a) z c)).flatMap (group a (flatten (wd a) x)) := by
  obtain ⟨z, hn, hall, hs⟩ := ordered_keys a
  refine ⟨z, hn, hall, fun x c => ?_⟩
  have g := group_sorted a (wd a) x z c L.le L.le_refl hq hk hs
  let input : Val (tree (wd a + 1) (row a)) := (queries a (wd a) x, dict a (wd a) z c)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => L.le_antisymm _ _)
    (sortTree_sorted _ input) g ((sortTree_perm _ input).trans (group_perm _ _ _ _ _ hn hall).symm)

private theorem cost {p C : ℝ} (hp : 1 ≤ p) {t m : ℕ}
    (hm : (m : ℝ) ≤ C * (2 : ℝ) ^ (t + 1) * ((t + 1 : ℕ) : ℝ) ^ p) :
    (↑(4 * m + 10000 * 2 ^ (t + 1) * ((t + 1) + 10000 * (t + 1) + 1) : ℕ) : ℝ) ≤
      (8 * C + 200040000) * (2 : ℝ) ^ t * (1 + (t : ℝ)) ^ p := by
  push_cast at hm ⊢
  rw [pow_succ, add_comm (t : ℝ) 1] at hm ⊢
  have h : 1 + (t : ℝ) ≤ (1 + (t : ℝ)) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + (t : ℝ) by simp) hp
  have e : (1 + (t : ℝ)) + 10000 * (1 + t) + 1 ≤ 10002 * (1 + (t : ℝ)) ^ p := by linarith
  have hmul := mul_le_mul_of_nonneg_left e (by positivity : (0 : ℝ) ≤ 2 ^ t)
  linarith

theorem sorting_of_tag {F : Type} [Field F] {p : ℝ} (hp : 1 ≤ p) (h : ShortTag F p) :
    Sorting F p := by
  obtain ⟨C, hC⟩ := h
  refine ⟨8 * C + 200040000, fun a => ?_⟩
  let t := wd a
  let _ := keyOrder a
  let _ := rowOrder a
  obtain ⟨z, hn, hall, he⟩ := sort_dict a (row_query a) (row_key a)
  obtain ⟨m, htag, hm⟩ := hC (t + 1) (by omega)
  have hw : wd (row a) ≤ 4 * (t + 1) := by simp [wd, t]; omega
  have hs := Tagged.sort_one htag hw (row_compare F a)
  exact ⟨z, _, _, hn, hall, hs, cost hp hm, he⟩

end OAI.LinearAlgebra.MatrixExponent.Lookup
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Control.BucketNet -/
section
/-! # Occurrence ranks in a finite sequence -/

namespace OAI.LinearAlgebra.MatrixExponent.Control
open Finset

variable {n : ℕ} {A : Type} [DecidableEq A]

/-- Count occurrences at earlier positions, or in the whole sequence for `none`. -/
def histogram (x : Fin n → A) (z : A) (j : Option (Fin n)) : ℕ :=
  (univ.filter fun i => x i = z ∧ ∀ k, j = some k → i < k).card

def rank (x : Fin n → A) (i : Fin n) : ℕ := histogram x (x i) (some i)

variable (x : Fin n → A)

theorem histogram_some (z : A) (j : Fin n) :
    histogram x z (some j) = (univ.filter fun i => x i = z ∧ i < j).card := by
  simp [histogram]

theorem histogram_none (z : A) :
    histogram x z none = (univ.filter fun i => x i = z).card := by
  simp [histogram]

theorem histogram_le (z : A) (j : Option (Fin n)) : histogram x z j ≤ n := by
  unfold histogram
  exact (card_filter_le ..).trans_eq (card_fin n)

theorem rank_lt (i : Fin n) : rank x i < histogram x (x i) none := by
  rw [rank, histogram_some, histogram_none]
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩
  · intro he
    have := congrArg (i ∈ ·) he
    simp at this

theorem rank_mono {i j : Fin n} (he : x i = x j) (h : i < j) : rank x i < rank x j := by
  rw [rank, rank, histogram_some, histogram_some, he]
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨_, hz, hi⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨mem_univ _, hz, hi.trans h⟩
  · intro hh
    have := congrArg (i ∈ ·) hh
    simp [h, he] at this

theorem rank_injective : Function.Injective (fun i => (x i, rank x i)) := by
  intro i j he
  obtain ⟨hz, hr⟩ := Prod.mk.inj he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((rank_mono x hz hij).ne hr).elim
  · exact hij
  · exact ((rank_mono x hz.symm hij).ne hr.symm).elim

theorem rank_range (z : A) (r : ℕ) :
    (∃ i, x i = z ∧ rank x i = r) ↔ r < histogram x z none := by
  let S := univ.filter (fun i => x i = z)
  have hi : Set.InjOn (rank x) ↑S := by
    intro i h₁ j h₂ h
    exact rank_injective x (Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) h)
  have he : S.image (rank x) = range (histogram x z none) := by
    apply eq_of_subset_of_card_le
    · rintro k hk
      obtain ⟨i, hz, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr ((mem_filter.mp hz).2 ▸ rank_lt x i)
    · rw [card_range, card_image_of_injOn hi, histogram_none]
  simpa [S] using congrArg (r ∈ ·) he

end OAI.LinearAlgebra.MatrixExponent.Control
end

section
/-!
# Binary prefix counts

At each bit, keep the old count and send the updated one to the next
position. Only that counter is connected between two blocks.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Control

private def run (t : ℕ) :
    (h : ℕ) → Val (.pair (word t) (tree h .bit)) → Val (.pair (tree h (word t)) (word t))
  | 0, x => (x.1, if x.2 then Lookup.inc t x.1 else x.1)
  | h + 1, x =>
    let l := run t h (x.1, x.2.1)
    let r := run t h (l.2, x.2.2)
    ((l.1, r.1), r.2)

private theorem run_net (F : Type) [Field F] (t h : ℕ) :
    DNet F (.pair (word t) (tree h .bit)) (.pair (tree h (word t)) (word t))
      (run t h) (2 ^ h * (200 * (1 + t))) := by
  induction h with
  | zero =>
    have a := DNet.fst F (word t) .bit
    have b := DNet.snd F (word t) .bit
    have next := (((a.comp (Lookup.inc_net F t)).pair a).pair b).comp (selectWord F t)
    exact (a.pair next).mono (by simp only [pow_zero, one_mul, wd_word, wd]; omega)
  | succ h ih =>
    rw [pow_succ, mul_two, add_mul]
    exact ((ih.plug ih).pre (.assoc' _ _ _)).post (.assoc' _ _ _)

private def counts (t k : ℕ) : List Bool → List (Val (word t))
  | [] => []
  | b::bs => Lookup.bits t k :: counts t (k + b.toNat) bs

private theorem counts_append (t k : ℕ) (xs ys : List Bool) :
    counts t k (xs ++ ys) = counts t k xs ++ counts t (k + xs.count true) ys := by
  induction xs generalizing k with
  | nil => simp [counts]
  | cons b xs ih => cases b <;> simp [counts, ih, Nat.add_left_comm, Nat.add_comm]

private theorem run_eq (t h k : ℕ) (x : Val (tree h .bit)) :
    flatten h (run t h (Lookup.bits t k, x)).1 = counts t k (flatten h x) ∧
    (run t h (Lookup.bits t k, x)).2 = Lookup.bits t (k + (flatten h x).count true) := by
  induction h generalizing k with
  | zero =>
    cases x <;> simp [flatten, counts, run, Lookup.bits, Function.iterate_succ_apply']
  | succ h ih =>
    simp only [run, flatten, counts_append, List.count_append, (ih _ x.1).1, (ih _ x.1).2,
      (ih _ x.2).1, (ih _ x.2).2, Nat.add_assoc, and_self]

private theorem histogram_succ {n : ℕ} (x : Fin (n + 1) → Bool) (i : Fin n) :
    histogram x true (some i.succ) = (x 0).toNat + histogram (fun j => x j.succ) true (some i) := by
  rw [histogram_some, histogram_some, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  cases x 0 <;> simp

private theorem counts_ofFn {n : ℕ} (x : Fin n → Bool) (t k : ℕ) :
    counts t k (List.ofFn x) =
      List.ofFn (fun i => Lookup.bits t (k + histogram x true (some i))) ∧
    (List.ofFn x).count true = histogram x true none := by
  induction n generalizing k with
  | zero => simp [counts, histogram_none]
  | succ n ih =>
    obtain ⟨h, he⟩ := ih (fun i => x i.succ) (k + (x 0).toNat)
    have hz : histogram x true (some 0) = 0 := by simp [histogram_some]
    constructor
    · rw [List.ofFn_succ, List.ofFn_succ, counts, h]
      simp only [hz, Nat.add_zero, histogram_succ, Nat.add_assoc]
    · rw [List.ofFn_succ, List.count_cons, he, histogram_none, histogram_none,
        Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      cases x 0 <;> simp [add_comm]

def bitPrefix (h : ℕ) (x : Val (tree h .bit)) :
    Val (.pair (tree h (word (h + 1))) (word (h + 1))) :=
  run (h + 1) h (Lookup.zero _, x)

theorem prefix_net (F : Type) [Field F] (h : ℕ) :
    DNet F (tree h .bit) (.pair (tree h (word (h + 1))) (word (h + 1)))
      (bitPrefix h) (500 * 2 ^ h * (h + 1)) := by
  have init := ((Lookup.const_net F (word (h + 1)) (Lookup.zero _)).par (DNet.id F (tree h .bit))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  apply (init.comp (run_net F (h + 1) h)).mono
  simp only [wd_tree, wd, wd_word]
  have hh := Nat.one_le_pow h 2 (by decide)
  nlinarith [Nat.mul_le_mul_right h hh]

theorem prefix_eq (h : ℕ) (x : Val (tree h .bit)) (r : Fin (2 ^ h) → Bool)
    (he : List.ofFn r = flatten h x) :
    flatten h (bitPrefix h x).1 = List.ofFn (fun i => Lookup.bits (h + 1) (histogram r true (some i))) ∧
    (bitPrefix h x).2 = Lookup.bits (h + 1) (histogram r true none) := by
  have hh := run_eq (h + 1) h 0 x
  obtain ⟨ha, hb⟩ := counts_ofFn r (h + 1) 0
  rw [← he, ha, hb] at hh
  simpa only [Nat.zero_add, bitPrefix, Lookup.bits, Function.iterate_zero_apply] using hh

theorem equal_net (F : Type) [Field F] (a : Wire) (z : Val a) :
    DNet F a .bit (fun y => decide (y = z)) (10 * wd a + 1) := by
  obtain ⟨e, he, hi⟩ := Rewire.exists_of_width (wd_word (wd a)).symm
  have h := ((DNet.id F a).par (Lookup.const_net F a z)).pre (.unit' _)
  have cmp := h.comp ((Lookup.eq_net F (wd a)).pre (he.par he))
  simpa only [hi.eq_iff] using cmp.mono (n := 10 * wd a + 1) (by omega)

theorem histogram_net (F : Type) [Field F] (a : Wire) (h : ℕ) (z : Val a) :
    ∃ f, DNet F (tree h a) (.pair (tree h (word (h + 1))) (word (h + 1)))
      f (2 ^ h * (wd a * 20 + 1000 * (h + 1))) ∧
      ∀ (x : Val (tree h a)) (r : Fin (2 ^ h) → Val a), List.ofFn r = flatten h x →
        flatten h (f x).1 = List.ofFn (fun i => Lookup.bits (h + 1) (histogram r z (some i))) ∧
        (f x).2 = Lookup.bits (h + 1) (histogram r z none) := by
  have hn := (Tagged.mapRows_net (equal_net F a z) h).comp (prefix_net F h)
  refine ⟨_, hn.mono (by ring_nf; omega), fun x r he => ?_⟩
  have hh := prefix_eq h (Tagged.mapRows (b := .bit) (fun y => decide (y = z)) h x)
    (fun i => decide (r i = z)) (by rw [Tagged.flatten_mapRows, ← he, List.map_ofFn]; rfl)
  simpa only [histogram, decide_eq_true_eq] using hh

def bitLayout {h : ℕ} (L : Layout .bit (tree h .bit) (Fin (2 ^ h))) :
    Fin (2 ^ h) ≃ slots (tree h .bit) :=
  (Equiv.prodUnique _ Unit).symm.trans L.positions

private def outputs {a : Wire} {h : ℕ} (L : Layout a (tree h a) (Fin (2 ^ h))) :
    Option (Fin (2 ^ h)) × slots a ≃ slots (.pair (tree h a) a) :=
  ((Equiv.optionEquivSumPUnit _).prodCongr (.refl _)).trans
    ((Equiv.sumProdDistrib _ Unit _).trans (L.positions.sumCongr (Equiv.uniqueProd _ Unit)))

theorem prefix_bnet (F : Type) [Field F] (h : ℕ) :
    Install.BNet F (fun (x : Fin (2 ^ h) → Bool) (p : Option (Fin (2 ^ h)) × slots (word (h + 1))) =>
      bits (word (h + 1)) (Lookup.bits (h + 1) (histogram x true p.1)) p.2)
      (1000 * 2 ^ h * (h + 1)) := by
  obtain ⟨L, hL⟩ := Layout.exists_tree .bit h
  obtain ⟨P, hP⟩ := Layout.exists_tree (word (h + 1)) h
  apply Install.BNet.of_layout (bitLayout L) (outputs P)
  convert (prefix_net F h).mono (n := 1000 * 2 ^ h * (h + 1)) (by gcongr; decide) using 1
  funext x
  apply (bits _).injective
  rw [Equiv.apply_symm_apply]
  obtain ⟨hs, hn⟩ := prefix_eq h x (L.read x) (hL _)
  have hs' := List.ofFn_injective ((hP _).trans hs)
  funext z
  obtain ⟨⟨i, k⟩, rfl⟩ := (outputs P).surjective z
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change bits (word (h + 1)) (Lookup.bits (h + 1) (histogram (L.read x) true i)) k = _
  cases i with
  | none => rw [← hn]; rfl
  | some i =>
    have hp := congrFun hs' i
    rw [← hp, Layout.read, Equiv.apply_symm_apply]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Control
end

section
/-!
# Selecting positions by occurrence rank

Dividing a little-endian count by a power of two discards leading wires.
A comparison with a constant selects the required bucket.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Control

private theorem value_test (F : Type) [Field F] (t j : ℕ) :
    DNet F (word t) .bit (fun x => decide (Lookup.value t x = j)) (10 * t + 1) := by
  by_cases h : j < 2 ^ t
  · have e (x) : Lookup.value t x = j ↔ x = Lookup.bits t j := by
      rw [← (value_injective t).eq_iff, Lookup.value_bits h]
    simpa only [e, wd_word] using equal_net F (word t) (Lookup.bits t j)
  · have e (x) : Lookup.value t x ≠ j := (value_lt t x).trans_le (le_of_not_gt h) |>.ne
    have hs := (DNet.discard F (word t)).comp (Lookup.const_net F .bit false)
    simpa only [e, decide_false] using hs.mono (n := 10 * t + 1) (by simp [wd]; omega)

theorem quotient_test (F : Type) [Field F] (t q j : ℕ) :
    DNet F (word t) .bit (fun x => decide (Lookup.value t x / 2 ^ q = j)) (10 * t + 1) := by
  induction t generalizing q with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ t ih =>
    cases q with
    | zero => simpa only [pow_zero, Nat.div_one] using value_test F (t + 1) j
    | succ q =>
      have hs := ((DNet.discard F .bit).par (ih q)).post ((Rewire.swap _ _).comp (.unit _))
      convert hs.mono (n := 10 * (t + 1) + 1) (by simp only [wd]; omega) using 1
      funext x
      have he : Lookup.value (t + 1) x / 2 = Lookup.value t x.2 := by
        obtain ⟨b, x⟩ := x
        cases b <;> simp [Lookup.value]
        omega
      rw [pow_succ', ← Nat.div_div_eq_div_mul, he]

theorem flatten_zip {a b c : Wire} (f : Val a → Val b → Val c)
    (h : ℕ) (x : Val (tree h a)) (y : Val (tree h b)) :
    flatten h (Tagged.zipRows f h x y) = List.zipWith f (flatten h x) (flatten h y) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [flatten, Tagged.zipRows, ih]
    rw [List.zipWith_append (by simp [Tagged.length_flatten])]

theorem zip_ofFn {A B C : Type} {n : ℕ} (f : A → B → C) (x : Fin n → A) (y : Fin n → B) :
    List.zipWith f (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, ih]

theorem bucket_bnet (F : Type) [Field F] (h q j : ℕ) :
    Install.BNet F (fun (x : Fin (2 ^ h) → Bool) (i : Fin (2 ^ h)) =>
      x i && decide (histogram x true (some i) / 2 ^ q = j)) (1000 * 2 ^ h * (h + 1)) := by
  let test (b : Bool) (v : Val (word (h + 1))) := b && decide (Lookup.value _ v / 2 ^ q = j)
  have ht := ((DNet.id F .bit).par (quotient_test F (h + 1) q j)).comp
    (DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide))
  have hp := (prefix_net F h).comp (DNet.fst F _ _)
  have hs := ((DNet.id F (tree h .bit)).pair hp).comp
    (Tagged.zipRows_net (a := .bit) (b := word (h + 1)) (c := .bit) (f := test) ht h)
  have hc := hs.mono (n := 1000 * 2 ^ h * (h + 1)) (by
    simp only [wd, wd_tree, wd_word]
    have := Nat.one_le_pow h 2 (by decide)
    nlinarith [Nat.mul_le_mul_right h this])
  obtain ⟨L, hL⟩ := Layout.exists_tree .bit h
  apply Install.BNet.of_layout (bitLayout L) (bitLayout L)
  convert hc using 1
  funext x
  have hx := (prefix_eq h x (L.read x) (hL _)).1
  apply L.injective
  apply List.ofFn_injective
  rw [hL (Tagged.zipRows ..), flatten_zip, hx, ← hL x, zip_ofFn]
  congr 1
  funext i
  have hv : histogram (L.read x) true (some i) < 2 ^ (h + 1) :=
    (histogram_le ..).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  simp only [test, Lookup.value_bits hv]
  change bits (tree h .bit) ((bits (tree h .bit)).symm _) (bitLayout L i) = _
  rw [Equiv.apply_symm_apply, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Control
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Control.Named -/
section
/-!
# Checking agreement on repeated addresses

Sort by address and then by bit. Complement the bit on every row and
test whether the list is still sorted. This holds exactly when all
rows with the same address agree.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Control

abbrev entry (h : ℕ) := Wire.pair (word h) .bit

def Agree {h : ℕ} (xs : List (Val (entry h))) : Prop :=
  ∀ i ∈ xs, ∀ j ∈ xs, i.1 = j.1 → i.2 = j.2

private local instance order (h : ℕ) : LinearOrder (Val (entry h)) :=
  @Prod.Lex.instLinearOrder _ _ (wordOrder h) inferInstance

private local instance (h : ℕ) : LT (Val (entry h)) := (order h).toLT
private local instance (h : ℕ) : LE (Val (entry h)) := (order h).toLE
private local instance (h : ℕ) : Min (Val (entry h)) := (order h).toMin
private local instance (h : ℕ) : Max (Val (entry h)) := (order h).toMax
private local instance (h : ℕ) : Preorder (Val (entry h)) := (order h).toPreorder

private def flip (h : ℕ) (i : Val (entry h)) : Val (entry h) := (i.1, !i.2)

private theorem le_iff {h : ℕ} (i j : Val (entry h)) :
    i ≤ j ↔ i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 ≤ j.2 :=
  Prod.Lex.toLex_le_toLex

private theorem both {h : ℕ} (i j : Val (entry h)) (ho : i ≤ j) :
    flip h i ≤ flip h j ↔ (i.1 = j.1 → i.2 = j.2) := by
  rw [le_iff] at ho ⊢
  rcases ho with ho | ⟨he, hb⟩
  · simp [flip, ho, ho.ne]
  · simp only [flip, he, lt_self_iff_false, true_and, false_or, true_implies]
    cases x : i.2 <;> cases y : j.2 <;> simp [x, y] at *
    all_goals exact (by decide : ¬(true ≤ false)) hb

private theorem agree_iff {h : ℕ} (xs : List (Val (entry h))) (hs : xs.Pairwise (· ≤ ·)) :
    (xs.map (flip h)).Pairwise (· ≤ ·) ↔ Agree xs := by
  rw [List.pairwise_map]
  constructor
  · intro ht
    have hp := (hs.and ht).imp (fun e => (both _ _ e.1).mp e.2)
    intro i hi j hj he
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hj
    rcases lt_trichotomy a b with h | rfl | h
    · exact List.pairwise_iff_getElem.mp hp a b ha hb h he
    · rfl
    · exact (List.pairwise_iff_getElem.mp hp b a hb ha h he.symm).symm
  · intro ht
    exact hs.imp_of_mem fun hi hj h => (both _ _ h).mpr (ht _ hi _ hj)

variable (F : Type) [Field F] (h : ℕ)

private theorem compare_net : DNet F (.pair (entry h) (entry h)) .bit
    (fun x => decide (x.1 < x.2)) (250 * (h + 1)) := by
  have bit := DNet.table F (.pair .bit .bit) .bit (fun x => decide (x.1 < x.2)) (by decide)
  exact (Tagged.lex_compare (compare_lt F h) bit).mono (by simp only [wd_word]; omega)

private theorem exchange : DNet F (.pair (entry h) (entry h)) (.pair (entry h) (entry h))
    (fun x => (min x.1 x.2, max x.1 x.2)) (500 * (h + 1)) := by
  let a := entry h
  have rev := Rewire.swap (word h) .bit
  have sel := ((selectWord F (h + 1)).pre ((rev.par rev).par (.id .bit))).post (.swap _ _)
  have cmp := (DNet.id F (.pair a a)).pair (compare_net F h)
  have net := cmp.comp (sel.pair (sel.pre ((Rewire.swap a a).par (.id .bit))))
  convert net.mono (n := 500 * (h + 1)) (by simp only [a, wd, wd_word]; omega) using 1
  funext ⟨x, y⟩
  by_cases ho : x < y
  · simp [ho, min_eq_left ho.le, max_eq_right ho.le]
  · simp [ho, min_eq_right (le_of_not_gt ho), max_eq_left (le_of_not_gt ho)]

theorem agree_net (w : ℕ) :
    ∃ f, DNet F (tree w (entry h)) .bit f (800 * 2 ^ w * (w + 1) ^ 2 * (h + 1)) ∧
      ∀ x, f x = true ↔ Agree (flatten w x) := by
  have flip_net : DNet F (entry h) (entry h) (flip h) (wd (word h) + 1) :=
    (DNet.id F (word h)).par (DNet.table F .bit .bit Bool.not (by decide))
  have sort := sortTree_net (exchange F h) w
  have net := (sort.comp (Tagged.mapRows_net flip_net w)).comp (Tagged.check_order (compare_net F h) w)
  refine ⟨_, net.mono ?_, fun x => ?_⟩
  · simp only [wd, wd_word]
    ring_nf
    omega
  · simp only [decide_eq_true_eq, Tagged.flatten_mapRows, agree_iff _ (sortTree_sorted w x)]
    simp only [Agree, (sortTree_perm w x).mem_iff]

end OAI.LinearAlgebra.MatrixExponent.Control
end

section
/-!
# Simultaneous reads from an array of bits

Pair each data bit with its fixed address and each proposed output bit
with its requested address. Consistency on the combined list uniquely
determines every output, even when the same address is requested often.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Control
open Tagged

def fetch (h : ℕ) (data : Val (tree h .bit)) (addr : Val (word h)) : Bool :=
  (flatten h data)[Lookup.value h addr]'(by rw [length_flatten]; exact value_lt h addr)

def batchRead (h : ℕ) (x : Val (.pair (tree h .bit) (tree h (word h)))) : Val (tree h .bit) :=
  mapRows (a := word h) (b := .bit) (fetch h x.1) h x.2

private def pairs (h w : ℕ) :=
  zipRows (a := word h) (b := .bit) (c := entry h) Prod.mk w

private theorem entries (h w : ℕ) (f : Val (word h) → Bool)
    (a : Val (tree w (word h))) (b : Val (tree w .bit)) :
    (∀ p ∈ flatten w (pairs h w a b), f p.1 = p.2) ↔
      mapRows (b := .bit) f w a = b := by
  induction w with
  | zero => simp [flatten, pairs, mapRows, zipRows]
  | succ w ih =>
    change (∀ p ∈ flatten w (pairs h w a.1 b.1) ++ flatten w (pairs h w a.2 b.2),
      f p.1 = p.2) ↔ _
    rw [List.forall_mem_append, ih, ih]
    simp only [mapRows, Prod.ext_iff]

private theorem entry_mem (h w : ℕ) (a : Val (tree w (word h))) (b : Val (tree w .bit))
    (i : Val (word h)) (hi : i ∈ flatten w a) :
    ∃ y, (i, y) ∈ flatten w (pairs h w a b) := by
  induction w with
  | zero =>
    rw [List.mem_singleton.mp hi]
    exact ⟨b, List.mem_singleton_self _⟩
  | succ w ih =>
    rcases List.mem_append.mp hi with hl | hr
    · obtain ⟨y, hy⟩ := ih a.1 b.1 hl
      exact ⟨y, List.mem_append_left _ hy⟩
    · obtain ⟨y, hy⟩ := ih a.2 b.2 hr
      exact ⟨y, List.mem_append_right _ hy⟩

private theorem dictionary (h : ℕ) :
    ∃ keys : Val (tree h (word h)), (∀ i, i ∈ flatten h keys) ∧
      ∀ b : Val (tree h .bit), mapRows (b := .bit) (fetch h b) h keys = b := by
  let code (i : Fin (2 ^ h)) := Lookup.bits h i
  obtain ⟨keys, hk⟩ := Lookup.as_tree (a := word h) h (List.ofFn code) List.length_ofFn
  refine ⟨keys, ?_, fun b => flatten_inj h ?_⟩
  · intro i
    rw [hk, List.mem_ofFn]
    exact ⟨⟨Lookup.value h i, value_lt h i⟩, value_injective h (Lookup.value_bits (value_lt h i))⟩
  · rw [flatten_mapRows, hk]
    have hb := length_flatten h b
    apply List.ext_getElem (by simp [hb])
    intro i hi hj
    simp [code, fetch, Lookup.value_bits (show i < 2 ^ h by rw [← hb]; exact hj)]

private theorem read_iff (h : ℕ) (keys : Val (tree h (word h))) (ha : ∀ i, i ∈ flatten h keys)
    (hk : ∀ b : Val (tree h .bit), mapRows (b := .bit) (fetch h b) h keys = b)
    (b : Val (tree h .bit)) (a : Val (tree h (word h))) (y : Val (tree h .bit)) :
    Agree (flatten h (pairs h h keys b) ++ flatten h (pairs h h a y)) ↔
      batchRead h (b, a) = y := by
  have hl := (entries h h (fetch h b) keys b).mpr (hk b)
  unfold batchRead
  rw [← entries]
  constructor
  · intro he i hi
    obtain ⟨c, hc⟩ := entry_mem h h keys b i.1 (ha _)
    exact (hl _ hc).trans (he _ (List.mem_append_left _ hc) _ (List.mem_append_right _ hi) rfl)
  · intro hr i hi j hj he
    have all := List.forall_mem_append.mpr ⟨hl, hr⟩
    exact (all i hi).symm.trans (he ▸ all j hj)

theorem batch_read_net (F : Type) [Field F] (h : ℕ) :
    DNet F (.pair (tree h .bit) (tree h (word h))) (tree h .bit)
      (batchRead h) (10000 * 2 ^ h * (h + 1) ^ 3) := by
  obtain ⟨keys, ha, hk⟩ := dictionary h
  obtain ⟨f, checker, ok⟩ := agree_net F h (h + 1)
  have zip := zipRows_net (a := word h) (b := .bit) (c := entry h) (f := Prod.mk)
    (DNet.id F (entry h)) h
  have left := (((literal_net F _ keys).par (DNet.id F (tree h .bit))).pre
    ((Rewire.unit' _).comp (.swap _ _))).comp zip
  obtain ⟨v, hv, net⟩ := ((left.par zip).pre (.assoc _ _ _)).comp checker
  have pin := Net.table (F := F) .bit .unit (fun b _ => if b then 1 else 0) (by decide)
  refine ⟨v + 1 + wd (tree h .bit), ?_, Net.curry ?_⟩
  · simp only [wd_tree, wd_word, wd, pow_succ] at hv ⊢
    have hp := Nat.one_le_pow h 2 (by decide)
    ring_nf at hv ⊢
    omega
  · convert net.comp pin using 1
    funext ⟨⟨b, a⟩, y⟩ u
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have he := ok (pairs h h keys b, pairs h h a y)
    exact if_congr (he.trans (read_iff h keys ha hk b a y)).symm rfl rfl

end OAI.LinearAlgebra.MatrixExponent.Control
end

section
/-! # Reading an array in any exterior bit layout -/

namespace OAI.LinearAlgebra.MatrixExponent.Control

private theorem read_eq {a : Wire} {w : ℕ} (L : Layout a (tree w a) (Fin (2 ^ w)))
    (hL : ∀ x, List.ofFn (L.read x) = flatten w x) (x : Val (tree w a)) (i : Fin (2 ^ w)) :
    L.read x i = (flatten w x)[i.val]'(by rw [Tagged.length_flatten]; exact i.isLt) := by
  simp [← hL]

theorem read_net (F : Type) [Field F] (w : ℕ) :
    Install.BNet F (read w) (10000 * 2 ^ w * (w + 1) ^ 3) := by
  obtain ⟨D, hD⟩ := Layout.exists_tree .bit w
  obtain ⟨A, hA⟩ := Layout.exists_tree (word w) w
  let b : Fin (2 ^ w) ≃ slots (tree w .bit) :=
    (Equiv.prodUnique _ Unit).symm.trans D.positions
  let a := b.sumCongr A.positions
  apply Install.BNet.of_layout (a := .pair (tree w .bit) (tree w (word w))) (b := tree w .bit) a b
  convert batch_read_net F w using 1
  funext x
  apply D.injective
  funext i
  have deref (data : Val (tree w .bit)) (k : Val (word w)) :
      fetch w data k = D.read data (index w k) :=
    (read_eq D hD data (index w k)).symm
  have hmap : D.read (batchRead w x) i = fetch w x.1 (A.read x.2 i) := by
    simp only [read_eq D hD, read_eq A hA, batchRead, Tagged.flatten_mapRows, List.getElem_map]
  rw [hmap, deref]
  change (bits (tree w .bit)) ((bits (tree w .bit)).symm _) (b i) = _
  rw [Equiv.apply_symm_apply, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Control
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Coloring.VectorSort -/
section
/-!
# Alternating colours on paired edges

The two endpoint involutions share their fixed points. On the remaining
edges each alternating cycle splits into two disjoint orbits of the
two-step permutation. Comparing the least indices of the two orbits
chooses one of the two possible colourings.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

def jump {α : Type} (P : α → α) : ℕ → α → α
  | 0 => P
  | k + 1 => fun x => jump P k (jump P k x)

def low {α : Type} [LinearOrder α] (P : α → α) : ℕ → α → α
  | 0 => id
  | k + 1 => fun x => min (low P k x) (low P k (jump P k x))

def colour (h : ℕ) (L R : Fin (2 ^ h) → Fin (2 ^ h)) (x : Fin (2 ^ h)) : Bool :=
  decide (low (R ∘ L) h x < low (R ∘ L) h (L x))

open Function

variable {α : Type}

private theorem jump_iterate (P : α → α) (k : ℕ) (x : α) :
    jump P k x = P^[2 ^ k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [jump, ih, pow_succ, mul_two, iterate_add_apply]

private theorem low_hit [LinearOrder α] (P : α → α) (k : ℕ) (x : α) :
    ∃ i : ℕ, low P k x = P^[i] x := by
  induction k generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [low]
    rcases min_choice (low P k x) (low P k (jump P k x)) with h | h
    · rw [h]; exact ih x
    · obtain ⟨i, hi⟩ := ih (jump P k x)
      exact ⟨i + 2 ^ k, by rw [h, hi, jump_iterate, iterate_add_apply]⟩

private theorem low_le [LinearOrder α] (P : α → α) (k : ℕ) (x : α)
    (i : ℕ) (hi : i < 2 ^ k) : low P k x ≤ P^[i] x := by
  induction k generalizing x i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    rfl
  | succ k ih =>
    simp only [low]
    by_cases h : i < 2 ^ k
    · exact (min_le_left ..).trans (ih _ _ h)
    rw [pow_succ] at hi
    calc
      _ ≤ low P k (jump P k x) := min_le_right ..
      _ ≤ P^[i - 2 ^ k] (jump P k x) := ih _ _ (by omega)
      _ = P^[i] x := by rw [jump_iterate, ← iterate_add_apply, Nat.sub_add_cancel (by omega)]

private theorem low_step {h : ℕ} {P : Fin (2 ^ h) → Fin (2 ^ h)}
    (hp : Injective P) (x : Fin (2 ^ h)) : low P h (P x) = low P h x := by
  have hpos (y) : 0 < minimalPeriod P y :=
    minimalPeriod_pos_of_mem_periodicPts (by rw [injective_iff_periodicPts_eq_univ.mp hp]; trivial)
  have hmin (y) (i : ℕ) : low P h y ≤ P^[i] y := by
    rw [← iterate_mod_minimalPeriod_eq]
    apply low_le
    exact (Nat.mod_lt _ (hpos y)).trans_le (minimalPeriod_le_card.trans_eq (Fintype.card_fin _))
  apply le_antisymm
  · obtain ⟨i, hi⟩ := low_hit P h x
    have he : P^[minimalPeriod P x - 1] (P x) = x := by
      rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (hpos x)]
      exact isPeriodicPt_minimalPeriod _ _
    rw [hi]
    simpa only [iterate_add_apply, he] using hmin (P x) (i + (minimalPeriod P x - 1))
  · obtain ⟨i, hi⟩ := low_hit P h (P x)
    rw [hi, ← iterate_succ_apply]
    exact hmin x _

private theorem no_mirror {L R : α → α} (hl : Involutive L) (hr : Involutive R)
    (hf : ∀ x, L x = x ↔ R x = x) (k : ℕ) (x : α) (hx : L x ≠ x) :
    (R ∘ L)^[k] x ≠ L x := by
  have hL (y) (hy : L y ≠ y) : L (L y) ≠ L y := hl.injective.ne hy
  have hR (y) (hy : L y ≠ y) : L (R y) ≠ R y :=
    (hf _).not.mpr (hr.injective.ne ((hf _).not.mp hy))
  induction k using Nat.twoStepInduction generalizing x with
  | zero => exact hx.symm
  | one => exact (hf _).not.mp (hL x hx)
  | more k ih _ =>
    intro h
    rw [iterate_succ_apply', iterate_succ_apply] at h
    have he : (R ∘ L) (L ((R ∘ L) x)) = L x := by simp only [comp_apply, hl _, hr _]
    exact ih ((R ∘ L) x) (hR _ (hL x hx))
      ((hr.injective.comp hl.injective) (h.trans he.symm))

variable {h : ℕ} {L R : Fin (2 ^ h) → Fin (2 ^ h)}

private theorem low_ne (hl : Involutive L) (hr : Involutive R) (hf : ∀ x, L x = x ↔ R x = x)
    {x : Fin (2 ^ h)} (hx : L x ≠ x) : low (R ∘ L) h x ≠ low (R ∘ L) h (L x) := by
  intro e
  obtain ⟨i, hi⟩ := low_hit (R ∘ L) h x
  obtain ⟨j, hj⟩ := low_hit (R ∘ L) h (L x)
  rw [hi, hj] at e
  have hp := hr.injective.comp hl.injective
  rcases le_total j i with hh | hh
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [iterate_add_apply] at e
    exact no_mirror hl hr hf k x hx ((hp.iterate j) e)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [iterate_add_apply] at e
    exact no_mirror hl hr hf k (L x) (hl.injective.ne hx) (((hp.iterate i) e.symm).trans (hl x).symm)

theorem colour_left (hl : Involutive L) (hr : Involutive R) (hf : ∀ x, L x = x ↔ R x = x)
    {x : Fin (2 ^ h)} (hx : L x ≠ x) : colour h L R (L x) = !(colour h L R x) := by
  unfold colour
  rw [hl x]
  rcases lt_or_gt_of_ne (low_ne hl hr hf hx) with h | h <;> simp [h, h.not_gt]

theorem colour_right (hl : Involutive L) (hr : Involutive R) (hf : ∀ x, L x = x ↔ R x = x)
    {x : Fin (2 ^ h)} (hx : L x ≠ x) : colour h L R (R x) = !(colour h L R x) := by
  rw [← colour_left hl hr hf hx]
  have hp := hr.injective.comp hl.injective
  have h₁ := low_step hp (L x)
  have h₂ := low_step hp (L (R x))
  simp only [comp_apply, hl _, hr _] at h₁ h₂
  simp only [colour, h₁, ← h₂, hl _]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-!
# Pairing adjacent active edges

After sorting, the active edges incident to any initial segment of
vertices form a prefix. Its length is even, so adjacent pairs never
straddle a change of vertex or the end of the active region.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h k : ℕ}

def permutation (f : Fin (2 ^ h) → Fin (2 ^ k)) (a : Fin (2 ^ h) → Bool) :=
  Tuple.sort (fun i => toLex (!a i, toLex (f i, i)))

def toggle : (h : ℕ) → Fin (2 ^ h) → Fin (2 ^ h)
  | 0, i => i
  | h + 1, i => ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
      have := i.isLt
      simp only [pow_succ] at *
      split <;> omega⟩

def partner (f : Fin (2 ^ h) → Fin (2 ^ k)) (a : Fin (2 ^ h) → Bool) (i : Fin (2 ^ h)) : Fin (2 ^ h) :=
  if a i then permutation f a (toggle h ((permutation f a).symm i)) else i

def EvenFibers (f : Fin (2 ^ h) → Fin (2 ^ k)) (a : Fin (2 ^ h) → Bool) : Prop :=
  ∀ j, Even (Finset.univ.filter fun i => a i = true ∧ f i = j).card

theorem toggle_involutive (h : ℕ) : Function.Involutive (toggle h) := by
  intro i
  cases h with
  | zero => rfl
  | succ h =>
    apply Fin.ext
    simp only [toggle]
    split_ifs <;> omega

variable {f : Fin (2 ^ h) → Fin (2 ^ k)} {a : Fin (2 ^ h) → Bool}

private theorem ordered {i j : Fin (2 ^ h)} (hij : i ≤ j) (ha : a (permutation f a j) = true) :
    a (permutation f a i) = true ∧ f (permutation f a i) ≤ f (permutation f a j) := by
  have hs := Tuple.monotone_sort (fun i => toLex (!a i, toLex (f i, i))) hij
  let σ := permutation f a
  change toLex (!a (σ i), toLex (f (σ i), σ i)) ≤ toLex (!a (σ j), toLex (f (σ j), σ j)) at hs
  rw [Prod.Lex.toLex_le_toLex, ha] at hs
  rcases hs with he | ⟨he, hr⟩
  · cases e : a (σ i) <;> simp [e] at he
    exact absurd he (by decide)
  · refine ⟨by simpa using he, ?_⟩
    rcases Prod.Lex.toLex_le_toLex.mp hr with hl | hl
    · exact hl.le
    · exact hl.1.le

private theorem EvenFibers.prefix_even (he : EvenFibers f a) (j : Fin (2 ^ k)) :
    Even (Finset.univ.filter fun i => a i = true ∧ f i ≤ j).card := by
  let S := Finset.univ.filter (fun i => a i)
  have hh := Finset.sum_card_fiberwise_eq_card_filter S (Finset.Iic j) f
  simp only [S, Finset.filter_filter, Finset.mem_Iic] at hh
  rw [← hh]
  choose b hb using he
  exact ⟨∑ t ∈ Finset.Iic j, b t, by simp only [hb, Finset.sum_add_distrib]⟩

private theorem EvenFibers.adjacent (he : EvenFibers f a) {i j : Fin (2 ^ h)}
    (hi : i.val % 2 = 0) (hj : j.val = i.val + 1) (ha : a (permutation f a i) = true) :
    a (permutation f a j) = true ∧ f (permutation f a j) = f (permutation f a i) := by
  let σ := permutation f a
  by_contra bad
  have hn : (Finset.Iic i).card = (Finset.univ.filter fun l => a l = true ∧ f l ≤ f (σ i)).card := by
    apply Finset.card_equiv σ
    intro s
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hsi => ordered hsi ha, fun ⟨hs, hf⟩ => ?_⟩
    by_contra! hlt
    obtain ⟨ha', hf'⟩ := ordered (show j ≤ s by omega) hs
    exact bad ⟨ha', le_antisymm (hf'.trans hf) (ordered (show i ≤ j by omega) ha').2⟩
  obtain ⟨t, ht⟩ := he.prefix_even (f (σ i))
  rw [← hn, Fin.card_Iic] at ht
  omega

private theorem EvenFibers.neighbor (he : EvenFibers f a) (i : Fin (2 ^ h))
    (ha : a (permutation f a i) = true) :
    a (permutation f a (toggle h i)) = true ∧
    f (permutation f a (toggle h i)) = f (permutation f a i) ∧ toggle h i ≠ i := by
  cases h with
  | zero =>
    let z := permutation f a i
    let S := Finset.univ.filter (fun j => a j = true ∧ f j = f z)
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, rfl⟩⟩
    have hle : S.card ≤ 1 := by simpa using Finset.card_le_univ S
    obtain ⟨b, hb⟩ : Even S.card := he (f z)
    omega
  | succ h =>
    let j := toggle (h + 1) i
    by_cases ht : i.val % 2 = 0
    · have hj : j.val = i.val + 1 := by simp [j, toggle, ht]
      obtain ⟨ha', heq⟩ := he.adjacent ht hj ha
      exact ⟨ha', heq, show j ≠ i by omega⟩
    · have hj : j.val = i.val - 1 := by simp [j, toggle, ht]
      have ha' := (ordered (show j ≤ i by omega) ha).1
      obtain ⟨_, heq⟩ := he.adjacent (i := j) (j := i) (by omega) (by omega) ha'
      exact ⟨ha', heq.symm, show j ≠ i by omega⟩

private theorem EvenFibers.active (he : EvenFibers f a) {i : Fin (2 ^ h)} (hi : a i = true) :
    a (partner f a i) = true ∧ f (partner f a i) = f i ∧ partner f a i ≠ i := by
  obtain ⟨j, rfl⟩ := (permutation f a).surjective i
  simpa [partner, hi] using he.neighbor j hi

theorem EvenFibers.fixed (he : EvenFibers f a) (i : Fin (2 ^ h)) :
    partner f a i = i ↔ a i = false := by
  cases hi : a i
  · simp [partner, hi]
  · simp [(he.active hi).2.2]

theorem EvenFibers.preserve (he : EvenFibers f a) (i : Fin (2 ^ h)) : f (partner f a i) = f i := by
  cases hi : a i
  · rw [(he.fixed i).mpr hi]
  · exact (he.active hi).2.1

theorem EvenFibers.involutive (he : EvenFibers f a) : Function.Involutive (partner f a) := by
  intro i
  cases hi : a i
  · rw [(he.fixed i).mpr hi, (he.fixed i).mpr hi]
  · have ha := (he.active hi).1
    rw [partner, if_pos ha, partner, if_pos hi, Equiv.symm_apply_apply,
      toggle_involutive, Equiv.apply_symm_apply]

def split {h k : ℕ} (f g : Fin (2 ^ h) → Fin (2 ^ k)) (a : Fin (2 ^ h) → Bool) :=
  colour h (partner f a) (partner g a)

private theorem EvenFibers.half (he : EvenFibers f a) {c : Fin (2 ^ h) → Bool}
    (hc : ∀ i, a i = true → c (partner f a i) = !(c i)) (j : Fin (2 ^ k)) (b : Bool) :
    2 * (Finset.univ.filter fun i => a i = true ∧ f i = j ∧ c i = b).card =
      (Finset.univ.filter fun i => a i = true ∧ f i = j).card := by
  let S := Finset.univ.filter (fun i => a i = true ∧ f i = j)
  have eq : (S.filter fun i => c i = b).card = (S.filter fun i => c i ≠ b).card := by
    apply Finset.card_equiv he.involutive.toPerm
    intro i
    change i ∈ _ ↔ partner f a i ∈ _
    simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, he.preserve]
    cases hi : a i
    · rw [(he.fixed i).mpr hi, hi]
      simp
    · rw [(he.active hi).1, hc i hi]
      cases b <;> cases c i <;> simp
  have sum := Finset.card_filter_add_card_filter_not (s := S) (fun i => c i = b)
  rw [← eq, ← two_mul] at sum
  simpa only [S, Finset.filter_filter, and_assoc] using sum

theorem split_balanced {g : Fin (2 ^ h) → Fin (2 ^ k)} (hf : EvenFibers f a) (hg : EvenFibers g a)
    (j : Fin (2 ^ k)) (b : Bool) :
    2 * (Finset.univ.filter fun i => a i = true ∧ f i = j ∧ split f g a i = b).card =
      (Finset.univ.filter fun i => a i = true ∧ f i = j).card ∧
    2 * (Finset.univ.filter fun i => a i = true ∧ g i = j ∧ split f g a i = b).card =
      (Finset.univ.filter fun i => a i = true ∧ g i = j).card := by
  have eq (i) : partner f a i = i ↔ partner g a i = i := (hf.fixed i).trans (hg.fixed i).symm
  exact ⟨hf.half (fun i hi => colour_left hf.involutive hg.involutive eq (hf.active hi).2.2) j b,
    hg.half (fun i hi => colour_right hf.involutive hg.involutive eq (hf.active hi).2.2) j b⟩

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # Polynomial overhead for compositions and parallel operations -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {F : Type} [Field F] {h k c d : ℕ} {A D E : Format} {f : A.obj → D.obj}

private theorem grow (h k c : ℕ) :
    100 * (2 ^ h * (100 + k) ^ c) ≤ 2 ^ h * (100 + k) ^ (c + 1) := by
  rw [mul_comm 100, pow_succ, ← mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

namespace Cheap

theorem mono (hf : Cheap F h k A D f c) (le : c ≤ d) : Cheap F h k A D f d := by
  obtain ⟨m, hf, hm⟩ := hf
  exact ⟨m, hf, hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) le))⟩

theorem widen {l : ℕ} (hf : Cheap F h k A D f c) (le : k ≤ l) : Cheap F h l A D f c := by
  obtain ⟨m, hf, hm⟩ := hf
  exact ⟨m, hf, hm.trans (by gcongr)⟩

theorem comp {g : D.obj → E.obj} (hf : Cheap F h k A D f c) (hg : Cheap F h k D E g d) :
    Cheap F h k A E (g ∘ f) (max c d + 1) := by
  obtain ⟨m, hf, hm⟩ := hf.mono (le_max_left c d)
  obtain ⟨n, hg, hn⟩ := hg.mono (le_max_right c d)
  exact ⟨_, hf.comp hg, le_trans (by omega) (grow h k (max c d))⟩

theorem pair {g : A.obj → E.obj} (hf : Cheap F h k A D f c) (hg : Cheap F h k A E g d) :
    Cheap F h k A (.pair D E) (fun x => (f x, g x)) (max c d + 1) := by
  obtain ⟨m, hf, hm⟩ := hf.mono (le_max_left c d)
  obtain ⟨n, hg, hn⟩ := hg.mono (le_max_right c d)
  refine ⟨_, hf.pair hg, le_trans ?_ (grow h k (max c d))⟩
  rw [Format.width_pair]
  omega

theorem id (F : Type) [Field F] (ha : A.width ≤ 2 ^ h * (100 + k) ^ c) :
    Cheap F h k A A _root_.id (c + 1) :=
  ⟨_, Circuit.id F A, le_trans (by omega) (grow h k c)⟩

theorem const (F : Type) [Field F] (ha : A.width ≤ 2 ^ h * (100 + k) ^ c)
    (hd : D.width ≤ 2 ^ h * (100 + k) ^ c) (x : D.obj) :
    Cheap F h k A D (fun _ => x) (c + 1) := by
  have t : Install.Depends (fun _ : A.pins → Bool => D.code x) 0 :=
    fun _ => ⟨∅, by simp, fun _ _ _ => rfl⟩
  refine ⟨_, t.bnet F, le_trans ?_ (grow h k c)⟩
  change A.width + D.width + (A.width + 16 * D.width) ≤ _
  omega

theorem project (F : Type) [Field F] (ha : A.width ≤ 2 ^ h * (100 + k) ^ c)
    (hd : D.width ≤ 2 ^ h * (100 + k) ^ c) (e : D.pins → A.pins)
    (he : ∀ x i, D.code (f x) i = A.code x (e i)) : Cheap F h k A D f (c + 1) :=
  ⟨_, Circuit.project e he, le_trans (by omega) (grow h k c)⟩

theorem fst {f : A.obj → D.obj × E.obj} (hf : Cheap F h k A (.pair D E) f c) :
    Cheap F h k A D (fun x => (f x).1) (c + 1) := by
  obtain ⟨m, hf, hm⟩ := hf
  have hp := Circuit.project (F := F) (A := .pair D E) (D := D) (f := Prod.fst) Sum.inl
    (fun _ _ => rfl)
  refine ⟨_, hf.comp hp, le_trans ?_ (grow h k c)⟩
  simp only [Format.width_pair] at hm ⊢
  omega

theorem snd {f : A.obj → D.obj × E.obj} (hf : Cheap F h k A (.pair D E) f c) :
    Cheap F h k A E (fun x => (f x).2) (c + 1) := by
  obtain ⟨m, hf, hm⟩ := hf
  have hp := Circuit.project (F := F) (A := .pair D E) (D := E) (f := Prod.snd) Sum.inr
    (fun _ _ => rfl)
  refine ⟨_, hf.comp hp, le_trans ?_ (grow h k c)⟩
  simp only [Format.width_pair] at hm ⊢
  omega

theorem map (f : B h → A.obj → D.obj) (hf : ∀ i, Cheap F 0 k A D (f i) c) :
    Cheap F h k (.vec h A) (.vec h D) (fun x i => f i (x i)) c := by
  let m := (100 + k) ^ c - (A.width + D.width)
  have hc (i) : Circuit F A D (f i) m := by
    obtain ⟨_, hh, hm⟩ := hf i
    exact hh.mono (by simp [m] at *; omega)
  refine ⟨_, Circuit.map f hc, ?_⟩
  obtain ⟨_, _, hm⟩ := hf 0
  simp only [Format.width_vec, ← mul_add]
  exact Nat.mul_le_mul_left _ (by simp [m] at *; omega)

theorem zip {B : Format} {f : A.obj → (Coloring.B h → D.obj) × (Coloring.B h → B.obj)}
    (hf : Cheap F h k A (.pair (.vec h D) (.vec h B)) f c) :
    Cheap F h k A (.vec h (.pair D B)) (fun x i => ((f x).1 i, (f x).2 i)) (c + 1) := by
  let g (y : (Coloring.B h → D.obj) × (Coloring.B h → B.obj)) (i : Coloring.B h) := (y.1 i, y.2 i)
  have hz := Circuit.project (F := F) (A := .pair (.vec h D) (.vec h B))
    (D := .vec h (.pair D B)) (f := g) (Equiv.prodSumDistrib _ _ _)
    (by rintro x ⟨i, j | j⟩ <;> rfl)
  obtain ⟨_, hf, hm⟩ := hf
  refine ⟨_, hf.comp hz, le_trans ?_ (grow h k c)⟩
  simp only [Format.width_vec, Format.width_pair, mul_add] at hm ⊢
  omega

theorem iterate {f : A.obj → A.obj} (hf : Cheap F h k A A f c) {r : ℕ} (hr : r ≤ k) :
    Cheap F h k A A (f^[r]) (c + 1) := by
  obtain ⟨m, hf, hm⟩ := hf
  have it (r : ℕ) : Circuit F A A (f^[r]) (A.width + r * m) := by
    induction r with
    | zero => simpa using Circuit.id F A
    | succ r ih =>
      rw [Function.iterate_succ', Nat.succ_mul, ← Nat.add_assoc]
      exact ih.comp hf
  refine ⟨_, it r, ?_⟩
  rw [pow_succ, ← mul_assoc]
  have := Nat.mul_le_mul hr (show m ≤ 2 ^ h * (100 + k) ^ c by omega)
  rw [mul_add, mul_comm _ 100, mul_comm _ k]
  omega

end Cheap
end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-! # Bitonic sorting in a prescribed order on encoded records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private theorem exchange {F : Type} [Field F] (t : ℕ) [L : LinearOrder (Val (word t))]
    {m : ℕ} (p : DNet F (.pair (word t) (word t)) .bit (fun x => decide (L.lt x.1 x.2)) m) :
    DNet F (.pair (word t) (word t)) (.pair (word t) (word t))
      (fun x => (min x.1 x.2, max x.1 x.2)) (m + 100 * (1 + t)) := by
  let a := word t
  have lo := selectWord F t
  have hi := lo.pre ((Rewire.swap a a).par (.id .bit))
  have k := ((DNet.id F (.pair a a)).pair p).comp (lo.pair hi)
  convert k.mono (n := m + 100 * (1 + t)) (by simp [wd, a]; omega) using 1
  funext ⟨x, y⟩
  by_cases hh : x < y
  · simp [hh, min_eq_left hh.le, max_eq_right hh.le]
  · simp [hh, min_eq_right (le_of_not_gt hh), max_eq_left (le_of_not_gt hh)]

variable {F : Type} [Field F] {A : Format} [LinearOrder A.obj] {m : ℕ}

theorem Circuit.sort (cmp : Circuit F (.pair A A) .bit (fun x => decide (x.1 < x.2)) m)
    (h : ℕ) :
    Circuit F (.vec h A) (.vec h A) (fun x => x ∘ Tuple.sort x)
      (2 ^ h * (h + 1) ^ 2 * (m + 100 * (1 + A.width) + A.width)) := by
  let t := A.width
  let a := word t
  let e : A.pins ≃ slots (word A.width) := Fintype.equivOfCardEq (by simp [Format.width])
  let decode (x : Val a) := A.code.symm (bits a x ∘ e)
  have inj : Function.Injective decode := by
    intro x y eq
    have hh := A.code.symm.injective eq
    apply (bits a).injective
    funext j
    simpa using congrFun hh (e.symm j)
  let ord : LinearOrder (Val a) := LinearOrder.lift' decode inj
  let _ := ord
  have hd : DNet F (.pair a a) .bit (fun x => decide (ord.lt x.1 x.2)) m :=
    cmp (.pair a a) .bit (e.sumCongr e) (.refl _)
  have hn := sortTree_net (exchange t hd) h
  rw [wd_word] at hn
  obtain ⟨L, hL⟩ := Layout.exists_tree a h
  let i := ((Equiv.refl (B h)).prodCongr e).trans L.positions
  apply Circuit.of_dnet (a := tree h a) (b := tree h a) i i hn
  intro x
  let read (y : Val (tree h a)) := decode ∘ L.read y
  have er (y : Val (tree h a)) :
      (Format.vec h A).code.symm (bits (tree h a) y ∘ i) = read y := by
    funext j
    change A.code.symm _ = A.code.symm _
    simp [Layout.read, i, Function.comp_def]
    rfl
  have ho : read (sortTree h x) = read x ∘ Tuple.sort (read x) := by
    apply List.ofFn_injective
    have ep (y : Val (tree h a)) : List.ofFn (read y) = (flatten h y).map decode := by
      rw [← hL y, List.map_ofFn]
    rw [ep]
    refine List.Perm.eq_of_pairwise' ?_ (Tuple.monotone_sort _).sortedLE_ofFn.pairwise ?_
    · exact List.pairwise_map.mpr (sortTree_sorted h x)
    · exact ((sortTree_perm h x).map decode).trans
        ((ep x).symm ▸ (Equiv.Perm.ofFn_comp_perm ..).symm)
  apply (Format.vec h A).code.symm.injective
  rw [Equiv.symm_apply_apply, er, er]
  exact ho

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # Comparing little-endian addresses -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private abbrev two := Wire.pair .bit .bit
private abbrev twoWords (n : ℕ) := Wire.pair (word n) (word n)

private def cmp (n : ℕ) (x : Val (twoWords n)) : Val two :=
  (decide (Lookup.value n x.1 < Lookup.value n x.2),
   decide (Lookup.value n x.1 = Lookup.value n x.2))

variable (F : Type) [Field F]

private theorem cmp_net (n : ℕ) : DNet F (twoWords n) two (cmp n) (514 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    let combine (x : Val (.pair two two)) : Val two :=
      (x.2.1 || (x.2.2 && !x.1.1 && x.1.2), x.2.2 && (x.1.1 == x.1.2))
    have gate : DNet F (.pair two two) two combine 512 := by
      obtain ⟨m, hm, hc⟩ := Net.dense (.pair two two) two
        (fun x y => if combine x = y then (1 : F) else 0)
      exact ⟨m, hc, hm⟩
    have f := (((DNet.id F two).par ih).pre (.middle .bit (word n) .bit (word n))).comp gate
    convert f.mono (n := 514 * (n + 1) + 1) (by simp [wd]; omega) using 1
    funext ⟨⟨i, x⟩, ⟨j, y⟩⟩
    cases i <;> cases j <;> apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
      simp [cmp, combine, Lookup.value] <;> omega

theorem lt_net (n : ℕ) : DNet F (twoWords n) .bit
    (fun x => decide (Lookup.value n x.1 < Lookup.value n x.2)) (520 * (1 + n)) :=
  ((cmp_net F n).comp (DNet.fst F .bit .bit)).mono (by simp [wd]; omega)

theorem code_addr (n : ℕ) (x : Val (word n)) :
    (Format.addr n).code (Control.index n x) = bits (word n) x := by
  change bits (word n) ((Control.index n).symm (Control.index n x)) = _
  rw [Equiv.symm_apply_apply]

theorem decode_addr (n : ℕ) (x : Val (word n)) :
    (Format.addr n).code.symm (bits (word n) x) = Control.index n x := by
  rw [← code_addr, Equiv.symm_apply_apply]

theorem decode_pair (n : ℕ) (x : Val (twoWords n)) :
    (Format.pair (.addr n) (.addr n)).code.symm (bits (twoWords n) x) =
      (Control.index n x.1, Control.index n x.2) :=
  Prod.ext (decode_addr n x.1) (decode_addr n x.2)

theorem numeric_lt (n : ℕ) :
    Circuit F (.pair (.addr n) (.addr n)) .bit (fun x => decide (x.1 < x.2)) (1000 * (1 + n)) := by
  apply Circuit.of_dnet (.refl _) (.refl _) ((lt_net F n).mono (n := 1000 * (1 + n)) (by omega))
  intro x
  exact congrArg (fun y : B n × B n => bits .bit (decide (y.1 < y.2))) (decode_pair n x).symm

theorem numeric_min (n : ℕ) :
    Circuit F (.pair (.addr n) (.addr n)) (.addr n) (fun x => min x.1 x.2) (1000 * (1 + n)) := by
  have h := ((DNet.id F (twoWords n)).pair (lt_net F n)).comp (selectWord F n)
  apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 1000 * (1 + n)) (by simp [wd]; omega))
  intro x
  simp only [Equiv.coe_refl, Function.comp_id, decide_eq_true_eq]
  rw [decode_pair n x]
  by_cases hx : Lookup.value n x.1 < Lookup.value n x.2
  · rw [if_pos hx, min_eq_left (show Control.index n x.1 ≤ Control.index n x.2 from hx.le), code_addr]
  · rw [if_neg hx, min_eq_right (show Control.index n x.2 ≤ Control.index n x.1 from le_of_not_gt hx),
      code_addr]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # Computing the ordered permutation of an array -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

abbrev Format.lex (A D : Format) : Format :=
  ⟨Lex (A.obj × D.obj), A.pins ⊕ D.pins, (Format.pair A D).code⟩

@[simp] theorem Format.width_lex (A D : Format) :
    (A.lex D).width = A.width + D.width := Format.width_pair A D

variable {F : Type} [Field F]

theorem small {A : Format} (hw : A.width ≤ 3) (f : A.obj → Bool) :
    Circuit F A .bit f 200 := by
  have hh : Install.Depends (Format.bit.code ∘ f ∘ A.code.symm) 3 := by
    intro i
    refine ⟨Finset.univ, hw, ?_⟩
    intro x y he
    rw [funext (fun j => he j (Finset.mem_univ _))]
  exact (hh.bnet F).mono (by change A.width + 134 * 1 ≤ 200; omega)

theorem lex_lt {A D : Format} [LinearOrder A.obj] [LinearOrder D.obj] {m n : ℕ}
    (ha : Circuit F (.pair A A) .bit (fun x => decide (x.1 < x.2)) m)
    (hd : Circuit F (.pair D D) .bit (fun x => decide (x.1 < x.2)) n) :
    Circuit F (.pair (.lex A D) (.lex A D)) .bit (fun x => decide (x.1 < x.2))
      (50 * (A.width + D.width) + 2 * m + n + 200) := by
  let X := Format.pair (.lex A D) (.lex A D)
  have l := Circuit.project (F := F) (A := X) (D := .pair A A)
    (f := fun x => (x.1.1, x.2.1)) (Sum.map Sum.inl Sum.inl)
    (by rintro x (i|j) <;> rfl)
  have r := Circuit.project (F := F) (A := X) (D := .pair A A)
    (f := fun x => (x.2.1, x.1.1)) (Sum.swap ∘ Sum.map Sum.inl Sum.inl)
    (by rintro x (i|j) <;> rfl)
  have u := Circuit.project (F := F) (A := X) (D := .pair D D)
    (f := fun x => (x.1.2, x.2.2)) (Sum.map Sum.inr Sum.inr)
    (by rintro x (i|j) <;> rfl)
  have g := small (F := F) (A := .pair .bit (.pair .bit .bit)) (by simp)
    (fun x => x.1 || (!x.2.1 && x.2.2))
  have net := ((l.comp ha).pair ((r.comp ha).pair (u.comp hd))).comp g
  convert net.mono (n := 50 * (A.width + D.width) + 2 * m + n + 200)
    (by simp only [X, Format.width_pair, Format.width_lex]; omega) using 1
  funext ⟨x, y⟩
  change decide (toLex (x.1, x.2) < toLex (y.1, y.2)) = _
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Prod.Lex.toLex_lt_toLex]
  grind

private abbrev Fields (h k : ℕ) := Format.pair (.vec h (.addr k)) (.vec h .bit)
private abbrev Row (h k : ℕ) := Format.lex .bit (.lex (.addr k) (.addr h))

private def rows (h k : ℕ) (x : (Fields h k).obj) (i : B h) : (Row h k).obj :=
  toLex (!x.2 i, toLex (x.1 i, i))

private theorem prepared (F : Type) [Field F] (h k : ℕ) :
    Circuit F (Fields h k) (.vec h (Row h k)) (rows h k)
      ((Fields h k).width + 34 * (Format.vec h (Row h k)).width) := by
  classical
  have t : Install.Depends ((Format.vec h (Row h k)).code ∘ rows h k ∘ (Fields h k).code.symm) 1 := by
    rintro ⟨i, j | j | j⟩
    · refine ⟨{Sum.inr (i, ())}, by simp, fun x y e => ?_⟩
      exact congrArg Bool.not (e _ (by simp))
    · refine ⟨{Sum.inl (i, j)}, by simp, fun x y e => ?_⟩
      change (Format.addr k).code ((Format.addr k).code.symm _) _ =
        (Format.addr k).code ((Format.addr k).code.symm _) _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e _ (by simp)
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  exact t.bnet F

theorem cheap_permutation (F : Type) [Field F] (h k : ℕ) :
    Cheap F h (h + k) (.pair (.vec h (.addr k)) (.vec h .bit)) (Perm h)
      (fun x => ⇑(permutation x.1 x.2)) 40 := by
  have flag := small (F := F) (A := .pair .bit .bit) (by simp) (fun x => decide (x.1 < x.2))
  have cmp := lex_lt flag (lex_lt (numeric_lt F k) (numeric_lt F h))
  have hs := cmp.sort h
  have out := Circuit.project (F := F) (A := .vec h (Row h k)) (D := Perm h)
    (f := fun x i => (x i).2.2) (fun z => (z.1, .inr (.inr z.2))) (fun _ _ => rfl)
  have net := ((prepared F h k).comp hs).comp out
  refine (show Cheap F h (h + k) (Fields h k) (Perm h) _ 5 from ⟨_, net, ?_⟩).mono (by decide)
  simp only [Format.width_pair, Format.width_lex, Format.width_addr,
    Format.width_vec]
  rw [Format.width_bit]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # Simultaneous indirect reads of encoded data -/

namespace OAI.LinearAlgebra.MatrixExponent.Install.BNet

variable {F I J : Type} [Field F] [Fintype I] [Fintype J]
variable {f : (I → Bool) → (J → Bool)} {m : ℕ}

private theorem copiesFin (h : BNet F f m) (n : ℕ) :
    BNet F (fun (x : Fin n × I → Bool) (p : Fin n × J) =>
      f (fun j => x (p.1, j)) p.2) (n * m) := by
  induction n with
  | zero =>
    have hp := (BNet.id F (Fin 0 × I)).rename (.refl _) (Equiv.equivOfIsEmpty _ (Fin 0 × J))
    convert hp using 1
    · funext x p
      exact p.1.elim0
    · simp
  | succ n ih =>
    let e (M : Type) := (Equiv.sumProdDistrib (Fin n) (Fin 1) M).symm.trans
      (finSumFinEquiv.prodCongr (.refl M))
    have k := (h.rename (Equiv.uniqueProd I (Fin 1)).symm (Equiv.uniqueProd J (Fin 1)).symm)
    rw [Nat.succ_mul]
    convert (ih.parallel k).rename (e I) (e J) using 1
    funext x p
    obtain ⟨⟨i, j⟩ | ⟨i, j⟩, rfl⟩ := (e J).surjective p
    · simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    · rw [Fin.eq_zero i]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rfl

theorem copies (h : BNet F f m) (P : Type) [Fintype P] :
    BNet F (fun (x : P × I → Bool) (p : P × J) => f (fun j => x (p.1, j)) p.2)
      (Fintype.card P * m) := by
  let e := (Fintype.equivFin P).symm
  convert (h.copiesFin _).rename (e.prodCongr (.refl I)) (e.prodCongr (.refl J)) using 1
  funext x p
  simp

end OAI.LinearAlgebra.MatrixExponent.Install.BNet

namespace OAI.LinearAlgebra.MatrixExponent.Coloring
open Install

private theorem read_all (F : Type) [Field F] (h : ℕ) (A : Format) :
    Circuit F (.pair (.vec h A) (Perm h)) (.vec h A) (fun y i => y.1 (y.2 i))
      ((2 ^ h * A.width + 2 ^ h * h) + 2 * (A.width * (2 ^ h + 2 ^ h * h)) +
        A.width * (10000 * 2 ^ h * (h + 1) ^ 3)) := by
  let e : A.pins × (B h ⊕ (B h × slots (word h))) →
      (Format.pair (.vec h A) (Perm h)).pins :=
    fun ⟨j, p⟩ => Sum.elim (fun i => .inl (i, j)) Sum.inr p
  have r := ((Control.read_net F h).copies A.pins).pull e
  have f := r.rename (.refl _) (Equiv.prodComm A.pins (B h))
  unfold Circuit
  convert f using 1
  · funext x ⟨i, j⟩
    change A.code (A.code.symm (fun j => x (.inl (Control.decode h (fun k => x (.inr (i, k))), j)))) j = _
    rw [Equiv.apply_symm_apply]
    rfl
  · simp [Format.width, Fintype.card_sum, Fintype.card_prod]

theorem Cheap.lookup (F : Type) [Field F] (h k : ℕ) (A : Format)
    (hh : h ≤ k) (ha : A.width ≤ k) :
    Cheap F h k (.pair (.vec h A) (Perm h)) (.vec h A) (fun y i => y.1 (y.2 i)) 8 := by
  refine ⟨_, read_all F h A, ?_⟩
  simp only [Format.width_pair, Format.width_vec, Format.width_addr]
  calc
    _ = 2 ^ h * (5 * A.width + 2 * h + 2 * A.width * h + A.width * (10000 * (h + 1) ^ 3)) := by ring
    _ ≤ 2 ^ h * (5 * k + 2 * k + 2 * k * k + k * (10000 * (k + 1) ^ 3)) := by gcongr
    _ ≤ 2 ^ h * (100 + k) ^ 8 := by gcongr; ring_nf; omega

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-!
# Simultaneous finite local tables with indirect addressing

The number of neighbors and the record format stay fixed as the
address width grows. The local truth table may depend on the center.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring
open Install

variable {F : Type} [Field F] {A D : Format} {h k c t : ℕ}

theorem Circuit.share (f : B t → A.obj → D.obj) {m : ℕ} (hf : ∀ i, Circuit F A D (f i) m) :
    Circuit F A (.vec t D) (fun x i => f i x) (2 ^ t * (3 * A.width + m)) :=
  BNet.share t _ hf

theorem Cheap.share (f : B t → A.obj → D.obj) (hf : ∀ i, Cheap F h k A D (f i) c)
    (ht : 2 ^ t ≤ k) : Cheap F h k A (.vec t D) (fun x i => f i x) (c + 2) := by
  let x := 2 ^ h * (100 + k) ^ c
  have hx (i) : Circuit F A D (f i) x := by
    obtain ⟨m, hm, he⟩ := hf i
    exact hm.mono (by unfold x; omega)
  obtain ⟨m, _, hm⟩ := hf 0
  have ha : A.width ≤ x := by unfold x; omega
  have hd : D.width ≤ x := by unfold x; omega
  refine ⟨_, Circuit.share f hx, ?_⟩
  rw [Format.width_vec, pow_add, ← mul_assoc]
  change A.width + 2 ^ t * D.width + 2 ^ t * (3 * A.width + x) ≤ x * (100 + k) ^ 2
  calc
    _ ≤ x + k * x + k * (3 * x + x) := by gcongr
    _ = x * (1 + 5 * k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

theorem Cheap.fixed (F : Type) [Field F] (f : A.obj → D.obj)
    (hk : 2 * A.width + D.width + localCost A.width * D.width ≤ k) :
    Cheap F 0 k A D f 1 := by
  have hd : Depends (D.code ∘ f ∘ A.code.symm) A.width :=
    fun _ => ⟨Finset.univ, le_rfl, fun _ _ h => by rw [funext fun i => h i (Finset.mem_univ _)]⟩
  refine ⟨_, hd.bnet F, ?_⟩
  change A.width + D.width + (A.width + localCost A.width * D.width) ≤ _
  simp only [pow_zero, one_mul, pow_one]
  omega

private theorem pick (F : Type) [Field F] (A : Format) (h k t : ℕ)
    (hh : h ≤ k) (ha : A.width ≤ k) (ht : 2 ^ t ≤ k) (j : B t) :
    Cheap F h k (.pair (.vec h A) (.vec t (Perm h))) (.pair (.vec h A) (Perm h))
      (fun x => (x.1, x.2 j)) 3 := by
  let X := Format.pair (.vec h A) (.vec t (Perm h))
  let Y := Format.pair (.vec h A) (Perm h)
  have bound : A.width + 2 ^ t * h ≤ (100 + k) ^ 2 := by
    nlinarith only [ha, Nat.mul_le_mul ht hh]
  have bx : X.width ≤ 2 ^ h * (100 + k) ^ 2 := by
    simp only [X, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [mul_left_comm (2 ^ t), ← mul_add]
    exact Nat.mul_le_mul_left _ bound
  have by' : Y.width ≤ 2 ^ h * (100 + k) ^ 2 := by
    simp only [Y, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith only [ha, hh])
  apply Cheap.project F bx by' (Sum.map _root_.id (fun i => (j, i)))
  rintro x (a | b) <;> rfl

/-- Gather a bounded number of neighbors from arbitrary address vectors. -/
theorem Cheap.neighbors (F : Type) [Field F] (A : Format) (h k t : ℕ)
    (hh : h ≤ k) (ha : A.width ≤ k) (ht : 2 ^ t ≤ k) :
    Cheap F h k (.pair (.vec h A) (.vec t (Perm h))) (.vec h (.vec t A))
      (fun x i j => x.1 (x.2 j i)) 12 := by
  let X := Format.pair (.vec h A) (.vec t (Perm h))
  have each (j : B t) : Cheap F h k X (.vec h A) (fun x i => x.1 (x.2 j i)) 9 :=
    (pick F A h k t hh ha ht j).comp (Cheap.lookup F h k A hh ha)
  have all := Cheap.share _ each ht
  let Z := Format.vec t (.vec h A)
  let W := Format.vec h (.vec t A)
  have bw : W.width ≤ 2 ^ h * (100 + k) ^ 2 := by
    simp only [W, Format.width_vec]
    exact Nat.mul_le_mul_left _ (by nlinarith only [Nat.mul_le_mul ht ha])
  have bz : Z.width ≤ 2 ^ h * (100 + k) ^ 2 := by
    simpa only [Z, W, Format.width_vec, mul_left_comm] using bw
  have flip : Cheap F h k Z W (fun x i j => x j i) 3 :=
    Cheap.project F bz bw (fun p => (p.2.1, p.1, p.2.2)) fun _ _ => rfl
  have ans := all.comp flip
  simp only [Function.comp_def] at ans
  exact ans

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-!
# Evaluating address coincidences

Transpose the address lists and compare every pair at the same center.
Only the fixed-size matrix of equality bits enters the arbitrary table.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

theorem numeric_eq (F : Type) [Field F] (h : ℕ) :
    Circuit F (.pair (.addr h) (.addr h)) .bit (fun x => decide (x.1 = x.2)) (2 * h + 1) := by
  apply Circuit.of_dnet (.refl _) (.refl _) (Lookup.eq_net F h)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id, decode_pair h x, (Control.index h).injective.eq_iff]

private abbrev row (t h : ℕ) := Format.vec t (.addr h)
private abbrev pattern (t : ℕ) := Format.vec t (.vec t .bit)

private theorem row_pattern (F : Type) [Field F] (t h k : ℕ) (hh : h ≤ k) (ht : 2 ^ t ≤ k) :
    Cheap F 0 k (row t h) (pattern t) (fun x j l => decide (x j = x l)) 8 := by
  let A := Format.pair (.addr h) (.addr h)
  have bx : (row t h).width ≤ 2 ^ 0 * (100 + k) ^ 2 := by
    simp only [Format.width_vec, Format.width_addr, pow_zero, one_mul]
    nlinarith only [Nat.mul_le_mul ht hh]
  have ba : A.width ≤ 2 ^ 0 * (100 + k) ^ 2 := by
    simp only [A, Format.width_pair, Format.width_addr, pow_zero, one_mul]
    nlinarith only [hh]
  have pick (j l : B t) : Cheap F 0 k (row t h) A (fun x => (x j, x l)) 3 := by
    apply Cheap.project F bx ba (Sum.elim (fun i => (j, i)) (fun i => (l, i)))
    rintro x (i | i) <;> rfl
  have cmp : Cheap F 0 k A .bit (fun x => decide (x.1 = x.2)) 2 := by
    refine ⟨_, numeric_eq F h, ?_⟩
    simp only [A, Format.width_pair, Format.width_addr, pow_zero, one_mul]
    change h + h + 1 + (2 * h + 1) ≤ (100 + k) ^ 2
    nlinarith only [hh]
  have each (j l : B t) : Cheap F 0 k (row t h) .bit (fun x => decide (x j = x l)) 4 :=
    (pick j l).comp cmp
  exact Cheap.share _ (fun j => Cheap.share _ (each j) ht) ht

theorem Cheap.equalityTable (F : Type) [Field F] (t q : ℕ) :
    ∃ k₀, ∀ h k : ℕ, h ≤ k → k₀ ≤ k → ∀ f : (B t → B t → Bool) → B q,
      Cheap F h k (.vec t (Perm h)) (.vec h (.addr q))
        (fun w i => f (fun j l => decide (w j i = w l i))) 30 := by
  let P := pattern t
  let D := Format.addr q
  let c := 2 * P.width + D.width + Install.localCost P.width * D.width
  refine ⟨max c (2 ^ t), fun h k hh hk f => ?_⟩
  obtain ⟨hc, ht⟩ := max_le_iff.mp hk
  let X := Format.vec t (Perm h)
  let Y := Format.vec h (row t h)
  have hy : Y.width ≤ 2 ^ h * (100 + k) ^ 2 := by
    simp only [Y, Format.width_vec, Format.width_addr]
    exact Nat.mul_le_mul_left _ (by nlinarith only [Nat.mul_le_mul ht hh])
  have hx : X.width ≤ 2 ^ h * (100 + k) ^ 2 := by
    simpa only [X, Y, Format.width_vec, mul_left_comm] using hy
  have tr : Cheap F h k X Y (fun w i j => w j i) 3 :=
    Cheap.project F hx hy (fun p => (p.2.1, p.1, p.2.2)) fun _ _ => rfl
  have table : Cheap F 0 k P D f 1 := Cheap.fixed F _ hc
  have one := (row_pattern F t h k hh ht).comp table
  have net := tr.comp (Cheap.map _ (fun _ => one))
  exact net.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Coloring.Shift -/
section
/-!
# Halving integral edge multiplicities

Split the edges of odd multiplicity at both sets of vertices. Keeping
the colour with fewer odd dummy edges halves every vertex degree and
at least halves the total number of dummy edges.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h k : ℕ}

def stock (f : Fin (2 ^ h) → Fin (2 ^ k)) (m : Fin (2 ^ h) → ℕ) (j : Fin (2 ^ k)) :=
  ∑ i ∈ Finset.univ.filter (fun i => f i = j), m i

def dummyStock (δ : Fin (2 ^ h) → Bool) (m : Fin (2 ^ h) → ℕ) :=
  ∑ i ∈ Finset.univ.filter (fun i => δ i), m i

def oddMask (m : Fin (2 ^ h) → ℕ) (i : Fin (2 ^ h)) := decide (m i % 2 = 1)

def minority (δ a c : Fin (2 ^ h) → Bool) : Bool :=
  decide ((Finset.univ.filter (fun i => δ i = true ∧ a i = true ∧ c i = true)).card ≤
    (Finset.univ.filter (fun i => δ i = true ∧ a i = true ∧ c i = false)).card)

def halve (f g : Fin (2 ^ h) → Fin (2 ^ k)) (δ : Fin (2 ^ h) → Bool) (m : Fin (2 ^ h) → ℕ)
    (i : Fin (2 ^ h)) : ℕ :=
  let a := oddMask m
  let c := split f g a
  m i / 2 + if a i && (c i == minority δ a c) then 1 else 0

variable {f g : Fin (2 ^ h) → Fin (2 ^ k)} {δ : Fin (2 ^ h) → Bool} {m : Fin (2 ^ h) → ℕ}

private theorem stock_sum (S : Finset (Fin (2 ^ h))) (m : Fin (2 ^ h) → ℕ) :
    ∑ i ∈ S, m i = 2 * (∑ i ∈ S, m i / 2) + (S.filter (fun i => oddMask m i)).card := by
  rw [Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [oddMask, decide_eq_true_eq]
  split <;> omega

private theorem halve_sum (S : Finset (Fin (2 ^ h))) :
    ∑ i ∈ S, halve f g δ m i = (∑ i ∈ S, m i / 2) +
      (S.filter (fun i => oddMask m i = true ∧
        split f g (oddMask m) i = minority δ (oddMask m) (split f g (oddMask m)))).card := by
  simp only [halve, Bool.and_eq_true, beq_iff_eq, Finset.sum_add_distrib, Finset.card_filter]

private theorem even_mask (hf : ∀ j, Even (stock f m j)) : EvenFibers f (oddMask m) := by
  intro j
  obtain ⟨n, hn⟩ := hf j
  rw [stock, stock_sum] at hn
  simp only [Finset.filter_filter, and_comm (a := f _ = j)] at hn
  refine ⟨n - ∑ i ∈ Finset.univ.filter (fun i => f i = j), m i / 2, ?_⟩
  omega

theorem stock_halve (hf : ∀ j, Even (stock f m j)) (hg : ∀ j, Even (stock g m j))
    (δ : Fin (2 ^ h) → Bool) (j : Fin (2 ^ k)) :
    2 * stock f (halve f g δ m) j = stock f m j ∧
    2 * stock g (halve f g δ m) j = stock g m j := by
  let a := oddMask m
  let c := split f g a
  let b := minority δ a c
  have aux (p : Fin (2 ^ h) → Fin (2 ^ k))
      (hp : 2 * (Finset.univ.filter (fun i => a i = true ∧ p i = j ∧ c i = b)).card =
        (Finset.univ.filter (fun i => a i = true ∧ p i = j)).card) :
      2 * stock p (halve f g δ m) j = stock p m j := by
    unfold stock
    rw [halve_sum, stock_sum _ m, mul_add]
    simp only [Finset.filter_filter, and_comm (a := p _ = j) (b := oddMask m _ = true),
      and_left_comm (a := p _ = j)]
    exact congrArg _ hp
  obtain ⟨hl, hr⟩ := split_balanced (even_mask hf) (even_mask hg) j b
  exact ⟨aux f hl, aux g hr⟩

private theorem minority_le (δ a c : Fin (2 ^ h) → Bool) :
    2 * (Finset.univ.filter fun i => δ i = true ∧ a i = true ∧ c i = minority δ a c).card ≤
      (Finset.univ.filter fun i => δ i = true ∧ a i = true).card := by
  let S := Finset.univ.filter (fun i => δ i = true ∧ a i = true)
  let num (b : Bool) := (Finset.univ.filter fun i => δ i = true ∧ a i = true ∧ c i = b).card
  have hs : num true + num false = S.card := by
    have he := Finset.card_filter_add_card_filter_not (s := S) (fun i => c i = true)
    simpa [S, num, Finset.filter_filter, and_assoc] using he
  change 2 * num (decide (num true ≤ num false)) ≤ S.card
  by_cases hd : num true ≤ num false
  · rw [decide_eq_true hd]
    omega
  · rw [decide_eq_false hd]
    omega

theorem dummy_halve (f g : Fin (2 ^ h) → Fin (2 ^ k)) (δ : Fin (2 ^ h) → Bool) (m : Fin (2 ^ h) → ℕ) :
    2 * dummyStock δ (halve f g δ m) ≤ dummyStock δ m := by
  unfold dummyStock
  rw [halve_sum, stock_sum _ m, mul_add]
  simp only [Finset.filter_filter]
  exact Nat.add_le_add_left (minority_le δ _ _) _

theorem halve_le (f g : Fin (2 ^ h) → Fin (2 ^ k)) (δ : Fin (2 ^ h) → Bool)
    (m : Fin (2 ^ h) → ℕ) (i : Fin (2 ^ h)) : halve f g δ m i ≤ m i := by
  simp only [halve, Bool.and_eq_true, oddMask, decide_eq_true_eq]
  split <;> omega

/-- Starting at power-of-two degree, repeated halving selects one edge
at each supported vertex. A strictly smaller dummy budget vanishes. -/
theorem perfect {d : ℕ} (S : Finset (Fin (2 ^ k)))
    (hf : ∀ j, stock f m j = if j ∈ S then 2 ^ d else 0)
    (hg : ∀ j, stock g m j = if j ∈ S then 2 ^ d else 0) (hd : dummyStock δ m < 2 ^ d) :
    let y := (halve f g δ)^[d] m
    (∀ j, stock f y j = if j ∈ S then 1 else 0) ∧
    (∀ j, stock g y j = if j ∈ S then 1 else 0) ∧
    (∀ i, y i ≤ m i) ∧ ∀ i, δ i = true → y i = 0 := by
  induction d generalizing m with
  | zero =>
    refine ⟨hf, hg, fun i => le_rfl, fun i hi => ?_⟩
    change m i = 0
    have h : m i ≤ dummyStock δ m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [hi])
    omega
  | succ d ih =>
    have he (j : Fin (2 ^ k)) : Even (if j ∈ S then 2 ^ (d + 1) else 0 : ℕ) := by
      split
      · exact ⟨2 ^ d, by rw [pow_succ, mul_two]⟩
      · exact ⟨0, rfl⟩
    have hp := stock_halve (fun j => (hf j).symm ▸ he j) (fun j => (hg j).symm ▸ he j) δ
    have next (j : Fin (2 ^ k)) :
        stock f (halve f g δ m) j = (if j ∈ S then 2 ^ d else 0) ∧
        stock g (halve f g δ m) j = (if j ∈ S then 2 ^ d else 0) := by
      obtain ⟨hl, hr⟩ := hp j
      rw [hf, pow_succ] at hl
      rw [hg, pow_succ] at hr
      split_ifs at * <;> omega
    have hs := dummy_halve f g δ m
    rw [pow_succ] at hd
    obtain ⟨hl, hr, hm, hz⟩ := ih (fun j => (next j).1) (fun j => (next j).2) (by omega)
    rw [Function.iterate_succ_apply]
    exact ⟨hl, hr, fun i => (hm i).trans (halve_le f g δ m i), hz⟩

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # Incrementing and shifting little-endian addresses -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

def double {n : ℕ} (x : B n) (b : Bool) : B (n + 1) :=
  ⟨2 * x.val + b.toNat, by have := x.isLt; cases b <;> simp [pow_succ] <;> omega⟩

def half {n : ℕ} (x : B n) : B n := ⟨x.val / 2, (Nat.div_le_self ..).trans_lt x.isLt⟩

def odd {n : ℕ} (x : B n) : Bool := decide (x.val % 2 = 1)

private theorem inc_value (n : ℕ) (x : Val (word n)) :
    Lookup.value n (Lookup.inc n x) =
      if Lookup.value n x + 1 < 2 ^ n then Lookup.value n x + 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, y⟩ := x
    have := Control.value_lt n y
    cases b <;> simp [Lookup.inc, Lookup.value, ih, pow_succ] <;> split_ifs <;> omega

private def extend : (n : ℕ) → Val (word n) → Val (word (n + 1))
  | 0, _ => (false, ())
  | n + 1, x => (x.1, extend n x.2)

private theorem extend_value (n : ℕ) (x : Val (word n)) :
    Lookup.value (n + 1) (extend n x) = Lookup.value n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change x.1.toNat + 2 * Lookup.value (n + 1) (extend n x.2) = _
    rw [ih]
    rfl

variable (F : Type) [Field F]

private theorem extend_net (n : ℕ) : DNet F (word n) (word (n + 1)) (extend n) (n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih => exact ((DNet.id F .bit).par ih).mono (by simp [wd]; omega)

/-- Append a zero as the new most significant bit. -/
theorem numeric_extend (n : ℕ) :
    Circuit F (.addr n) (.addr (n + 1))
      (fun x => Fin.castLE (by rw [pow_succ]; omega) x) (n + 1) := by
  apply Circuit.of_dnet (.refl _) (.refl _) (extend_net F n)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr, ← code_addr]
  congr 1
  exact Fin.ext (extend_value n x)

theorem numeric_select (n : ℕ) :
    Circuit F (.pair (.pair (.addr n) (.addr n)) .bit) (.addr n)
      (fun x => if x.2 then x.1.1 else x.1.2) (1000 * (1 + n)) := by
  apply Circuit.of_dnet (.refl _) (.refl _) ((selectWord F n).mono (n := 1000 * (1 + n)) (by omega))
  intro x
  let f (p : (B n × B n) × Bool) := (Format.addr n).code (if p.2 then p.1.1 else p.1.2)
  have hd : (Format.pair (.pair (.addr n) (.addr n)) .bit).code.symm
      (bits (.pair (.pair (word n) (word n)) .bit) x) =
      ((Control.index n x.1.1, Control.index n x.1.2), x.2) :=
    Prod.ext (decode_pair n x.1) rfl
  refine Eq.trans ?_ (congrArg f hd.symm)
  obtain ⟨⟨a, b⟩, c⟩ := x
  cases c <;> exact (code_addr n _).symm

theorem numeric_inc (n : ℕ) :
    Circuit F (.addr n) (.addr n) (fun x => x + 1) (1000 * (1 + n)) := by
  apply Circuit.of_dnet (.refl _) (.refl _) ((Lookup.inc_net F n).mono (n := 1000 * (1 + n)) (by omega))
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr n x, ← code_addr n (Lookup.inc n x)]
  congr 1
  apply Fin.ext
  change Lookup.value n (Lookup.inc n x) = (Lookup.value n x + 1 % 2 ^ n) % 2 ^ n
  rw [Nat.add_mod_mod, inc_value]
  have := Control.value_lt n x
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · rw [show Lookup.value n x + 1 = 2 ^ n by omega, Nat.mod_self]

theorem numeric_double (n : ℕ) :
    Circuit F (.pair (.addr n) .bit) (.addr (n + 1)) (fun x => double x.1 x.2) (1000 * (1 + n)) := by
  have h := (DNet.id F (.pair (word n) .bit)).post (.swap _ _)
  apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 1000 * (1 + n)) (by simp [wd]; omega))
  intro x
  change bits (word (n + 1)) (x.2, x.1) =
    (Format.addr (n + 1)).code (double ((Format.addr n).code.symm (bits (word n) x.1)) x.2)
  rw [decode_addr, ← code_addr]
  congr 1
  apply Fin.ext
  exact Nat.add_comm _ _

theorem numeric_half (n : ℕ) :
    Circuit F (.addr n) (.addr n) half (1000 * (1 + n)) := by
  cases n with
  | zero =>
    convert (Circuit.id F (.addr 0)).mono (n := 1000 * (1 + 0)) (by simp) using 1
    funext x
    exact @Subsingleton.elim (Fin 1) _ _ _
  | succ n =>
    have h := (DNet.snd F .bit (word n)).comp (extend_net F n)
    apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 1000 * (1 + (n + 1))) (by simp [wd]; omega))
    intro x
    change bits (word (n + 1)) (extend n x.2) =
      (Format.addr (n + 1)).code (half ((Format.addr (n + 1)).code.symm (bits (word (n + 1)) x)))
    rw [decode_addr, ← code_addr]
    congr 1
    apply Fin.ext
    change Lookup.value (n + 1) (extend n x.2) = Lookup.value (n + 1) x / 2
    obtain ⟨b, x⟩ := x
    rw [extend_value]
    cases b <;> simp [Lookup.value]
    omega

theorem numeric_odd (n : ℕ) :
    Circuit F (.addr n) .bit odd (1000 * (1 + n)) := by
  cases n with
  | zero =>
    have h := Lookup.const_net F .bit false
    apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 1000 * (1 + 0)) (by decide))
    intro x
    rfl
  | succ n =>
    have h := DNet.fst F .bit (word n)
    apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 1000 * (1 + (n + 1))) (by simp [wd]; omega))
    intro x
    change bits .bit x.1 = bits .bit (odd ((Format.addr (n + 1)).code.symm (bits (word (n + 1)) x)))
    rw [decode_addr]
    congr 1
    change x.1 = decide (Lookup.value (n + 1) x % 2 = 1)
    obtain ⟨b, x⟩ := x
    cases b <;> simp [Lookup.value]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # Inverting an explicitly listed permutation by sorting -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private theorem sorted_inverse {h : ℕ} (g : Equiv.Perm (B h)) :
    permutation g (fun _ => true) = g.symm := by
  let σ := permutation g (fun _ => true)
  have hm : Monotone (g ∘ σ) := by
    intro i j hij
    have he := Tuple.monotone_sort (fun a => toLex (false, toLex (g a, a))) hij
    change toLex (false, toLex (g (σ i), σ i)) ≤ toLex (false, toLex (g (σ j), σ j)) at he
    rcases Prod.Lex.toLex_le_toLex.mp he with he | ⟨_, he⟩
    · exact (lt_irrefl _ he).elim
    rcases Prod.Lex.toLex_le_toLex.mp he with hl | ⟨he, _⟩
    · exact hl.le
    · exact he.le
  have he := (hm.strictMono_of_injective (g.injective.comp σ.injective)).eq_id
  exact Equiv.ext (fun i => g.eq_symm_apply.mpr (congrFun he i))

theorem cheap_inverse (F : Type) [Field F] (h : ℕ) :
    ∃ f, Cheap F h h (Perm h) (Perm h) f 100 ∧
      ∀ g : Equiv.Perm (B h), f g = ⇑g.symm := by
  have hp : (Perm h).width ≤ 2 ^ h * (100 + h) ^ 1 := by simp [Perm]
  have hb : (Format.vec h .bit).width ≤ 2 ^ h * (100 + h) ^ 1 := by
    rw [Format.width_vec, Format.width_bit, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have he : Cheap F h h (.pair (Perm h) (.vec h .bit)) (Perm h)
      (fun x => ⇑(permutation x.1 x.2)) 80 := by
    obtain ⟨m, hm, hc⟩ := cheap_permutation F h h
    refine ⟨m, hm, hc.trans (Nat.mul_le_mul_left _ ?_)⟩
    rw [show 80 = 2 * 40 from rfl, pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hi := (Cheap.id F hp).pair (Cheap.const F hp hb (fun _ => true))
  refine ⟨_, (hi.comp he).mono (by decide), fun g => ?_⟩
  change ⇑(permutation g (fun _ => true)) = ⇑g.symm
  rw [sorted_inverse]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Coloring.Add -/
section
/-! # Ripple-carry addition of addresses modulo `2^n` -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private abbrev args (n : ℕ) := Wire.pair .bit (.pair (word n) (word n))
private abbrev twoAdd := Wire.pair .bit .bit

private def full (x : Val (.pair .bit twoAdd)) : Val twoAdd :=
  let k := x.1.toNat + x.2.1.toNat + x.2.2.toNat
  (decide (k % 2 = 1), decide (2 ≤ k))

private theorem full_sum (b p q : Bool) :
    b.toNat + p.toNat + q.toNat = (full (b, p, q)).1.toNat + 2 * (full (b, p, q)).2.toNat := by
  cases b <;> cases p <;> cases q <;> decide

private def addBits : (n : ℕ) → Val (args n) → Val (word n)
  | 0, _ => ()
  | n + 1, x =>
    let z := full (x.1, x.2.1.1, x.2.2.1)
    (z.1, addBits n (z.2, x.2.1.2, x.2.2.2))

private theorem add_value (n : ℕ) (b : Bool) (x y : Val (word n)) :
    ∃ k, b.toNat + Lookup.value n x + Lookup.value n y =
      Lookup.value n (addBits n (b, x, y)) + k * 2 ^ n := by
  induction n generalizing b with
  | zero => exact ⟨b.toNat, by simp [Lookup.value]⟩
  | succ n ih =>
    let z := full (b, x.1, y.1)
    obtain ⟨k, hk⟩ := ih z.2 x.2 y.2
    refine ⟨k, ?_⟩
    simp only [Lookup.value, addBits, pow_succ, ← mul_assoc]
    have := full_sum b x.1 y.1
    unfold z at hk
    omega

variable (F : Type) [Field F]

private theorem addBits_net (n : ℕ) : DNet F (args n) (word n) (addBits n) (256 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    have gate : DNet F (.pair .bit twoAdd) twoAdd full 256 := by
      obtain ⟨m, hm, hle⟩ := Net.dense (.pair .bit twoAdd) twoAdd (fun x y => if full x = y then (1 : F) else 0)
      exact ⟨m, hle, hm⟩
    have r := ((Rewire.id .bit).par (.middle .bit (word n) .bit (word n))).comp (.assoc' _ _ _)
    exact ((gate.plug ih).pre r).mono (by omega)

theorem numeric_add (n : ℕ) :
    Circuit F (.pair (.addr n) (.addr n)) (.addr n) (fun x => x.1 + x.2) (10000 * (1 + n)) := by
  have seed := ((Lookup.const_net F .bit false).par (DNet.id F (.pair (word n) (word n)))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  have h := seed.comp (addBits_net F n)
  apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 10000 * (1 + n)) (by simp [wd]; omega))
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_pair, ← code_addr]
  congr 1
  apply Fin.ext
  change Lookup.value n (addBits n (false, x)) = (Lookup.value n x.1 + Lookup.value n x.2) % 2 ^ n
  obtain ⟨k, hk⟩ := add_value n false x.1 x.2
  simp only [Bool.toNat_false, zero_add] at hk
  rw [hk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Control.value_lt ..)]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-!
# A circuit for alternating colours

Keep the orbit minimum and the next pointer at every position.
Two gathers and a pointwise minimum double the range in one step.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private abbrev tables (h : ℕ) := Format.pair (Perm h) (Perm h)

private def tick (h : ℕ) (x : (tables h).obj) : (tables h).obj :=
  (x.1 ∘ x.1, fun i => min (x.2 i) (x.2 (x.1 i)))

private theorem ticks (h k : ℕ) (P : B h → B h) :
    (tick h)^[k] (P, id) = (jump P k, low P k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

variable (F : Type) [Field F]

theorem cheap_colour (h : ℕ) :
    Cheap F h h (.pair (Perm h) (Perm h)) (.vec h .bit) (fun x => colour h x.1 x.2) 50 := by
  have hw : (tables h).width ≤ 2 ^ h * (100 + h) ^ 2 := by
    simp only [Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add]
    gcongr
    nlinarith
  have hv : (Perm h).width ≤ 2 ^ h * (100 + h) ^ 2 :=
    le_trans (by rw [Format.width_pair]; omega) hw
  have base := Cheap.id F hw
  have first := base.fst
  have second := base.snd
  have minimum : Cheap F 0 h (.pair (.addr h) (.addr h)) (.addr h) (fun x => min x.1 x.2) 3 :=
    ⟨_, numeric_min F h, by simp only [Format.width_addr, Format.width_pair]; ring_nf; omega⟩
  have cmp : Cheap F 0 h (.pair (.addr h) (.addr h)) .bit (fun x => decide (x.1 < x.2)) 3 :=
    ⟨_, numeric_lt F h, by
      simp only [Format.width_addr, Format.width_pair]
      have := Format.width_bit
      ring_nf
      omega⟩
  have gather := Cheap.lookup F h h (.addr h) le_rfl (Format.width_addr h).le
  have stride := (first.pair first).comp gather
  have next := (second.pair first).comp gather
  have merge := (second.pair next).zip.comp (Cheap.map _ (fun _ : B h => minimum))
  have step : Cheap F h h (tables h) (tables h) (tick h) 15 :=
    (stride.pair merge).mono (by decide)
  have start := next.pair (Cheap.const F hw hv id)
  have scan := (start.comp (step.iterate le_rfl)).snd
  have mins : Cheap F h h (tables h) (Perm h) (fun x => low (x.2 ∘ x.1) h) 20 := by
    convert scan.mono (d := 20) (by decide) using 1
    funext x
    exact (congrArg Prod.snd (ticks h h (x.2 ∘ x.1))).symm
  have mirror := (mins.pair first).comp gather
  exact ((mins.pair mirror).zip.comp (Cheap.map _ (fun _ : B h => cmp))).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-!
# Computing balanced edge splits

Sort edges by endpoint and activity. At every active edge, use the
inverse order to find its rank, pair neighboring ranks, and retrieve
the partner. The twoAdd resulting arrays determine the colouring.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

abbrev GraphInput (h k : ℕ) := Format.pair (.pair (.vec h (.addr k)) (.vec h (.addr k))) (.vec h .bit)

theorem graph_width (h k : ℕ) : (GraphInput h k).width = 2 ^ h * (2 * k + 1) := by
  simp only [Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]; ring

variable (F : Type) [Field F]

theorem cheap_select (n : ℕ) :
    Cheap F 0 n (.pair (.pair (.addr n) (.addr n)) .bit) (.addr n)
      (fun x => if x.2 then x.1.1 else x.1.2) 3 :=
  ⟨_, numeric_select F n, by
    simp only [Format.width_pair, Format.width_addr]
    rw [Format.width_bit]; ring_nf; omega⟩

private abbrev endInput (h k : ℕ) := Format.pair (.vec h (.addr k)) (.vec h .bit)

theorem cheap_partner (h k : ℕ) :
    Cheap F h (h + k) (.pair (.vec h (.addr k)) (.vec h .bit)) (Perm h)
      (fun x => partner x.1 x.2) 120 := by
  have hi : (endInput h k).width ≤ 2 ^ h * (100 + (h + k)) ^ 1 := by
    simp only [Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_one]
    rw [Format.width_bit]; apply Nat.mul_le_mul_left; omega
  have hp : (Perm h).width ≤ 2 ^ h * (100 + (h + k)) ^ 1 := by
    simp only [Format.width_vec, Format.width_addr, pow_one]; apply Nat.mul_le_mul_left; omega
  have base := Cheap.id F hi
  have self := Cheap.const F hi hp id
  have flip := Cheap.const F hi hp (toggle h)
  have get := Cheap.lookup F h (h + k) (.addr h) (by omega) (by rw [Format.width_addr]; omega)
  have perm := cheap_permutation F h k
  obtain ⟨f, hf, he⟩ := cheap_inverse F h
  have inv' : Cheap F h (h + k) (endInput h k) (Perm h)
      (fun x => ⇑(permutation x.1 x.2).symm) 101 := by
    convert (perm.comp (hf.widen (l := h + k) (by omega))).mono (d := 101) (by decide) using 1
    funext x
    exact (he _).symm
  have other := (perm.pair ((flip.pair inv').comp get)).comp get
  have args := ((other.pair self).zip.pair base.snd).zip
  have choose := Cheap.map _ (fun _ : B h => (cheap_select F h).widen (l := h + k) (by omega))
  exact (args.comp choose).mono (by decide)

theorem cheap_split (h k : ℕ) :
    Cheap F h (h + k) (GraphInput h k) (.vec h .bit) (fun x => split x.1.1 x.1.2 x.2) 130 := by
  have hw : (GraphInput h k).width ≤ 2 ^ h * (100 + (h + k)) ^ 2 := by
    rw [graph_width]; apply Nat.mul_le_mul_left; ring_nf; omega
  have base := Cheap.id F hw
  have other := cheap_partner F h k
  have left := (base.fst.fst.pair base.snd).comp other
  have right := (base.fst.snd.pair base.snd).comp other
  exact ((left.pair right).comp ((cheap_colour F h).widen (l := h + k) (by omega))).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end


