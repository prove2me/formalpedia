-- Prove2me | solution 1 for Lax689794Proofs.Seq.nf_length_le
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:11:35.935786+00:00
-- url     : https://prove2.me/submissions/801e60f3-de79-43c1-8e6c-923996428723

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

-- Lax689794Proofs.Seq.Stack
section SourceModule3

/-! ### `Lax689794Proofs.Seq.Basic` -/

section

/-!
# Typical sequences (Bodlaender–Kloks, §3): the two reduction operations

Integer sequences are `List ℕ`.  This file defines the two operations of Def. 3.5
(remove a consecutive repetition; the *typical operation*) as one reduction step `Red`,
its reflexive-transitive closure `Reach`, the normal forms `NF` ("no operation possible
any more"), and an index view (`Dup`, `Win`) of the same notions.
-/

namespace Lax689794Proofs.Seq

theorem InR.symm {z x y : ℕ} (h : InR z x y) : InR z y x := by unfold InR at *; omega

theorem InR.self_iff {z x : ℕ} : InR z x x ↔ z = x := by unfold InR; omega

theorem Red.append_left (c : List ℕ) {a b : List ℕ} (h : Red a b) : Red (c ++ a) (c ++ b) := by
  cases h with
  | dup l x r => simpa [List.append_assoc] using Red.dup (c ++ l) x r
  | typ l x m y r hm hz => simpa [List.append_assoc] using Red.typ (c ++ l) x m y r hm hz

theorem Red.append_right (c : List ℕ) {a b : List ℕ} (h : Red a b) : Red (a ++ c) (b ++ c) := by
  cases h with
  | dup l x r => simpa [List.append_assoc] using Red.dup l x (r ++ c)
  | typ l x m y r hm hz => simpa [List.append_assoc] using Red.typ l x m y (r ++ c) hm hz

theorem NF.append_left {a b : List ℕ} (h : NF (a ++ b)) : NF a := fun _ hc =>
  h _ (hc.append_right b)

theorem NF.append_right {a b : List ℕ} (h : NF (a ++ b)) : NF b := fun _ hc =>
  h _ (hc.append_left a)

/-! ### The index view -/

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Seq.Stack` -/

/-!
# The stack algorithm computing the typical sequence

`typical a` is a left fold of `push` over `a`; the intermediate state is always a normal
form.  `push t y` cuts the stack back to the *leftmost* index `i` whose entry `t_i` "sees"
the rest of the stack `t_{i+1}, …` inside the interval spanned by `t_i` and the new entry `y`,
and then appends `y`.
-/

/-! ### Entries of `t.take (i+1) ++ [y]` -/

/-! ### `push` preserves normal forms -/

/-! ### The fixed points of `push` -/

/-! ### Absorption: pushing an entry that the cut index of `y` already sees changes nothing -/

/-! ### Skipping a window -/

end SourceModule3

-- Lax689794Proofs.Seq.Symmetry
section SourceModule10

/-!
# Symmetries of `τ` (Althaus–Ziegler (H1), (H3))

* reversal: `typical a.reverse = (typical a).reverse`;
* shift: `typical (a.map (· + c)) = (typical a).map (· + c)` (and the subtraction version).
-/

namespace Lax689794Proofs.Seq

/-! ### Reversal -/

theorem Red.reverse {a b : List ℕ} (h : Red a b) : Red a.reverse b.reverse := by
  cases h with
  | dup l x r =>
    simpa [List.reverse_append] using Red.dup r.reverse x l.reverse
  | typ l x m y r hm hz =>
    have := Red.typ r.reverse y m.reverse x l.reverse (by simpa using hm)
      (fun z hz' => (hz z (by simpa using hz')).symm)
    simpa [List.reverse_append] using this

theorem nf_reverse {a : List ℕ} (h : NF a) : NF a.reverse := by
  intro b hb
  have := hb.reverse
  rw [List.reverse_reverse] at this
  exact h _ this

/-! ### Shifting by a constant -/

end Lax689794Proofs.Seq

end SourceModule10

-- Lax689794Proofs.Seq.Structure
section SourceModule11

/-!
# Structure of typical sequences (Bodlaender–Kloks, Lemma 3.3)

* `maxOf`, `minOf` and the invariance of the set of upper (lower) bounds under the two
  operations, hence `maxOf (typical a) = maxOf a` (**Lemma 3.3 (i)**);
* the *spiral lemma*: if `NF (u ++ [w])` and `w` is strictly above (below) every entry of `u`,
  then the last entry of `u` is a strict minimum (maximum) of `u`; consequently such a `u` has
  pairwise distinct entries and is uniquely determined by its set of values;
* the *extreme lemma*: a non-empty normal form contains its minimum exactly once or its maximum
  exactly once;
* **Lemma 3.3 (ii)**: `(typical a).length ≤ 2 * maxOf a + 1`.
-/

namespace Lax689794Proofs.Seq

/-! ### Maximum and minimum -/

/-- The maximum entry (`0` for the empty list). -/
def maxOf (a : List ℕ) : ℕ := a.foldr max 0

/-- The minimum entry (`0` for the empty list). -/
def minOf : List ℕ → ℕ
  | [] => 0
  | x :: a => a.foldr min x

theorem maxOf_nil : maxOf [] = 0 := rfl

theorem maxOf_cons (x : ℕ) (a : List ℕ) : maxOf (x :: a) = max x (maxOf a) := rfl

theorem le_maxOf {a : List ℕ} {x : ℕ} (h : x ∈ a) : x ≤ maxOf a := by
  induction a with
  | nil => simp at h
  | cons y t ih =>
    rw [maxOf_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem maxOf_mem {a : List ℕ} (h : a ≠ []) : maxOf a ∈ a := by
  induction a with
  | nil => exact absurd rfl h
  | cons y t ih =>
    rw [maxOf_cons]
    by_cases ht : t = []
    · subst ht; rw [maxOf_nil]; simp
    · rcases max_choice y (maxOf t) with e | e
      · rw [e]; simp
      · rw [e]; exact List.mem_cons_of_mem _ (ih ht)

theorem foldr_min_le (x : ℕ) (a : List ℕ) : ∀ z ∈ x :: a, a.foldr min x ≤ z := by
  induction a with
  | nil => intro z hz; simp at hz; simp [hz]
  | cons y t ih =>
    intro z hz
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hz with rfl | hz
    · exact (min_le_right _ _).trans (ih z (by simp))
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih z (List.mem_cons_of_mem _ hz))

theorem foldr_min_mem (x : ℕ) (a : List ℕ) : a.foldr min x ∈ x :: a := by
  induction a with
  | nil => simp
  | cons y t ih =>
    simp only [List.foldr_cons]
    rcases min_choice y (t.foldr min x) with e | e
    · rw [e]; simp
    · rw [e]
      rcases List.mem_cons.1 ih with h | h
      · rw [h]; simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem minOf_le {a : List ℕ} {x : ℕ} (h : x ∈ a) : minOf a ≤ x := by
  cases a with
  | nil => simp at h
  | cons y t => exact foldr_min_le y t x h

theorem minOf_mem {a : List ℕ} (h : a ≠ []) : minOf a ∈ a := by
  cases a with
  | nil => exact absurd rfl h
  | cons y t => exact foldr_min_mem y t

/-! ### Lemma 3.3 (i): the bounds are invariant -/

/-! ### Windows and repetitions at the level of lists -/

theorem nf_no_win {l m r : List ℕ} {x y : ℕ} (h : NF (l ++ x :: (m ++ y :: r))) (hm : m ≠ [])
    (hz : ∀ z ∈ m, InR z x y) : False := h _ (Red.typ l x m y r hm hz)

theorem nf_no_dup {l r : List ℕ} {x : ℕ} (h : NF (l ++ x :: x :: r)) : False :=
  h _ (Red.dup l x r)

/-! ### The spiral lemma -/

/-- If `w` is strictly above all of `v ++ [e]`, then `e` is strictly below all of `v`. -/
theorem spiral_last_min {v : List ℕ} {e w : ℕ} (h : NF (v ++ [e] ++ [w]))
    (hw : ∀ x ∈ v ++ [e], x < w) : ∀ x ∈ v, e < x := by
  intro x hx
  by_contra hxe
  have hxe : x ≤ e := by omega
  have hv : v ≠ [] := List.ne_nil_of_mem hx
  obtain ⟨m0, hm0, hle⟩ : ∃ m0 ∈ v, ∀ z ∈ v, m0 ≤ z :=
    ⟨minOf v, minOf_mem hv, fun z hz => minOf_le hz⟩
  have hm0e : m0 ≤ e := (hle x hx).trans hxe
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hm0
  refine nf_no_win (l := s) (m := t ++ [e]) (r := []) (x := m0) (y := w) ?_ (by simp) ?_
  · have : s ++ m0 :: t ++ [e] ++ [w] = s ++ m0 :: ((t ++ [e]) ++ w :: []) := by simp
    rwa [this] at h
  · intro z hz
    have hzw : z < w := hw z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
    have hz0 : m0 ≤ z := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | rfl
      · exact hle z (by simp [hz])
      · exact hm0e
    unfold InR; omega

/-- If `w` is strictly below all of `v ++ [e]`, then `e` is strictly above all of `v`. -/
theorem spiral_last_max {v : List ℕ} {e w : ℕ} (h : NF (v ++ [e] ++ [w]))
    (hw : ∀ x ∈ v ++ [e], w < x) : ∀ x ∈ v, x < e := by
  intro x hx
  by_contra hxe
  have hxe : e ≤ x := by omega
  have hv : v ≠ [] := List.ne_nil_of_mem hx
  obtain ⟨m0, hm0, hle⟩ : ∃ m0 ∈ v, ∀ z ∈ v, z ≤ m0 :=
    ⟨maxOf v, maxOf_mem hv, fun z hz => le_maxOf hz⟩
  have hm0e : e ≤ m0 := hxe.trans (hle x hx)
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hm0
  refine nf_no_win (l := s) (m := t ++ [e]) (r := []) (x := m0) (y := w) ?_ (by simp) ?_
  · have : s ++ m0 :: t ++ [e] ++ [w] = s ++ m0 :: ((t ++ [e]) ++ w :: []) := by simp
    rwa [this] at h
  · intro z hz
    have hzw : w < z := hw z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
    have hz0 : z ≤ m0 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | rfl
      · exact hle z (by simp [hz])
      · exact hm0e
    unfold InR; omega

theorem eq_nil_or_snoc (u : List ℕ) : u = [] ∨ ∃ v e, u = v ++ [e] := by
  rcases List.eq_nil_or_concat u with h | ⟨v, e, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨v, e, by simpa using h⟩

theorem spiral_nodup_aux : ∀ n : ℕ, ∀ (u : List ℕ) (w : ℕ), u.length ≤ n → NF (u ++ [w]) →
    ((∀ x ∈ u, x < w) ∨ (∀ x ∈ u, w < x)) → u.Nodup := by
  intro n
  induction n with
  | zero =>
    intro u w hl _ _
    have : u = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; exact List.nodup_nil
  | succ n ih =>
    intro u w hl h hw
    rcases eq_nil_or_snoc u with rfl | ⟨v, e, rfl⟩
    · exact List.nodup_nil
    · have hv : v.length ≤ n := by simp at hl; omega
      have hnf : NF (v ++ [e]) := h.append_left
      rcases hw with hw | hw
      · have hs := spiral_last_min h hw
        have := ih v e hv hnf (Or.inr hs)
        rw [List.nodup_append]
        refine ⟨this, List.nodup_singleton _, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy; subst hy
        exact Nat.ne_of_gt (hs x hx)
      · have hs := spiral_last_max h hw
        have := ih v e hv hnf (Or.inl hs)
        rw [List.nodup_append]
        refine ⟨this, List.nodup_singleton _, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy; subst hy
        exact Nat.ne_of_lt (hs x hx)

/-- A *spiral* `u` (a normal form `u ++ [w]` with `w` strictly on one side of all of `u`) has
pairwise distinct entries. -/
theorem spiral_nodup {u : List ℕ} {w : ℕ} (h : NF (u ++ [w]))
    (hw : (∀ x ∈ u, x < w) ∨ (∀ x ∈ u, w < x)) : u.Nodup :=
  spiral_nodup_aux u.length u w le_rfl h hw

/-- A spiral inside a finite set of values is no longer than that set. -/
theorem spiral_length_le {u : List ℕ} {w : ℕ} (h : NF (u ++ [w]))
    (hw : (∀ x ∈ u, x < w) ∨ (∀ x ∈ u, w < x)) {S : Finset ℕ} (hS : ∀ x ∈ u, x ∈ S) :
    u.length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup (spiral_nodup h hw)]
  exact Finset.card_le_card fun x hx => hS x (List.mem_toFinset.1 hx)

/-! ### Extremes of a normal form -/

theorem exists_two_of_count {a : ℕ} : ∀ {l : List ℕ}, 2 ≤ l.count a →
    ∃ A B C, l = A ++ a :: (B ++ a :: C)
  | [], h => by simp at h
  | y :: t, h => by
    by_cases hy : y = a
    · subst hy
      have h1 : 0 < t.count y := by
        simp only [List.count_cons, beq_self_eq_true, if_true] at h; omega
      obtain ⟨B, C, htc⟩ := List.append_of_mem (List.count_pos_iff.1 h1)
      exact ⟨[], B, C, by simp [htc]⟩
    · have h2 : 2 ≤ t.count a := by
        simp only [List.count_cons] at h
        have : (y == a) = false := by simpa using hy
        simp [this] at h; exact h
      obtain ⟨A, B, C, e⟩ := exists_two_of_count h2
      exact ⟨y :: A, B, C, by simp [e]⟩

/-- If the maximum `M` occurs twice (`n = A ++ M :: (B ++ M :: C)`) then a strictly smaller
minimum occurs exactly once. -/
theorem nf_min_unique {A B C : List ℕ} {m M : ℕ}
    (h : NF (A ++ M :: (B ++ M :: C)))
    (hmin : ∀ z ∈ A ++ M :: (B ++ M :: C), m ≤ z) (hmax : ∀ z ∈ A ++ M :: (B ++ M :: C), z ≤ M)
    (hmM : m ≠ M) (hmn : m ∈ A ++ M :: (B ++ M :: C)) :
    (A ++ M :: (B ++ M :: C)).count m = 1 := by
  have hA : m ∉ A := by
    intro hmA
    obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hmA
    refine nf_no_win (l := A1) (m := A2 ++ M :: B) (r := C) (x := m) (y := M) ?_ (by simp) ?_
    · have : A1 ++ m :: A2 ++ M :: (B ++ M :: C) = A1 ++ m :: ((A2 ++ M :: B) ++ M :: C) := by
        simp
      rwa [this] at h
    · intro z hz
      have h1 := hmin z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      have h2 := hmax z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      unfold InR; omega
  have hC : m ∉ C := by
    intro hmC
    obtain ⟨C1, C2, rfl⟩ := List.append_of_mem hmC
    refine nf_no_win (l := A) (m := B ++ M :: C1) (r := C2) (x := M) (y := m) ?_ (by simp) ?_
    · have : A ++ M :: (B ++ M :: (C1 ++ m :: C2)) = A ++ M :: ((B ++ M :: C1) ++ m :: C2) := by
        simp
      rwa [this] at h
    · intro z hz
      have h1 := hmin z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      have h2 := hmax z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      unfold InR; omega
  have hB : m ∈ B := by
    simp only [List.mem_append, List.mem_cons] at hmn
    rcases hmn with h1 | h1 | h1 | h1 | h1
    · exact absurd h1 hA
    · exact absurd h1 hmM
    · exact h1
    · exact absurd h1 hmM
    · exact absurd h1 hC
  obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hB
  have hB1 : B1 = [] := by
    by_contra hne
    refine nf_no_win (l := A) (m := B1) (r := B2 ++ M :: C) (x := M) (y := m) ?_ hne ?_
    · have : A ++ M :: (B1 ++ m :: B2 ++ M :: C) = A ++ M :: (B1 ++ m :: (B2 ++ M :: C)) := by
        simp
      rwa [this] at h
    · intro z hz
      have h1 := hmin z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      have h2 := hmax z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      unfold InR; omega
  have hB2 : B2 = [] := by
    by_contra hne
    refine nf_no_win (l := A ++ M :: B1) (m := B2) (r := C) (x := m) (y := M) ?_ hne ?_
    · have : A ++ M :: (B1 ++ m :: B2 ++ M :: C) = (A ++ M :: B1) ++ m :: (B2 ++ M :: C) := by
        simp
      rwa [this] at h
    · intro z hz
      have h1 := hmin z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      have h2 := hmax z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      unfold InR; omega
  subst hB1; subst hB2
  have h0A : A.count m = 0 := List.count_eq_zero.2 hA
  have h0C : C.count m = 0 := List.count_eq_zero.2 hC
  simp [List.count_append, List.count_cons, h0A, h0C, hmM.symm]

theorem nf_count_aux {n : List ℕ} (h : NF n) {m M : ℕ} (hmin : ∀ z ∈ n, m ≤ z)
    (hmax : ∀ z ∈ n, z ≤ M) (hmn : m ∈ n) (hMn : M ∈ n) (h1 : n.count M ≠ 1) :
    n.count m = 1 := by
  have hpos : 0 < n.count M := List.count_pos_iff.2 hMn
  obtain ⟨A, B, C, hn⟩ := exists_two_of_count (a := M) (l := n) (by omega)
  subst hn
  by_cases hmM : m = M
  · exfalso
    subst hmM
    have hall : ∀ z ∈ A ++ m :: (B ++ m :: C), z = m := fun z hz => by
      have := hmin z hz; have := hmax z hz; omega
    by_cases hB : B = []
    · subst hB
      exact nf_no_dup (l := A) (r := C) (x := m) (by simpa using h)
    · refine nf_no_win h hB ?_
      intro z hz
      have := hall z (by simp [hz])
      rw [InR.self_iff]; exact this
  · exact nf_min_unique h hmin hmax hmM hmn

/-- A non-empty normal form contains its minimum exactly once, or its maximum exactly once. -/
theorem nf_count_extreme {n : List ℕ} (h : NF n) (hne : n ≠ []) :
    n.count (minOf n) = 1 ∨ n.count (maxOf n) = 1 := by
  by_cases h1 : n.count (maxOf n) = 1
  · exact Or.inr h1
  · exact Or.inl (nf_count_aux h (fun z hz => minOf_le hz) (fun z hz => le_maxOf hz)
      (minOf_mem hne) (maxOf_mem hne) h1)

theorem decomp_of_count_one {n : List ℕ} {a : ℕ} (h : n.count a = 1) :
    ∃ P Q, n = P ++ a :: Q ∧ a ∉ P ∧ a ∉ Q := by
  obtain ⟨P, Q, e⟩ := List.append_of_mem (List.count_pos_iff.1 (by omega : 0 < n.count a))
  refine ⟨P, Q, e, ?_, ?_⟩
  · intro hP
    have := List.count_pos_iff.2 hP
    rw [e] at h; simp [List.count_append, List.count_cons] at h; omega
  · intro hQ
    have := List.count_pos_iff.2 hQ
    rw [e] at h; simp [List.count_append, List.count_cons] at h; omega

/-- **The extreme lemma**: in a non-empty normal form, the minimum or the maximum occurs exactly
once, so `n = P ++ m :: Q` with `m` strictly below (resp. above) everything else. -/
theorem nf_extreme_decomp {n : List ℕ} (h : NF n) (hne : n ≠ []) :
    (∃ P m Q, n = P ++ m :: Q ∧ (∀ x ∈ P, m < x) ∧ (∀ x ∈ Q, m < x)) ∨
    (∃ P M Q, n = P ++ M :: Q ∧ (∀ x ∈ P, x < M) ∧ (∀ x ∈ Q, x < M)) := by
  rcases nf_count_extreme h hne with h1 | h1
  · left
    obtain ⟨P, Q, e, hP, hQ⟩ := decomp_of_count_one h1
    refine ⟨P, minOf n, Q, e, fun x hx => ?_, fun x hx => ?_⟩
    · have := minOf_le (a := n) (x := x) (by rw [e]; simp [hx])
      have : x ≠ minOf n := fun h => hP (h ▸ hx)
      omega
    · have := minOf_le (a := n) (x := x) (by rw [e]; simp [hx])
      have : x ≠ minOf n := fun h => hQ (h ▸ hx)
      omega
  · right
    obtain ⟨P, Q, e, hP, hQ⟩ := decomp_of_count_one h1
    refine ⟨P, maxOf n, Q, e, fun x hx => ?_, fun x hx => ?_⟩
    · have := le_maxOf (a := n) (x := x) (by rw [e]; simp [hx])
      have : x ≠ maxOf n := fun h => hP (h ▸ hx)
      omega
    · have := le_maxOf (a := n) (x := x) (by rw [e]; simp [hx])
      have : x ≠ maxOf n := fun h => hQ (h ▸ hx)
      omega

/-! ### Lemma 3.3 (ii): the length bound -/

theorem card_Ioc_le (m L : ℕ) : (Finset.Ioc m L).card ≤ L := by
  rw [Nat.card_Ioc]; omega

/-- A normal form over `{0, …, L}` has at most `2 L + 1` entries. -/
theorem verified_nf_length_le {n : List ℕ} {L : ℕ} (h : NF n) (hL : ∀ x ∈ n, x ≤ L) :
    n.length ≤ 2 * L + 1 := by
  by_cases hne : n = []
  · subst hne; simp
  rcases nf_extreme_decomp h hne with ⟨P, m, Q, rfl, hP, hQ⟩ | ⟨P, M, Q, rfl, hP, hQ⟩
  · have h1 : NF (P ++ [m]) := by
      have : P ++ m :: Q = (P ++ [m]) ++ Q := by simp
      rw [this] at h; exact h.append_left
    have h2 : NF (Q.reverse ++ [m]) := by
      have := nf_reverse h.append_right
      simpa using this
    have l1 := spiral_length_le h1 (Or.inr hP) (S := Finset.Ioc m L) (fun x hx => by
      simp only [Finset.mem_Ioc]; exact ⟨hP x hx, hL x (by simp [hx])⟩)
    have l2 := spiral_length_le h2 (Or.inr (fun x hx => hQ x (List.mem_reverse.1 hx)))
      (S := Finset.Ioc m L) (fun x hx => by
        have hx' := List.mem_reverse.1 hx
        simp only [Finset.mem_Ioc]; exact ⟨hQ x hx', hL x (by simp [hx'])⟩)
    have := card_Ioc_le m L
    simp only [List.length_append, List.length_cons, List.length_reverse] at l2 ⊢
    omega
  · have h1 : NF (P ++ [M]) := by
      have : P ++ M :: Q = (P ++ [M]) ++ Q := by simp
      rw [this] at h; exact h.append_left
    have h2 : NF (Q.reverse ++ [M]) := by
      have := nf_reverse h.append_right
      simpa using this
    have hML : M ≤ L := hL M (by simp)
    have l1 := spiral_length_le h1 (Or.inl hP) (S := Finset.range M) (fun x hx => by
      simp only [Finset.mem_range]; exact hP x hx)
    have l2 := spiral_length_le h2 (Or.inl (fun x hx => hQ x (List.mem_reverse.1 hx)))
      (S := Finset.range M) (fun x hx => by
        have hx' := List.mem_reverse.1 hx
        simp only [Finset.mem_range]; exact hQ x hx')
    simp only [Finset.card_range] at l1 l2
    simp only [List.length_append, List.length_cons, List.length_reverse] at l2 ⊢
    omega

end Lax689794Proofs.Seq

end SourceModule11


theorem solution : type_of% @Lax689794Proofs.Seq.verified_nf_length_le := @Lax689794Proofs.Seq.verified_nf_length_le

/-
Source attribution
The treewidth algorithm and its correctness proof are from yuvalyitz/treewidth-lax, commit b6743cf02087f552d8f023581f4718e68c42e444. The word-RAM semantics are from lax-archive/lax-submissions, commit 9394e531cc51cb67a0214bca3f9264dfe97ba5c7, word-ram/. The local streaming header and uniform output bounds extend these sources. Project-local proof tactics have been expanded into ordinary Lean proof steps.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
