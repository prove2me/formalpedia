-- Prove2me | solution 1 for Lax689794Proofs.Chars.applyPlan_spec
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T15:16:46.242249+00:00
-- url     : https://prove2.me/submissions/d0faafbb-3a03-41f1-9fcc-2bce3b73d065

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

-- Lax689794Proofs.Trees.Bridge1Rt
section SourceModule1

/-!
# Basic facts about `RT`

Induction principle, membership characterisations of `verts`/`bags`, and unfolding of `Conn`.
-/

namespace Lax689794Proofs.Trees

namespace RT

mutual
theorem ind_rec {P : RT → Prop} (h : ∀ b ks, (∀ k ∈ ks, P k) → P (.node b ks)) : ∀ t, P t
  | .node b ks => h b ks (indL_rec h ks)
theorem indL_rec {P : RT → Prop} (h : ∀ b ks, (∀ k ∈ ks, P k) → P (.node b ks)) :
    ∀ ks : List RT, ∀ k ∈ ks, P k
  | [] => by simp
  | k' :: ks => by
    intro k hk
    rcases List.mem_cons.1 hk with e | hk
    · exact e ▸ ind_rec h k'
    · exact indL_rec h ks k hk
end

theorem ind_pair : (type_of% @ind_rec) ∧ (type_of% @indL_rec) :=
  ⟨@ind_rec, @indL_rec⟩

/-- Induction principle for `RT` (nested through `List`). -/
theorem ind : type_of% @ind_rec := ind_pair.1

mutual
theorem mem_verts_iff : ∀ (t : RT) (x : ℕ), x ∈ t.verts ↔ ∃ X ∈ t.bags, x ∈ X
  | .node b ks, x => by
    simp only [verts, bags, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    rw [mem_vertsL_iff ks x]
    simp only [mem_bagsL_iff ks]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact Or.inl h
      · obtain ⟨X, hX, hx⟩ := (mem_verts_iff k x).1 h
        exact Or.inr ⟨X, ⟨k, hk, hX⟩, hx⟩
    · rintro (h | ⟨X, ⟨k, hk, hX⟩, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, hk, (mem_verts_iff k x).2 ⟨X, hX, hx⟩⟩
theorem mem_vertsL_iff : ∀ (ks : List RT) (x : ℕ), x ∈ vertsL ks ↔ ∃ k ∈ ks, x ∈ k.verts
  | [], x => by simp [vertsL]
  | k :: ks, x => by
    simp only [vertsL, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    rw [mem_vertsL_iff ks x]
theorem mem_bagsL_iff : ∀ (ks : List RT) (X : Finset ℕ), X ∈ bagsL ks ↔ ∃ k ∈ ks, X ∈ k.bags
  | [], X => by simp [bagsL]
  | k :: ks, X => by
    simp only [bagsL, List.mem_append, List.mem_cons, exists_eq_or_imp]
    rw [mem_bagsL_iff ks X]
end

mutual
theorem connL_iff : ∀ ks : List RT, ConnL ks ↔ ∀ k ∈ ks, Conn k
  | [] => by simp [ConnL]
  | k :: ks => by
    simp only [ConnL, List.mem_cons, forall_eq_or_imp]
    rw [connL_iff ks]
end

theorem conn_node_iff (b : Finset ℕ) (ks : List RT) :
    Conn (.node b ks) ↔ (∀ k ∈ ks, Conn k) ∧ (∀ k ∈ ks, ∀ v ∈ b, v ∈ verts k → v ∈ rootBag k) ∧
      ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ b) := by
  rw [Conn, connL_iff]

theorem verts_node {x : ℕ} (b : Finset ℕ) (ks : List RT) :
    x ∈ verts (.node b ks) ↔ x ∈ b ∨ ∃ k ∈ ks, x ∈ verts k := by
  simp only [verts, Finset.mem_union, mem_vertsL_iff]

theorem bags_node {X : Finset ℕ} (b : Finset ℕ) (ks : List RT) :
    X ∈ bags (.node b ks) ↔ X = b ∨ ∃ k ∈ ks, X ∈ bags k := by
  simp only [bags, List.mem_cons, mem_bagsL_iff]

end RT

end Lax689794Proofs.Trees

end SourceModule1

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

theorem InR.left (x y : ℕ) : InR x x y := by unfold InR; omega

theorem InR.right (x y : ℕ) : InR y x y := by unfold InR; omega

theorem InR.self_iff {z x : ℕ} : InR z x x ↔ z = x := by unfold InR; omega

/-- One reduction step (Def. 3.5): removal of a consecutive repetition, or the typical
operation (delete a non-empty interior all of whose entries lie between its two neighbours). -/
inductive Red : List ℕ → List ℕ → Prop
  | dup (l : List ℕ) (x : ℕ) (r : List ℕ) : Red (l ++ x :: x :: r) (l ++ x :: r)
  | typ (l : List ℕ) (x : ℕ) (m : List ℕ) (y : ℕ) (r : List ℕ) :
      m ≠ [] → (∀ z ∈ m, InR z x y) →
      Red (l ++ x :: (m ++ y :: r)) (l ++ x :: y :: r)

/-- Iterating the operations. -/
abbrev Reach : List ℕ → List ℕ → Prop := Relation.ReflTransGen Red

/-- No operation is possible any more. -/
def NF (a : List ℕ) : Prop := ∀ b, ¬ Red a b

theorem Red.length_lt {a b : List ℕ} (h : Red a b) : b.length < a.length := by
  cases h with
  | dup l x r => simp
  | typ l x m y r hm _ =>
    have : 0 < m.length := List.length_pos_iff.mpr hm
    simp; omega

theorem Red.sublist {a b : List ℕ} (h : Red a b) : b.Sublist a := by
  cases h with
  | dup l x r =>
    apply List.Sublist.append_left
    exact (List.Sublist.cons _ (List.Sublist.refl _))
  | typ l x m y r hm _ =>
    apply List.Sublist.append_left
    exact List.Sublist.cons_cons x (List.sublist_append_right _ _)

theorem Reach.sublist {a b : List ℕ} (h : Reach a b) : b.Sublist a := by
  induction h with
  | refl => exact List.Sublist.refl _
  | tail _ hr ih => exact hr.sublist.trans ih

theorem Red.append_left (c : List ℕ) {a b : List ℕ} (h : Red a b) : Red (c ++ a) (c ++ b) := by
  cases h with
  | dup l x r => simpa [List.append_assoc] using Red.dup (c ++ l) x r
  | typ l x m y r hm hz => simpa [List.append_assoc] using Red.typ (c ++ l) x m y r hm hz

theorem Red.append_right (c : List ℕ) {a b : List ℕ} (h : Red a b) : Red (a ++ c) (b ++ c) := by
  cases h with
  | dup l x r => simpa [List.append_assoc] using Red.dup l x (r ++ c)
  | typ l x m y r hm hz => simpa [List.append_assoc] using Red.typ l x m y (r ++ c) hm hz

theorem Reach.append_left (c : List ℕ) {a b : List ℕ} (h : Reach a b) : Reach (c ++ a) (c ++ b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact ih.tail (hr.append_left c)

theorem Reach.append_right (c : List ℕ) {a b : List ℕ} (h : Reach a b) : Reach (a ++ c) (b ++ c) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact ih.tail (hr.append_right c)

theorem NF.append_left {a b : List ℕ} (h : NF (a ++ b)) : NF a := fun _ hc =>
  h _ (hc.append_right b)

theorem nf_nil : NF [] := by
  intro b h; have := h.length_lt; simp at this

theorem exists_nf_aux : ∀ (n : ℕ) (a : List ℕ), a.length = n → ∃ b, Reach a b ∧ NF b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn
    by_cases h : NF a
    · exact ⟨a, Relation.ReflTransGen.refl, h⟩
    · simp only [NF, not_forall, not_not] at h
      obtain ⟨c, hc⟩ := h
      obtain ⟨b, hb, hnf⟩ := ih c.length (hn ▸ hc.length_lt) c rfl
      exact ⟨b, Relation.ReflTransGen.head hc hb, hnf⟩

/-- Some normal form is reachable (the operations terminate). -/
theorem exists_nf (a : List ℕ) : ∃ b, Reach a b ∧ NF b := exists_nf_aux _ a rfl

/-! ### The index view -/

/-- Entry `i` of `a` (`0` outside the range). -/
def ent (a : List ℕ) (i : ℕ) : ℕ := a.getD i 0

theorem ent_append_left {a : List ℕ} (b : List ℕ) {i : ℕ} (h : i < a.length) :
    ent (a ++ b) i = ent a i := by
  unfold ent; exact List.getD_append _ _ _ _ h

theorem ent_append_right (a : List ℕ) {b : List ℕ} {i : ℕ} (h : a.length ≤ i) :
    ent (a ++ b) i = ent b (i - a.length) := by
  unfold ent; exact List.getD_append_right _ _ _ _ h

@[simp] theorem ent_cons_zero (x : ℕ) (a : List ℕ) : ent (x :: a) 0 = x := by
  simp [ent]

@[simp] theorem ent_cons_succ (x : ℕ) (a : List ℕ) (i : ℕ) : ent (x :: a) (i + 1) = ent a i := by
  simp [ent]

theorem ent_eq_getElem {a : List ℕ} {i : ℕ} (h : i < a.length) : ent a i = a[i] := by
  unfold ent; exact List.getD_eq_getElem _ _ h

theorem ent_mem {a : List ℕ} {i : ℕ} (h : i < a.length) : ent a i ∈ a := by
  rw [ent_eq_getElem h]; exact List.getElem_mem h

/-- A repetition at index `k`. -/
def Dup (a : List ℕ) (k : ℕ) : Prop := k + 1 < a.length ∧ ent a k = ent a (k + 1)

/-- A window: indices `k < j` with `j - k ≥ 2` whose interior lies between the endpoints. -/
def Win (a : List ℕ) (k j : ℕ) : Prop :=
  k + 2 ≤ j ∧ j < a.length ∧ ∀ m, k < m → m < j → InR (ent a m) (ent a k) (ent a j)

theorem red_witness {a b : List ℕ} (h : Red a b) : (∃ k, Dup a k) ∨ ∃ k j, Win a k j := by
  cases h with
  | dup l x r =>
    left; refine ⟨l.length, ?_, ?_⟩
    · simp
    · rw [ent_append_right _ (Nat.le_refl _), ent_append_right _ (by omega)]; simp
  | typ l x m y r hm hz =>
    right
    have hmpos : 0 < m.length := List.length_pos_iff.mpr hm
    refine ⟨l.length, l.length + m.length + 1, by omega, by simp; omega, ?_⟩
    intro q hq1 hq2
    have e1 : ent (l ++ x :: (m ++ y :: r)) l.length = x := by
      rw [ent_append_right _ (Nat.le_refl _)]; simp
    have e2 : ent (l ++ x :: (m ++ y :: r)) (l.length + m.length + 1) = y := by
      rw [ent_append_right _ (by omega)]
      have : l.length + m.length + 1 - l.length = m.length + 1 := by omega
      rw [this]; simp only [ent_cons_succ]
      rw [ent_append_right _ (Nat.le_refl _)]; simp
    have e3 : ent (l ++ x :: (m ++ y :: r)) q = ent m (q - l.length - 1) := by
      rw [ent_append_right _ (by omega)]
      have : q - l.length = (q - l.length - 1) + 1 := by omega
      rw [this]; simp only [ent_cons_succ]
      rw [ent_append_left _ (by omega)]; simp
    rw [e1, e2, e3]
    exact hz _ (ent_mem (by omega))

theorem exists_red_of_dup {a : List ℕ} {k : ℕ} (h : Dup a k) : ∃ b, Red a b := by
  obtain ⟨hk, he⟩ := h
  rw [ent_eq_getElem (by omega), ent_eq_getElem hk] at he
  have h1 : a = a.take k ++ a[k] :: a[k] :: a.drop (k + 1 + 1) := by
    calc a = a.take k ++ a.drop k := (List.take_append_drop k a).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), ← he]
  have := Red.dup (a.take k) a[k] (a.drop (k + 1 + 1))
  rw [← h1] at this
  exact ⟨_, this⟩

theorem exists_red_of_win {a : List ℕ} {k j : ℕ} (h : Win a k j) : ∃ b, Red a b := by
  obtain ⟨hkj, hj, hz⟩ := h
  set m := (a.drop (k + 1)).take (j - k - 1) with hm
  have hmlen : m.length = j - k - 1 := by
    rw [hm]; simp; omega
  have hdrop : a.drop (k + 1) = m ++ a.drop j := by
    rw [hm]
    conv_lhs => rw [← List.take_append_drop (j - k - 1) (a.drop (k + 1))]
    rw [List.drop_drop]
    congr 2; omega
  have h1 : a = a.take k ++ ent a k :: (m ++ ent a j :: a.drop (j + 1)) := by
    calc a = a.take k ++ a.drop k := (List.take_append_drop k a).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons (by omega), hdrop, ent_eq_getElem (by omega),
          List.drop_eq_getElem_cons hj, ent_eq_getElem hj]
  have hm0 : m ≠ [] := by
    intro h0; rw [h0] at hmlen; simp at hmlen; omega
  have hmz : ∀ z ∈ m, InR z (ent a k) (ent a j) := by
    intro z hz'
    rw [hm] at hz'
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hz'
    have hu' : u < j - k - 1 := by simp at hu; omega
    simp only [List.getElem_take, List.getElem_drop]
    rw [← ent_eq_getElem (by omega)]
    exact hz _ (by omega) (by omega)
  have := Red.typ (a.take k) (ent a k) m (ent a j) (a.drop (j + 1)) hm0 hmz
  rw [← h1] at this
  exact ⟨_, this⟩

theorem nf_iff {a : List ℕ} : NF a ↔ (∀ k, ¬ Dup a k) ∧ ∀ k j, ¬ Win a k j := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k j hw => ?_⟩
    · obtain ⟨b, hb⟩ := exists_red_of_dup hk; exact h b hb
    · obtain ⟨b, hb⟩ := exists_red_of_win hw; exact h b hb
  · rintro ⟨h1, h2⟩ b hb
    rcases red_witness hb with ⟨k, hk⟩ | ⟨k, j, hw⟩
    · exact h1 k hk
    · exact h2 k j hw

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Seq.Stack` -/

section

/-!
# The stack algorithm computing the typical sequence

`typical a` is a left fold of `push` over `a`; the intermediate state is always a normal
form.  `push t y` cuts the stack back to the *leftmost* index `i` whose entry `t_i` "sees"
the rest of the stack `t_{i+1}, …` inside the interval spanned by `t_i` and the new entry `y`,
and then appends `y`.
-/

namespace Lax689794Proofs.Seq

/-- Index `i` is a *candidate* for the new entry `y`: everything above it lies between `t_i` and
`y`. -/
def Cand (t : List ℕ) (i y : ℕ) : Prop :=
  ∀ k, i < k → k < t.length → InR (ent t k) (ent t i) y

theorem cand_cons_zero {x : ℕ} {t : List ℕ} {y : ℕ} :
    Cand (x :: t) 0 y ↔ ∀ z ∈ t, InR z x y := by
  constructor
  · intro h z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hz
    have := h (u + 1) (by omega) (by simp; omega)
    rw [← ent_eq_getElem hu]; simpa using this
  · intro h k hk hk'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ent_cons_succ, ent_cons_zero]
    exact h _ (ent_mem (by simp at hk'; omega))

theorem cand_cons_succ {x : ℕ} {t : List ℕ} {i y : ℕ} :
    Cand (x :: t) (i + 1) y ↔ Cand t i y := by
  constructor
  · intro h k hk hk'
    have := h (k + 1) (by omega) (by simp; omega)
    simpa using this
  · intro h k hk hk'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ent_cons_succ]
    exact h _ (by omega) (by simp at hk'; omega)

theorem cut_spec {t : List ℕ} {y : ℕ} (h0 : t ≠ []) (hy : t ≠ [y]) :
    ∃ i, i < t.length ∧ Cand t i y ∧ (∀ i' < i, ¬ Cand t i' y) ∧ cut t y = t.take (i + 1) := by
  induction t with
  | nil => exact absurd rfl h0
  | cons x t0 ih =>
    by_cases h : ∀ z ∈ t0, InR z x y
    · have hc : cut (x :: t0) y = [x] := by
        rw [cut, if_pos h, if_neg]
        rintro ⟨h1, h2⟩; subst h1; subst h2; exact hy rfl
      exact ⟨0, by simp, cand_cons_zero.mpr h, fun i' hi' => absurd hi' (by omega), by simp [hc]⟩
    · have hc : cut (x :: t0) y = x :: cut t0 y := by rw [cut, if_neg h]
      have ht0 : t0 ≠ [] := by
        rintro rfl; exact h (by simp)
      have ht0y : t0 ≠ [y] := by
        rintro rfl; exact h (by simp [InR.right])
      obtain ⟨i, hi, hci, hli, hcut⟩ := ih ht0 ht0y
      refine ⟨i + 1, by simp; omega, cand_cons_succ.mpr hci, ?_, ?_⟩
      · intro i' hi'
        cases i' with
        | zero => exact fun hc0 => h (cand_cons_zero.mp hc0)
        | succ i'' => exact fun hc' => hli i'' (by omega) (cand_cons_succ.mp hc')
      · rw [hc, hcut]; simp

theorem push_eq {t : List ℕ} {y i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y]) (hi : i < t.length)
    (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y) : push t y = t.take (i + 1) ++ [y] := by
  obtain ⟨i0, hi0, hc0, hl0, hcut⟩ := cut_spec h0 hy
  have : i = i0 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hl0 i hlt hc
    · exact hl i0 hgt hc0
  subst this
  simp [push, hcut]

theorem push_nil (y : ℕ) : push [] y = [y] := by simp [push, cut]

theorem push_single_self (y : ℕ) : push [y] y = [y] := by simp [push, cut]

theorem push_ne_nil (t : List ℕ) (y : ℕ) : push t y ≠ [] := by simp [push]

theorem push_getLast (t : List ℕ) (y : ℕ) : (push t y).getLast? = some y := by simp [push]

theorem nf_singleton (x : ℕ) : NF [x] := by
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hw => ?_⟩
  · have := hk.1; simp at this
  · have := hw.2.1; have := hw.1; simp at *; omega

/-! ### Entries of `t.take (i+1) ++ [y]` -/

theorem ent_take {t : List ℕ} {n m : ℕ} (h : m < n) : ent (t.take n) m = ent t m := by
  unfold ent
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem ent_top {t : List ℕ} {i y m : ℕ} (hi : i < t.length) (hm : m ≤ i) :
    ent (t.take (i + 1) ++ [y]) m = ent t m := by
  rw [ent_append_left _ (by simp; omega), ent_take (by omega)]

theorem ent_top_new {t : List ℕ} {i y : ℕ} (hi : i < t.length) :
    ent (t.take (i + 1) ++ [y]) (i + 1) = y := by
  have hl : (t.take (i + 1)).length = i + 1 := by simp; omega
  rw [ent_append_right _ (by omega), hl]
  simp

/-! ### `push` preserves normal forms -/

theorem nf_push {t : List ℕ} (ht : NF t) (y : ℕ) : NF (push t y) := by
  by_cases h0 : t = []
  · subst h0; rw [push_nil]; exact nf_singleton y
  by_cases hy : t = [y]
  · subst hy; rw [push_single_self]; exact nf_singleton y
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hp : push t y = t.take (i + 1) ++ [y] := by simp [push, hcut]
  rw [hp]
  have ht' := nf_iff.mp ht
  obtain ⟨hd, hw⟩ := ht'
  have hlen : (t.take (i + 1) ++ [y]).length = i + 2 := by simp; omega
  have e1 : ∀ m ≤ i, ent (t.take (i + 1) ++ [y]) m = ent t m := fun m hm => ent_top hi hm
  have e2 : ent (t.take (i + 1) ++ [y]) (i + 1) = y := ent_top_new hi
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hwin => ?_⟩
  · obtain ⟨hk1, hk2⟩ := hk
    rw [hlen] at hk1
    by_cases hki : k + 1 ≤ i
    · rw [e1 k (by omega), e1 (k + 1) hki] at hk2
      exact hd k ⟨by omega, hk2⟩
    · have hk : k = i := by omega
      subst hk
      rw [e1 k le_rfl, e2] at hk2
      by_cases hlt : k + 1 < t.length
      · have := hc (k + 1) (by omega) hlt
        rw [hk2] at this
        have := InR.self_iff.mp this
        exact hd k ⟨hlt, by rw [hk2, this]⟩
      · have hlen1 : t.length = k + 1 := by omega
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
          simp at hk2; exact hy (by rw [hk2])
        · apply hl (k - 1) (by omega)
          intro m hm1 hm2
          have : m = k := by omega
          subst this
          rw [hk2]; exact InR.right _ _
  · obtain ⟨hk1, hj, hwin⟩ := hwin
    rw [hlen] at hj
    by_cases hji : j ≤ i
    · apply hw k j
      refine ⟨hk1, by omega, fun m hm1 hm2 => ?_⟩
      have := hwin m hm1 hm2
      rwa [e1 m (by omega), e1 k (by omega), e1 j hji] at this
    · have hj' : j = i + 1 := by omega
      subst hj'
      apply hl k (by omega)
      intro m hm1 hm2
      by_cases hmi : m ≤ i
      · have := hwin m hm1 (by omega)
        rwa [e1 m hmi, e1 k (by omega), e2] at this
      · have h1 := hc m (by omega) hm2
        have h2 := hwin i (by omega) (by omega)
        rw [e1 i le_rfl, e1 k (by omega), e2] at h2
        unfold InR at *; omega

/-! ### The fixed points of `push` -/

/-- Appending to a normal form that stays a normal form is `push`. -/
theorem push_of_nf {t : List ℕ} {y : ℕ} (h : NF (t ++ [y])) : push t y = t ++ [y] := by
  by_cases h0 : t = []
  · subst h0; simp [push_nil]
  by_cases hy : t = [y]
  · subst hy
    exfalso; exact ((nf_iff.mp h).1 0) ⟨by simp, by simp [ent]⟩
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hin : i = t.length - 1 := by
    by_contra hne
    have hlt : i + 1 < t.length := by omega
    apply (nf_iff.mp h).2 i t.length
    refine ⟨by omega, by simp, fun m hm1 hm2 => ?_⟩
    rw [ent_append_left _ hm2, ent_append_left _ hi, ent_append_right _ (le_refl _)]
    simpa using hc m hm1 hm2
  have : t.length - 1 + 1 = t.length := by omega
  rw [push, hcut, hin, this, List.take_length]

/-- Pushing the current top of a normal form changes nothing. -/
theorem push_of_last {t : List ℕ} {y : ℕ} (ht : NF t) (hlast : t.getLast? = some y) :
    push t y = t := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  by_cases hys : ys = []
  · subst hys; exact push_single_self y
  have h0 : ys ++ [y] ≠ [] := by simp
  have hy : ys ++ [y] ≠ [y] := by simpa using hys
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hn : 1 ≤ ys.length := List.length_pos_iff.mpr hys
  have hlen : (ys ++ [y]).length = ys.length + 1 := by simp
  have hly : ent (ys ++ [y]) ys.length = y := by
    rw [ent_append_right _ (le_refl _)]; simp
  have hin : i = ys.length - 1 := by
    apply le_antisymm
    · by_contra hne
      apply hl (ys.length - 1) (by omega)
      intro k hk1 hk2
      have : k = ys.length := by omega
      subst this; rw [hly]; exact InR.right _ _
    · by_contra hne
      apply (nf_iff.mp ht).2 i ys.length
      refine ⟨by omega, by omega, fun m hm1 hm2 => ?_⟩
      rw [hly]; exact hc m hm1 (by omega)
  have : ys.length - 1 + 1 = ys.length := by omega
  rw [push, hcut, hin, this, List.take_append_of_le_length (le_refl _), List.take_length]

/-! ### Absorption: pushing an entry that the cut index of `y` already sees changes nothing -/

theorem push_push {t : List ℕ} (ht : NF t) {y z i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y])
    (hi : i < t.length) (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y)
    (hz : InR z (ent t i) y) : push (push t z) y = push t y := by
  have hpy : push t y = t.take (i + 1) ++ [y] := push_eq h0 hy hi hc hl
  by_cases htz : t = [z]
  · subst htz; rw [push_single_self]
  obtain ⟨j, hj, hcj, hlj, hcutj⟩ := cut_spec h0 htz
  have hpz : push t z = t.take (j + 1) ++ [z] := by simp [push, hcutj]
  have hlen' : (t.take (j + 1) ++ [z]).length = j + 2 := by simp; omega
  have e1 : ∀ m ≤ j, ent (t.take (j + 1) ++ [z]) m = ent t m := fun m hm => ent_top hj hm
  have e2 : ent (t.take (j + 1) ++ [z]) (j + 1) = z := ent_top_new hj
  have ht'0 : t.take (j + 1) ++ [z] ≠ [] := by
    intro h; rw [h] at hlen'; simp at hlen'
  have ht'y : t.take (j + 1) ++ [z] ≠ [y] := by
    intro h; rw [h] at hlen'; simp at hlen'
  rw [hpz]
  by_cases hij : i ≤ j
  · have hc' : Cand (t.take (j + 1) ++ [z]) i y := by
      intro k hk1 hk2
      by_cases hkj : k ≤ j
      · rw [e1 k hkj, e1 i hij]; exact hc k hk1 (by omega)
      · have : k = j + 1 := by omega
        rw [this, e2, e1 i hij]; exact hz
    have hl' : ∀ i' < i, ¬ Cand (t.take (j + 1) ++ [z]) i' y := by
      intro i' hi' hcand
      apply hl i' hi'
      intro k hk1 hk2
      by_cases hkj : k ≤ j
      · rw [← e1 k hkj, ← e1 i' (by omega)]; exact hcand k hk1 (by omega)
      · have h1 := hcj k (by omega) hk2
        have h2 := hcand j (by omega) (by omega)
        have h3 := hcand (j + 1) (by omega) (by omega)
        rw [e1 j le_rfl, e1 i' (by omega)] at h2
        rw [e2, e1 i' (by omega)] at h3
        unfold InR at *; omega
    rw [push_eq ht'0 ht'y (by omega) hc' hl', hpy]
    congr 1
    rw [List.take_append_of_le_length (by simp; omega), List.take_take]
    congr 1; omega
  · have hji : j < i := by omega
    have h1 : InR (ent t i) (ent t j) z := hcj i hji hi
    have hzeq : ent t i = z := by
      by_contra hne
      apply hl j hji
      intro k hk1 hk2
      have h2 := hcj k hk1 hk2
      unfold InR at *; omega
    have hij1 : i = j + 1 := by
      by_contra hne
      have hwin : Win t j i := ⟨by omega, hi, fun m hm1 hm2 => by
        have := hcj m hm1 (by omega); rw [hzeq]; exact this⟩
      exact (nf_iff.mp ht).2 j i hwin
    subst hij1
    have hc' : Cand (t.take (j + 1) ++ [z]) (j + 1) y := fun k hk1 hk2 => by omega
    have hl' : ∀ i' < j + 1, ¬ Cand (t.take (j + 1) ++ [z]) i' y := by
      intro i' hi' hcand
      apply hl i' (by omega)
      intro k hk1 hk2
      have h3 := hcand (j + 1) (by omega) (by omega)
      rw [e2, e1 i' (by omega)] at h3
      by_cases hkj : k ≤ j
      · rw [← e1 k hkj, ← e1 i' (by omega)]; exact hcand k hk1 (by omega)
      · have h1 := hcj k (by omega) hk2
        have h2 : InR (ent t j) (ent t i') y := by
          by_cases hij' : i' = j
          · subst hij'; exact InR.left _ _
          · have := hcand j (by omega) (by omega)
            rwa [e1 j le_rfl, e1 i' (by omega)] at this
        unfold InR at *; omega
    rw [push_eq ht'0 ht'y (by omega) hc' hl', hpy]
    congr 1
    have hh : (t.take (j + 1) ++ [z]).take (j + 1 + 1) = t.take (j + 1 + 1) := by
      rw [List.take_of_length_le (by omega), List.take_succ_eq_append_getElem (i := j + 1) (by omega),
        ← ent_eq_getElem (by omega), hzeq]
    rw [hh]

/-! ### Skipping a window -/

theorem foldl_push_inv {t : List ℕ} {x y i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y])
    (hi : i < t.length) (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y)
    (hx : InR x (ent t i) y) :
    ∀ (m t' : List ℕ), NF t' → push t' y = push t y → (∀ w ∈ m, InR w x y) →
      NF (m.foldl push t') ∧ push (m.foldl push t') y = push t y := by
  intro m
  induction m with
  | nil => intro t' h1 h2 _; exact ⟨h1, h2⟩
  | cons w m ih =>
    intro t' h1 h2 hm
    have hpy : push t y = t.take (i + 1) ++ [y] := push_eq h0 hy hi hc hl
    have hlen : (push t y).length = i + 2 := by rw [hpy]; simp; omega
    have ht'0 : t' ≠ [] := by
      rintro rfl; rw [push_nil] at h2; rw [← h2] at hlen; simp at hlen
    have ht'y : t' ≠ [y] := by
      rintro rfl; rw [push_single_self] at h2; rw [← h2] at hlen; simp at hlen
    obtain ⟨i', hi', hc', hl', hcut'⟩ := cut_spec ht'0 ht'y
    have hpy' : push t' y = t'.take (i' + 1) ++ [y] := by simp [push, hcut']
    have htk : t'.take (i' + 1) = t.take (i + 1) := by
      rw [hpy'] at h2; rw [hpy] at h2; exact List.append_cancel_right h2
    have hii : i' = i := by
      have := congrArg List.length htk
      simp at this; omega
    subst hii
    have hent : ent t' i' = ent t i' := by
      have := congrArg (fun l => ent l i') htk
      simp only [ent_take (Nat.lt_succ_self i')] at this
      exact this
    have hw : InR w (ent t' i') y := by
      have := hm w (List.mem_cons_self ..)
      rw [hent]; unfold InR at *; omega
    have hnf' : NF t' := h1
    have hpp := push_push hnf' ht'0 ht'y hi' hc' hl' hw
    refine ih (push t' w) (nf_push h1 w) ?_ (fun w' hw' => hm w' (List.mem_cons_of_mem _ hw'))
    rw [hpp, h2]

theorem foldl_push_window {t : List ℕ} (ht : NF t) {x y : ℕ} (hlast : t.getLast? = some x)
    (m : List ℕ) (hm : ∀ z ∈ m, InR z x y) : (m ++ [y]).foldl push t = push t y := by
  by_cases hty : t = [y]
  · subst hty
    have hx : x = y := by simpa using hlast.symm
    subst hx
    have : ∀ m : List ℕ, (∀ z ∈ m, InR z x x) → (m ++ [x]).foldl push [x] = push [x] x := by
      intro m
      induction m with
      | nil => intro _; rfl
      | cons w m ih =>
        intro hm
        have hw : w = x := InR.self_iff.mp (hm w (List.mem_cons_self ..))
        subst hw
        simp only [List.cons_append, List.foldl_cons, push_single_self] at *
        exact ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))
    exact this m hm
  · have h0 : t ≠ [] := by rintro rfl; simp at hlast
    obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hty
    have hx : InR x (ent t i) y := by
      have hlt : t.length - 1 < t.length := by have := List.length_pos_iff.mpr h0; omega
      have hxe : ent t (t.length - 1) = x := by
        rw [ent_eq_getElem hlt]
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt] at hlast
        exact Option.some.inj hlast
      by_cases hin : i = t.length - 1
      · rw [← hin] at hxe; rw [← hxe]; exact InR.left _ _
      · have := hc (t.length - 1) (by omega) hlt
        rwa [hxe] at this
    have := (foldl_push_inv h0 hty hi hc hl hx m t ht rfl hm).2
    rw [List.foldl_append]
    simpa using this

end Lax689794Proofs.Seq

end

end SourceModule3

-- Lax689794Proofs.Seq.Typical
section SourceModule4

/-!
# Lemma 3.2: the typical sequence is uniquely defined

`typical` (a stack algorithm, see `Stack.lean`) computes the *unique* normal form reachable
from `a` by the two operations of Def. 3.5.  The paper's proof is one line ("removability of
`a_k` is preserved by every operation"), which is not literally true at the level of
positions (two equal entries may each be removable, and removing one makes the other
irremovable); the real content is the confluence of the rewriting system, which is proved
here through the invariance of the stack algorithm under every single step
(`typical_red`, using the absorption lemma `push_push`).
-/

namespace Lax689794Proofs.Seq

theorem foldl_push_nf {t : List ℕ} (ht : NF t) (a : List ℕ) : NF (a.foldl push t) := by
  induction a generalizing t with
  | nil => exact ht
  | cons y a ih => exact ih (nf_push ht y)

theorem nf_typical (a : List ℕ) : NF (typical a) := foldl_push_nf nf_nil a

theorem typical_append (a b : List ℕ) : typical (a ++ b) = b.foldl push (typical a) := by
  simp [typical, List.foldl_append]

theorem typical_concat (a : List ℕ) (y : ℕ) : typical (a ++ [y]) = push (typical a) y := by
  simp [typical_append]

@[simp] theorem typical_nil : typical [] = [] := rfl

theorem typical_of_nf {a : List ℕ} (h : NF a) : typical a = a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a y ih =>
    rw [typical_concat, ih h.append_left]
    exact push_of_nf h

theorem typical_typical (a : List ℕ) : typical (typical a) = typical a :=
  typical_of_nf (nf_typical a)

theorem typical_ne_nil {a : List ℕ} (h : a ≠ []) : typical a ≠ [] := by
  induction a using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton b y _ => rw [typical_concat]; exact push_ne_nil _ _

theorem typical_singleton (x : ℕ) : typical [x] = [x] := by
  have := typical_concat [] x
  rw [List.nil_append, typical_nil, push_nil] at this
  exact this

/-- The stack invariant of one step: the algorithm cannot tell `a` from `b`. -/
theorem typical_red {a b : List ℕ} (h : Red a b) : typical a = typical b := by
  cases h with
  | dup l x r =>
    have e1 : l ++ x :: x :: r = (l ++ [x]) ++ (x :: r) := by simp
    have e2 : l ++ x :: r = (l ++ [x]) ++ r := by simp
    have hnf : NF (typical (l ++ [x])) := nf_typical _
    have hlast : (typical (l ++ [x])).getLast? = some x := by
      rw [typical_concat]; exact push_getLast _ _
    rw [e1, e2, typical_append (l ++ [x]) (x :: r), typical_append (l ++ [x]) r]
    simp only [List.foldl_cons]
    rw [push_of_last hnf hlast]
  | typ l x m y r hm hz =>
    have e1 : l ++ x :: (m ++ y :: r) = (l ++ [x]) ++ ((m ++ [y]) ++ r) := by simp
    have e2 : l ++ x :: y :: r = (l ++ [x]) ++ (y :: r) := by simp
    have hnf : NF (typical (l ++ [x])) := nf_typical _
    have hlast : (typical (l ++ [x])).getLast? = some x := by
      rw [typical_concat]; exact push_getLast _ _
    rw [e1, e2, typical_append (l ++ [x]) ((m ++ [y]) ++ r), typical_append (l ++ [x]) (y :: r),
      List.foldl_append, foldl_push_window hnf hlast m hz]
    simp

theorem typical_reach {a b : List ℕ} (h : Reach a b) : typical a = typical b := by
  induction h with
  | refl => rfl
  | tail _ hr ih => rw [ih, typical_red hr]

/-- The typical sequence is reachable from `a` by the two operations. -/
theorem reach_typical (a : List ℕ) : Reach a (typical a) := by
  obtain ⟨b, hab, hb⟩ := exists_nf a
  have : typical a = b := by rw [typical_reach hab, typical_of_nf hb]
  rw [this]; exact hab

/-- **Lemma 3.2**: any normal form reachable from `a` is `typical a`. -/
theorem eq_typical_of_reach_nf {a b : List ℕ} (h : Reach a b) (hb : NF b) : b = typical a := by
  rw [typical_reach h, typical_of_nf hb]

end Lax689794Proofs.Seq

end SourceModule4

-- Lax689794Proofs.Seq.Ext
section SourceModule5

/-!
# Extensions of integer sequences (Def. 3.6) and Lemma 3.6

`Ext a a'` says `a' ∈ E(a)`: `a'` arises from `a` by repeating every entry at least once.
It is defined by the "stay or move" recursion on `a'` (each entry of `a'` is either another copy
of the current entry of `a`, or the first copy of the next one), which is decidable
(`extB`), and equivalent to the paper's index description `1 = t₁ < … < t_{n+1}` (see
`ext_cons_iff`, the block form).
-/

namespace Lax689794Proofs.Seq

theorem Ext.mem {a w : List ℕ} (h : Ext a w) {x : ℕ} : x ∈ w ↔ x ∈ a := by
  induction w generalizing a with
  | nil => rw [ext_nil_right] at h; subst h; simp
  | cons y w ih =>
    cases a with
    | nil => exact absurd h (ext_nil_cons _ _)
    | cons x0 a =>
      obtain ⟨rfl, h | h⟩ := ext_cons_cons.mp h
      · have := ih h; simp at *; tauto
      · have := ih h; simp at *; tauto

/-! ### Uniform stretching -/

/-! ### Lifting along an extension -/

end Lax689794Proofs.Seq

end SourceModule5

-- Lax689794Proofs.Seq.Dom
section SourceModule6

/-! ### `Lax689794Proofs.Seq.Rel` -/

section

/-!
# Entrywise order on sequences

`List.Forall₂ (· ≤ ·) a b` is "`a ≤ b`" of the paper (same length, `a_i ≤ b_i`).  Small helper
lemmas about it.
-/

namespace Lax689794Proofs.Seq

theorem LeSeq.append {a b c d : List ℕ} (h1 : LeSeq a b) (h2 : LeSeq c d) :
    LeSeq (a ++ c) (b ++ d) := by
  induction h1 with
  | nil => simpa using h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

theorem leSeq_replicate_left {x : ℕ} {m : List ℕ} (h : ∀ z ∈ m, x ≤ z) :
    LeSeq (List.replicate m.length x) m := by
  induction m with
  | nil => exact List.Forall₂.nil
  | cons z m ih =>
    simp only [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (h z (by simp)) (ih fun w hw => h w (by simp [hw]))

theorem leSeq_replicate_right {x : ℕ} {m : List ℕ} (h : ∀ z ∈ m, z ≤ x) :
    LeSeq m (List.replicate m.length x) := by
  induction m with
  | nil => exact List.Forall₂.nil
  | cons z m ih =>
    simp only [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (h z (by simp)) (ih fun w hw => h w (by simp [hw]))

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Seq.Dom` -/

section

/-!
# The dominance preorder `≺` (Defs 3.7; Lemmas 3.7, 3.9, 3.10; Cor. 3.8, 3.11)

`Dom a b` is `a ≺ b`: there are extensions `a* ∈ E(a)`, `b* ∈ E(b)` of the same length with
`a* ≤ b*`.  `DomEquiv a b` is `a ≡ b`.
-/

namespace Lax689794Proofs.Seq

/-! ### Lemma 3.9 / 3.10 -/

/-- `n` has an extension lying entrywise below `a` (in particular of the length of `a`). -/
def Below (a n : List ℕ) : Prop := ∃ n', Ext n n' ∧ LeSeq n' a

/-- `n` has an extension lying entrywise above `a` (in particular of the length of `a`). -/
def Above (a n : List ℕ) : Prop := ∃ n', Ext n n' ∧ LeSeq a n'

theorem Below.refl (a : List ℕ) : Below a a := ⟨a, Ext.refl a, LeSeq.refl a⟩

theorem Above.refl (a : List ℕ) : Above a a := ⟨a, Ext.refl a, LeSeq.refl a⟩

theorem Below.trans {a b c : List ℕ} (h1 : Below a b) (h2 : Below b c) : Below a c := by
  obtain ⟨b', hb', hba⟩ := h1
  obtain ⟨c', hc', hcb⟩ := h2
  obtain ⟨x, hx, hxb⟩ := ext_lift hb' hcb
  exact ⟨x, hc'.trans hx, LeSeq.trans hxb hba⟩

theorem Above.trans {a b c : List ℕ} (h1 : Above a b) (h2 : Above b c) : Above a c := by
  obtain ⟨b', hb', hab⟩ := h1
  obtain ⟨c', hc', hbc⟩ := h2
  obtain ⟨x, hx, hxb⟩ := ext_lift (R := fun p q => q ≤ p) hb' hbc.flip'
  exact ⟨x, hc'.trans hx, LeSeq.trans hab (LeSeq.flip hxb)⟩

theorem Below.append {a1 a2 b1 b2 : List ℕ} (h1 : Below a1 b1) (h2 : Below a2 b2) :
    Below (a1 ++ a2) (b1 ++ b2) := by
  obtain ⟨x, hx, hxa⟩ := h1
  obtain ⟨y, hy, hya⟩ := h2
  exact ⟨x ++ y, hx.append hy, hxa.append hya⟩

theorem Above.append {a1 a2 b1 b2 : List ℕ} (h1 : Above a1 b1) (h2 : Above a2 b2) :
    Above (a1 ++ a2) (b1 ++ b2) := by
  obtain ⟨x, hx, hxa⟩ := h1
  obtain ⟨y, hy, hya⟩ := h2
  exact ⟨x ++ y, hx.append hy, hxa.append hya⟩

theorem Below.dom {a n : List ℕ} (h : Below a n) : Dom n a :=
  let ⟨n', hn', hle⟩ := h
  ⟨n', a, hn', Ext.refl a, hle⟩

theorem Above.dom {a n : List ℕ} (h : Above a n) : Dom a n :=
  let ⟨n', hn', hle⟩ := h
  ⟨a, n', Ext.refl a, hn', hle⟩

/-- The interior of a window lies between its ends: the window is `≡` to its two ends, from
below. -/
theorem below_window {x y : ℕ} {m : List ℕ} (hz : ∀ z ∈ m, InR z x y) :
    Below (x :: (m ++ [y])) [x, y] := by
  by_cases hxy : x ≤ y
  · refine ⟨List.replicate (m.length + 1) x ++ [y], ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨m.length, [y], by simp, Ext.refl [y]⟩
    · rw [List.replicate_succ, List.cons_append]
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_left fun z hzm => by have := hz z hzm; unfold InR at this; omega
  · refine ⟨x :: List.replicate (m.length + 1) y, ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨0, List.replicate (m.length + 1) y, by simp,
        by simpa using ext_replicate (x := y) (p := 1) (q := m.length + 1) (by omega) (by omega)⟩
    · rw [List.replicate_succ']
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_left fun z hzm => by have := hz z hzm; unfold InR at this; omega

theorem above_window {x y : ℕ} {m : List ℕ} (hz : ∀ z ∈ m, InR z x y) :
    Above (x :: (m ++ [y])) [x, y] := by
  by_cases hxy : x ≤ y
  · refine ⟨x :: List.replicate (m.length + 1) y, ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨0, List.replicate (m.length + 1) y, by simp,
        by simpa using ext_replicate (x := y) (p := 1) (q := m.length + 1) (by omega) (by omega)⟩
    · rw [List.replicate_succ']
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_right fun z hzm => by have := hz z hzm; unfold InR at this; omega
  · refine ⟨List.replicate (m.length + 1) x ++ [y], ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨m.length, [y], by simp, Ext.refl [y]⟩
    · rw [List.replicate_succ, List.cons_append]
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_right fun z hzm => by have := hz z hzm; unfold InR at this; omega

/-- **Lemma 3.9** (one operation): the result of an operation has an extension below `a` and
one above `a`, of the length of `a`; hence `a' ≡ a`. -/
theorem below_of_red {a b : List ℕ} (h : Red a b) : Below a b := by
  cases h with
  | dup l x r =>
    refine ⟨l ++ x :: x :: r, ?_, LeSeq.refl _⟩
    have := Ext.append (Ext.refl l) (Ext.append (ext_replicate (x := x) (p := 1) (q := 2) (by omega)
      (by omega)) (Ext.refl r))
    simpa using this
  | typ l x m y r hm hz =>
    have := Below.append (Below.refl l) (Below.append (below_window hz) (Below.refl r))
    simpa using this

theorem above_of_red {a b : List ℕ} (h : Red a b) : Above a b := by
  cases h with
  | dup l x r =>
    refine ⟨l ++ x :: x :: r, ?_, LeSeq.refl _⟩
    have := Ext.append (Ext.refl l) (Ext.append (ext_replicate (x := x) (p := 1) (q := 2) (by omega)
      (by omega)) (Ext.refl r))
    simpa using this
  | typ l x m y r hm hz =>
    have := Above.append (Above.refl l) (Above.append (above_window hz) (Above.refl r))
    simpa using this

theorem below_of_reach {a b : List ℕ} (h : Reach a b) : Below a b := by
  induction h with
  | refl => exact Below.refl _
  | tail _ hr ih => exact ih.trans (below_of_red hr)

theorem above_of_reach {a b : List ℕ} (h : Reach a b) : Above a b := by
  induction h with
  | refl => exact Above.refl _
  | tail _ hr ih => exact ih.trans (above_of_red hr)

/-- **Lemma 3.10**: `τ(a)` has an extension of the length of `a` below `a` and one above `a`. -/
theorem below_typical (a : List ℕ) : Below a (typical a) := below_of_reach (reach_typical a)

theorem above_typical (a : List ℕ) : Above a (typical a) := above_of_reach (reach_typical a)

/-- **Lemma 3.10**: `τ(a) ≡ a`. -/
theorem domEquiv_typical (a : List ℕ) : DomEquiv (typical a) a :=
  ⟨(below_typical a).dom, (above_typical a).dom⟩

/-- **Corollary 3.11**: `a ≺ b ↔ τ(a) ≺ τ(b)`. -/
theorem dom_typical_iff {a b : List ℕ} : Dom a b ↔ Dom (typical a) (typical b) := by
  constructor
  · intro h
    exact ((domEquiv_typical a).1.trans h).trans (domEquiv_typical b).2
  · intro h
    exact ((domEquiv_typical a).2.trans h).trans (domEquiv_typical b).1

/-! ### `≺` is decidable: the alignment recursion

`domB (x :: a) (y :: b)` walks a monotone lattice path: the current entries must satisfy
`x ≤ y`, and then either both sequences end, or one of them advances, or both do. -/

end Lax689794Proofs.Seq

end

end SourceModule6

-- Lax689794Proofs.Chars.Defs
section SourceModule7

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## the characteristic trees -/

namespace CT

theorem norm_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) : norm (node S y ks) = normNode S y (normL ks) := rfl

/-! ### join -/

/-! ### introduce -/

/-! ### dominance -/

/-! ### well-formed characteristics -/

end CT

end Lax689794Proofs.Chars

/-! ## the characteristic of a real rooted decomposition -/

end SourceModule7

-- Lax689794Proofs.Seq.Concat
section SourceModule9

/-!
# Concatenation and splits (Lemmas 3.17–3.20, Def. 3.10)

Concatenation `∘ab` of the paper is `a ++ b`.
-/

namespace Lax689794Proofs.Seq

theorem typical_append_typical_left (a b : List ℕ) :
    typical (a ++ b) = typical (typical a ++ b) :=
  typical_reach ((reach_typical a).append_right b)

theorem typical_append_typical_right (a b : List ℕ) :
    typical (a ++ b) = typical (a ++ typical b) :=
  typical_reach ((reach_typical b).append_left a)

/-- **Lemma 3.19**: `a' ≺ a` and `b' ≺ b` ⟹ `∘a'b' ≺ ∘ab`. -/
theorem Dom.append {a b a' b' : List ℕ} (h1 : Dom a' a) (h2 : Dom b' b) :
    Dom (a' ++ b') (a ++ b) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h1
  obtain ⟨u, v, hu, hv, huv⟩ := h2
  exact ⟨x ++ u, y ++ v, hx.append hu, hy.append hv, hxy.append huv⟩

/-! ### Splits (Def. 3.10) -/

/-! ### Lemma 3.20 -/

end Lax689794Proofs.Seq

end SourceModule9

-- Lax689794Proofs.Seq.Symmetry
section SourceModule10

/-!
# Symmetries of `τ` (Althaus–Ziegler (H1), (H3))

* reversal: `typical a.reverse = (typical a).reverse`;
* shift: `typical (a.map (· + c)) = (typical a).map (· + c)` (and the subtraction version).
-/

namespace Lax689794Proofs.Seq

/-! ### Reversal -/

/-! ### Shifting by a constant -/

theorem ent_map_add {a : List ℕ} {c i : ℕ} (h : i < a.length) :
    ent (a.map (· + c)) i = ent a i + c := by
  rw [ent_eq_getElem (by simpa using h), ent_eq_getElem h]; simp

theorem InR.add_iff {z x y c : ℕ} : InR (z + c) (x + c) (y + c) ↔ InR z x y := by
  unfold InR; omega

theorem nf_map_add {a : List ℕ} (c : ℕ) (h : NF a) : NF (a.map (· + c)) := by
  obtain ⟨hd, hw⟩ := nf_iff.mp h
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hwin => ?_⟩
  · obtain ⟨h1, h2⟩ := hk
    simp only [List.length_map] at h1
    rw [ent_map_add (by omega), ent_map_add h1] at h2
    exact hd k ⟨h1, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := hwin
    simp only [List.length_map] at h2
    apply hw k j
    refine ⟨h1, h2, fun m hm1 hm2 => ?_⟩
    have := h3 m hm1 hm2
    rw [ent_map_add (by omega), ent_map_add (by omega), ent_map_add h2] at this
    exact InR.add_iff.mp this

theorem Red.map_add {a b : List ℕ} (c : ℕ) (h : Red a b) :
    Red (a.map (· + c)) (b.map (· + c)) := by
  cases h with
  | dup l x r => simpa using Red.dup (l.map (· + c)) (x + c) (r.map (· + c))
  | typ l x m y r hm hz =>
    simpa using Red.typ (l.map (· + c)) (x + c) (m.map (· + c)) (y + c) (r.map (· + c))
      (by simpa using hm) (fun z hz' => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz'
        exact InR.add_iff.mpr (hz w hw))

theorem Reach.map_add {a b : List ℕ} (c : ℕ) (h : Reach a b) :
    Reach (a.map (· + c)) (b.map (· + c)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact ih.tail (hr.map_add c)

/-- (H3): `τ` commutes with adding a constant. -/
theorem typical_map_add (a : List ℕ) (c : ℕ) :
    typical (a.map (· + c)) = (typical a).map (· + c) :=
  (eq_typical_of_reach_nf ((reach_typical a).map_add c) (nf_map_add c (nf_typical a))).symm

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

theorem maxOf_cons (x : ℕ) (a : List ℕ) : maxOf (x :: a) = max x (maxOf a) := rfl

theorem le_maxOf {a : List ℕ} {x : ℕ} (h : x ∈ a) : x ≤ maxOf a := by
  induction a with
  | nil => simp at h
  | cons y t ih =>
    rw [maxOf_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem maxOf_le {a : List ℕ} {L : ℕ} (h : ∀ x ∈ a, x ≤ L) : maxOf a ≤ L := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons y t ih =>
    rw [maxOf_cons]
    exact max_le (h y (by simp)) (ih fun x hx => h x (by simp [hx]))

/-! ### Lemma 3.3 (i): the bounds are invariant -/

theorem Red.upper_iff {a b : List ℕ} (h : Red a b) (L : ℕ) :
    (∀ x ∈ b, x ≤ L) ↔ ∀ x ∈ a, x ≤ L := by
  constructor
  · intro hb
    cases h with
    | dup l x r =>
      intro z hz
      apply hb z
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto
    | typ l x m y r hm hz =>
      intro z hzm
      have hx := hb x (by simp)
      have hy := hb y (by simp)
      simp only [List.mem_append, List.mem_cons] at hzm
      by_cases hzz : z ∈ m
      · have := hz z hzz
        unfold InR at this; omega
      · apply hb z
        simp only [List.mem_append, List.mem_cons]
        tauto
  · intro ha x hx; exact ha x (h.sublist.subset hx)

theorem Reach.upper_iff {a b : List ℕ} (h : Reach a b) (L : ℕ) :
    (∀ x ∈ b, x ≤ L) ↔ ∀ x ∈ a, x ≤ L := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hr ih => exact (hr.upper_iff L).trans ih

/-- Every entry of the typical sequence occurs in the original sequence. -/
theorem mem_of_mem_typical {a : List ℕ} {x : ℕ} (h : x ∈ typical a) : x ∈ a :=
  (reach_typical a).sublist.subset h

/-- **Lemma 3.3 (i)**, in the form of bounds. -/
theorem typical_upper_iff (a : List ℕ) (L : ℕ) :
    (∀ x ∈ typical a, x ≤ L) ↔ ∀ x ∈ a, x ≤ L := (reach_typical a).upper_iff L

/-- **Lemma 3.3 (i)**: the maximum is invariant. -/
theorem maxOf_typical (a : List ℕ) : maxOf (typical a) = maxOf a := by
  apply le_antisymm
  · exact maxOf_le ((typical_upper_iff a _).2 fun x hx => le_maxOf hx)
  · exact maxOf_le fun x hx =>
      (typical_upper_iff a (maxOf (typical a))).1 (fun y hy => le_maxOf hy) x hx

/-! ### Windows and repetitions at the level of lists -/

/-! ### The spiral lemma -/

/-! ### Extremes of a normal form -/

/-! ### Lemma 3.3 (ii): the length bound -/

end Lax689794Proofs.Seq

end SourceModule11

-- Lax689794Proofs.Chars.Norm
section SourceModule12

/-!
# The normal form `norm`: basic API and idempotence (work package C1)

* `keep S k` — the kid `k` of a run labelled `S` is *not* junk (a leaf run whose label lies in `S` is junk);
* `normF S y F` — `normNode` as a function of the *filtered* kids (`normNode_eq` is `rfl`);
* `Nf` — the syntactic normal forms; `norm_nf : Nf (norm q)`, `nf_norm : Nf q → norm q = q`, hence `norm_idem`;
* `verts_norm : verts (norm q) = verts q`, `S_norm : (norm q).S = q.S`;
* sorting API (`sortKids` is a stable merge sort on keys).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## `keep`, `normF` -/

/-- The kid survives the pruning (rule (i)). -/
def keep (S : Finset ℕ) (k : CT) : Bool := !(k.isLeaf && decide (k.S ⊆ S))

theorem keep_eq_true_iff {S : Finset ℕ} {k : CT} : keep S k = true ↔ ¬ (k.kids = [] ∧ k.S ⊆ S) := by
  simp [keep, isLeaf]
  tauto

theorem keep_eq_false_iff {S : Finset ℕ} {k : CT} : keep S k = false ↔ (k.kids = [] ∧ k.S ⊆ S) := by
  have := @keep_eq_true_iff S k
  rw [← Bool.not_eq_true, this]; tauto

/-- `normNode` as a function of the filtered kids. -/
def normF (S : Finset ℕ) (y : List ℕ) : List CT → CT
  | [] => node S (y.take 1) []
  | [k] => if k.S = S then node S (typical (y ++ k.y)) k.kids else node S y [k]
  | ks' => node S y (sortKids S ks')

theorem normNode_eq (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    normNode S y ks = normF S y (ks.filter (keep S)) := rfl

theorem normF_nil (S : Finset ℕ) (y : List ℕ) : normF S y [] = node S (y.take 1) [] := rfl

theorem normF_single (S : Finset ℕ) (y : List ℕ) (k : CT) :
    normF S y [k] = if k.S = S then node S (typical (y ++ k.y)) k.kids else node S y [k] := rfl

theorem normF_ge2 (S : Finset ℕ) (y : List ℕ) (a b : CT) (t : List CT) :
    normF S y (a :: b :: t) = node S y (sortKids S (a :: b :: t)) := rfl

theorem normL_eq_map (ks : List CT) : normL ks = ks.map norm := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [normL, ih]

theorem relabelL_eq_map (f : Finset ℕ → Finset ℕ) (ks : List CT) : relabelL f ks = ks.map (relabel f) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [relabelL, ih]

theorem norm_node' (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    norm (node S y ks) = normF S y ((ks.map norm).filter (keep S)) := by
  rw [norm_node, normL_eq_map]; rfl

theorem relabel_node (f : Finset ℕ → Finset ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    relabel f (node S y ks) = node (f S) y (ks.map (relabel f)) := by
  simp [relabel, relabelL_eq_map]

theorem verts_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    verts (node S y ks) = S ∪ vertsL ks := rfl

theorem mem_vertsL {v : ℕ} {ks : List CT} : v ∈ vertsL ks ↔ ∃ k ∈ ks, v ∈ verts k := by
  induction ks with
  | nil => simp [vertsL]
  | cons k ks ih => simp [vertsL, ih]

theorem mem_verts {v : ℕ} {S : Finset ℕ} {y : List ℕ} {ks : List CT} :
    v ∈ verts (node S y ks) ↔ v ∈ S ∨ ∃ k ∈ ks, v ∈ verts k := by
  simp [verts_node, mem_vertsL]

theorem S_le_verts (k : CT) : k.S ⊆ verts k := by
  cases k; simp [S, verts]

theorem verts_le_of_kid {q k : CT} (h : k ∈ q.kids) : verts k ⊆ verts q := by
  cases q with
  | node S y ks =>
    intro v hv
    exact mem_verts.2 (Or.inr ⟨k, h, hv⟩)

/-! ## the sorting -/

theorem sortKids_perm (S : Finset ℕ) (l : List CT) : (sortKids S l).Perm l := List.mergeSort_perm _ _

theorem mem_sortKids {S : Finset ℕ} {l : List CT} {k : CT} : k ∈ sortKids S l ↔ k ∈ l :=
  (sortKids_perm S l).mem_iff

theorem length_sortKids (S : Finset ℕ) (l : List CT) : (sortKids S l).length = l.length :=
  (sortKids_perm S l).length_eq

theorem sortKids_pairwise (S : Finset ℕ) (l : List CT) :
    (sortKids S l).Pairwise (fun a b => key S a ≤ key S b) := by
  have := List.pairwise_mergeSort (le := fun a b : CT => decide (key S a ≤ key S b))
    (by intro a b c h1 h2; simp at *; exact le_trans h1 h2)
    (by intro a b; simp; exact le_total _ _) l
  simpa [sortKids] using this

theorem sortKids_of_pairwise {S : Finset ℕ} {l : List CT} (h : l.Pairwise (fun a b => key S a ≤ key S b)) :
    sortKids S l = l := by
  unfold sortKids
  exact List.mergeSort_of_pairwise (by simpa using h)

theorem sortKids_ne_nil {S : Finset ℕ} {l : List CT} (h : l ≠ []) : sortKids S l ≠ [] := by
  intro e; apply h
  have := length_sortKids S l; rw [e] at this
  exact List.length_eq_zero_iff.1 this.symm

theorem sortKids_idem (S : Finset ℕ) (l : List CT) : sortKids S (sortKids S l) = sortKids S l :=
  sortKids_of_pairwise (sortKids_pairwise S l)

/-! ## normal forms and idempotence -/

/-- The shape of a normalised kid list below a run labelled `S`. -/
def Shaped (S : Finset ℕ) (ks : List CT) : Prop :=
  ks ≠ [] ∧ (∀ k ∈ ks, ¬ (k.kids = [] ∧ k.S ⊆ S)) ∧ (∀ k, ks = [k] → k.S ≠ S) ∧
    (2 ≤ ks.length → sortKids S ks = ks)

mutual
/-- Syntactic normal forms. -/
def Nf : CT → Prop
  | node S y ks => NfL ks ∧ (ks = [] → y.length ≤ 1) ∧ (ks ≠ [] → Shaped S ks)
def NfL : List CT → Prop
  | [] => True
  | k :: ks => Nf k ∧ NfL ks
end

theorem NfL_iff {ks : List CT} : NfL ks ↔ ∀ k ∈ ks, Nf k := by
  induction ks with
  | nil => simp [NfL]
  | cons k ks ih => simp [NfL, ih]

theorem normNode_nf (S : Finset ℕ) (y : List ℕ) (K : List CT) (h : ∀ k ∈ K, Nf k) :
    Nf (normF S y (K.filter (keep S))) := by
  have hf : ∀ k ∈ K.filter (keep S), Nf k ∧ ¬ (k.kids = [] ∧ k.S ⊆ S) := by
    intro k hk
    rw [List.mem_filter] at hk
    exact ⟨h k hk.1, keep_eq_true_iff.1 hk.2⟩
  generalize K.filter (keep S) = F at hf
  match F, hf with
  | [], _ =>
    simp only [normF_nil, Nf]
    refine ⟨trivial, fun _ => by simp, fun h => absurd rfl h⟩
  | [k], hf =>
    rw [normF_single]
    obtain ⟨hk, hkp⟩ := hf k (by simp)
    split_ifs with hS
    · -- merge
      obtain ⟨Sk, yk, kk⟩ := k
      simp only [Nf, CT.S] at hk hS hkp
      have hkk : kk ≠ [] := by
        intro e; subst e; exact hkp ⟨rfl, by rw [hS]⟩
      subst hS
      simp only [Nf, CT.kids]
      exact ⟨hk.1, fun e => absurd e hkk, fun _ => hk.2.2 hkk⟩
    · simp only [Nf]
      refine ⟨⟨hk, trivial⟩, fun e => by simp at e, fun _ => ?_⟩
      refine ⟨by simp, by simpa using hkp, ?_, by simp⟩
      intro k' hk'
      have : k = k' := by simpa using hk'
      subst this; exact hS
  | a :: b :: t, hf =>
    rw [normF_ge2]
    simp only [Nf]
    have hne : sortKids S (a :: b :: t) ≠ [] := sortKids_ne_nil (by simp)
    refine ⟨?_, fun e => absurd e hne, fun _ => ?_⟩
    · rw [NfL_iff]; intro k hk; rw [mem_sortKids] at hk; exact (hf k hk).1
    · refine ⟨hne, ?_, ?_, ?_⟩
      · intro k hk; rw [mem_sortKids] at hk; exact (hf k hk).2
      · intro k hk; have := length_sortKids S (a :: b :: t); rw [hk] at this; simp at this
      · intro _; exact sortKids_idem S _

mutual
theorem norm_nf_rec : ∀ q : CT, Nf (norm q)
  | node S y ks => by
    rw [norm_node']
    apply normNode_nf
    have := normL_nf_rec ks
    rw [normL_eq_map, NfL_iff] at this
    exact this
theorem normL_nf_rec : ∀ ks : List CT, NfL (normL ks)
  | [] => trivial
  | k :: ks => ⟨norm_nf_rec k, normL_nf_rec ks⟩
end

theorem norm_nf_pair : (type_of% @norm_nf_rec) ∧ (type_of% @normL_nf_rec) :=
  ⟨@norm_nf_rec, @normL_nf_rec⟩

theorem norm_nf : type_of% @norm_nf_rec := norm_nf_pair.1

theorem norm_of_nf_node (S : Finset ℕ) (y : List ℕ) (ks : List CT)
    (h1 : ks = [] → y.length ≤ 1) (h2 : ks ≠ [] → Shaped S ks) : normNode S y ks = node S y ks := by
  rw [normNode_eq]
  by_cases hk : ks = []
  · subst hk
    simp only [List.filter_nil, normF_nil]
    rw [List.take_of_length_le (h1 rfl)]
  · obtain ⟨-, hp, hs, hsort⟩ := h2 hk
    have hf : ks.filter (keep S) = ks := by
      rw [List.filter_eq_self]
      intro k hk'; exact keep_eq_true_iff.2 (hp k hk')
    rw [hf]
    match ks, hk, hs, hsort with
    | [k], _, hs, _ => rw [normF_single, if_neg (hs k rfl)]
    | a :: b :: t, _, _, hsort => rw [normF_ge2, hsort (by simp)]

mutual
theorem nf_norm_rec : ∀ q : CT, Nf q → norm q = q
  | node S y ks, h => by
    rw [norm_node, normL_of_nfL_rec ks h.1]
    exact norm_of_nf_node S y ks h.2.1 h.2.2
theorem normL_of_nfL_rec : ∀ ks : List CT, NfL ks → normL ks = ks
  | [], _ => rfl
  | k :: ks, h => by rw [normL, nf_norm_rec k h.1, normL_of_nfL_rec ks h.2]
end

theorem nf_norm_pair : (type_of% @nf_norm_rec) ∧ (type_of% @normL_of_nfL_rec) :=
  ⟨@nf_norm_rec, @normL_of_nfL_rec⟩

theorem nf_norm : type_of% @nf_norm_rec := nf_norm_pair.1

/-- **`norm` is idempotent.** -/
theorem norm_idem (p : CT) : norm (norm p) = norm p := nf_norm _ (norm_nf p)

/-! ## `norm` keeps the vertices and the root label -/

theorem normF_S (S : Finset ℕ) (y : List ℕ) (F : List CT) : (normF S y F).S = S := by
  match F with
  | [] => rfl
  | [k] => rw [normF_single]; split_ifs <;> rfl
  | a :: b :: t => rfl

theorem S_norm (q : CT) : (norm q).S = q.S := by
  cases q with
  | node S y ks => rw [norm_node']; exact normF_S _ _ _

/-- Pruned kids lie inside the parent's label. -/
theorem verts_le_of_not_keep {S : Finset ℕ} {k : CT} (h : keep S k = false) : verts k ⊆ S := by
  obtain ⟨h1, h2⟩ := keep_eq_false_iff.1 h
  cases k with
  | node Sk yk kk =>
    simp only [CT.kids, CT.S] at h1 h2; subst h1
    simpa [verts, vertsL] using h2

theorem mem_verts_normF {S : Finset ℕ} {y : List ℕ} {K : List CT} {v : ℕ}
    (hv : v ∈ verts (normF S y (K.filter (keep S)))) : v ∈ S ∨ ∃ k ∈ K, v ∈ verts k := by
  have hf : ∀ k ∈ K.filter (keep S), k ∈ K := fun k hk => (List.mem_filter.1 hk).1
  generalize K.filter (keep S) = F at hv hf
  match F, hv, hf with
  | [], hv, _ => left; simpa [normF_nil, verts, vertsL] using hv
  | [k], hv, hf =>
    rw [normF_single] at hv
    split_ifs at hv with hS
    · rcases mem_verts.1 hv with h | ⟨k', hk', h⟩
      · left; exact h
      · right; refine ⟨k, hf k (by simp), ?_⟩
        exact verts_le_of_kid (q := k) hk' h
    · rcases mem_verts.1 hv with h | ⟨k', hk', h⟩
      · left; exact h
      · right; simp at hk'; subst hk'; exact ⟨k', hf k' (by simp), h⟩
  | a :: b :: t, hv, hf =>
    rw [normF_ge2] at hv
    rcases mem_verts.1 hv with h | ⟨k', hk', h⟩
    · left; exact h
    · right; rw [mem_sortKids] at hk'; exact ⟨k', hf k' hk', h⟩

theorem mem_verts_of_mem_verts_normF {S : Finset ℕ} {y : List ℕ} {K : List CT} {v : ℕ}
    (hv : ∃ k ∈ K, v ∈ verts k) : v ∈ verts (normF S y (K.filter (keep S))) ∨ v ∈ S := by
  obtain ⟨k, hk, hvk⟩ := hv
  by_cases hkeep : keep S k = true
  · left
    have hmem : k ∈ K.filter (keep S) := List.mem_filter.2 ⟨hk, hkeep⟩
    have hf : ∀ k' ∈ K.filter (keep S), True := fun _ _ => trivial
    generalize K.filter (keep S) = F at hmem
    match F, hmem with
    | [], hmem => simp at hmem
    | [k'], hmem =>
      have : k = k' := by simpa using hmem
      subst this
      rw [normF_single]
      split_ifs with hS
      · -- merged: `v ∈ verts k`
        cases k with
        | node Sk yk kk =>
          simp only [CT.S] at hS; subst hS
          rw [mem_verts]; rw [mem_verts] at hvk; exact hvk
      · rw [mem_verts]; right; exact ⟨k, by simp, hvk⟩
    | a :: b :: t, hmem =>
      rw [normF_ge2, mem_verts]; right
      exact ⟨k, mem_sortKids.2 hmem, hvk⟩
  · right
    rw [Bool.not_eq_true] at hkeep
    exact verts_le_of_not_keep hkeep hvk

mutual
theorem verts_norm_rec : ∀ q : CT, verts (norm q) = verts q
  | node S y ks => by
    have ih := vertsL_normL_rec ks
    have hK : ∀ v, (∃ k ∈ ks.map norm, v ∈ verts k) ↔ (∃ k ∈ ks, v ∈ verts k) := by
      intro v; rw [← mem_vertsL, ← mem_vertsL, ← normL_eq_map, ih]
    ext v
    rw [norm_node']
    constructor
    · intro hv
      rcases mem_verts_normF hv with h | h
      · exact mem_verts.2 (Or.inl h)
      · exact mem_verts.2 (Or.inr ((hK v).1 h))
    · intro hv
      have hSv : S ⊆ verts (normF S y ((ks.map norm).filter (keep S))) := by
        have := S_le_verts (normF S y ((ks.map norm).filter (keep S)))
        rwa [normF_S] at this
      rcases mem_verts.1 hv with h | h
      · exact hSv h
      · rcases mem_verts_of_mem_verts_normF ((hK v).2 h) with h' | h'
        · exact h'
        · exact hSv h'
theorem vertsL_normL_rec : ∀ ks : List CT, vertsL (normL ks) = vertsL ks
  | [] => rfl
  | k :: ks => by rw [normL, vertsL, vertsL, verts_norm_rec k, vertsL_normL_rec ks]
end

theorem verts_norm_pair : (type_of% @verts_norm_rec) ∧ (type_of% @vertsL_normL_rec) :=
  ⟨@verts_norm_rec, @vertsL_normL_rec⟩

theorem verts_norm : type_of% @verts_norm_rec := verts_norm_pair.1

end CT

end Lax689794Proofs.Chars

end SourceModule12

-- Lax689794Proofs.Chars.JoinShape
section SourceModule13

/-!
# Characteristics through the analysis: `norm (profF f B t) = (analyze B t).charF f` (C3)

The normal form of a profile depends on the *shape and labels* of the tree only; the sizes enter through the exact
sequences of the chains.  We make this precise: for an arbitrary "size function" `f : Finset ℕ → ℕ` on bags,

* `RT.profF f B t` is the profile of `t` with sizes `f X` instead of `|X|`;
* `AR.charF f` reads a characteristic off an analysis with sizes `f (bag)`;
* `norm_profF : norm (profF f B t) = (analyze B t).charF f`.

Since `analyze B t` does not depend on `f`, the characteristics of `t` and of its restrictions (whose sizes are
`|X ∩ U|`) are all read off the *same* analysis.  This is what makes the exact join layer a run-wise statement.
-/

namespace Lax689794Proofs.Trees.RT

open Lax689794Proofs.Chars

mutual
/-- The profile with sizes `f X` (instead of `|X|`). -/
def profF (f : Finset ℕ → ℕ) (B : Finset ℕ) : RT → CT
  | .node X ks => .node (X ∩ B) [f X] (profFL f B ks)
def profFL (f : Finset ℕ → ℕ) (B : Finset ℕ) : List RT → List CT
  | [] => []
  | k :: ks => profF f B k :: profFL f B ks
end

theorem profFL_eq (f : Finset ℕ → ℕ) (B : Finset ℕ) : ∀ ks : List RT, profFL f B ks = ks.map (profF f B)
  | [] => rfl
  | k :: ks => by simp [profFL, profFL_eq f B ks]

theorem profF_node (f : Finset ℕ → ℕ) (B X : Finset ℕ) (ks : List RT) :
    profF f B (.node X ks) = .node (X ∩ B) [f X] (ks.map (profF f B)) := by
  simp [profF, profFL_eq]

theorem prof_node (B X : Finset ℕ) (ks : List RT) :
    prof B (.node X ks) = .node (X ∩ B) [X.card] (ks.map (prof B)) := by
  have h : ∀ ks : List RT, profL B ks = ks.map (prof B) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp [profL, ih]
  simp [prof, h]

theorem prof_eq_profF (B : Finset ℕ) : ∀ t : RT, prof B t = profF Finset.card B t := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [prof_node, profF_node]
    congr 1
    exact List.map_congr_left ih

end Lax689794Proofs.Trees.RT

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## induction on `AR` -/

mutual
theorem AR.ind_rec {P : AR → Prop} (h : ∀ S c ks, (∀ k ∈ ks, P k) → P (.run S c ks)) : ∀ r, P r
  | .run S c ks => h S c ks (AR.indL_rec h ks)
theorem AR.indL_rec {P : AR → Prop} (h : ∀ S c ks, (∀ k ∈ ks, P k) → P (.run S c ks)) :
    ∀ ks : List AR, ∀ k ∈ ks, P k
  | [] => by simp
  | k' :: ks => by
    intro k hk
    rcases List.mem_cons.1 hk with e | hk
    · exact e ▸ AR.ind_rec h k'
    · exact AR.indL_rec h ks k hk
end

theorem AR.ind_pair : (type_of% @AR.ind_rec) ∧ (type_of% @AR.indL_rec) :=
  ⟨@AR.ind_rec, @AR.indL_rec⟩

theorem AR.ind : type_of% @AR.ind_rec := AR.ind_pair.1

/-! ## `charF` -/

mutual
/-- The characteristic read off an analysis, with sizes `f (bag)` along the chains. -/
def AR.charF (f : Finset ℕ → ℕ) : AR → CT
  | .run S c ks => CT.node S (typical (c.map (fun n => f n.bag))) (AR.charFL f ks)
def AR.charFL (f : Finset ℕ → ℕ) : List AR → List CT
  | [] => []
  | k :: ks => AR.charF f k :: AR.charFL f ks
end

theorem AR.charFL_eq (f : Finset ℕ → ℕ) : ∀ ks : List AR, AR.charFL f ks = ks.map (AR.charF f)
  | [] => rfl
  | k :: ks => by simp [AR.charFL, AR.charFL_eq f ks]

theorem AR.charF_run (f : Finset ℕ → ℕ) (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.charF f (.run S c ks) = CT.node S (typical (c.map (fun n => f n.bag))) (ks.map (AR.charF f)) := by
  simp [AR.charF, AR.charFL_eq]

theorem AR.charL_eq : ∀ ks : List AR, AR.charL ks = ks.map AR.char
  | [] => rfl
  | k :: ks => by simp [AR.charL, AR.charL_eq ks]

theorem AR.char_run (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.char (.run S c ks) = CT.node S (typical (c.map (fun n => n.bag.card))) (ks.map AR.char) := by
  simp [AR.char, AR.charL_eq]

theorem AR.char_eq_charF : ∀ r : AR, AR.char r = AR.charF Finset.card r := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    rw [AR.char_run, AR.charF_run]
    congr 1
    exact List.map_congr_left ih

@[simp] theorem AR.S_charF (f : Finset ℕ → ℕ) (r : AR) : (AR.charF f r).S = r.S := by
  cases r; rfl

theorem AR.isLeaf_charF (f : Finset ℕ → ℕ) (r : AR) : (AR.charF f r).isLeaf = r.isLeaf := by
  cases r with
  | run S c ks => cases ks <;> simp [AR.charF_run, CT.isLeaf, AR.isLeaf, CT.kids, AR.kids]

theorem AR.keep_charF (f : Finset ℕ → ℕ) (S : Finset ℕ) (r : AR) :
    CT.keep S (AR.charF f r) = !(r.isLeaf && decide (r.S ⊆ S)) := by
  simp [CT.keep, AR.isLeaf_charF]

theorem AR.verts_charF_eq (f g : Finset ℕ → ℕ) : ∀ r : AR, CT.verts (AR.charF f r) = CT.verts (AR.charF g r) := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    rw [AR.charF_run, AR.charF_run]
    ext v
    rw [CT.mem_verts, CT.mem_verts]
    simp only [List.mem_map]
    constructor
    · rintro (h | ⟨_, ⟨k, hk, rfl⟩, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨k, hk, rfl⟩, (ih k hk) ▸ hv⟩
    · rintro (h | ⟨_, ⟨k, hk, rfl⟩, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨k, hk, rfl⟩, (ih k hk).symm ▸ hv⟩

theorem AR.key_char (f : Finset ℕ → ℕ) (S : Finset ℕ) (r : AR) :
    CT.key S r.char = CT.key S (AR.charF f r) := by
  unfold CT.key
  rw [AR.char_eq_charF, AR.verts_charF_eq Finset.card f]

/-! ## the sorting commutes with `charF` -/

theorem sortAR_charF (f : Finset ℕ → ℕ) (S : Finset ℕ) (l : List AR) :
    (sortAR S l).map (AR.charF f) = CT.sortKids S (l.map (AR.charF f)) := by
  unfold sortAR CT.sortKids
  apply List.map_mergeSort
  intro a _ b _
  simp only [AR.key_char f]

/-! ## the case analysis of `analyzeNode` -/

/-- The three cases of `analyzeNode`, as a function of the surviving kids. -/
def mkNode (S X : Finset ℕ) (junk : List RT) : List AR → AR
  | [] => .run S [⟨X, junk⟩] []
  | [k] => if k.S = S then .run S (⟨X, junk⟩ :: k.chain) k.kids else .run S [⟨X, junk⟩] [k]
  | a :: b :: t => .run S [⟨X, junk⟩] (sortAR S (a :: b :: t))

theorem typical_single (z : ℕ) : typical [z] = [z] := by simp [typical, push_nil]

theorem normF_charF (f : Finset ℕ → ℕ) (S X : Finset ℕ) (junk : List RT) :
    ∀ core : List AR, normF S [f X] (core.map (AR.charF f)) = (mkNode S X junk core).charF f := by
  intro core
  match core with
  | [] =>
    simp [normF_nil, mkNode, AR.charF_run, typical_single]
  | [k] =>
    rw [List.map_singleton, normF_single]
    obtain ⟨S', c, ks⟩ := k
    have e1 : (AR.charF f (.run S' c ks)).S = S' := by simp [AR.S_charF, AR.S]
    rw [e1]
    by_cases h : S' = S
    · subst h
      simp only [mkNode, AR.S, if_true, AR.chain, AR.kids, AR.charF_run, List.map_cons, CT.y, CT.kids]
      rw [← typical_append_typical_right [f X] (c.map (fun n => f n.bag))]
      rfl
    · simp [mkNode, AR.S, h, AR.charF_run, typical_single]
  | a :: b :: t =>
    rw [List.map_cons, List.map_cons, normF_ge2]
    simp only [mkNode, AR.charF_run, List.map_cons, List.map_nil, typical_single]
    rw [← List.map_cons, ← List.map_cons, sortAR_charF]

theorem analyzeL_eq (B : Finset ℕ) : ∀ ks : List RT, analyzeL B ks = ks.map (fun k => (k, analyze B k))
  | [] => rfl
  | k :: ks => by simp [analyzeL, analyzeL_eq B ks]

theorem analyze_node (B X : Finset ℕ) (ks : List RT) :
    analyze B (.node X ks) = analyzeNode B X (ks.map (fun k => (k, analyze B k))) := by
  simp [analyze, analyzeL_eq]

theorem analyzeNode_eq (B X : Finset ℕ) (kids : List (RT × AR)) :
    analyzeNode B X kids =
      mkNode (X ∩ B) X ((kids.filter (fun p => p.2.isLeaf && decide (p.2.S ⊆ X ∩ B))).map Prod.fst)
        ((kids.filter (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)))).map Prod.snd) := by
  unfold analyzeNode
  dsimp only
  generalize ((kids.filter (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)))).map Prod.snd) = core
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩ <;> rfl

theorem filter_keep_map (f : Finset ℕ → ℕ) (S : Finset ℕ) :
    ∀ L : List (RT × AR), ((L.map (fun p => AR.charF f p.2)).filter (CT.keep S)) =
      ((L.filter (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ S)))).map Prod.snd).map (AR.charF f)
  | [] => rfl
  | p :: L => by
    simp only [List.map_cons, List.filter_cons, AR.keep_charF]
    split <;> simp [filter_keep_map f S L, *]

/-- **The characteristic of a profile is read off the analysis.** -/
theorem norm_profF (f : Finset ℕ → ℕ) (B : Finset ℕ) : ∀ t : RT, norm (RT.profF f B t) = (analyze B t).charF f := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [RT.profF_node, norm_node', analyze_node, analyzeNode_eq]
    have e1 : (ks.map (RT.profF f B)).map norm = ks.map (fun k => (analyze B k).charF f) := by
      rw [List.map_map]; exact List.map_congr_left (fun k hk => ih k hk)
    rw [e1]
    have e2 : ks.map (fun k => (analyze B k).charF f) =
        (ks.map (fun k => (k, analyze B k))).map (fun p => AR.charF f p.2) := by
      rw [List.map_map]; rfl
    rw [e2, filter_keep_map, normF_charF]

/-- `analyze` computes the characteristic (`RT.char`). -/
theorem char_eq_charF (B : Finset ℕ) (t : RT) : t.char B = (analyze B t).charF Finset.card := by
  unfold RT.char
  rw [RT.prof_eq_profF, norm_profF]

end Lax689794Proofs.Chars

end SourceModule13

-- Lax689794Proofs.Chars.Dom
section SourceModule20

/-!
# `DomC` is a preorder, and `domCB` decides it (work package C1)

`DomC a b` ("`a` is at least as good as `b`") = same shape, same labels, run-wise `Seq.Dom`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

mutual
theorem DomC.refl : ∀ c : CT, DomC c c
  | node S y ks => ⟨rfl, Dom.refl y, DomCL.refl ks⟩
theorem DomCL.refl : ∀ l : List CT, DomCL l l
  | [] => trivial
  | k :: ks => ⟨DomC.refl k, DomCL.refl ks⟩
end

end CT

end Lax689794Proofs.Chars

end SourceModule20

-- Lax689794Proofs.Chars.Join
section SourceModule21

/-!
# The exact join layer (C3): `char_join_dom` (Lemma 3.14) and `joinC_mono` (Lemma 3.13 per run)

* `AR.All P` — a predicate on the chains of every run of an analysis (a generic invariant carrier);
* `analyze_all` — chains are non-empty, every chain node of a run with label `S` has `bag ∩ B = S` and is a bag of
  the analysed tree;
* `joinC_charF` — for one analysis `r` and three size functions with `f₃ + |S| = f₁ + f₂` on the chains, the join of
  `charF f₁` and `charF f₂` contains an element dominating `charF f₃`;
* `char_join_dom`, `joinC_mono`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## invariants on analyses -/

mutual
/-- `P` holds of (label, chain) of every run. -/
def AR.All (P : Finset ℕ → List CNode → Prop) : AR → Prop
  | .run S c ks => P S c ∧ AR.AllL P ks
def AR.AllL (P : Finset ℕ → List CNode → Prop) : List AR → Prop
  | [] => True
  | k :: ks => AR.All P k ∧ AR.AllL P ks
end

theorem AR.allL_iff (P : Finset ℕ → List CNode → Prop) : ∀ ks : List AR, AR.AllL P ks ↔ ∀ k ∈ ks, AR.All P k
  | [] => by simp [AR.AllL]
  | k :: ks => by simp [AR.AllL, AR.allL_iff P ks]

theorem AR.all_run (P : Finset ℕ → List CNode → Prop) (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.All P (.run S c ks) ↔ P S c ∧ ∀ k ∈ ks, AR.All P k := by
  simp [AR.All, AR.allL_iff]

theorem AR.All.mono {P Q : Finset ℕ → List CNode → Prop} (h : ∀ S c, P S c → Q S c) :
    ∀ r : AR, AR.All P r → AR.All Q r := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    rw [AR.all_run, AR.all_run]
    rintro ⟨h1, h2⟩
    exact ⟨h S c h1, fun k hk => ih k hk (h2 k hk)⟩

theorem AR.All.kid {P : Finset ℕ → List CNode → Prop} {r : AR} (h : AR.All P r) {k : AR} (hk : k ∈ r.kids) :
    AR.All P k := by
  cases r with
  | run S c ks => exact ((AR.all_run P S c ks).1 h).2 k hk

theorem AR.All.here {P : Finset ℕ → List CNode → Prop} {r : AR} (h : AR.All P r) : P r.S r.chain := by
  cases r with
  | run S c ks => exact ((AR.all_run P S c ks).1 h).1

theorem mkNode_all (P : Finset ℕ → List CNode → Prop) (S X : Finset ℕ) (junk : List RT) (core : List AR)
    (hcore : ∀ r ∈ core, AR.All P r) (hroot : P S [⟨X, junk⟩])
    (hmerge : ∀ k ∈ core, k.S = S → P k.S k.chain → P S (⟨X, junk⟩ :: k.chain)) : AR.All P (mkNode S X junk core) := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · simp only [mkNode, AR.all_run]
    exact ⟨hroot, by simp⟩
  · simp only [mkNode]
    have hk := hcore k (by simp)
    obtain ⟨S', c, ks⟩ := k
    by_cases h : S' = S
    · subst h
      have := hmerge (.run S' c ks) (by simp) rfl hk.here
      simp only [AR.S, AR.chain, AR.kids, if_true, AR.all_run] at this ⊢
      exact ⟨this, fun k' hk' => hk.kid hk'⟩
    · have : (AR.run S' c ks).S ≠ S := h
      simp only [this, if_false, AR.all_run]
      exact ⟨hroot, by simpa using hk⟩
  · simp only [mkNode, AR.all_run]
    refine ⟨hroot, fun r hr => ?_⟩
    have hr' : r ∈ k :: k2 :: t := by
      unfold sortAR at hr
      exact (List.mergeSort_perm _ _).mem_iff.1 hr
    exact hcore r hr'

theorem analyze_all (B : Finset ℕ) : ∀ t : RT,
    AR.All (fun S c => c ≠ [] ∧ ∀ n ∈ c, n.bag ∩ B = S ∧ n.bag ∈ t.bags) (analyze B t) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [analyze_node, analyzeNode_eq]
    have hcore : ∀ r ∈ ((ks.map (fun k => (k, analyze B k))).filter
        (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)))).map Prod.snd,
        AR.All (fun S c => c ≠ [] ∧ ∀ n ∈ c, n.bag ∩ B = S ∧ n.bag ∈ (RT.node X ks).bags) r := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hp1, -⟩ := List.mem_filter.1 hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp1
      refine AR.All.mono ?_ _ (ih k hk)
      intro S c ⟨hne, hn⟩
      refine ⟨hne, fun n hn' => ⟨(hn n hn').1, ?_⟩⟩
      exact (RT.bags_node X ks).2 (Or.inr ⟨k, hk, (hn n hn').2⟩)
    apply mkNode_all _ _ _ _ _ hcore
    · refine ⟨by simp, fun n hn => ?_⟩
      simp only [List.mem_singleton] at hn
      subst hn
      exact ⟨rfl, (RT.bags_node X ks).2 (Or.inl rfl)⟩
    · intro k hk hkS ⟨hne, hn⟩
      refine ⟨by simp, fun n hn' => ?_⟩
      rcases List.mem_cons.1 hn' with rfl | hn'
      · exact ⟨rfl, (RT.bags_node X ks).2 (Or.inl rfl)⟩
      · obtain ⟨h1, h2⟩ := (hcore k hk).here
        obtain ⟨h1', h2'⟩ := h2 n hn'
        exact ⟨by rw [h1', hkS], h2'⟩

/-! ## the join of one analysis -/

/-! ## `char_join_dom` -/

/-! ## `joinC_mono` -/

end Lax689794Proofs.Chars

end SourceModule21

-- Lax689794Proofs.Chars.AnalyzeRT
section SourceModule22

/-!
# The analysis and its inverse (C3 infrastructure for `mergeReal_spec`)

* `Jk B S J` — `J` is *junk* below a node of label `S`: its analysis is a leaf run with label `⊆ S`;
* `Canon B M` — the invariants of an analysis `analyze B t` (non-empty chains, labels, junk, unpruned kids, sorted
  kids, a leaf run has a one-node chain);
* `analyze_canon : Canon B (analyze B t)` and `analyze_toRT : Canon B M → analyze B (M.toRT) = M`: reassembling a
  canonical analysis and analysing again gives it back.  Consequently `(analyze B t).toRT.char B = t.char B`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## `toRT` basics -/

theorem AR.toRTL_eq (ks : List AR) : AR.toRTL ks = ks.map AR.toRT := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [AR.toRTL, ih]

theorem AR.toRT_run (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.toRT (.run S c ks) = AR.chainToRT c (ks.map AR.toRT) := by
  simp [AR.toRT, AR.toRTL_eq]

/-! ## sorting -/

theorem sortAR_pairwise (S : Finset ℕ) (l : List AR) :
    (sortAR S l).Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char) := by
  have := List.pairwise_mergeSort (le := fun a b : AR => decide (CT.key S a.char ≤ CT.key S b.char))
    (by intro a b c h1 h2; simp at *; exact le_trans h1 h2)
    (by intro a b; simp; exact le_total _ _) l
  simpa [sortAR] using this

theorem sortAR_of_pairwise {S : Finset ℕ} {l : List AR}
    (h : l.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char)) : sortAR S l = l := by
  unfold sortAR
  exact List.mergeSort_of_pairwise (by simpa using h)

theorem mem_sortAR {S : Finset ℕ} {l : List AR} {r : AR} : r ∈ sortAR S l ↔ r ∈ l :=
  (List.mergeSort_perm _ _).mem_iff

/-! ## canonical analyses -/

/-- `J` is junk below a node with label `S`. -/
def Jk (B S : Finset ℕ) (J : RT) : Prop := (analyze B J).isLeaf = true ∧ (analyze B J).S ⊆ S

/-- A kid `k` of a run with label `S` is *pruned* (junk) iff this Boolean holds. -/
def prunedB (S : Finset ℕ) (k : AR) : Bool := k.isLeaf && decide (k.S ⊆ S)

mutual
/-- The invariants of an analysis. -/
def Canon (B : Finset ℕ) : AR → Prop
  | .run S c ks =>
    c ≠ [] ∧ (∀ n ∈ c, n.bag ∩ B = S ∧ ∀ J ∈ n.junk, Jk B S J) ∧
    (∀ k ∈ ks, prunedB S k = false) ∧ (∀ k, ks = [k] → k.S ≠ S) ∧
    ks.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char) ∧ (ks = [] → c.length = 1) ∧ CanonL B ks
def CanonL (B : Finset ℕ) : List AR → Prop
  | [] => True
  | k :: ks => Canon B k ∧ CanonL B ks
end

theorem canonL_iff (B : Finset ℕ) : ∀ ks : List AR, CanonL B ks ↔ ∀ k ∈ ks, Canon B k
  | [] => by simp [CanonL]
  | k :: ks => by simp [CanonL, canonL_iff B ks]

theorem canon_run (B S : Finset ℕ) (c : List CNode) (ks : List AR) :
    Canon B (.run S c ks) ↔
      c ≠ [] ∧ (∀ n ∈ c, n.bag ∩ B = S ∧ ∀ J ∈ n.junk, Jk B S J) ∧
      (∀ k ∈ ks, prunedB S k = false) ∧ (∀ k, ks = [k] → k.S ≠ S) ∧
      ks.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char) ∧ (ks = [] → c.length = 1) ∧
      ∀ k ∈ ks, Canon B k := by
  simp only [Canon, canonL_iff]

theorem prunedB_false_of_not {S : Finset ℕ} {k : AR} (h : (!(k.isLeaf && decide (k.S ⊆ S))) = true) :
    prunedB S k = false := by
  unfold prunedB
  cases hb : (k.isLeaf && decide (k.S ⊆ S)) <;> simp_all

theorem not_of_prunedB_false {S : Finset ℕ} {k : AR} (h : prunedB S k = false) :
    (!(k.isLeaf && decide (k.S ⊆ S))) = true := by
  unfold prunedB at h; simp [h]

theorem mkNode_canon (B S X : Finset ℕ) (junk : List RT) (core : List AR) (hS : X ∩ B = S)
    (hjunk : ∀ J ∈ junk, Jk B S J) (hcore : ∀ r ∈ core, Canon B r) (hunp : ∀ r ∈ core, prunedB S r = false) :
    Canon B (mkNode S X junk core) := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · simp only [mkNode, canon_run]
    refine ⟨by simp, ?_, by simp, by simp, by simp, by simp, by simp⟩
    intro n hn
    simp only [List.mem_singleton] at hn
    subst hn
    exact ⟨hS, hjunk⟩
  · simp only [mkNode]
    have hk := hcore k (by simp)
    have hu := hunp k (by simp)
    obtain ⟨S', c, ks⟩ := k
    rw [canon_run] at hk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hk
    by_cases h : S' = S
    · subst h
      simp only [AR.S, AR.chain, AR.kids, if_true, canon_run]
      refine ⟨by simp, ?_, h3, h4, h5, ?_, h7⟩
      · intro n hn
        rcases List.mem_cons.1 hn with rfl | hn
        · exact ⟨hS, hjunk⟩
        · exact h2 n hn
      · intro hks
        exfalso
        subst hks
        simp [prunedB, AR.isLeaf, AR.kids, AR.S] at hu
    · have : (AR.run S' c ks).S ≠ S := h
      simp only [this, if_false, canon_run]
      refine ⟨by simp, ?_, ?_, ?_, by simp, by simp, ?_⟩
      · intro n hn
        simp only [List.mem_singleton] at hn
        subst hn
        exact ⟨hS, hjunk⟩
      · intro k' hk'
        simp only [List.mem_singleton] at hk'
        subst hk'; exact hu
      · intro k' hk'
        simp only [List.cons.injEq, and_true] at hk'
        subst hk'; exact h
      · intro k' hk'
        simp only [List.mem_singleton] at hk'
        subst hk'; rw [canon_run]; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · simp only [mkNode, canon_run]
    have hmem : ∀ r, r ∈ sortAR S (k :: k2 :: t) ↔ r ∈ k :: k2 :: t := fun r => mem_sortAR
    refine ⟨by simp, ?_, ?_, ?_, sortAR_pairwise S _, by simp [sortAR, ← List.length_eq_zero_iff, List.length_mergeSort], ?_⟩
    · intro n hn
      simp only [List.mem_singleton] at hn
      subst hn
      exact ⟨hS, hjunk⟩
    · intro r hr; exact hunp r ((hmem r).1 hr)
    · intro k' hk'
      have hl := (List.mergeSort_perm (k :: k2 :: t)
        (fun a b => decide (CT.key S a.char ≤ CT.key S b.char))).length_eq
      have : (sortAR S (k :: k2 :: t)).length = 1 := by rw [hk']; rfl
      unfold sortAR at this
      simp at this hl
    · intro r hr; exact hcore r ((hmem r).1 hr)

theorem analyze_canon (B : Finset ℕ) : ∀ t : RT, Canon B (analyze B t) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [analyze_node, analyzeNode_eq]
    apply mkNode_canon _ _ _ _ _ rfl
    · intro J hJ
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hJ
      obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp1
      simpa [Jk, Bool.and_eq_true] using hp2
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hp1, -⟩ := List.mem_filter.1 hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp1
      exact ih k hk
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
      exact prunedB_false_of_not hp2

/-! ## the inverse -/

theorem analyze_chainToRT (B S : Finset ℕ) (kids : List AR)
    (hinv : ∀ k ∈ kids, analyze B (AR.toRT k) = k) (hunp : ∀ k ∈ kids, prunedB S k = false)
    (hsingle : ∀ k, kids = [k] → k.S ≠ S)
    (hsort : kids.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char)) :
    ∀ c : List CNode, c ≠ [] → (∀ n ∈ c, n.bag ∩ B = S ∧ ∀ J ∈ n.junk, Jk B S J) →
      (2 ≤ c.length → kids ≠ []) →
      analyze B (AR.chainToRT c (kids.map AR.toRT)) = .run S c kids := by
  intro c
  induction c with
  | nil => intro h; exact absurd rfl h
  | cons n r ih =>
    intro _ hc hlen
    obtain ⟨hn1, hn2⟩ := hc n (by simp)
    -- the junk part of the kid list
    have hjunkP : ∀ p ∈ n.junk.map (fun J => (J, analyze B J)), prunedB S p.2 = true := by
      intro p hp
      obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hp
      obtain ⟨h1, h2⟩ := hn2 J hJ
      simp [prunedB, h1, h2]
    have hkidsP : ∀ p ∈ kids.map (fun k => (AR.toRT k, analyze B (AR.toRT k))), prunedB S p.2 = false := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      simp only [hinv k hk]
      exact hunp k hk
    -- analysis of `node n.bag L` when `L` is `junk ++ tail`
    have key : ∀ tailT : List RT, ∀ tailP : List (RT × AR),
        tailP = tailT.map (fun t => (t, analyze B t)) →
        (∀ p ∈ tailP, prunedB S p.2 = false) →
        analyze B (RT.node n.bag (n.junk ++ tailT)) =
          mkNode S n.bag n.junk (tailP.map Prod.snd) := by
      intro tailT tailP hP hpr
      rw [analyze_node, analyzeNode_eq, List.map_append, ← hP, hn1]
      have e1 : ((n.junk.map (fun J => (J, analyze B J))) ++ tailP).filter
          (fun p => p.2.isLeaf && decide (p.2.S ⊆ S)) = n.junk.map (fun J => (J, analyze B J)) := by
        rw [List.filter_append]
        rw [List.filter_eq_self.2 (by intro p hp; simpa [prunedB] using hjunkP p hp)]
        rw [List.filter_eq_nil_iff.2 (by intro p hp; simpa [prunedB] using hpr p hp)]
        simp
      have e2 : ((n.junk.map (fun J => (J, analyze B J))) ++ tailP).filter
          (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ S))) = tailP := by
        rw [List.filter_append]
        rw [List.filter_eq_nil_iff.2 (by intro p hp; simpa [prunedB] using hjunkP p hp)]
        rw [List.filter_eq_self.2 (by intro p hp; exact not_of_prunedB_false (hpr p hp))]
        simp
      rw [e1, e2]
      have e3 : List.map (Prod.fst ∘ fun J => (J, analyze B J)) n.junk = n.junk := by
        simp [Function.comp_def]
      rw [List.map_map, e3]
    cases r with
    | nil =>
      simp only [AR.chainToRT]
      rw [key (kids.map AR.toRT) (kids.map (fun k => (AR.toRT k, analyze B (AR.toRT k))))
        (by rw [List.map_map]; rfl) hkidsP]
      have : (kids.map (fun k => (AR.toRT k, analyze B (AR.toRT k)))).map Prod.snd = kids := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id kids]
        exact List.map_congr_left (fun k hk => hinv k hk)
      rw [this]
      rcases kids with _ | ⟨k, _ | ⟨k2, t⟩⟩
      · simp [mkNode]
      · simp only [mkNode]
        have := hsingle k rfl
        simp only [this, if_false]
      · simp only [mkNode]
        rw [sortAR_of_pairwise hsort]
    | cons m r' =>
      simp only [AR.chainToRT]
      have hk : kids ≠ [] := hlen (by simp)
      have hsub := ih (by simp) (fun n' hn' => hc n' (List.mem_cons_of_mem _ hn'))
        (fun h => hk)
      have hne : ∀ p ∈ [(AR.chainToRT (m :: r') (kids.map AR.toRT),
          analyze B (AR.chainToRT (m :: r') (kids.map AR.toRT)))], prunedB S p.2 = false := by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [hsub, prunedB, AR.isLeaf, AR.kids]
        cases kids with
        | nil => exact absurd rfl hk
        | cons k ks => simp
      have := key [AR.chainToRT (m :: r') (kids.map AR.toRT)]
        [(AR.chainToRT (m :: r') (kids.map AR.toRT), analyze B (AR.chainToRT (m :: r') (kids.map AR.toRT)))]
        rfl hne
      rw [this]
      simp only [List.map_cons, List.map_nil, hsub, mkNode, AR.S, AR.chain, AR.kids, if_true]

theorem analyze_toRT (B : Finset ℕ) : ∀ M : AR, Canon B M → analyze B (AR.toRT M) = M := by
  intro M
  induction M using AR.ind with
  | _ S c ks ih =>
    intro h
    rw [canon_run] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    rw [AR.toRT_run]
    apply analyze_chainToRT B S ks (fun k hk => ih k hk (h7 k hk)) h3 h4 h5 c h1 h2
    intro hl hks
    have := h6 hks
    omega

/-! ## the reassembled analysis is the same tree up to the order of the kids -/

theorem analyze_node_shape (B X : Finset ℕ) (ks : List RT) :
    analyze B (.node X ks) =
      mkNode (X ∩ B) X (ks.filter (fun k => prunedB (X ∩ B) (analyze B k)))
        ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B)) := by
  rw [analyze_node, analyzeNode_eq]
  congr 1
  · rw [List.filter_map, List.map_map]
    have : (fun p : RT × AR => p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)) ∘ (fun k => (k, analyze B k)) =
        fun k => prunedB (X ∩ B) (analyze B k) := by funext k; rfl
    rw [this]
    conv_rhs => rw [← List.map_id (ks.filter _)]
    exact List.map_congr_left (fun _ _ => rfl)
  · rw [List.filter_map, List.map_map]
    have : (fun p : RT × AR => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B))) ∘ (fun k => (k, analyze B k)) =
        fun k => !prunedB (X ∩ B) (analyze B k) := by funext k; rfl
    rw [this]
    exact List.map_congr_left (fun _ _ => rfl)

theorem toRT_mkNode (S X : Finset ℕ) (junk : List RT) (core : List AR) (hne : ∀ k ∈ core, k.chain ≠ []) :
    ∃ core' : List AR, core'.Perm core ∧ AR.toRT (mkNode S X junk core) = RT.node X (junk ++ core'.map AR.toRT) := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · exact ⟨[], List.Perm.refl _, by simp [mkNode, AR.toRT_run, AR.chainToRT]⟩
  · refine ⟨[k], List.Perm.refl _, ?_⟩
    have hk := hne k (by simp)
    obtain ⟨S', c, ks⟩ := k
    by_cases h : S' = S
    · subst h
      obtain ⟨c0, r, rfl⟩ := List.exists_cons_of_ne_nil hk
      simp [mkNode, AR.toRT_run, AR.chainToRT, AR.S, AR.chain, AR.kids]
    · have : (AR.run S' c ks).S ≠ S := h
      simp [mkNode, this, AR.toRT_run, AR.chainToRT]
  · refine ⟨sortAR S (k :: k2 :: t), (List.mergeSort_perm _ _), ?_⟩
    simp [mkNode, AR.toRT_run, AR.chainToRT]

theorem chain_ne_nil_analyze (B : Finset ℕ) (t : RT) : (analyze B t).chain ≠ [] := by
  have := (analyze_all B t).here
  exact this.1

theorem toRT_analyze_shape (B X : Finset ℕ) (ks : List RT) :
    ∃ core' : List AR, core'.Perm ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B)) ∧
      AR.toRT (analyze B (.node X ks)) =
        RT.node X (ks.filter (fun k => prunedB (X ∩ B) (analyze B k)) ++ core'.map AR.toRT) := by
  rw [analyze_node_shape]
  apply toRT_mkNode
  intro r hr
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hr
  exact chain_ne_nil_analyze B k

theorem rootBag_toRT_analyze (B : Finset ℕ) (t : RT) : (AR.toRT (analyze B t)).rootBag = t.rootBag := by
  cases t with
  | node X ks =>
    obtain ⟨core', _, e⟩ := toRT_analyze_shape B X ks
    rw [e]; rfl

/-- membership of a kid of the reassembled analysis -/
theorem mem_toRT_analyze_kids (B X : Finset ℕ) (ks : List RT) {core' : List AR}
    (hp : core'.Perm ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B))) {K : RT} :
    K ∈ ks.filter (fun k => prunedB (X ∩ B) (analyze B k)) ++ core'.map AR.toRT ↔
      ∃ k ∈ ks, K = (if prunedB (X ∩ B) (analyze B k) = true then k else AR.toRT (analyze B k)) := by
  rw [List.mem_append, List.mem_filter, List.mem_map]
  constructor
  · rintro (⟨hk, hp1⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨K, hk, by simp [hp1]⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((hp.mem_iff).1 hr)
      obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
      refine ⟨k, hk1, ?_⟩
      have : prunedB (X ∩ B) (analyze B k) = false := prunedB_false_of_not hk2
      simp [this]
  · rintro ⟨k, hk, rfl⟩
    by_cases h : prunedB (X ∩ B) (analyze B k) = true
    · left; exact ⟨by simpa [h] using hk, by simp [h]⟩
    · right
      have h' : prunedB (X ∩ B) (analyze B k) = false := by simpa using h
      refine ⟨analyze B k, (hp.mem_iff).2 (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨hk, by simp [h']⟩, rfl⟩), ?_⟩
      simp [h']

theorem verts_toRT_analyze (B : Finset ℕ) : ∀ t : RT, (AR.toRT (analyze B t)).verts = t.verts := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    obtain ⟨core', hp, e⟩ := toRT_analyze_shape B X ks
    rw [e]
    ext x
    rw [RT.verts_node, RT.verts_node]
    apply or_congr_right
    constructor
    · rintro ⟨K, hK, hx⟩
      obtain ⟨k, hk, rfl⟩ := (mem_toRT_analyze_kids B X ks hp).1 hK
      refine ⟨k, hk, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx
    · rintro ⟨k, hk, hx⟩
      refine ⟨_, (mem_toRT_analyze_kids B X ks hp).2 ⟨k, hk, rfl⟩, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx

theorem mem_bags_toRT_analyze (B : Finset ℕ) : ∀ (t : RT) (Y : Finset ℕ),
    Y ∈ (AR.toRT (analyze B t)).bags ↔ Y ∈ t.bags := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro Y
    obtain ⟨core', hp, e⟩ := toRT_analyze_shape B X ks
    rw [e, RT.bags_node, RT.bags_node]
    apply or_congr_right
    constructor
    · rintro ⟨K, hK, hx⟩
      obtain ⟨k, hk, rfl⟩ := (mem_toRT_analyze_kids B X ks hp).1 hK
      refine ⟨k, hk, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx
    · rintro ⟨k, hk, hx⟩
      refine ⟨_, (mem_toRT_analyze_kids B X ks hp).2 ⟨k, hk, rfl⟩, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx

/-! ### `Conn` is invariant under this rearrangement -/

theorem conn_node_rearr {X : Finset ℕ} {ks L : List RT} (ψ : RT → RT)
    (hv : ∀ k ∈ ks, (ψ k).verts = k.verts) (hr : ∀ k ∈ ks, (ψ k).rootBag = k.rootBag)
    (hc : ∀ k ∈ ks, k.Conn → (ψ k).Conn) (hperm : L.Perm (ks.map ψ)) (h : (RT.node X ks).Conn) :
    (RT.node X L).Conn := by
  obtain ⟨h1, h2, h3⟩ := (RT.conn_node_iff X ks).1 h
  rw [RT.conn_node_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((hperm.mem_iff).1 hK)
    exact hc k hk (h1 k hk)
  · intro K hK v hvX hvK
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((hperm.mem_iff).1 hK)
    rw [hv k hk] at hvK
    rw [hr k hk]
    exact h2 k hk v hvX hvK
  · have hsymm : ∀ {x y : RT}, (∀ v ∈ x.verts, v ∈ y.verts → v ∈ X) → (∀ v ∈ y.verts, v ∈ x.verts → v ∈ X) :=
      fun hxy v hy hx => hxy v hx hy
    rw [List.Perm.pairwise_iff hsymm hperm]
    rw [List.pairwise_map]
    refine (List.Pairwise.and_mem.1 h3).imp ?_
    rintro a b ⟨ha, hb, hab⟩ v hva hvb
    rw [hv a ha] at hva
    rw [hv b hb] at hvb
    exact hab v hva hvb

theorem conn_toRT_analyze (B : Finset ℕ) : ∀ t : RT, t.Conn → (AR.toRT (analyze B t)).Conn := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro h
    obtain ⟨core', hp, e⟩ := toRT_analyze_shape B X ks
    rw [e]
    let ψ : RT → RT := fun k => if prunedB (X ∩ B) (analyze B k) = true then k else AR.toRT (analyze B k)
    have hks := (RT.conn_node_iff X ks).1 h
    apply conn_node_rearr (ks := ks) ψ ?_ ?_ ?_ ?_ h
    · intro k hk
      by_cases hh : prunedB (X ∩ B) (analyze B k) = true
      · simp [ψ, hh]
      · simp [ψ, hh, verts_toRT_analyze]
    · intro k hk
      by_cases hh : prunedB (X ∩ B) (analyze B k) = true
      · simp [ψ, hh]
      · simp [ψ, hh, rootBag_toRT_analyze]
    · intro k hk hck
      by_cases hh : prunedB (X ∩ B) (analyze B k) = true
      · simp [ψ, hh, hck]
      · simp only [ψ, hh]
        exact ih k hk hck
    · -- L ~ ks.map ψ
      have h1 : (ks.map ψ).Perm ((ks.filter (fun k => prunedB (X ∩ B) (analyze B k))).map ψ ++
          (ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map ψ) :=
        (((List.filter_append_perm (fun k => prunedB (X ∩ B) (analyze B k)) ks).map ψ).symm).trans
          (by rw [List.map_append])
      refine List.Perm.trans ?_ h1.symm
      have e1 : (ks.filter (fun k => prunedB (X ∩ B) (analyze B k))).map ψ =
          ks.filter (fun k => prunedB (X ∩ B) (analyze B k)) := by
        conv_rhs => rw [← List.map_id (ks.filter _)]
        apply List.map_congr_left
        intro k hk
        simp [ψ, (List.mem_filter.1 hk).2]
      have e2 : (ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map ψ =
          ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B)).map AR.toRT := by
        rw [List.map_map]
        apply List.map_congr_left
        intro k hk
        have : prunedB (X ∩ B) (analyze B k) = false := prunedB_false_of_not (List.mem_filter.1 hk).2
        simp [ψ, this]
      rw [e1, e2]
      exact List.Perm.append_left _ (hp.map AR.toRT)

theorem width_toRT_analyze {t : RT} {w : ℕ} (B : Finset ℕ) (h : t.Width w) : (AR.toRT (analyze B t)).Width w :=
  fun X hX => h X ((mem_bags_toRT_analyze B t X).1 hX)

end Lax689794Proofs.Chars

end SourceModule22

-- Lax689794Proofs.Chars.NormConn
section SourceModule25

/-!
# `Conn` and `norm` (work package C1)

* `Conn_relabel_erase`, `verts_relabel_erase` — forgetting a vertex keeps connectedness;
* `collapse` — a connected run tree all of whose vertices lie in its root label normalises to one leaf run;
* `Conn_norm` — `norm` preserves connectedness;
* `survivors_keys_distinct` — the un-pruned normalised kids of a connected run have pairwise distinct keys
  (this is why the sorting of `norm` is canonical on connected trees).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

theorem ConnL_iff {ks : List CT} : ConnL ks ↔ ∀ k ∈ ks, Conn k := by
  induction ks with
  | nil => simp [ConnL]
  | cons k ks ih => simp [ConnL, ih]

/-- The clauses of `Conn (node S y ks)`. -/
def KidsConn (S : Finset ℕ) (ks : List CT) : Prop :=
  ConnL ks ∧ (∀ k ∈ ks, ∀ v ∈ S, v ∈ verts k → v ∈ k.S) ∧
      ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ S)

theorem conn_node {S : Finset ℕ} {y : List ℕ} {ks : List CT} : Conn (node S y ks) ↔ KidsConn S ks := Iff.rfl

/-! ## forgetting a vertex -/

theorem S_relabel (f : Finset ℕ → Finset ℕ) (q : CT) : (relabel f q).S = f q.S := by
  cases q; rfl

mutual
theorem mem_verts_relabel_erase_rec (x : ℕ) : ∀ (q : CT) (v : ℕ),
    v ∈ verts (relabel (fun S => S.erase x) q) ↔ v ≠ x ∧ v ∈ verts q
  | node S y ks, v => by
    rw [relabel_node, mem_verts, mem_verts, Finset.mem_erase, ← mem_vertsL, ← mem_vertsL,
      ← relabelL_eq_map, mem_vertsL_relabelL_rec x ks v]
    tauto
theorem mem_vertsL_relabelL_rec (x : ℕ) : ∀ (ks : List CT) (v : ℕ),
    v ∈ vertsL (relabelL (fun S => S.erase x) ks) ↔ v ≠ x ∧ v ∈ vertsL ks
  | [], v => by simp [relabelL, vertsL]
  | k :: ks, v => by
    rw [relabelL, vertsL, vertsL, Finset.mem_union, Finset.mem_union, mem_verts_relabel_erase_rec x k v,
      mem_vertsL_relabelL_rec x ks v]
    tauto
end

theorem mem_verts_relabel_erase_pair : (type_of% @mem_verts_relabel_erase_rec) ∧ (type_of% @mem_vertsL_relabelL_rec) :=
  ⟨@mem_verts_relabel_erase_rec, @mem_vertsL_relabelL_rec⟩

theorem mem_verts_relabel_erase : type_of% @mem_verts_relabel_erase_rec := mem_verts_relabel_erase_pair.1

mutual
theorem conn_relabel_erase_rec (x : ℕ) : ∀ q : CT, Conn q → Conn (relabel (fun S => S.erase x) q)
  | node S y ks, h => by
    have hL := connL_relabelL_erase_rec x ks h.1
    rw [relabel_node, conn_node]
    refine ⟨?_, ?_, ?_⟩
    · rw [← relabelL_eq_map]; exact hL
    · intro k' hk' v hv hvk
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
      rw [S_relabel, Finset.mem_erase]
      rw [Finset.mem_erase] at hv
      rw [mem_verts_relabel_erase] at hvk
      exact ⟨hv.1, h.2.1 k hk v hv.2 hvk.2⟩
    · rw [List.pairwise_map]
      refine h.2.2.imp ?_
      intro a b hab v hva hvb
      rw [mem_verts_relabel_erase] at hva hvb
      rw [Finset.mem_erase]
      exact ⟨hva.1, hab v hva.2 hvb.2⟩
theorem connL_relabelL_erase_rec (x : ℕ) : ∀ ks : List CT, ConnL ks → ConnL (relabelL (fun S => S.erase x) ks)
  | [], _ => trivial
  | k :: ks, h => ⟨conn_relabel_erase_rec x k h.1, connL_relabelL_erase_rec x ks h.2⟩
end

/-! ## collapse -/

mutual
/-- A connected run tree whose vertices all lie in its root label normalises to a single leaf run. -/
theorem norm_collapse : ∀ q : CT, Conn q → verts q ⊆ q.S → norm q = node q.S (q.y.take 1) []
  | node S y ks, h, hv => by
    rw [norm_node']
    have hk : ((ks.map norm).filter (keep S)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro n hn
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
      have hvk : verts k ⊆ k.S := fun v hvv =>
        h.2.1 k hk v (hv (verts_le_of_kid (q := node S y ks) hk hvv)) hvv
      have h1 : (norm k).kids = [] := by rw [norm_collapseL ks h.1 k hk hvk]; rfl
      have h2 : (norm k).S ⊆ S := by
        rw [S_norm]
        exact (S_le_verts k).trans ((verts_le_of_kid (q := node S y ks) hk).trans hv)
      intro hkeep
      exact (keep_eq_true_iff.1 hkeep) ⟨h1, h2⟩
    rw [hk]; rfl
theorem norm_collapseL : ∀ ks : List CT, ConnL ks → ∀ k ∈ ks, verts k ⊆ k.S → norm k = node k.S (k.y.take 1) []
  | [], _, k, hk, _ => by simp at hk
  | k' :: ks, h, k, hk, hv => by
    rcases List.mem_cons.1 hk with e | hk
    · rw [e] at hv ⊢; exact norm_collapse k' h.1 hv
    · exact norm_collapseL ks h.2 k hk hv
end

theorem collapseL {ks : List CT} (h : ConnL ks) {k : CT} (hk : k ∈ ks) (hv : verts k ⊆ k.S) :
    (norm k).kids = [] := by
  rw [norm_collapseL ks h k hk hv]; rfl

/-! ## survivors have distinct keys -/

theorem key_norm (S : Finset ℕ) (k : CT) : key S (norm k) = key S k := by
  simp [key, verts_norm]

/-- A kid of a connected run that survives the pruning owns a vertex. -/
theorem owns_of_keep {S : Finset ℕ} {ks : List CT} (h : KidsConn S ks) {k : CT} (hk : k ∈ ks)
    (hkeep : keep S (norm k) = true) : (verts k \ S).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
  have hvk : verts k ⊆ k.S := fun v hv => h.2.1 k hk v (hne hv) hv
  have h1 := collapseL h.1 hk hvk
  have h2 : (norm k).S ⊆ S := by
    rw [S_norm]; exact (S_le_verts k).trans hne
  exact (keep_eq_true_iff.1 hkeep) ⟨h1, h2⟩

theorem survivors_keys_distinct {S : Finset ℕ} {ks : List CT} (h : KidsConn S ks) :
    ((ks.map norm).filter (keep S)).Pairwise (fun a b => key S a ≠ key S b) := by
  rw [List.pairwise_filter, List.pairwise_map]
  refine h.2.2.imp_of_mem ?_
  intro a b ha hb hab hka hkb hkey
  rw [key_norm, key_norm] at hkey
  have hne := owns_of_keep h ha hka
  obtain ⟨u, hu⟩ := Finset.min_of_nonempty hne
  have hu' : u ∈ verts a \ S := Finset.mem_of_min hu
  have hu'' : u ∈ verts b \ S := Finset.mem_of_min (by unfold key at hkey; rw [← hkey]; exact hu)
  exact (Finset.mem_sdiff.1 hu').2 (hab u (Finset.mem_sdiff.1 hu').1 (Finset.mem_sdiff.1 hu'').1)

/-- Sorting a list with pairwise distinct keys gives strictly increasing keys. -/
theorem sortKids_strict {S : Finset ℕ} {F : List CT} (h : F.Pairwise (fun a b => key S a ≠ key S b)) :
    (sortKids S F).Pairwise (fun a b => key S a < key S b) := by
  have h1 : (sortKids S F).Pairwise (fun a b => key S a ≠ key S b) :=
    ((sortKids_perm S F).pairwise_iff (fun {x y} hxy => Ne.symm hxy)).2 h
  have h2 := sortKids_pairwise S F
  have := h1.and h2
  exact this.imp (fun ⟨a, b⟩ => lt_of_le_of_ne b a)

/-! ## `norm` preserves `Conn` -/

theorem kidsConn_map_norm {S : Finset ℕ} {ks : List CT} (h : KidsConn S ks) :
    (∀ n ∈ ks.map norm, ∀ v ∈ S, v ∈ verts n → v ∈ n.S) ∧
    (ks.map norm).Pairwise (fun a b => ∀ v, v ∈ verts a → v ∈ verts b → v ∈ S) := by
  refine ⟨?_, ?_⟩
  · intro n hn v hv hvn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
    rw [verts_norm] at hvn; rw [S_norm]; exact h.2.1 k hk v hv hvn
  · rw [List.pairwise_map]
    refine h.2.2.imp ?_
    intro a b hab v hva hvb
    rw [verts_norm] at hva hvb; exact hab v hva hvb

theorem conn_normF {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : KidsConn S ks)
    (hn : ConnL (ks.map norm)) : Conn (normF S y ((ks.map norm).filter (keep S))) := by
  obtain ⟨h2, h3⟩ := kidsConn_map_norm h
  have hcn := ConnL_iff.1 hn
  have hsub : ∀ n ∈ (ks.map norm).filter (keep S), n ∈ ks.map norm := fun n hn => (List.mem_filter.1 hn).1
  have h3' : ((ks.map norm).filter (keep S)).Pairwise
      (fun a b => ∀ v, v ∈ verts a → v ∈ verts b → v ∈ S) := h3.sublist (List.filter_sublist)
  generalize (ks.map norm).filter (keep S) = F at hsub h3'
  match F, hsub, h3' with
  | [], _, _ => simp only [normF_nil, conn_node, KidsConn]; exact ⟨trivial, by simp, by simp⟩
  | [k], hsub, _ =>
    rw [normF_single]
    have hk := hsub k (by simp)
    split_ifs with hS
    · obtain ⟨Sk, yk, kk⟩ := k
      have hc := hcn _ hk
      simp only [CT.S] at hS; subst hS
      exact hc
    · simp only [conn_node, KidsConn]
      refine ⟨⟨hcn k hk, trivial⟩, ?_, by simp⟩
      intro k' hk'
      simp at hk'; subst hk'; exact h2 k' hk
  | a :: b :: t, hsub, h3' =>
    rw [normF_ge2, conn_node]
    refine ⟨?_, ?_, ?_⟩
    · rw [ConnL_iff]; intro k hk; rw [mem_sortKids] at hk; exact hcn k (hsub k hk)
    · intro k hk; rw [mem_sortKids] at hk; exact h2 k (hsub k hk)
    · exact ((sortKids_perm S _).pairwise_iff (fun {x y} hxy v hvy hvx => hxy v hvx hvy)).2 h3'

mutual
theorem conn_norm_rec : ∀ q : CT, Conn q → Conn (norm q)
  | node S y ks, h => by
    rw [norm_node']
    apply conn_normF h
    rw [← normL_eq_map]
    exact connL_normL_rec ks h.1
theorem connL_normL_rec : ∀ ks : List CT, ConnL ks → ConnL (normL ks)
  | [], _ => trivial
  | k :: ks, h => ⟨conn_norm_rec k h.1, connL_normL_rec ks h.2⟩
end

theorem conn_norm_pair : (type_of% @conn_norm_rec) ∧ (type_of% @connL_normL_rec) :=
  ⟨@conn_norm_rec, @connL_normL_rec⟩

theorem conn_norm : type_of% @conn_norm_rec := conn_norm_pair.1

end CT

end Lax689794Proofs.Chars

end SourceModule25

-- Lax689794Proofs.Chars.NormConfl
section SourceModule26

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## sequence facts -/

theorem head_push (t : List ℕ) (x y : ℕ) : (push (x :: t) y).head? = some x := by
  unfold push cut
  by_cases h : ∀ z ∈ t, InR z x y
  · rw [if_pos h]
    by_cases h2 : t = [] ∧ x = y
    · rw [if_pos h2]; simp [h2.2]
    · rw [if_neg h2]; simp
  · rw [if_neg h]; simp

theorem head_foldl_push (z : List ℕ) : ∀ (t : List ℕ) (x : ℕ), t.head? = some x → (z.foldl push t).head? = some x := by
  induction z with
  | nil => intro t x h; exact h
  | cons a z ih =>
    intro t x h
    cases t with
    | nil => simp at h
    | cons x' t' =>
      simp only [List.head?_cons, Option.some.injEq] at h; subst h
      exact ih _ _ (head_push t' x' a)

theorem head_typical_cons (a : ℕ) (l : List ℕ) : (typical (a :: l)).head? = some a := by
  have : typical (a :: l) = l.foldl push [a] := by
    simp [typical, push_nil]
  rw [this]
  exact head_foldl_push l [a] a rfl

theorem take_one_of_head {l : List ℕ} {a : ℕ} (h : l.head? = some a) : l.take 1 = [a] := by
  cases l with
  | nil => simp at h
  | cons b l => simp at h; simp [h]

/-- The first entry of a concatenation's typical sequence is the first entry of the first part. -/
theorem typical_append_take_one {y : List ℕ} (hy : y ≠ []) (z : List ℕ) :
    (typical (y ++ z)).take 1 = y.take 1 := by
  cases y with
  | nil => exact absurd rfl hy
  | cons a l =>
    rw [List.cons_append, take_one_of_head (head_typical_cons a (l ++ z))]
    simp

/-! ## non-empty sequences -/

/-! ## the relabelling -/

/-- A permutation of the (filtered) kids with distinct keys does not change the normal form. -/
theorem normF_perm {S : Finset ℕ} {y : List ℕ} {L1 L2 : List CT} (hp : L1.Perm L2)
    (hd : L2.Pairwise (fun a b => key S a ≠ key S b)) : normF S y L1 = normF S y L2 := by
  match L1, L2, hp, hd with
  | [], [], _, _ => rfl
  | [], _ :: _, hp, _ => exact absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _ => exact absurd hp.length_eq (by simp)
  | [a], [b], hp, _ =>
    have : a = b := by simpa using hp.eq_singleton
    subst this; rfl
  | [a], _ :: _ :: _, hp, _ => exact absurd hp.length_eq (by simp)
  | _ :: _ :: _, [b], hp, _ => exact absurd hp.length_eq (by simp)
  | a :: b :: t, c :: d :: u, hp, hd =>
    rw [normF_ge2, normF_ge2]
    congr 1
    haveI : Std.Symm (fun a b : CT => key S a ≠ key S b) := ⟨fun a b h => Ne.symm h⟩
    apply List.Perm.eq_of_pairwise (le := fun a b => key S a ≤ key S b)
    · intro a b ha hb h1 h2
      have ha' : a ∈ c :: d :: u := (sortKids_perm S _).mem_iff.1 ha |> hp.mem_iff.1
      have hb' : b ∈ c :: d :: u := (sortKids_perm S _).mem_iff.1 hb
      by_contra hne
      exact hd.forall ha' hb' hne (le_antisymm h1 h2)
    · exact sortKids_pairwise _ _
    · exact sortKids_pairwise _ _
    · exact ((sortKids_perm S _).trans hp).trans (sortKids_perm S _).symm

theorem keep_normF_nil (S : Finset ℕ) (y : List ℕ) : keep S (normF S y []) = false := by
  rw [keep_eq_false_iff]; exact ⟨rfl, subset_rfl⟩

theorem keep_normF_ne {S : Finset ℕ} {y : List ℕ} {N : List CT} (hN : N ≠ []) (hk : ∀ n ∈ N, keep S n = true) :
    keep S (normF S y N) = true := by
  rw [keep_eq_true_iff]
  match N, hN, hk with
  | [k'], _, hk =>
    rw [normF_single]
    have hk' := keep_eq_true_iff.1 (hk k' (by simp))
    split_ifs with hS
    · intro ⟨h1, h2⟩
      exact hk' ⟨h1, by rw [hS]⟩
    · intro ⟨h1, _⟩; exact absurd h1 (by simp [CT.kids])
  | a :: b :: t, _, hk =>
    rw [normF_ge2]
    intro ⟨h1, _⟩
    exact sortKids_ne_nil (by simp) h1

theorem typ_assoc_l (a b c : List ℕ) : typical (typical (a ++ b) ++ c) = typical (a ++ b ++ c) :=
  (typical_append_typical_left (a ++ b) c).symm

theorem typ_assoc_r (a b c : List ℕ) : typical (a ++ typical (b ++ c)) = typical (a ++ (b ++ c)) :=
  (typical_append_typical_right a (b ++ c)).symm

end CT

end Lax689794Proofs.Chars

end SourceModule26

-- Lax689794Proofs.Chars.NormMono
section SourceModule27

/-!
# `norm` and `relabel` are monotone for `DomC` (work package C1)

`norm_mono : DomC a b → DomC (norm a) (norm b)` — the pruning and the sorting depend on the labels (shared by
`DomC`-related trees), and the sequences are only concatenated, cut to their first entry and made typical
(Lemmas 3.19 and 3.11).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## sequence facts -/

theorem dom_take_one {a b : List ℕ} (h : Dom a b) : Dom (a.take 1) (b.take 1) := by
  obtain ⟨a', b', ha, hb, hle⟩ := h
  cases a with
  | nil =>
    rw [ext_nil_iff] at ha; subst ha
    have : b' = [] := by simpa using hle
    subst this
    rw [ext_nil_right] at hb; subst hb
    exact Dom.refl _
  | cons x a0 =>
    cases b with
    | nil =>
      rw [ext_nil_iff] at hb; subst hb
      have : a' = [] := by simpa using hle
      subst this; exact absurd ha (by simp)
    | cons z b0 =>
      obtain ⟨p, u, rfl, -⟩ := ext_cons_iff.1 ha
      obtain ⟨q, v, rfl, -⟩ := ext_cons_iff.1 hb
      simp only [List.replicate_succ, List.cons_append] at hle
      cases hle with
      | cons hxz _ =>
        exact ⟨[x], [z], by simpa using Ext.refl [x], by simpa using Ext.refl [z],
          List.Forall₂.cons hxz List.Forall₂.nil⟩

namespace CT

/-! ## `DomCL` as `Forall₂` -/

theorem domCL_iff {a b : List CT} : DomCL a b ↔ List.Forall₂ DomC a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [DomCL]
  | cons k ks ih =>
    cases b with
    | nil => simp [DomCL]
    | cons k' ks' => simp [DomCL, ih]

mutual
theorem domC_verts_rec : ∀ {a b : CT}, DomC a b → verts a = verts b
  | node S y ks, node S' y' ks', h => by
    obtain ⟨rfl, -, hk⟩ := h
    simp only [verts_node]; rw [domCL_vertsL_rec hk]
theorem domCL_vertsL_rec : ∀ {a b : List CT}, DomCL a b → vertsL a = vertsL b
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
    simp only [vertsL]; rw [domC_verts_rec h.1, domCL_vertsL_rec h.2]
end

theorem domC_verts_pair : (type_of% @domC_verts_rec) ∧ (type_of% @domCL_vertsL_rec) :=
  ⟨@domC_verts_rec, @domCL_vertsL_rec⟩

theorem domC_verts : type_of% @domC_verts_rec := domC_verts_pair.1

theorem domC_S {a b : CT} (h : DomC a b) : a.S = b.S := by
  cases a; cases b; exact h.1

theorem domC_kids_nil {a b : CT} (h : DomC a b) : a.kids = [] ↔ b.kids = [] := by
  cases a with
  | node S y ks =>
    cases b with
    | node S' y' ks' =>
      have hk := domCL_iff.1 h.2.2
      simp only [CT.kids]
      exact ⟨fun e => by subst e; simpa using hk, fun e => by subst e; simpa using hk.length_eq⟩

theorem domC_keep (S : Finset ℕ) {a b : CT} (h : DomC a b) : keep S a = keep S b := by
  have h1 := domC_S h
  have h2 := domC_kids_nil h
  unfold keep isLeaf
  have : (a.kids.isEmpty) = (b.kids.isEmpty) := by
    rw [Bool.eq_iff_iff]; simp [h2]
  rw [this, h1]

theorem domC_key (S : Finset ℕ) {a b : CT} (h : DomC a b) : key S a = key S b := by
  unfold key; rw [domC_verts h]

theorem domCL_filter (S : Finset ℕ) {K K' : List CT} (h : DomCL K K') :
    DomCL (K.filter (keep S)) (K'.filter (keep S)) := by
  rw [domCL_iff] at h ⊢
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b l l' hab _ ih =>
    rw [List.filter_cons, List.filter_cons, domC_keep S hab]
    split_ifs
    · exact List.Forall₂.cons hab ih
    · exact ih

theorem domCL_sortKids (S : Finset ℕ) {F F' : List CT} (h : DomCL F F') :
    DomCL (sortKids S F) (sortKids S F') := by
  rw [domCL_iff] at h ⊢
  set l := F.zip F' with hl
  have hF : F = l.map Prod.fst := by
    rw [hl, List.map_fst_zip h.length_eq.le]
  have hF' : F' = l.map Prod.snd := by
    rw [hl, List.map_snd_zip h.length_eq.ge]
  have hmem : ∀ p ∈ l, DomC p.1 p.2 := by
    intro ⟨a, b⟩ hp
    rw [hl] at hp
    exact (List.forall₂_iff_zip.1 h).2 hp
  set r : CT × CT → CT × CT → Bool := fun p q => decide (key S p.1 ≤ key S q.1) with hr
  have h1 : (l.mergeSort r).map Prod.fst = sortKids S F := by
    rw [hF]; unfold sortKids
    exact List.map_mergeSort (fun a _ b _ => rfl)
  have h2 : (l.mergeSort r).map Prod.snd = sortKids S F' := by
    rw [hF']; unfold sortKids
    apply List.map_mergeSort
    intro a ha b hb
    simp only [hr]
    rw [domC_key S (hmem a ha), domC_key S (hmem b hb)]
  rw [← h1, ← h2, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.2
  intro p hp
  exact hmem p ((List.mem_mergeSort).1 hp)

theorem normF_mono {S : Finset ℕ} {y y' : List ℕ} (hy : Dom y y') :
    ∀ {F F' : List CT}, DomCL F F' → DomC (normF S y F) (normF S y' F')
  | [], [], _ => ⟨rfl, dom_take_one hy, trivial⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | [k], [k'], h => by
    rw [normF_single, normF_single]
    have hS := domC_S h.1
    by_cases hk : k.S = S
    · rw [if_pos hk, if_pos (hS ▸ hk)]
      cases k; cases k'
      obtain ⟨-, hyk, hkids⟩ := h.1
      exact ⟨rfl, dom_typical_iff.1 (Dom.append hy hyk), hkids⟩
    · rw [if_neg hk, if_neg (hS ▸ hk)]
      exact ⟨rfl, hy, h.1, trivial⟩
  | [k], _ :: _ :: _, h => h.2.elim
  | _ :: _ :: _, [k'], h => h.2.elim
  | a :: b :: t, a' :: b' :: t', h => by
    rw [normF_ge2, normF_ge2]
    exact ⟨rfl, hy, domCL_sortKids S h⟩

mutual
theorem norm_mono_rec : ∀ {a b : CT}, DomC a b → DomC (norm a) (norm b)
  | node S y ks, node S' y' ks', h => by
    obtain ⟨rfl, hy, hk⟩ := h
    rw [norm_node', norm_node']
    apply normF_mono hy
    apply domCL_filter
    have := normL_mono_rec hk
    rwa [normL_eq_map, normL_eq_map] at this
theorem normL_mono_rec : ∀ {a b : List CT}, DomCL a b → DomCL (normL a) (normL b)
  | [], [], _ => trivial
  | k :: ks, k' :: ks', h => ⟨norm_mono_rec h.1, normL_mono_rec h.2⟩
end

theorem norm_mono_pair : (type_of% @norm_mono_rec) ∧ (type_of% @normL_mono_rec) :=
  ⟨@norm_mono_rec, @normL_mono_rec⟩

theorem norm_mono : type_of% @norm_mono_rec := norm_mono_pair.1

end CT

end Lax689794Proofs.Chars

end SourceModule27

-- Lax689794Proofs.Chars.NormGood
section SourceModule28

/-!
# `norm` produces well-formed characteristics (work package C1)

`good_norm : Loc B q → Conn q → Good B (norm q)` — `Loc` is the local part of `Good` that survives relabelling
(labels in `B`, typical non-empty sequences at least `|S|`); the remaining clauses of `Good` (no prunable leaf kid,
single kids change label, strict key order, leaf runs have one entry) are *produced* by `norm`.
`maxEntry_norm_le : maxEntry (norm q) ≤ maxEntry q`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

theorem GoodL_iff {B : Finset ℕ} {ks : List CT} : GoodL B ks ↔ ∀ k ∈ ks, Good B k := by
  induction ks with
  | nil => simp [GoodL]
  | cons k ks ih => simp [GoodL, ih]

/-- The cut-down sequence of a run is typical. -/
theorem typical_take_one {y : List ℕ} (hy : y ≠ []) : typical (y.take 1) = y.take 1 := by
  cases y with
  | nil => exact absurd rfl hy
  | cons a l => simpa using typical_singleton a

theorem good_normF {B S : Finset ℕ} {y : List ℕ} {F : List CT} (hS : S ⊆ B) (hyt : typical y = y) (hyne : y ≠ [])
    (hge : ∀ e ∈ y, S.card ≤ e) (hF : ∀ n ∈ F, Good B n ∧ ¬ (n.kids = [] ∧ n.S ⊆ S))
    (hd : F.Pairwise (fun a b => key S a ≠ key S b)) : Good B (normF S y F) := by
  match F, hF, hd with
  | [], _, _ =>
    rw [normF_nil]
    refine ⟨hS, typical_take_one hyne, ?_, ?_, fun _ => ?_, by simp, by simp, by simp, trivial⟩
    · cases y with
      | nil => exact absurd rfl hyne
      | cons a l => simp
    · intro e he; exact hge e (List.mem_of_mem_take he)
    · cases y with
      | nil => exact absurd rfl hyne
      | cons a l => simp
  | [k], hF, _ =>
    rw [normF_single]
    obtain ⟨hk, hkp⟩ := hF k (by simp)
    split_ifs with hkS
    · obtain ⟨Sk, yk, kk⟩ := k
      simp only [CT.S] at hkS; subst hkS
      simp only [Good] at hk
      obtain ⟨hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9⟩ := hk
      simp only [CT.kids] at hkp
      have hkk : kk ≠ [] := fun e => hkp ⟨e, subset_rfl⟩
      refine ⟨hS, typical_typical _, typical_ne_nil (by simp [hyne]), ?_, fun e => absurd e hkk, hk6, hk7, hk8, hk9⟩
      intro e he
      rcases List.mem_append.1 (mem_of_mem_typical he) with h | h
      · exact hge e h
      · exact hk4 e h
    · refine ⟨hS, hyt, hyne, hge, fun e => by simp at e, ?_, ?_, by simp, ⟨hk, trivial⟩⟩
      · intro j hj hjk; simp at hj; subst hj; exact fun h => hkp ⟨hjk, h⟩
      · intro j hj; have : k = j := by simpa using hj
        subst this; exact hkS
  | a :: b :: t, hF, hd =>
    rw [normF_ge2]
    have hne : sortKids S (a :: b :: t) ≠ [] := sortKids_ne_nil (by simp)
    refine ⟨hS, hyt, hyne, hge, fun e => absurd e hne, ?_, ?_, sortKids_strict hd, ?_⟩
    · intro k hk hkk; rw [mem_sortKids] at hk; exact fun h => (hF k hk).2 ⟨hkk, h⟩
    · intro k hk; have := length_sortKids S (a :: b :: t); rw [hk] at this; simp at this
    · rw [GoodL_iff]; intro k hk; rw [mem_sortKids] at hk; exact (hF k hk).1

/-! ## the largest entry -/

theorem foldr_max_le_iff {l : List ℕ} {n : ℕ} : l.foldr max 0 ≤ n ↔ ∀ e ∈ l, e ≤ n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem maxEntryL_le_iff {ks : List CT} {n : ℕ} :
    maxEntryL ks ≤ n ↔ ∀ k ∈ ks, maxEntry k ≤ n := by
  induction ks with
  | nil => simp [maxEntryL]
  | cons k ks ih => simp [maxEntryL, ih]

theorem maxEntry_le_iff {S : Finset ℕ} {y : List ℕ} {ks : List CT} {n : ℕ} :
    maxEntry (node S y ks) ≤ n ↔ (∀ e ∈ y, e ≤ n) ∧ ∀ k ∈ ks, maxEntry k ≤ n := by
  rw [maxEntry, max_le_iff, foldr_max_le_iff, maxEntryL_le_iff]

theorem maxEntry_kid_le {k q : CT} (h : k ∈ q.kids) : maxEntry k ≤ maxEntry q := by
  cases q with
  | node S y ks =>
    have := (maxEntry_le_iff (n := maxEntry (node S y ks))).1 le_rfl
    exact this.2 k h

end CT

end Lax689794Proofs.Chars

end SourceModule28

-- Lax689794Proofs.Chars.IntroChains
section SourceModule29

/-!
# `allChains` enumerates exactly the nested chains (work package C4, part 1)

`mem_allChains`: `(chain, M) ∈ allChains S N` iff `chain` is a strictly decreasing sequence of subsets of `S`
containing `N` and `M` is a superset of `N` inside the last chain element (inside `S` if the chain is empty).

The enumeration `chainsGo` is a fuelled recursion; `chainsGo_iff` characterises its outputs for arbitrary fuel,
`bound` and accumulated `chain`, and the fuel `|S| + 1` of `allChains` is then shown not to cut any chain (a strictly
decreasing chain of subsets of `S` has at most `|S| + 1` elements).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## the candidates -/

theorem sort_sublist_of_subset {A B : Finset ℕ} (h : A ⊆ B) :
    (A.sort (· ≤ ·)).Sublist (B.sort (· ≤ ·)) := by
  have hf : (B.sort (· ≤ ·)).filter (fun x => decide (x ∈ A)) = A.sort (· ≤ ·) := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    · intro a b _ _ h1 h2; exact le_antisymm h1 h2
    · exact (Finset.pairwise_sort _ _).filter _
    · exact Finset.pairwise_sort _ _
    · rw [List.perm_ext_iff_of_nodup]
      · intro x
        simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
        exact ⟨fun hx => hx.2, fun hx => ⟨h hx, hx⟩⟩
      · exact (Finset.sort_nodup _ _).filter _
      · exact Finset.sort_nodup _ _
  rw [← hf]; exact List.filter_sublist

/-- The candidates are exactly the sets between `N` and `N ∪ S`. -/
theorem mem_chainCands {S N X : Finset ℕ} : X ∈ chainCands S N ↔ N ⊆ X ∧ X ⊆ N ∪ S := by
  unfold chainCands
  rw [List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [List.mem_sublists] at hc
    refine ⟨Finset.subset_union_left, Finset.union_subset Finset.subset_union_left ?_⟩
    intro x hx
    rw [List.mem_toFinset] at hx
    have := hc.subset hx
    rw [Finset.mem_sort, Finset.mem_sdiff] at this
    exact Finset.mem_union_right _ this.1
  · rintro ⟨h1, h2⟩
    refine ⟨(X \ N).sort (· ≤ ·), ?_, ?_⟩
    · rw [List.mem_sublists]
      apply sort_sublist_of_subset
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨?_, hx.2⟩
      rcases Finset.mem_union.1 (h2 hx.1) with h | h
      · exact absurd h hx.2
      · exact h
    · rw [Finset.sort_toFinset]; exact Finset.union_sdiff_of_subset h1

/-! ## the recursion `chainsGo` -/

/-- The chain conditions of an extension `l` below the bound `b`; `s` says that the first element must be strictly
inside `b` (the accumulated chain is non-empty). -/
def ChainOK (b : Finset ℕ) (s : Bool) : List (Finset ℕ) → Prop
  | [] => True
  | X :: r => X ⊆ b ∧ (s = true → X ⊂ b) ∧ ChainOK X true r

theorem chainsGo_iff (cands : List (Finset ℕ)) : ∀ (fuel : ℕ) (bound : Finset ℕ) (chain : List (Finset ℕ))
    (c : List (Finset ℕ)) (M : Finset ℕ),
    (c, M) ∈ chainsGo cands fuel bound chain ↔
      ∃ ext, c = chain ++ ext ∧ ext.length ≤ fuel ∧ (∀ X ∈ ext, X ∈ cands) ∧
        ChainOK bound (!chain.isEmpty) ext ∧ M ∈ cands ∧ M ⊆ ext.getLastD bound := by
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain c M
    simp only [chainsGo, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨M', ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨[], by simp, by simp, by simp, trivial, h1, by simpa using h2⟩
    · rintro ⟨ext, rfl, hl, -, -, hM, hsub⟩
      have : ext = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact ⟨M, ⟨hM, by simpa using hsub⟩, by simp, rfl⟩
  | succ fuel ih =>
    intro bound chain c M
    simp only [chainsGo, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq,
      List.mem_flatMap, Bool.and_eq_true, Bool.or_eq_true]
    constructor
    · rintro (⟨M', ⟨h1, h2⟩, rfl, rfl⟩ | ⟨X, ⟨hX, ⟨hXb, hs⟩⟩, hm⟩)
      · exact ⟨[], by simp, by simp, by simp, trivial, h1, by simpa using h2⟩
      · obtain ⟨ext', rfl, hl, hc, hok, hM, hsub⟩ := (ih X (chain ++ [X]) c M).1 hm
        have hne : (!(chain ++ [X]).isEmpty) = true := by simp
        rw [hne] at hok
        refine ⟨X :: ext', by simp, by simp; omega, ?_, ?_, hM, by rw [List.getLastD_cons]; exact hsub⟩
        · intro Y hY
          rcases List.mem_cons.1 hY with rfl | hY
          · exact hX
          · exact hc Y hY
        · refine ⟨hXb, ?_, hok⟩
          intro hs'
          rcases hs with h | h
          · simp [List.isEmpty_iff] at h hs'
            subst h; simp at hs'
          · exact h
    · rintro ⟨ext, rfl, hl, hc, hok, hM, hsub⟩
      cases ext with
      | nil => exact Or.inl ⟨M, ⟨hM, by simpa using hsub⟩, by simp, rfl⟩
      | cons X ext' =>
        right
        obtain ⟨hXb, hXs, hok'⟩ := hok
        refine ⟨X, ⟨hc X (by simp), hXb, ?_⟩, ?_⟩
        · by_cases hch : chain = []
          · left; simp [hch]
          · right; exact hXs (by simp [hch])
        · rw [ih X (chain ++ [X])]
          have hne : (!(chain ++ [X]).isEmpty) = true := by simp
          refine ⟨ext', by simp, by simp at hl; omega, fun Y hY => hc Y (by simp [hY]), ?_, hM, ?_⟩
          · rw [hne]; exact hok'
          · rw [List.getLastD_cons] at hsub; exact hsub

/-! ## chains are short -/

theorem chain_length_le {n : ℕ} : ∀ {l : List (Finset ℕ)}, l.IsChain (fun X Y => Y ⊂ X) →
    (∀ X ∈ l, X.card ≤ n) → l.length ≤ n + 1 := by
  intro l
  induction l generalizing n with
  | nil => intro _ _; simp
  | cons X r ih =>
    intro hc hn
    cases r with
    | nil => simp
    | cons Y r' =>
      rw [List.isChain_cons_cons] at hc
      have hXn := hn X (by simp)
      have hlt : Y.card < X.card := Finset.card_lt_card hc.1
      have := ih (n := n - 1) hc.2 (by
        intro Z hZ
        have hpw : (Y :: r').Pairwise (fun X Y => Y ⊂ X) := hc.2.pairwise
        rcases List.mem_cons.1 hZ with rfl | hZ'
        · omega
        · have := (List.pairwise_cons.1 hpw).1 Z hZ'
          have := Finset.card_lt_card this
          omega)
      simp only [List.length_cons] at this ⊢
      omega

theorem chainOK_of {N : Finset ℕ} : ∀ (l : List (Finset ℕ)) (b : Finset ℕ) (s : Bool),
    l.IsChain (fun X Y => Y ⊂ X) → (∀ X ∈ l.head?, X ⊆ b ∧ (s = true → X ⊂ b)) → ChainOK b s l := by
  intro l
  induction l with
  | nil => intro b s _ _; trivial
  | cons X r ih =>
    intro b s hc hh
    obtain ⟨h1, h2⟩ := hh X rfl
    refine ⟨h1, h2, ih X true (List.isChain_cons.1 hc).2 ?_⟩
    intro Y hY
    have := (List.isChain_cons.1 hc).1 Y hY
    exact ⟨this.subset, fun _ => this⟩

theorem chainOK_sub (b : Finset ℕ) (s : Bool) : ∀ (l : List (Finset ℕ)), ChainOK b s l → ∀ X ∈ l, X ⊆ b := by
  intro l
  induction l generalizing b s with
  | nil => intro _ X hX; simp at hX
  | cons Y r ih =>
    intro h X hX
    obtain ⟨h1, h2, h3⟩ := h
    rcases List.mem_cons.1 hX with rfl | hX
    · exact h1
    · exact (ih Y true h3 X hX).trans h1

theorem chainOK_chain (b : Finset ℕ) (s : Bool) : ∀ (l : List (Finset ℕ)), ChainOK b s l →
    l.IsChain (fun X Y => Y ⊂ X) := by
  intro l
  induction l generalizing b s with
  | nil => intro _; exact List.IsChain.nil
  | cons X r ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := h
    cases r with
    | nil => exact List.IsChain.singleton X
    | cons Y r' =>
      obtain ⟨h4, h5, h6⟩ := h3
      exact List.IsChain.cons_cons (h5 rfl) (ih X true ⟨h4, h5, h6⟩)

/-- **`allChains` enumerates exactly the chains described in its docstring.** -/
theorem mem_allChains {S N : Finset ℕ} {chain : List (Finset ℕ)} {M : Finset ℕ} :
    (chain, M) ∈ allChains S N ↔
      (∀ X ∈ chain, N ⊆ X ∧ X ⊆ S) ∧ chain.IsChain (fun X Y => Y ⊂ X) ∧ N ⊆ M ∧ M ⊆ chain.getLastD S := by
  unfold allChains
  rw [chainsGo_iff]
  constructor
  · rintro ⟨ext, rfl, hl, hc, hok, hM, hsub⟩
    have hsubS := chainOK_sub S (!([] : List (Finset ℕ)).isEmpty) _ hok
    refine ⟨fun X hX => ⟨(mem_chainCands.1 (hc X hX)).1, hsubS X hX⟩, chainOK_chain _ _ _ hok,
      (mem_chainCands.1 hM).1, hsub⟩
  · rintro ⟨hX, hch, hNM, hM⟩
    refine ⟨chain, by simp, ?_, ?_, ?_, ?_, hM⟩
    · apply (chain_length_le (n := S.card) hch _).trans (le_refl _)
      intro X hX'
      exact Finset.card_le_card (hX X hX').2
    · intro X hX'
      exact mem_chainCands.2 ⟨(hX X hX').1, (hX X hX').2.trans Finset.subset_union_right⟩
    · apply chainOK_of (N := N) chain S _ hch
      intro X hXh
      have hmem : X ∈ chain := List.mem_of_mem_head? hXh
      exact ⟨(hX X hmem).2, fun h => by simp at h⟩
    · have hMS : M ⊆ S := by
        refine hM.trans ?_
        -- the last element (or `S`) lies inside `S`
        cases hl : chain.getLast? with
        | none =>
          have : chain = [] := List.getLast?_eq_none_iff.1 hl
          subst this; simp
        | some Z =>
          have hZ : Z ∈ chain := List.mem_of_getLast? hl
          rw [List.getLastD_eq_getLast?, hl]; exact (hX Z hZ).2
      exact mem_chainCands.2 ⟨hNM, hMS.trans Finset.subset_union_right⟩

end Lax689794Proofs.Chars

end SourceModule29

-- Lax689794Proofs.Chars.IntroSetup
section SourceModule33

/-! ### `Lax689794Proofs.Chars.IntroNorm` -/

section

/-!
# Normal-form algebra for the introduce case (work package C4, part 5)

* `normF_merge` — the merge law: an already normalised run merged into a parent of the same label;
* `align` — comparison of two normal-form computations whose kid lists are permutations of each other
  (`normF_perm` with the keys of the target distinct, then `normF_mono`);
* `Nested σ p` — every label lies inside its parent's, the root inside `σ` ("junk"); it is exactly
  `keep σ (norm p) = false`, and such a tree normalises to a single leaf run.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## the merge law -/

theorem normF_merge (S : Finset ℕ) {s y : List ℕ} (hs : s ≠ []) {F : List CT}
    (hF : ∀ k ∈ F, keep S k = true) :
    normF S s ([normF S y F].filter (keep S)) = normF S (typical (s ++ y)) F := by
  match F, hF with
  | [], _ =>
    rw [List.filter_cons_of_neg (by rw [keep_normF_nil]; simp), List.filter_nil, normF_nil, normF_nil,
      typical_append_take_one hs]
  | [k], hF =>
    have hkeep : keep S (normF S y [k]) = true := keep_normF_ne (by simp) hF
    rw [List.filter_cons_of_pos hkeep, List.filter_nil]
    by_cases hk : k.S = S
    · rw [normF_single S y k, if_pos hk, normF_single S s, normF_single S _ k, if_pos hk]
      simp only [CT.S, CT.y, CT.kids, if_true]
      rw [typ_assoc_l, typ_assoc_r, List.append_assoc]
    · rw [normF_single S y k, if_neg hk, normF_single S s, normF_single S _ k, if_neg hk]
      simp only [CT.S, CT.y, CT.kids, if_true]
  | a :: b :: t, hF =>
    have hkeep : keep S (normF S y (a :: b :: t)) = true := keep_normF_ne (by simp) hF
    rw [List.filter_cons_of_pos hkeep, List.filter_nil, normF_ge2 S y, normF_single S s, normF_ge2]
    simp only [CT.S, CT.y, CT.kids, if_true]

/-! ## comparison of normal-form computations up to a permutation of the kids -/

/-! ## junk: nested run trees -/

mutual
/-- Every label lies inside its parent's; the root label inside `σ`. -/
def Nested (σ : Finset ℕ) : CT → Prop
  | node S _ ks => S ⊆ σ ∧ NestedL S ks
def NestedL (σ : Finset ℕ) : List CT → Prop
  | [] => True
  | k :: ks => Nested σ k ∧ NestedL σ ks
end

theorem NestedL_iff {σ : Finset ℕ} {ks : List CT} : NestedL σ ks ↔ ∀ k ∈ ks, Nested σ k := by
  induction ks with
  | nil => simp [NestedL]
  | cons k ks ih => simp [NestedL, ih]

theorem kids_normF_ne_nil (S : Finset ℕ) (y : List ℕ) {F : List CT} (hF : ∀ k ∈ F, keep S k = true) (hne : F ≠ []) :
    (normF S y F).kids ≠ [] := by
  have := keep_normF_ne (S := S) (y := y) hne hF
  intro h
  rw [keep_eq_true_iff] at this
  exact this ⟨h, by rw [normF_S]⟩

theorem kids_norm_nil (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    (norm (node S y ks)).kids = [] ↔ ∀ k ∈ ks, keep S (norm k) = false := by
  rw [norm_node']
  generalize hF : (ks.map norm).filter (keep S) = F
  have hF' : ∀ k ∈ F, keep S k = true := by
    intro k hk; rw [← hF] at hk; exact (List.mem_filter.1 hk).2
  constructor
  · intro hk
    by_contra hne
    have hFne : F ≠ [] := by
      intro e
      apply hne
      rw [← hF, List.filter_eq_nil_iff] at e
      intro k hkm
      have := e (norm k) (List.mem_map.2 ⟨k, hkm, rfl⟩)
      simpa using this
    exact kids_normF_ne_nil S y hF' hFne hk
  · intro hn
    have hFe : F = [] := by
      rw [← hF, List.filter_eq_nil_iff]
      intro n hn'
      obtain ⟨k, hkm, rfl⟩ := List.mem_map.1 hn'
      simpa using hn k hkm
    rw [hFe]; rfl

mutual
theorem keep_norm_false_iff : ∀ (σ : Finset ℕ) (p : CT), keep σ (norm p) = false ↔ Nested σ p
  | σ, node S y ks => by
    rw [keep_eq_false_iff, S_norm, kids_norm_nil]
    simp only [CT.S, Nested]
    rw [and_comm]
    exact and_congr_right (fun _ => nestedL_iff_keep S ks)
theorem nestedL_iff_keep : ∀ (S : Finset ℕ) (ks : List CT), (∀ k ∈ ks, keep S (norm k) = false) ↔ NestedL S ks
  | S, [] => by simp [NestedL]
  | S, k :: ks => by
    have h1 := keep_norm_false_iff S k
    have h2 := nestedL_iff_keep S ks
    simp only [List.mem_cons, forall_eq_or_imp, NestedL]
    rw [h1, h2]
end

mutual
theorem verts_nested : ∀ (σ : Finset ℕ) (p : CT), Nested σ p → verts p ⊆ p.S
  | σ, node S y ks, h => by
    intro x hx
    rw [verts_node] at hx
    rcases Finset.mem_union.1 hx with h1 | h1
    · exact h1
    · obtain ⟨k, hk, hxk⟩ := mem_vertsL.1 h1
      have hkn := NestedL_iff.1 h.2 k hk
      have := verts_nested S k hkn hxk
      exact (nested_root_sub hkn) this
theorem nested_root_sub : ∀ {σ : Finset ℕ} {p : CT}, Nested σ p → p.S ⊆ σ
  | σ, node S y ks, h => h.1
end

/-! ## non-empty run sequences survive `norm` -/

end CT

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.IntroFT` -/

/-!
# Flagged profile trees (work package C4, part 6)

The introduction of a vertex `v` changes a decomposition `t` (of `G[U ∪ {v}]`) only at the region `W` of the nodes whose
bag contains `v`: `t.restrict U` and `t` have the same tree.  A *flagged profile tree* `FT.node S e w ks` records, per
node, the label `S = X ∩ B`, the size `e = |X ∩ U|` (of the restriction) and the flag `w = [v ∈ X]`; then

* `uT P` — the profile of the restriction (label `S`, size `e`): the source `a := norm (uT P)`;
* `fT v P` — the profile of the full tree (label `S ∪ {v}` and size `e + 1` on the flagged nodes): the target
  `T := norm (fT v P)`.

`FOk v P` (well-formedness): `v ∉ S` and `|S| ≤ e` at every node, and the flags form a connected region (a flagged
node has only flagged occupied kids; an unflagged node has at most one occupied kid).

Facts (prune / flag correspondences, all consequences of `keep σ (norm p) = false ↔ Nested σ p`):
* below a flagged node, `Nested (insert v σ) (fT v K) ↔ Nested σ (uT K)` (`keep_flag`);
* an occupied subtree below an unflagged parent is never pruned (`keep_occ`).
-/

/-! ## unflagged trees -/

/-! ## labels and vertices -/

/-! ## flag correspondences -/

/-! ### `Lax689794Proofs.Chars.IntroJunk` -/

section

/-!
# Case (b): the region `W` lies in a junk subtree (work package C4, part 7)

`junk_branch`: if the occupied subtree `K` is junk below a run labelled `σ` (`Nested σ (uT K)`), then `norm (fT v K)` is
a branch of strictly nested labels ending in the leaf `S_w ∪ {v}` — dominating the plan's branch `pathSubtree v chain M`
for some `(chain, M) ∈ allChains σ N`.  (The plan's runs carry the sizes of their *labels*, the real ones are larger.)
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## sequences dominating a singleton -/

/-! ## induction principle for `FT` -/


theorem pathSubtree_nil (v : ℕ) (M : Finset ℕ) : pathSubtree v [] M = CT.node (insert v M) [M.card + 1] [] := rfl

theorem pathSubtree_cons (v : ℕ) (X : Finset ℕ) (r : List (Finset ℕ)) (M : Finset ℕ) :
    pathSubtree v (X :: r) M = CT.node X [X.card] [pathSubtree v r M] := rfl

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.IntroPrefix` -/

/-!
# Prefixing a run with an exact chain (work package C4, part 8)

If the run `k = node S yk kk` has the same label as its (single non-junk) parent node of size `s`, the normal form
merges them into one run whose sequence is `typical (s ++ yk)`.  The options of `k`, and the options that end exactly at
the junction, lift *syntactically* to the options of the *exact* run `k' = node S (s ++ yk) kk` (cut indices shift by
`|s|`); `IR_mono` then moves them to the typical run.

* `winR_prefix`   — parent flagged, `W` continues into `k`  (`r ↦ preC (plus1 s) r`);
* `winR_end`      — parent flagged, `W` ends at the junction;
* `wtopR_wrap`    — parent unflagged, `W` starts at the root of `k`  (`r ↦ node S s [r]`);
* `IR_prefix`     — parent unflagged, any option of `k`;
* `attR_junction` — parent unflagged, a new branch hangs at the parent node.
-/

/-! ### `Lax689794Proofs.Chars.IntroSetup` -/

/-!
# Set-up for the main induction of `char_intro_dom` (work package C4, part 9)

The source `a = norm (uT P)` and the target `T = norm (fT v P)` of a flagged profile tree `P = node S e w ks` are both
`normF` of a list of kids obtained from the kept kids; on the source side the kept kids are sorted by key
(`order`).  Shapes of `a`: *non-merge* (`node S [e] (order.map gA)`) or *merge* (a single kept kid with the same label).
-/

/-! ## comparing normal forms up to a permutation -/

end SourceModule33

-- Lax689794Proofs.Chars.MergeIface
section SourceModule34

/-! ### `Lax689794Proofs.Seq.RingRealise` -/

/-!
# Realising a typical ring sum on exact sequences (S1)

`ringTyp (τ a) (τ b)` is computed from the *typical* forms; every element `d` of it is realised, up to
`≺`, by a genuine element `c ∈ a ⊕ b` of the exact sequences: `τ c ≺ d`.  This is
Lemma 3.13 applied to `a ≡ τ a`, `b ≡ τ b` (compare `ringTyp_cover_right`).
-/

/-! ### `Lax689794Proofs.Chars.MergeAR` -/

/-!
# `mergeAR`: existence and unfolding (C3, realisation of the join)

* `F3`, `F4` — aligned lists;
* `joinC_inv`, `joinKids_F3` — inversion of `joinC`;
* `mergeKids_F4`, `mergeAR_inv` — unfolding of `mergeAR = some`;
* `mergeAR_exists` — the merge succeeds for every option `c ∈ joinC …` of two analyses with non-empty chains.
-/

/-! ## aligned lists -/

/-! ## inversion of `joinC` -/

/-! ## unfolding `mergeAR` -/

/-! ## existence of the merge -/

/-! ### `Lax689794Proofs.Chars.MergeBasic` -/

/-!
# Chains of an analysis as trees: indexing, local `Conn` facts, and the generic step for a merged node (C3)

* `cbag`, `cjunk`, `succL` — the `i`-th node of a chain `n` with tail `K`: its bag, its junk, and what hangs below it;
* `chainToRT_drop` — `chainToRT (n.drop i) K = node (cbag n i) (cjunk n i ++ succL n K i)`;
* `local_facts` — the local `Conn` conditions at the `i`-th node;
* `conn_merged_node` — the *generic step*: the `Conn` condition of a node whose bag is the union of an `A`-bag and a
  `B`-bag, given the local facts of both sides and of the successors.
-/

/-! ## indexing a chain -/

/-! ## local `Conn` facts -/

/-! ## vertices along a chain -/

/-! ## the generic step for a merged node -/

/-! ## aligned lists -/

/-! ### `Lax689794Proofs.Chars.MergeSide` -/

/-!
# One side of a merged chain (C3)

`PA n K i b` is the set of vertices below and at the `i`-th node of the chain `n` with tail `K` (the junk of the
node itself only if `b`).  The *side lemmas* describe how it changes when the merged path moves from the `i`-th to
the `i'`-th node of this side (`i' = i` or `i' = i + 1`); they are used for both sides of the merge.
-/

/-! ## the `B`-vertices of a side -/

/-! ### `Lax689794Proofs.Chars.MergeConn` -/

/-!
# `Conn` of a merged chain (C3)

The interface `MergeI KM KA KB` says that the tree `KM` is a merge of `KA` and `KB`: it is connected, its vertices and
root bag are the unions, and every bag of `KA`, `KB` is contained in a bag of `KM`.  `MergeCtx` collects the
hypotheses on the two chains and the merged kid trees; `chain_claim` proves the interface for the merged chain by
induction along the lattice path.
-/

/-! ## small helpers -/

/-! ## the induction along the path -/

/-! ### `Lax689794Proofs.Chars.MergeIface` -/

section

/-!
# The interface of a merged run (C3)

`merge_interface`: if `mergeAR A A' c = some M` for two canonical analyses `A`, `A'` of tree decompositions of graphs on
`Ua`, `Ub` with `Ua ∩ Ub = B` and `c` a join option of their characteristics, then `M.toRT` is connected, has the
union of the vertex sets and root bags, and contains (a superset of) every bag of `A.toRT` and `A'.toRT`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## vertices and bags of a chain -/

theorem verts_chainToRT_cons (a : CNode) (r : List CNode) (K : List RT) (x : ℕ) :
    x ∈ (AR.chainToRT (a :: r) K).verts ↔
      x ∈ a.bag ∨ (∃ J ∈ a.junk, x ∈ J.verts) ∨ x ∈ (AR.chainToRT r K).verts := by
  cases r with
  | nil =>
    rw [AR.chainToRT, RT.verts_node, AR.chainToRT, RT.verts_node]
    simp only [List.mem_append, Finset.notMem_empty, false_or]
    constructor
    · rintro (h | ⟨k, hk | hk, hx⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨k, hk, hx⟩)
      · exact Or.inr (Or.inr ⟨k, hk, hx⟩)
    · rintro (h | ⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, Or.inl hk, hx⟩
      · exact Or.inr ⟨k, Or.inr hk, hx⟩
  | cons b r =>
    rw [AR.chainToRT, RT.verts_node]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | ⟨k, hk | rfl, hx⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨k, hk, hx⟩)
      · exact Or.inr (Or.inr hx)
    · rintro (h | ⟨k, hk, hx⟩ | hx)
      · exact Or.inl h
      · exact Or.inr ⟨k, Or.inl hk, hx⟩
      · exact Or.inr ⟨_, Or.inr rfl, hx⟩

theorem mem_verts_chainToRT (K : List RT) : ∀ (n : List CNode) (x : ℕ),
    x ∈ (AR.chainToRT n K).verts ↔ (∃ y ∈ n, x ∈ y.bag) ∨ (∃ y ∈ n, ∃ J ∈ y.junk, x ∈ J.verts) ∨
      ∃ K' ∈ K, x ∈ K'.verts := by
  intro n
  induction n with
  | nil => intro x; simp [AR.chainToRT, RT.verts_node]
  | cons a r ih =>
    intro x
    rw [verts_chainToRT_cons, ih x]
    constructor
    · rintro (h | ⟨J, hJ, hx⟩ | ⟨y, hy, hxy⟩ | ⟨y, hy, hx⟩ | h)
      · exact Or.inl ⟨a, List.mem_cons_self, h⟩
      · exact Or.inr (Or.inl ⟨a, List.mem_cons_self, J, hJ, hx⟩)
      · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
      · obtain ⟨J, hJ, hxJ⟩ := hx
        exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, J, hJ, hxJ⟩)
      · exact Or.inr (Or.inr h)
    · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, J, hJ, hxJ⟩ | h)
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inl hxy
        · exact Or.inr (Or.inr (Or.inl ⟨y, hy, hxy⟩))
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inr (Or.inl ⟨J, hJ, hxJ⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, J, hJ, hxJ⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ## `B`-vertices of the profile and the analysis -/

/-! ## the joined runs have the same labels -/

/-! ## the package of an analysis of a tree decomposition -/

/-! ## the merged run -/

end Lax689794Proofs.Chars

end

end SourceModule34

-- Lax689794Proofs.Chars.RealizeWinClaim
section SourceModule36

/-! ### `Lax689794Proofs.Chars.IntroWitness` -/

section

/-!
# The witnesses of a typical sequence (work package C4, part 2)

`witnesses a` (`Chars/Alg.lean`) runs the stack algorithm of `Seq.push` on pairs `(value, index)`.
`witnesses_spec`: the indices are strictly increasing, in range, and read off exactly `typical a`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-- The values of `wpush` are `push` of the values. -/
theorem wpush_map_fst : ∀ (st : List (ℕ × ℕ)) (y j : ℕ),
    (wpush st y j).map Prod.fst = push (st.map Prod.fst) y := by
  intro st y j
  induction st with
  | nil => simp [wpush, push, cut]
  | cons p t ih =>
    obtain ⟨x, i⟩ := p
    simp only [wpush, List.map_cons, push, cut]
    by_cases h : t.all (fun z => decide (InR z.1 x y)) = true
    · have h' : ∀ z ∈ t.map Prod.fst, InR z x y := by
        intro z hz
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
        have := List.all_eq_true.1 h p hp
        simpa using this
      rw [h, if_pos h']
      by_cases hte : t = [] ∧ x = y
      · obtain ⟨rfl, rfl⟩ := hte
        simp
      · have h2 : ¬ (t.isEmpty = true ∧ decide (x = y) = true) := by
          intro hh
          apply hte
          exact ⟨List.isEmpty_iff.1 hh.1, by simpa using hh.2⟩
        have h3 : ¬ (t.map Prod.fst = [] ∧ x = y) := by
          intro hh; apply hte
          exact ⟨by simpa using hh.1, hh.2⟩
        rw [if_neg h3]
        simp only [Bool.and_eq_true] at *
        rw [if_neg h2]
        simp
    · have h' : ¬ ∀ z ∈ t.map Prod.fst, InR z x y := by
        intro hh
        apply h
        rw [List.all_eq_true]
        intro p hp
        simpa using hh p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
      rw [if_neg h', if_neg (by simpa using h)]
      have := ih
      simp only [push] at this
      simp [this]

/-- Every pair of `wpush` is an old pair or the new one. -/
theorem mem_wpush : ∀ (st : List (ℕ × ℕ)) (y j : ℕ), ∀ p ∈ wpush st y j, p ∈ st ∨ p = (y, j) := by
  intro st y j
  induction st with
  | nil => intro p hp; simp [wpush] at hp; exact Or.inr hp
  | cons q t ih =>
    obtain ⟨x, i⟩ := q
    intro p hp
    simp only [wpush] at hp
    split_ifs at hp with h1 h2
    · simp at hp; exact Or.inl (by simp [hp])
    · simp at hp
      rcases hp with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr rfl
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inl (by simp)
      · rcases ih p hp with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr h

theorem witnessesAux_map_fst : ∀ (a : List ℕ) (j : ℕ) (st : List (ℕ × ℕ)),
    (witnessesAux j st a).map Prod.fst = a.foldl push (st.map Prod.fst) := by
  intro a
  induction a with
  | nil => intro j st; simp [witnessesAux]
  | cons y a ih =>
    intro j st
    simp only [witnessesAux, List.foldl_cons]
    rw [ih, wpush_map_fst]

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeSeq` -/

section

/-!
# The witnesses cover the exact sequence (work package C5, part 1: sequences)

`witnesses a` (`Chars/Alg.lean`) runs the stack algorithm of `Seq.push` on pairs `(value, index)`.  Here we prove the
*covering property* of the final stack, which is what makes the cuts of `applyPlan` correct:

* `WInv pre st`: the stack `st` (pairs `(value, index)`) after processing `pre` has strictly increasing indices reading
  entries of `pre`, starts at index `0`, every entry of `pre` strictly between two consecutive stack indices lies in the
  interval spanned by their values, and every entry after the last stack index equals its value;
* `witnesses_cover`: the consequences for `w = witnesses a`, `y = typical a` (the three facts `F1`, `F2`, `F3` below).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## intervals -/

theorem InR_of_range {z a b x y : ℕ} (h : InR z a b) (ha : InR a x y) (hb : InR b x y) : InR z x y := by
  unfold InR at *; omega

/-! ## the invariant of the stack of pairs -/

/-- Entries strictly between two consecutive stack indices lie between their values. -/
def GapRel (pre : List ℕ) (p q : ℕ × ℕ) : Prop :=
  ∀ j, p.2 < j → j < q.2 → InR (pre.getD j 0) p.1 q.1

structure WCore (pre : List ℕ) (st : List (ℕ × ℕ)) : Prop where
  vals : ∀ p ∈ st, p.2 < pre.length ∧ pre.getD p.2 0 = p.1
  inc : (st.map Prod.snd).Pairwise (· < ·)
  gap : st.IsChain (GapRel pre)
  tail : ∀ p ∈ st.getLast?, ∀ j, p.2 < j → j < pre.length → pre.getD j 0 = p.1

theorem WCore.nil (pre : List ℕ) : WCore pre [] :=
  ⟨by simp, by simp, List.IsChain.nil, by simp⟩

/-- Everything above the head lies in the interval `[X, y]`, given that the values do. -/
theorem above_range (pre : List ℕ) {X y : ℕ} : ∀ (t : List (ℕ × ℕ)) (x i : ℕ),
    ((x, i) :: t).IsChain (GapRel pre) →
    (∀ p ∈ ((x, i) :: t).getLast?, ∀ j, p.2 < j → j < pre.length → pre.getD j 0 = p.1) →
    (∀ p ∈ t, p.2 < pre.length ∧ pre.getD p.2 0 = p.1) → InR x X y →
    (∀ z ∈ t, InR z.1 X y) → ∀ j, i < j → j < pre.length → InR (pre.getD j 0) X y := by
  intro t
  induction t with
  | nil =>
    intro x i _ htail _ hx _ j hij hjl
    have := htail (x, i) (by simp) j hij hjl
    simp only at this
    rw [this]; exact hx
  | cons q t ih =>
    obtain ⟨x1, i1⟩ := q
    intro x i hg htail hvals hx hin j hij hjl
    rw [List.isChain_cons] at hg
    obtain ⟨hg1, hg2⟩ := hg
    have hrel : GapRel pre (x, i) (x1, i1) := hg1 (x1, i1) (by simp)
    have hx1 : InR x1 X y := hin (x1, i1) (by simp)
    have hv1 := hvals (x1, i1) (by simp)
    rcases lt_trichotomy j i1 with h | h | h
    · have := hrel j hij h
      exact InR_of_range this hx hx1
    · subst h
      rw [hv1.2]; exact hx1
    · have htail' : ∀ p ∈ ((x1, i1) :: t).getLast?, ∀ j, p.2 < j → j < pre.length → pre.getD j 0 = p.1 := by
        intro p hp
        apply htail p
        simpa using hp
      exact ih x1 i1 hg2 htail' (fun p hp => hvals p (by simp [hp])) hx1
        (fun z hz => hin z (by simp [hz])) j h hjl

/-! ## `wpush` preserves the invariant -/

theorem wpush_head (t : List (ℕ × ℕ)) (x i y j : ℕ) : ∀ p ∈ (wpush ((x, i) :: t) y j).head?, p = (x, i) := by
  intro p hp
  simp only [wpush] at hp
  split_ifs at hp <;> simp_all

theorem wpush_ne (st : List (ℕ × ℕ)) (y j : ℕ) : wpush st y j ≠ [] := by
  cases st with
  | nil => simp [wpush]
  | cons q t =>
    obtain ⟨x, i⟩ := q
    simp only [wpush]
    split_ifs <;> simp

theorem getD_append_single_lt {pre : List ℕ} {y j : ℕ} (hj : j < pre.length) :
    (pre ++ [y]).getD j 0 = pre.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem getD_append_single_eq (pre : List ℕ) (y : ℕ) : (pre ++ [y]).getD pre.length 0 = y := by
  simp [List.getD_eq_getElem?_getD]

theorem WCore.push {pre : List ℕ} (y : ℕ) : ∀ {st : List (ℕ × ℕ)}, WCore pre st →
    WCore (pre ++ [y]) (wpush st y pre.length) := by
  intro st
  induction st with
  | nil =>
    intro h
    simp only [wpush]
    refine ⟨?_, by simp, List.IsChain.singleton _, ?_⟩
    · intro p hp; simp at hp; subst hp; simp [getD_append_single_eq]
    · intro p hp j hj hjl; simp at hp; subst hp; simp at hj hjl; omega
  | cons q t ih =>
    obtain ⟨x, i⟩ := q
    intro h
    have hvals := h.vals
    have hinc := h.inc
    have hgap := h.gap
    have htail := h.tail
    have hi : i < pre.length := (hvals (x, i) (by simp)).1
    have hix : pre.getD i 0 = x := (hvals (x, i) (by simp)).2
    have hlen : (pre ++ [y]).length = pre.length + 1 := by simp
    have hgetD : ∀ j, j < pre.length → (pre ++ [y]).getD j 0 = pre.getD j 0 := fun j hj =>
      getD_append_single_lt hj
    have hgetLast : (pre ++ [y]).getD pre.length 0 = y := getD_append_single_eq pre y
    simp only [wpush]
    by_cases hall : (t.all fun z => decide (InR z.1 x y)) = true
    · have hin : ∀ z ∈ t, InR z.1 x y := by
        intro z hz
        have := List.all_eq_true.1 hall z hz
        simpa using this
      have hrange : ∀ j, i < j → j < pre.length → InR (pre.getD j 0) x y :=
        above_range pre t x i hgap htail (fun p hp => hvals p (by simp [hp])) (InR.left x y) hin
      rw [if_pos hall]
      by_cases hsp : (t.isEmpty && decide (x = y)) = true
      · rw [if_pos hsp]
        have ht : t = [] := by simpa using (Bool.and_eq_true_iff.1 hsp).1
        have hxy : x = y := by simpa using (Bool.and_eq_true_iff.1 hsp).2
        subst ht; subst hxy
        refine ⟨?_, by simp, List.IsChain.singleton _, ?_⟩
        · intro p hp; simp at hp; subst hp
          exact ⟨by omega, by rw [hgetD i hi]; exact hix⟩
        · intro p hp j hj hjl
          simp at hp; subst hp
          simp only at hj
          rw [hlen] at hjl
          by_cases hj' : j < pre.length
          · rw [hgetD j hj']
            exact htail (x, i) (by simp) j hj hj'
          · have : j = pre.length := by omega
            subst this
            rw [hgetLast]
      · rw [if_neg hsp]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨by omega, by rw [hgetD i hi]; exact hix⟩
          · exact ⟨by omega, hgetLast⟩
        · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
            List.pairwise_singleton, and_true]
          simp [hi]
        · rw [List.isChain_cons_cons]
          refine ⟨?_, List.IsChain.singleton _⟩
          intro j hij hjl
          simp only at hij hjl
          rw [hgetD j hjl]
          exact hrange j hij hjl
        · intro p hp j hj hjl
          simp at hp; subst hp
          simp at hj hjl; omega
    · rw [if_neg hall]
      have ht0 : t ≠ [] := by
        rintro rfl; simp at hall
      obtain ⟨q1, t1, rfl⟩ := List.exists_cons_of_ne_nil ht0
      obtain ⟨x1, i1⟩ := q1
      have h' : WCore pre ((x1, i1) :: t1) := by
        refine ⟨fun p hp => hvals p (by simp [hp]), ?_, (List.isChain_cons.1 hgap).2, ?_⟩
        · have hinc' : (i :: (i1 :: t1.map Prod.snd)).Pairwise (· < ·) := hinc
          exact (List.pairwise_cons.1 hinc').2
        · intro p hp
          apply htail p
          simpa [List.getLast?_cons_cons] using hp
      have IH := ih h'
      -- the new tail
      have hne := wpush_ne ((x1, i1) :: t1) y pre.length
      obtain ⟨z0, l0, hl0⟩ := List.exists_cons_of_ne_nil hne
      have hhead : z0 = (x1, i1) := by
        have := wpush_head t1 x1 i1 y pre.length z0 (by rw [hl0]; simp)
        exact this
      have hg1 : GapRel pre (x, i) (x1, i1) := ((List.isChain_cons.1 hgap).1 (x1, i1) (by simp))
      have hinc' : (i :: (i1 :: t1.map Prod.snd)).Pairwise (· < ·) := hinc
      have hi1 : i < i1 := (List.pairwise_cons.1 hinc').1 i1 (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨by omega, by rw [hgetD i hi]; exact hix⟩
        · exact IH.vals p hp
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, IH.inc⟩
        intro b hb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
        rcases mem_wpush ((x1, i1) :: t1) y pre.length p hp with h2 | h2
        · exact (List.pairwise_cons.1 hinc').1 p.2 (List.mem_map.2 ⟨p, h2, rfl⟩)
        · rw [h2]; exact hi
      · rw [List.isChain_cons]
        refine ⟨?_, IH.gap⟩
        intro z hz
        rw [hl0] at hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        subst hz
        rw [hhead]
        intro j hij hjl
        simp only at hij hjl
        rw [hgetD j (by have := (hvals (x1, i1) (by simp)).1; simp only at this; omega)]
        exact hg1 j hij hjl
      · intro p hp
        have : ((x, i) :: wpush ((x1, i1) :: t1) y pre.length).getLast? =
            (wpush ((x1, i1) :: t1) y pre.length).getLast? := by
          rw [hl0]; simp [List.getLast?_cons_cons]
        rw [this] at hp
        exact IH.tail p hp

theorem WCore.witnessesAux : ∀ (a pre : List ℕ) (st : List (ℕ × ℕ)), WCore pre st →
    WCore (pre ++ a) (witnessesAux pre.length st a) := by
  intro a
  induction a with
  | nil => intro pre st h; simpa [Lax689794Proofs.Chars.witnessesAux] using h
  | cons y a ih =>
    intro pre st h
    have := ih (pre ++ [y]) (wpush st y pre.length) (h.push y)
    simp only [Lax689794Proofs.Chars.witnessesAux, List.length_append, List.length_cons, List.length_nil] at this ⊢
    simpa [List.append_assoc] using this

/-! ## blocks of the witnesses and the upper index `ub` -/

section Blocks

variable {m : ℕ} {W Y : ℕ → ℕ}

theorem exists_block (hm : 0 < m) (hW0 : W 0 = 0) (j : ℕ) :
    ∃ f, f < m ∧ W f ≤ j ∧ (f + 1 < m → j < W (f + 1)) := by
  classical
  have hf0 : W (Nat.findGreatest (fun g => W g ≤ j) (m - 1)) ≤ j :=
    Nat.findGreatest_spec (P := fun g => W g ≤ j) (Nat.zero_le _) (by simp [hW0])
  have hfle : Nat.findGreatest (fun g => W g ≤ j) (m - 1) ≤ m - 1 := Nat.findGreatest_le _
  refine ⟨Nat.findGreatest (fun g => W g ≤ j) (m - 1), by omega, hf0, fun h => ?_⟩
  by_contra hcon
  have := Nat.findGreatest_is_greatest (P := fun g => W g ≤ j) (n := m - 1)
    (k := Nat.findGreatest (fun g => W g ≤ j) (m - 1) + 1) (by omega) (by omega)
  exact this (by omega)

/-- The block of `j`: the last index `f` with `W f ≤ j`. -/
noncomputable def blk (m : ℕ) (W : ℕ → ℕ) (j : ℕ) : ℕ :=
  if h : ∃ f, f < m ∧ W f ≤ j ∧ (f + 1 < m → j < W (f + 1)) then Classical.choose h else 0

theorem block_unique (hmono : ∀ f g, f < g → g < m → W f < W g) {j f f' : ℕ}
    (h : f < m ∧ W f ≤ j ∧ (f + 1 < m → j < W (f + 1)))
    (h' : f' < m ∧ W f' ≤ j ∧ (f' + 1 < m → j < W (f' + 1))) : f = f' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h'.1
    have h1 := h.2.2 (by omega)
    have h3 : W (f + 1) ≤ W f' := by
      rcases Nat.eq_or_lt_of_le (show f + 1 ≤ f' by omega) with e | e
      · rw [e]
      · exact (hmono (f + 1) f' e h'.1).le
    have := h'.2.1
    omega
  · have := h.1
    have h1 := h'.2.2 (by omega)
    have h3 : W (f' + 1) ≤ W f := by
      rcases Nat.eq_or_lt_of_le (show f' + 1 ≤ f by omega) with e | e
      · rw [e]
      · exact (hmono (f' + 1) f e h.1).le
    have := h.2.1
    omega

theorem blk_spec (hm : 0 < m) (hW0 : W 0 = 0) (j : ℕ) :
    blk m W j < m ∧ W (blk m W j) ≤ j ∧ (blk m W j + 1 < m → j < W (blk m W j + 1)) := by
  have h := exists_block hm hW0 j
  unfold blk
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem blk_eq (hm : 0 < m) (hW0 : W 0 = 0) (hmono : ∀ f g, f < g → g < m → W f < W g) {j f : ℕ}
    (h : f < m ∧ W f ≤ j ∧ (f + 1 < m → j < W (f + 1))) : blk m W j = f :=
  block_unique hmono (blk_spec hm hW0 j) h

/-- The upper index: `j` is charged to the larger of the two witnesses around it. -/
noncomputable def ub (m : ℕ) (W Y : ℕ → ℕ) (j : ℕ) : ℕ :=
  if W (blk m W j) < j ∧ blk m W j + 1 < m ∧ Y (blk m W j) < Y (blk m W j + 1) then blk m W j + 1 else blk m W j

theorem ub_lt (hm : 0 < m) (hW0 : W 0 = 0) (j : ℕ) : ub m W Y j < m := by
  have h := blk_spec hm hW0 j
  unfold ub
  split_ifs with hc
  · exact hc.2.1
  · exact h.1

theorem ub_wit (hm : 0 < m) (hW0 : W 0 = 0) (hmono : ∀ f g, f < g → g < m → W f < W g) {f : ℕ} (hf : f < m) :
    ub m W Y (W f) = f := by
  have hb : blk m W (W f) = f := blk_eq hm hW0 hmono ⟨hf, le_rfl, fun h => hmono f (f + 1) (by omega) h⟩
  unfold ub
  rw [hb]
  split_ifs with hc
  · exact absurd hc.1 (lt_irrefl _)
  · rfl

theorem ub_gap_rise (hm : 0 < m) (hW0 : W 0 = 0) (hmono : ∀ f g, f < g → g < m → W f < W g) {f j : ℕ}
    (hf : f + 1 < m) (h1 : W f < j) (h2 : j < W (f + 1)) (hr : Y f < Y (f + 1)) : ub m W Y j = f + 1 := by
  have hb : blk m W j = f := blk_eq hm hW0 hmono ⟨by omega, h1.le, fun _ => h2⟩
  unfold ub
  rw [hb, if_pos ⟨h1, hf, hr⟩]

theorem ub_gap_fall (hm : 0 < m) (hW0 : W 0 = 0) (hmono : ∀ f g, f < g → g < m → W f < W g) {f j : ℕ}
    (hf : f < m) (h1 : W f ≤ j) (h2 : f + 1 < m → j < W (f + 1)) (hr : ¬ (Y f < Y (f + 1))) :
    ub m W Y j = f := by
  have hb : blk m W j = f := blk_eq hm hW0 hmono ⟨hf, h1, h2⟩
  unfold ub
  rw [hb, if_neg]
  rintro ⟨-, -, h⟩
  exact hr h

theorem ub_last (hm : 0 < m) (hW0 : W 0 = 0) (hmono : ∀ f g, f < g → g < m → W f < W g) {j : ℕ}
    (h1 : W (m - 1) ≤ j) : ub m W Y j = m - 1 := by
  have hb : blk m W j = m - 1 := blk_eq hm hW0 hmono ⟨by omega, h1, fun h => by omega⟩
  unfold ub
  rw [hb, if_neg]
  rintro ⟨-, h, -⟩
  omega

/-- The step property of `ub`. -/
theorem ub_step (hm : 0 < m) (hW0 : W 0 = 0) (hmono : ∀ f g, f < g → g < m → W f < W g) (j : ℕ) :
    ub m W Y j ≤ ub m W Y (j + 1) ∧ ub m W Y (j + 1) ≤ ub m W Y j + 1 := by
  obtain ⟨hb1, hb2, hb3⟩ := blk_spec hm hW0 j
  set b := blk m W j with hb
  by_cases hnext : b + 1 < m ∧ W (b + 1) = j + 1
  · -- `j + 1` is a witness
    have e : ub m W Y (j + 1) = b + 1 := by
      rw [← hnext.2]; exact ub_wit hm hW0 hmono hnext.1
    rw [e]
    have : ub m W Y j ≤ b + 1 := by
      unfold ub; rw [← hb]; split_ifs <;> omega
    have : b ≤ ub m W Y j := by
      unfold ub; rw [← hb]; split_ifs <;> omega
    omega
  · -- same block
    have hb' : blk m W (j + 1) = b := by
      apply blk_eq hm hW0 hmono
      refine ⟨hb1, by omega, fun h => ?_⟩
      have := hb3 h
      by_contra hcon
      apply hnext
      exact ⟨h, by omega⟩
    have hu : ∀ i, ub m W Y i = if W (blk m W i) < i ∧ blk m W i + 1 < m ∧ Y (blk m W i) < Y (blk m W i + 1)
        then blk m W i + 1 else blk m W i := fun i => rfl
    rw [hu j, hu (j + 1), hb', ← hb]
    split_ifs <;> omega

end Blocks

/-! ## segments of `s` are dominated by the corresponding window of `y` -/

theorem slice_cons {y : List ℕ} {i n : ℕ} (hi : i < n + 1) (hn : n < y.length) :
    (y.take (n + 1)).drop i = y.getD i 0 :: (y.take (n + 1)).drop (i + 1) := by
  have h1 : i < (y.take (n + 1)).length := by simp; omega
  rw [List.drop_eq_getElem_cons h1]
  congr 1
  · rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem ext_of_idx (y : List ℕ) (u : ℕ → ℕ) : ∀ (n p : ℕ), (∀ j, p ≤ j → j ≤ p + n → u j < y.length) →
    (∀ j, p ≤ j → j < p + n → u j ≤ u (j + 1) ∧ u (j + 1) ≤ u j + 1) →
    u p ≤ u (p + n) ∧
      Ext ((y.take (u (p + n) + 1)).drop (u p)) ((List.range' p (n + 1)).map (fun j => y.getD (u j) 0)) := by
  intro n
  induction n with
  | zero =>
    intro p hlt _
    have hp := hlt p le_rfl (by omega)
    refine ⟨le_rfl, ?_⟩
    simp only [Nat.add_zero, List.range'_one, List.map_cons, List.map_nil]
    rw [slice_cons (by omega) hp]
    have : (y.take (u p + 1)).drop (u p + 1) = [] := by simp
    rw [this]
    exact Ext.refl _
  | succ n ih =>
    intro p hlt hst
    have hstep := hst p le_rfl (by omega)
    obtain ⟨hle, hext⟩ := ih (p + 1) (fun j h1 h2 => hlt j (by omega) (by omega))
      (fun j h1 h2 => hst j (by omega) (by omega))
    have e : p + 1 + n = p + (n + 1) := by omega
    rw [e] at hle hext
    have hup : u (p + (n + 1)) < y.length := hlt _ (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    rw [List.range'_succ, List.map_cons]
    have hi : u p < u (p + (n + 1)) + 1 := by omega
    rw [slice_cons hi hup]
    rw [ext_cons_cons]
    refine ⟨rfl, ?_⟩
    rcases Nat.eq_or_lt_of_le hstep.1 with h | h
    · left
      rw [← slice_cons hi hup]
      rw [h]; exact hext
    · right
      have : u (p + 1) = u p + 1 := by omega
      rw [this] at hext
      exact hext

theorem seg_eq_map (s : List ℕ) {p q : ℕ} (hpq : p ≤ q) (hq : q < s.length) :
    (s.drop p).take (q + 1 - p) = (List.range' p (q + 1 - p)).map (fun j => s.getD j 0) := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.length_take, List.length_drop, List.length_map, List.length_range'] at h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range',
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    simp [Nat.add_comm, Nat.one_mul]

theorem seg_dom (s y : List ℕ) (u : ℕ → ℕ)
    (h1 : ∀ j, j < s.length → s.getD j 0 ≤ y.getD (u j) 0 ∧ u j < y.length)
    (h2 : ∀ j, j + 1 < s.length → u j ≤ u (j + 1) ∧ u (j + 1) ≤ u j + 1) :
    ∀ p q, p ≤ q → q < s.length →
      Dom (typical ((s.drop p).take (q + 1 - p))) ((y.take (u q + 1)).drop (u p)) := by
  intro p q hpq hq
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hpq
  obtain ⟨hle, hext⟩ := ext_of_idx y u n p (fun j hj hj' => (h1 j (by omega)).2)
    (fun j hj hj' => h2 j (by omega))
  refine Dom.trans (domEquiv_typical _).1 ?_
  refine ⟨_, _, Ext.refl _, hext, ?_⟩
  rw [seg_eq_map s (by omega) hq]
  have : p + n + 1 - p = n + 1 := by omega
  rw [this]
  rw [LeSeq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.2
  intro j hj
  rw [List.mem_range'_1] at hj
  exact (h1 j (by omega)).1

/-! ## the covering property of `witnesses a` -/

theorem head_witnessesAux (a : List ℕ) : ∀ (j : ℕ) (st : List (ℕ × ℕ)) (p : ℕ × ℕ), st.head? = some p →
    (witnessesAux j st a).head? = some p := by
  induction a with
  | nil => intro j st p h; simpa [Lax689794Proofs.Chars.witnessesAux] using h
  | cons y a ih =>
    intro j st p h
    simp only [Lax689794Proofs.Chars.witnessesAux]
    apply ih
    obtain ⟨q, t, rfl⟩ : ∃ q t, st = q :: t := by
      cases st with
      | nil => simp at h
      | cons q t => exact ⟨q, t, rfl⟩
    obtain ⟨x, i⟩ := q
    have := wpush_head t x i y j
    have hne := wpush_ne ((x, i) :: t) y j
    obtain ⟨z0, l0, hl0⟩ := List.exists_cons_of_ne_nil hne
    have hz : z0 = (x, i) := this z0 (by rw [hl0]; simp)
    rw [hl0, hz]
    simp at h
    simp [h]

theorem witnessesAux_zero_cons (y0 : ℕ) (a' : List ℕ) :
    witnessesAux 0 [] (y0 :: a') = witnessesAux 1 [(y0, 0)] a' := by
  simp [Lax689794Proofs.Chars.witnessesAux, wpush]

theorem witnessesAux_head0 (y0 : ℕ) (a' : List ℕ) :
    (witnessesAux 0 [] (y0 :: a')).head? = some (y0, 0) := by
  rw [witnessesAux_zero_cons]
  exact head_witnessesAux a' 1 [(y0, 0)] (y0, 0) (by simp)

structure WCover (a w y : List ℕ) : Prop where
  len : w.length = y.length
  pos : a ≠ [] → 0 < w.length
  wit : ∀ f, f < w.length → w.getD f 0 < a.length ∧ a.getD (w.getD f 0) 0 = y.getD f 0
  mono : ∀ f g, f < g → g < w.length → w.getD f 0 < w.getD g 0
  w0 : a ≠ [] → w.getD 0 0 = 0
  gap : ∀ f, f + 1 < w.length → ∀ j, w.getD f 0 < j → j < w.getD (f + 1) 0 →
    InR (a.getD j 0) (y.getD f 0) (y.getD (f + 1) 0)
  tail : ∀ j, w.getD (w.length - 1) 0 < j → j < a.length → a.getD j 0 = y.getD (w.length - 1) 0

theorem witnesses_cover (a : List ℕ) : WCover a (witnesses a) (typical a) := by
  set st := witnessesAux 0 [] a with hst
  have hcore : WCore ([] ++ a) st := WCore.witnessesAux a [] [] (WCore.nil [])
  simp only [List.nil_append] at hcore
  have hw : witnesses a = st.map Prod.snd := rfl
  have hy : typical a = st.map Prod.fst := by
    have := witnessesAux_map_fst a 0 []
    simp only [List.map_nil] at this
    rw [← hst] at this
    exact this.symm
  have hlen : (witnesses a).length = (typical a).length := by rw [hw, hy]; simp
  have hgetw : ∀ f (hf : f < st.length), (witnesses a).getD f 0 = (st[f]'hf).2 := by
    intro f hf
    rw [hw, List.getD_eq_getElem?_getD]
    simp [hf]
  have hgety : ∀ f (hf : f < st.length), (typical a).getD f 0 = (st[f]'hf).1 := by
    intro f hf
    rw [hy, List.getD_eq_getElem?_getD]
    simp [hf]
  have hlenst : (witnesses a).length = st.length := by rw [hw]; simp
  have hstne : a ≠ [] → st ≠ [] := by
    intro ha
    obtain ⟨y0, a', rfl⟩ := List.exists_cons_of_ne_nil ha
    have hh := witnessesAux_head0 y0 a'
    intro h
    rw [hst] at h
    rw [h] at hh; simp at hh
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha
    rw [hlenst]; exact List.length_pos_of_ne_nil (hstne ha)
  · intro f hf
    have hf' : f < st.length := by omega
    have hv := hcore.vals (st[f]) (List.getElem_mem hf')
    rw [hgetw f hf', hgety f hf']
    exact ⟨hv.1, hv.2⟩
  · intro f g hfg hg
    have hg' : g < st.length := by omega
    have := hcore.inc
    rw [List.pairwise_iff_getElem] at this
    rw [hgetw f (by omega), hgetw g hg']
    have h := this f g (by simpa using (by omega : f < st.length)) (by simpa using hg') hfg
    rw [List.getElem_map, List.getElem_map] at h
    exact h
  · intro ha
    obtain ⟨y0, a', rfl⟩ := List.exists_cons_of_ne_nil ha
    have hh := witnessesAux_head0 y0 a'
    rw [hw]
    obtain ⟨z0, l0, hl0⟩ : ∃ z0 l0, st = z0 :: l0 := by
      cases h : st with
      | nil => rw [hst] at h; rw [h] at hh; simp at hh
      | cons z l => exact ⟨z, l, rfl⟩
    rw [hst] at hl0
    rw [hl0] at hh
    simp at hh
    subst hh
    rw [hst, hl0]
    simp
  · intro f hf j h1 h2
    have hf' : f + 1 < st.length := by omega
    have hch := hcore.gap
    rw [List.isChain_iff_getElem] at hch
    have := hch f hf' j (by rw [hgetw f (by omega)] at h1; simpa using h1)
      (by rw [hgetw (f + 1) hf'] at h2; simpa using h2)
    rw [hgety f (by omega), hgety (f + 1) hf']
    simpa using this
  · intro j h1 h2
    have ha : a ≠ [] := by rintro rfl; simp at h2
    have hne := hstne ha
    have hl : st.length - 1 < st.length := by have := List.length_pos_of_ne_nil hne; omega
    have := hcore.tail (st[st.length - 1]) (by
      simp [List.getLast?_eq_getElem?, hl])
    rw [hlenst] at h1 ⊢
    rw [hgetw _ hl] at h1
    rw [hgety _ hl]
    simpa using this j (by simpa using h1) (by simpa using h2)

/-! ## the index map of a sequence and its witnesses -/

/-- The `f`-th witness / typical entry of `a`. -/
def Wf (a : List ℕ) (f : ℕ) : ℕ := (witnesses a).getD f 0

def Yf (a : List ℕ) (f : ℕ) : ℕ := (typical a).getD f 0

/-- `ubA a j`: the (upper) index of `typical a` charged for the position `j` of `a`. -/
noncomputable def ubA (a : List ℕ) (j : ℕ) : ℕ := ub (witnesses a).length (Wf a) (Yf a) j

section UbA

variable {a : List ℕ}

theorem ubA_facts (ha : a ≠ []) :
    (∀ j, j < a.length → a.getD j 0 ≤ (typical a).getD (ubA a j) 0 ∧ ubA a j < (typical a).length) ∧
    (∀ j, j + 1 < a.length → ubA a j ≤ ubA a (j + 1) ∧ ubA a (j + 1) ≤ ubA a j + 1) := by
  have C := witnesses_cover a
  have hm := C.pos ha
  have hW0 : Wf a 0 = 0 := C.w0 ha
  have hmono : ∀ f g, f < g → g < (witnesses a).length → Wf a f < Wf a g := C.mono
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun j _ => ub_step (W := Wf a) (Y := Yf a) hm hW0 hmono j⟩
  · obtain ⟨hb1, hb2, hb3⟩ := blk_spec (W := Wf a) hm hW0 j
    unfold ubA ub
    set b := blk (witnesses a).length (Wf a) j with hb
    by_cases hlt : Wf a b < j
    · by_cases hb' : b + 1 < (witnesses a).length
      · have hg := C.gap b hb' j hlt (hb3 hb')
        by_cases hr : Yf a b < Yf a (b + 1)
        · rw [if_pos ⟨hlt, hb', hr⟩]
          unfold InR at hg; unfold Yf at hr; omega
        · rw [if_neg (by rintro ⟨-, -, h⟩; exact hr h)]
          unfold InR at hg; unfold Yf at hr; omega
      · rw [if_neg (by rintro ⟨-, h, -⟩; exact hb' h)]
        have hbm : b = (witnesses a).length - 1 := by omega
        have := C.tail j (by rw [← hbm]; exact hlt) hj
        rw [hbm]; exact this.le
    · have hle : Wf a b = j := by omega
      rw [if_neg (by rintro ⟨h, -, -⟩; exact hlt h)]
      have := (C.wit b hb1).2
      rw [← hle]
      exact this.le
  · have hu := ub_lt (W := Wf a) (Y := Yf a) hm hW0 j
    unfold ubA
    rw [← C.len] at *
    exact hu

theorem ubA_zero (ha : a ≠ []) : ubA a 0 = 0 := by
  have C := witnesses_cover a
  have hm := C.pos ha
  have hW0 : Wf a 0 = 0 := C.w0 ha
  have := ub_wit (W := Wf a) (Y := Yf a) hm hW0 C.mono hm
  unfold ubA
  rw [hW0] at this; exact this

theorem ubA_wit (ha : a ≠ []) {f : ℕ} (hf : f < (witnesses a).length) : ubA a (Wf a f) = f := by
  have C := witnesses_cover a
  exact ub_wit (W := Wf a) (Y := Yf a) (C.pos ha) (C.w0 ha) C.mono hf

theorem ubA_last (ha : a ≠ []) : ubA a (a.length - 1) = (witnesses a).length - 1 := by
  have C := witnesses_cover a
  have hm := C.pos ha
  have h1 := (C.wit ((witnesses a).length - 1) (by omega)).1
  exact ub_last (W := Wf a) (Y := Yf a) hm (C.w0 ha) C.mono (by
    show Wf a _ ≤ _
    unfold Wf; omega)

/-- The position of the last entry of the left part of a cut of the second type after `f`. -/
def leftEnd2 (a : List ℕ) (f : ℕ) : ℕ :=
  if Yf a f < Yf a (f + 1) then Wf a f else Wf a (f + 1) - 1

theorem ubA_leftEnd2 (ha : a ≠ []) {f : ℕ} (hf : f + 1 < (witnesses a).length) :
    ubA a (leftEnd2 a f) = f ∧ ubA a (leftEnd2 a f + 1) = f + 1 := by
  have C := witnesses_cover a
  have hm := C.pos ha
  have hW0 : Wf a 0 = 0 := C.w0 ha
  have hmono : ∀ f g, f < g → g < (witnesses a).length → Wf a f < Wf a g := C.mono
  have hlt := hmono f (f + 1) (by omega) hf
  unfold leftEnd2
  by_cases hr : Yf a f < Yf a (f + 1)
  · rw [if_pos hr]
    refine ⟨ubA_wit ha (by omega), ?_⟩
    rcases Nat.eq_or_lt_of_le (show Wf a f + 1 ≤ Wf a (f + 1) by omega) with e | e
    · rw [e]; exact ubA_wit ha hf
    · exact ub_gap_rise (W := Wf a) (Y := Yf a) hm hW0 hmono hf (by omega) e hr
  · rw [if_neg hr]
    have hpos : 0 < Wf a (f + 1) := by omega
    constructor
    · exact ub_gap_fall (W := Wf a) (Y := Yf a) hm hW0 hmono (by omega) (by omega)
        (fun _ => by omega) hr
    · have : Wf a (f + 1) - 1 + 1 = Wf a (f + 1) := by omega
      rw [this]; exact ubA_wit ha hf

end UbA

/-! ## cuts in coordinates -/

/-- The cut is valid for `y = typical s`. -/
def CT.Cut.Valid (m : ℕ) : Cut → Prop
  | .t1 f => f < m
  | .t2 f => f + 1 < m

/-- The left part of a cut of `s` is `s.take (cA s c)`. -/
def cA (s : List ℕ) : Cut → ℕ
  | .t1 f => Wf s f + 1
  | .t2 f => leftEnd2 s f + 1

/-- The right part of a cut of `s` is `s.drop (cB s c)`. -/
def cB (s : List ℕ) : Cut → ℕ
  | .t1 f => Wf s f
  | .t2 f => leftEnd2 s f + 1

/-- The window of `y` matching the right part starts at `cLo c`. -/
def cLo : Cut → ℕ
  | .t1 f => f
  | .t2 f => f + 1

/-- The window of `y` matching the left part ends at `cHi c`. -/
def cHi : Cut → ℕ
  | .t1 f => f
  | .t2 f => f

section CutCoords

variable {s : List ℕ}

theorem Wf_lt (hs : s ≠ []) {f : ℕ} (hf : f < (witnesses s).length) : Wf s f < s.length :=
  ((witnesses_cover s).wit f hf).1

theorem cA_pos (c : Cut) : 1 ≤ cA s c := by cases c <;> simp [cA]

theorem cB_le_cA (c : Cut) : cB s c ≤ cA s c ∧ cA s c ≤ cB s c + 1 := by
  cases c <;> simp [cA, cB]

theorem leftEnd2_bounds (hs : s ≠ []) {f : ℕ} (hf : f + 1 < (witnesses s).length) :
    Wf s f ≤ leftEnd2 s f ∧ leftEnd2 s f + 1 ≤ Wf s (f + 1) := by
  have C := witnesses_cover s
  have hlt : Wf s f < Wf s (f + 1) := C.mono f (f + 1) (by omega) hf
  unfold leftEnd2
  split_ifs <;> omega

theorem cA_le (hs : s ≠ []) {c : Cut} (hc : c.Valid (witnesses s).length) : cA s c ≤ s.length := by
  cases c with
  | t1 f =>
    have := Wf_lt hs (f := f) hc; simp only [cA]; omega
  | t2 f =>
    have h1 := Wf_lt hs (f := f + 1) hc
    have h2 := leftEnd2_bounds hs hc
    simp only [cA]; omega

theorem cB_lt (hs : s ≠ []) {c : Cut} (hc : c.Valid (witnesses s).length) : cB s c < s.length := by
  cases c with
  | t1 f =>
    have := Wf_lt hs (f := f) hc; simp only [cB]; omega
  | t2 f =>
    have h1 := Wf_lt hs (f := f + 1) hc
    have h2 := leftEnd2_bounds hs hc
    simp only [cB]; omega

theorem ub_cB (hs : s ≠ []) {c : Cut} (hc : c.Valid (witnesses s).length) : ubA s (cB s c) = cLo c := by
  cases c with
  | t1 f => exact ubA_wit hs hc
  | t2 f => exact (ubA_leftEnd2 hs hc).2

theorem ub_cA (hs : s ≠ []) {c : Cut} (hc : c.Valid (witnesses s).length) : ubA s (cA s c - 1) = cHi c := by
  cases c with
  | t1 f =>
    show ubA s (Wf s f + 1 - 1) = f
    rw [Nat.add_sub_cancel]; exact ubA_wit hs hc
  | t2 f =>
    show ubA s (leftEnd2 s f + 1 - 1) = f
    rw [Nat.add_sub_cancel]; exact (ubA_leftEnd2 hs hc).1

/-- The left part of a cut. -/
theorem dom_left (hs : s ≠ []) {c : Cut} (hc : c.Valid (witnesses s).length) :
    Dom (typical (s.take (cA s c))) ((typical s).take (cHi c + 1)) := by
  have hF := ubA_facts hs
  have h := seg_dom s (typical s) (ubA s) hF.1 hF.2 0 (cA s c - 1) (Nat.zero_le _)
    (by have := cA_le hs hc; have := cA_pos (s := s) c; omega)
  rw [ubA_zero hs, ub_cA hs hc] at h
  have e : cA s c - 1 + 1 - 0 = cA s c := by have := cA_pos (s := s) c; omega
  rw [e, List.drop_zero, List.drop_zero] at h
  exact h

/-- The right part of a cut. -/
theorem dom_right (hs : s ≠ []) {c : Cut} (hc : c.Valid (witnesses s).length) :
    Dom (typical (s.drop (cB s c))) ((typical s).drop (cLo c)) := by
  have hF := ubA_facts hs
  have hb := cB_lt hs hc
  have h := seg_dom s (typical s) (ubA s) hF.1 hF.2 (cB s c) (s.length - 1) (by omega) (by omega)
  rw [ubA_last hs, ub_cB hs hc] at h
  have e : s.length - 1 + 1 - cB s c = s.length - cB s c := by omega
  have e2 : (witnesses s).length - 1 + 1 = (typical s).length := by
    have := (witnesses_cover s).len; have := (witnesses_cover s).pos hs; omega
  rw [e, List.take_of_length_le (by simp)] at h
  rw [e2, List.take_length] at h
  exact h

/-- The part between two cuts: the pre-cut `c1` and the end-cut `c2` (`lo(c1) ≤ hi(c2)`). -/
theorem dom_mid (hs : s ≠ []) {c1 c2 : Cut} (h1 : c1.Valid (witnesses s).length)
    (h2 : c2.Valid (witnesses s).length) (hle : cLo c1 ≤ cHi c2) :
    cB s c1 + 1 ≤ cA s c2 ∧
    Dom (typical ((s.drop (cB s c1)).take (cA s c2 - cB s c1))) (((typical s).take (cHi c2 + 1)).drop (cLo c1)) := by
  have C := witnesses_cover s
  have hF := ubA_facts hs
  have hbo : cB s c1 ≤ Wf s (cLo c1) := by
    cases c1 with
    | t1 f => simp [cB, cLo]
    | t2 f => have := leftEnd2_bounds hs h1; simp only [cB, cLo]; omega
  have hao : Wf s (cHi c2) + 1 ≤ cA s c2 := by
    cases c2 with
    | t1 f => simp [cA, cHi]
    | t2 f => have := leftEnd2_bounds hs h2; simp only [cA, cHi]; omega
  have hmon : Wf s (cLo c1) ≤ Wf s (cHi c2) := by
    rcases Nat.eq_or_lt_of_le hle with e | e
    · rw [e]
    · have hlo : cLo c1 < (witnesses s).length := by
        cases c1 <;> simp [cLo, Cut.Valid] at h1 ⊢ <;> omega
      have hhi : cHi c2 < (witnesses s).length := by
        cases c2 <;> simp [cHi, Cut.Valid] at h2 ⊢ <;> omega
      exact (C.mono _ _ e hhi).le
  have hlt : cB s c1 + 1 ≤ cA s c2 := by omega
  refine ⟨hlt, ?_⟩
  have hq : cA s c2 - 1 < s.length := by have := cA_le hs h2; omega
  have h := seg_dom s (typical s) (ubA s) hF.1 hF.2 (cB s c1) (cA s c2 - 1) (by omega) hq
  rw [ub_cB hs h1, ub_cA hs h2] at h
  have e : cA s c2 - 1 + 1 - cB s c1 = cA s c2 - cB s c1 := by omega
  rw [e] at h
  exact h

end CutCoords

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeChain` -/

section

/-!
# The chain surgery of `applyPlan`, in coordinates (work package C5, part 2)

`processRun` cuts the chain of a run (at most twice: an optional *pre-cut* and an *end-cut*), then adds `v` to the nodes
between the two cuts.  Here we compute the resulting chain in the coordinates of `RealizeSeq`:

* `DupOf ns ns'` — `ns'` arises from `ns` by inserting copies (same bag, no junk) after some nodes (`dupAfter`);
* `processRun_chain` — the new chain is `L ++ M.map av ++ R` where `L ++ M ++ R` is a `DupOf` of the old chain and the
  bag sizes of `L`, `M`, `R` are `s.take a₁`, `(s.drop b₁).take (a₂ - b₁)`, `s.drop b₂` for the coordinates of the cuts.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- The bag sizes of a chain. -/
def csz (ns : List CNode) : List ℕ := ns.map (fun n => n.bag.card)

/-- Add the vertex `v` to the bag of a node. -/
def av (v : ℕ) (n : CNode) : CNode := ⟨insert v n.bag, n.junk⟩

/-! ## `dupAfter` -/

theorem dupAfter_of_lt {i : ℕ} {ns : List CNode} (hi : i < ns.length) :
    dupAfter i ns = ns.take (i + 1) ++ [⟨ns[i].bag, []⟩] ++ ns.drop (i + 1) := by
  unfold dupAfter
  rw [List.getElem?_eq_getElem hi]

theorem length_dupAfter (i : ℕ) (ns : List CNode) (hi : i < ns.length) :
    (dupAfter i ns).length = ns.length + 1 := by
  rw [dupAfter_of_lt hi]; simp; omega

theorem dupAfter_of_ge {i : ℕ} {ns : List CNode} (hi : ns.length ≤ i) : dupAfter i ns = ns := by
  unfold dupAfter
  rw [List.getElem?_eq_none hi]

theorem csz_dupAfter {i : ℕ} {ns : List CNode} (hi : i < ns.length) :
    csz (dupAfter i ns) = (csz ns).take (i + 1) ++ (csz ns).drop i := by
  unfold csz
  rw [dupAfter_of_lt hi]
  simp only [List.map_append, List.map_cons, List.map_nil, ← List.map_take, ← List.map_drop]
  rw [List.drop_eq_getElem_cons hi]
  simp only [List.map_cons, List.singleton_append, List.append_assoc]

/-- `ns'` arises from `ns` by inserting copies. -/
inductive DupOf (ns : List CNode) : List CNode → Prop
  | refl : DupOf ns ns
  | dup {ns' : List CNode} (i : ℕ) : DupOf ns ns' → DupOf ns (dupAfter i ns')

theorem DupOf.length_ge {ns ns' : List CNode} (h : DupOf ns ns') : ns.length ≤ ns'.length := by
  induction h with
  | refl => exact le_rfl
  | @dup ns' i _ ih =>
    by_cases hi : i < ns'.length
    · rw [length_dupAfter i ns' hi]; omega
    · rw [dupAfter_of_ge (by omega)]; exact ih

/-- Every node of a duplicated chain is an old node or a junk-free copy of one. -/
theorem DupOf.mem {ns ns' : List CNode} (h : DupOf ns ns') :
    ∀ n ∈ ns', n ∈ ns ∨ ∃ n0 ∈ ns, n = ⟨n0.bag, []⟩ := by
  induction h with
  | refl => intro n hn; exact Or.inl hn
  | @dup ns' i _ ih =>
    intro n hn
    unfold dupAfter at hn
    cases hh : ns'[i]? with
    | none => rw [hh] at hn; exact ih n hn
    | some m =>
      rw [hh] at hn
      simp only [List.mem_append, List.mem_singleton] at hn
      rcases hn with (hn | rfl) | hn
      · exact ih n (List.mem_of_mem_take hn)
      · rcases ih m (List.mem_of_getElem? hh) with h1 | ⟨n0, hn0, rfl⟩
        · exact Or.inr ⟨m, h1, rfl⟩
        · exact Or.inr ⟨n0, hn0, rfl⟩
      · exact ih n (List.mem_of_mem_drop hn)

/-! ## `cutAt` -/

theorem csz_cutAt_t1 (y w : List ℕ) (f : ℕ) {ns : List CNode} (hi : w.getD f 0 < ns.length) :
    csz (cutAt y w (Cut.t1 f) ns).1 = (csz ns).take (w.getD f 0 + 1) ++ (csz ns).drop (w.getD f 0) := by
  simp only [cutAt]
  exact csz_dupAfter hi

theorem DupOf_cutAt {ns ns' : List CNode} (h : DupOf ns ns') (y w : List ℕ) (c : Cut) :
    DupOf ns (cutAt y w c ns').1 := by
  cases c with
  | t1 f => exact DupOf.dup _ h
  | t2 f => exact h

/-- Coordinates: the size list of the cut chain. -/
theorem csz_cutAt {s : List ℕ} (hs : s ≠ []) {c : Cut} (hc : c.Valid (witnesses s).length) {ns : List CNode}
    (hns : s.length ≤ ns.length) :
    csz (cutAt (typical s) (witnesses s) c ns).1 = (csz ns).take (cA s c) ++ (csz ns).drop (cB s c) := by
  cases c with
  | t1 f =>
    have := Wf_lt hs (f := f) hc
    exact csz_cutAt_t1 (typical s) (witnesses s) f (by
      show Wf s f < ns.length
      omega)
  | t2 f =>
    simp only [cutAt, cA, cB]
    rw [List.take_append_drop]

/-- The index returned by a cut. -/
theorem cutAt_snd {s : List ℕ} (c : Cut) (ns : List CNode) :
    (cutAt (typical s) (witnesses s) c ns).2 + 1 = cA s c := by
  cases c with
  | t1 f => simp [cutAt, cA, Wf]
  | t2 f => simp [cutAt, cA, leftEnd2, Wf, Yf]

/-! ## `addV` -/

theorem addV_some (v : ℕ) {st e : ℕ} (ns : List CNode) (h1 : st ≤ e + 1) (h2 : e + 1 ≤ ns.length) :
    addV v st (some e) ns = ns.take st ++ ((ns.drop st).take (e + 1 - st)).map (av v) ++ ns.drop (e + 1) := by
  apply List.ext_getElem?
  intro k
  unfold addV
  rw [List.getElem?_mapIdx]
  have hlA : (ns.take st).length = st := by simp; omega
  have hlM : (((ns.drop st).take (e + 1 - st)).map (av v)).length = e + 1 - st := by simp; omega
  have hlAM : (ns.take st ++ ((ns.drop st).take (e + 1 - st)).map (av v)).length = e + 1 := by
    rw [List.length_append, hlA, hlM]; omega
  by_cases hk1 : k < st
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt hk1]
    cases hh : ns[k]? with
    | none => simp
    | some n =>
      simp only [Option.map_some]
      rw [if_neg (by simp; omega)]
  · by_cases hk2 : k < e + 1
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)]
      rw [hlA, List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      have : st + (k - st) = k := by omega
      rw [this]
      cases hh : ns[k]? with
      | none => simp
      | some n =>
        simp only [Option.map_some, Option.map]
        rw [if_pos (by simp; omega)]
        rfl
    · rw [List.getElem?_append_right (by omega)]
      rw [hlAM]
      rw [List.getElem?_drop]
      have : e + 1 + (k - (e + 1)) = k := by omega
      rw [this]
      cases hh : ns[k]? with
      | none => simp
      | some n =>
        simp only [Option.map_some]
        rw [if_neg (by simp; omega)]

theorem addV_none (v : ℕ) {st : ℕ} (ns : List CNode) :
    addV v st none ns = ns.take st ++ (ns.drop st).map (av v) := by
  apply List.ext_getElem?
  intro k
  unfold addV
  rw [List.getElem?_mapIdx]
  by_cases hkl : k < ns.length
  · by_cases hk1 : k < st
    · have hlA : (ns.take st).length = min st ns.length := by simp
      rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hk1,
        List.getElem?_eq_getElem hkl]
      simp only [Option.map_some]
      rw [if_neg (by simp; omega)]
    · have hlA : (ns.take st).length = min st ns.length := by simp
      have hlA' : (ns.take st).length = st := by omega
      rw [List.getElem?_append_right (by omega), hlA', List.getElem?_map, List.getElem?_drop]
      have : st + (k - st) = k := by omega
      rw [this, List.getElem?_eq_getElem hkl]
      simp only [Option.map_some, Option.map]
      rw [if_pos (by simp; omega)]
      rfl
  · rw [List.getElem?_eq_none (by omega)]
    simp only [Option.map_none]
    symm
    rw [List.getElem?_eq_none]
    simp; omega

/-! ## `processRun`: the chain in coordinates -/

/-- Coordinates `(a₁, b₁)` of the pre-cut. -/
def preAB (s : List ℕ) : Option Cut → ℕ × ℕ
  | none => (0, 0)
  | some c => (cA s c, cB s c)

/-- Coordinates `(a₂, b₂)` of the end of the region. -/
def endAB (s : List ℕ) : WPlan → ℕ × ℕ
  | .endAt c => (cA s c, cB s c)
  | .whole _ => (s.length, s.length)

def PreOk (m : ℕ) : Option Cut → Prop
  | none => True
  | some c => c.Valid m

def WOk (m : ℕ) : WPlan → Prop
  | .endAt c => c.Valid m
  | .whole _ => True

/-- The region starts (in `y`) no later than it ends. -/
def LoHi : Option Cut → WPlan → Prop
  | some c1, .endAt c2 => cLo c1 ≤ cHi c2
  | _, _ => True

theorem comp_cuts (s : List ℕ) {a1 b1 a2 b2 : ℕ} (h1 : b1 ≤ a1) (h2 : a1 ≤ a2) (h3 : a2 ≤ s.length) :
    (s.take a2 ++ s.drop b2).take a1 ++ (s.take a2 ++ s.drop b2).drop b1 =
      s.take a1 ++ (s.drop b1).take (a2 - b1) ++ s.drop b2 := by
  have hl : (s.take a2).length = a2 := by simp; omega
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
    List.take_take, List.drop_take, Nat.min_eq_left h2]
  simp [List.append_assoc]

theorem coords_ok {s : List ℕ} (hs : s ≠ []) {pre : Option Cut} {w : WPlan}
    (hp : PreOk (witnesses s).length pre) (hw : WOk (witnesses s).length w) (hlh : LoHi pre w) :
    (preAB s pre).2 ≤ (preAB s pre).1 ∧ (preAB s pre).1 ≤ (preAB s pre).2 + 1 ∧
    (preAB s pre).2 + 1 ≤ (endAB s w).1 ∧ (preAB s pre).1 ≤ (endAB s w).1 ∧
    (endAB s w).1 ≤ s.length ∧ (endAB s w).2 ≤ s.length ∧ (endAB s w).2 ≤ (endAB s w).1 := by
  have hn : 0 < s.length := List.length_pos_of_ne_nil hs
  cases pre with
  | none =>
    cases w with
    | endAt c2 =>
      have := cA_pos (s := s) c2
      have := cA_le hs hw
      have := cB_le_cA (s := s) c2
      simp only [preAB, endAB]; omega
    | whole ps => simp only [preAB, endAB]; omega
  | some c1 =>
    have hc1 : c1.Valid (witnesses s).length := hp
    have := cB_le_cA (s := s) c1
    cases w with
    | endAt c2 =>
      have hm := dom_mid hs hc1 hw hlh
      have := cA_le hs hw
      have := cB_le_cA (s := s) c2
      simp only [preAB, endAB]; omega
    | whole ps =>
      have := cB_lt hs hc1
      have := cA_le hs hc1
      simp only [preAB, endAB]; omega

theorem csz_exists_pieces {ns : List CNode} {A M R : List ℕ} (h : csz ns = A ++ M ++ R) :
    ∃ L M' R', ns = L ++ M' ++ R' ∧ csz L = A ∧ csz M' = M ∧ csz R' = R := by
  unfold csz at h
  obtain ⟨l12, R', rfl, h12, hR⟩ := List.map_eq_append_iff.1 h
  obtain ⟨L, M', rfl, hL, hM⟩ := List.map_eq_append_iff.1 h12
  exact ⟨L, M', R', rfl, hL, hM, hR⟩

/-- The end index of the region (in the chain after both cuts), if it does not extend to the end. -/
def regionEnd (s : List ℕ) (pre : Option Cut) : WPlan → Option ℕ
  | .endAt c => some ((cA s c) + ((preAB s pre).1 - (preAB s pre).2) - 1)
  | .whole _ => none

/-- The chain computation of `processRun`, factored out. -/
def prStep (pre : Option Cut) (w : WPlan) (ns : List CNode) : List CNode × ℕ × Option ℕ :=
  let y := typical (csz ns)
  let wp := witnesses (csz ns)
  let endStep : List CNode × Option ℕ := match w with
    | .endAt c => ((cutAt y wp c ns).1, some (cutAt y wp c ns).2)
    | .whole _ => (ns, none)
  match pre with
  | none => (endStep.1, 0, endStep.2)
  | some c => ((cutAt y wp c endStep.1).1, (cutAt y wp c endStep.1).2 + 1,
      if c.isT1 then endStep.2.map (· + 1) else endStep.2)

theorem processRun_eq (v : ℕ) (pre : Option Cut) (w : WPlan) (S : Finset ℕ) (ns : List CNode) (ks : List AR) :
    processRun v pre w (.run S ns ks) = .run S
      (addV v (prStep pre w ns).2.1 (prStep pre w ns).2.2 (prStep pre w ns).1)
      (match w with
        | .endAt _ => ks
        | .whole ps => applyKids v ps ks) := by
  cases w <;> cases pre <;> (simp only [processRun, prStep]; try rfl)

theorem processRun_chain_eq (v : ℕ) (pre : Option Cut) (w : WPlan) (S : Finset ℕ) (ns : List CNode) (ks : List AR) :
    (processRun v pre w (.run S ns ks)).chain =
      addV v (prStep pre w ns).2.1 (prStep pre w ns).2.2 (prStep pre w ns).1 := by
  rw [processRun_eq]; rfl

theorem cA_sub_cB_t1 (s : List ℕ) (f : ℕ) : cA s (Cut.t1 f) - cB s (Cut.t1 f) = 1 := by simp [cA, cB]

theorem cA_sub_cB_t2 (s : List ℕ) (f : ℕ) : cA s (Cut.t2 f) - cB s (Cut.t2 f) = 0 := by simp [cA, cB]

theorem prStep_spec (pre : Option Cut) (w : WPlan) (ns : List CNode) (hne : ns ≠ [])
    (hp : PreOk (witnesses (csz ns)).length pre) (hw : WOk (witnesses (csz ns)).length w) (hlh : LoHi pre w) :
    ∃ ns2, (prStep pre w ns).1 = ns2 ∧ (prStep pre w ns).2.1 = (preAB (csz ns) pre).1 ∧
      (prStep pre w ns).2.2 = regionEnd (csz ns) pre w ∧ DupOf ns ns2 ∧
      csz ns2 = (csz ns).take (preAB (csz ns) pre).1 ++
        ((csz ns).drop (preAB (csz ns) pre).2).take ((endAB (csz ns) w).1 - (preAB (csz ns) pre).2) ++
        (csz ns).drop (endAB (csz ns) w).2 := by
  have hs : csz ns ≠ [] := by
    intro h; apply hne; unfold csz at h
    exact List.map_eq_nil_iff.1 h
  have hco := coords_ok hs hp hw hlh
  have hlen : (csz ns).length = ns.length := by simp [csz]
  cases pre with
  | none =>
    cases w with
    | endAt c2 =>
      have hc2 : c2.Valid (witnesses (csz ns)).length := hw
      have e2 := cutAt_snd (s := csz ns) c2 ns
      have h1 := cA_pos (s := csz ns) c2
      refine ⟨(cutAt (typical (csz ns)) (witnesses (csz ns)) c2 ns).1, rfl, rfl, ?_,
        DupOf_cutAt DupOf.refl _ _ c2, ?_⟩
      · simp only [prStep, regionEnd, preAB]
        congr 1
        omega
      · rw [csz_cutAt hs hc2 (by omega)]
        simp only [preAB, endAB, List.take_zero, List.drop_zero, List.nil_append, Nat.sub_zero]
    | whole ps =>
      refine ⟨ns, rfl, rfl, rfl, DupOf.refl, ?_⟩
      simp only [preAB, endAB, List.take_zero, List.drop_zero, List.nil_append, Nat.sub_zero,
        List.take_length, List.drop_length, List.append_nil]
  | some c1 =>
    have hc1 : c1.Valid (witnesses (csz ns)).length := hp
    obtain ⟨hb1, hab1, hba, ha12, ha2, hb2, hb2a⟩ := hco
    simp only [preAB] at hb1 hab1 hba ha12
    cases w with
    | endAt c2 =>
      have hc2 : c2.Valid (witnesses (csz ns)).length := hw
      have hs1 : csz (cutAt (typical (csz ns)) (witnesses (csz ns)) c2 ns).1 =
          (csz ns).take (cA (csz ns) c2) ++ (csz ns).drop (cB (csz ns) c2) :=
        csz_cutAt hs hc2 (by omega)
      have hlen1 : (csz ns).length ≤ (cutAt (typical (csz ns)) (witnesses (csz ns)) c2 ns).1.length :=
        (hlen.le.trans (DupOf_cutAt DupOf.refl (typical (csz ns)) (witnesses (csz ns)) c2).length_ge)
      refine ⟨(cutAt (typical (csz ns)) (witnesses (csz ns)) c1
          (cutAt (typical (csz ns)) (witnesses (csz ns)) c2 ns).1).1, rfl, ?_, ?_,
        DupOf_cutAt (DupOf_cutAt DupOf.refl _ _ c2) _ _ c1, ?_⟩
      · have e1 := cutAt_snd (s := csz ns) c1 (cutAt (typical (csz ns)) (witnesses (csz ns)) c2 ns).1
        simp only [prStep, preAB]
        omega
      · have e2 := cutAt_snd (s := csz ns) c2 ns
        have e1 := cutAt_snd (s := csz ns) c1 (cutAt (typical (csz ns)) (witnesses (csz ns)) c2 ns).1
        have h1 := cA_pos (s := csz ns) c2
        have hc := cB_le_cA (s := csz ns) c1
        simp only [prStep, regionEnd, preAB]
        cases c1 with
        | t1 f =>
          simp only [Cut.isT1, if_true, Option.map_some]
          rw [cA_sub_cB_t1]
          congr 1 <;> omega
        | t2 f =>
          simp only [Cut.isT1, Bool.false_eq_true, if_false]
          rw [cA_sub_cB_t2]
          congr 1 <;> omega
      · rw [csz_cutAt hs hc1 hlen1, hs1]
        simp only [preAB, endAB]
        exact comp_cuts (csz ns) hb1 ha12 ha2
    | whole ps =>
      refine ⟨(cutAt (typical (csz ns)) (witnesses (csz ns)) c1 ns).1, rfl, ?_, ?_,
        DupOf_cutAt DupOf.refl _ _ c1, ?_⟩
      · have e1 := cutAt_snd (s := csz ns) c1 ns
        simp only [prStep, preAB]
        omega
      · simp only [prStep, regionEnd, preAB]
        cases c1 <;> simp [Cut.isT1]
      · rw [csz_cutAt hs hc1 hlen.le]
        have := comp_cuts (csz ns) (a1 := cA (csz ns) c1) (b1 := cB (csz ns) c1) (a2 := (csz ns).length)
          (b2 := (csz ns).length) hb1 ha12 (le_refl _)
        simp only [preAB, endAB, List.take_length, List.drop_length, List.append_nil] at this ⊢
        simpa using this

theorem addV_pieces_some (v : ℕ) (L M R : List CNode) {e : ℕ} (h : L.length + M.length = e + 1) :
    addV v L.length (some e) (L ++ M ++ R) = L ++ M.map (av v) ++ R := by
  rw [addV_some v _ (by omega) (by simp; omega)]
  have e1 : (L ++ M ++ R).take L.length = L := by
    rw [List.append_assoc, List.take_left']; rfl
  have e2 : (L ++ M ++ R).drop L.length = M ++ R := by
    rw [List.append_assoc, List.drop_left']; rfl
  have e3 : (M ++ R).take (e + 1 - L.length) = M := by
    rw [show e + 1 - L.length = M.length by omega, List.take_left']; rfl
  have e4 : (L ++ M ++ R).drop (e + 1) = R := by
    rw [← h, ← List.length_append, List.drop_left']; rfl
  rw [e1, e2, e3, e4]

theorem addV_pieces_none (v : ℕ) (L M : List CNode) :
    addV v L.length none (L ++ M) = L ++ M.map (av v) := by
  rw [addV_none, List.take_left' rfl, List.drop_left' rfl]

theorem csz_length (ns : List CNode) : (csz ns).length = ns.length := by simp [csz]

theorem processRun_chain (v : ℕ) (pre : Option Cut) (w : WPlan) (S : Finset ℕ) (ns : List CNode)
    (ks : List AR) (hne : ns ≠ []) (hp : PreOk (witnesses (csz ns)).length pre)
    (hw : WOk (witnesses (csz ns)).length w) (hlh : LoHi pre w) :
    ∃ L M R ns2 st re, DupOf ns ns2 ∧ ns2 = L ++ M ++ R ∧
      (processRun v pre w (.run S ns ks)).chain = addV v st re ns2 ∧
      (processRun v pre w (.run S ns ks)).chain = L ++ M.map (av v) ++ R ∧
      csz L = (csz ns).take (preAB (csz ns) pre).1 ∧
      csz M = ((csz ns).drop (preAB (csz ns) pre).2).take ((endAB (csz ns) w).1 - (preAB (csz ns) pre).2) ∧
      csz R = (csz ns).drop (endAB (csz ns) w).2 ∧
      M ≠ [] ∧ (pre = none → L = []) ∧ (pre ≠ none → L ≠ []) ∧
      (∀ ps, w = .whole ps → R = []) ∧ (∀ c, w = .endAt c → R ≠ []) := by
  have hs : csz ns ≠ [] := by
    intro h; apply hne; unfold csz at h
    exact List.map_eq_nil_iff.1 h
  have hco := coords_ok hs hp hw hlh
  obtain ⟨b1a1, a1b1, hba, ha12, ha2, hb2, hb2a⟩ := hco
  obtain ⟨ns2, h1, h2, h3, hdup, hcsz⟩ := prStep_spec pre w ns hne hp hw hlh
  obtain ⟨L, M, R, rfl, hL, hM, hR⟩ := csz_exists_pieces hcsz
  have hlenL : L.length = (preAB (csz ns) pre).1 := by
    rw [← csz_length L, hL]; simp; omega
  have hlenM : M.length = (endAB (csz ns) w).1 - (preAB (csz ns) pre).2 := by
    rw [← csz_length M, hM]; simp; omega
  have hlenR : R.length = (csz ns).length - (endAB (csz ns) w).2 := by
    rw [← csz_length R, hR]; simp
  refine ⟨L, M, R, L ++ M ++ R, (preAB (csz ns) pre).1, regionEnd (csz ns) pre w, hdup, rfl, ?_, ?_, hL, hM, hR,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [processRun_chain_eq, h1, h2, h3]
  · rw [processRun_chain_eq, h1, h2, h3, ← hlenL]
    cases w with
    | endAt c2 =>
      simp only [regionEnd]
      apply addV_pieces_some
      simp only [endAB] at hlenM b1a1 a1b1 hba ha12 ha2 hb2 hb2a ⊢
      omega
    | whole ps =>
      simp only [regionEnd]
      have hR0 : R = [] := by
        rw [← List.length_eq_zero_iff, hlenR]; simp [endAB]
      subst hR0
      simpa using addV_pieces_none v L M
  · rw [← List.length_pos_iff, hlenM]; omega
  · intro h; subst h
    rw [← List.length_eq_zero_iff, hlenL]; rfl
  · intro h
    rw [← List.length_pos_iff, hlenL]
    cases pre with
    | none => exact absurd rfl h
    | some c => simp only [preAB]; exact cA_pos c
  · intro ps hps; subst hps
    rw [← List.length_eq_zero_iff, hlenR]; simp [endAB]
  · intro c hc; subst hc
    rw [← List.length_pos_iff, hlenR]
    have := cB_lt hs (c := c) hw
    simp only [endAB]; omega

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeNorm` -/

section

/-!
# Normal-form algebra for the realisation of the introduce step (work package C5, part 3)

* `prof_insert_of_free` — a `v`-free tree has the same profile with respect to `B` and `insert v B`;
* `chainToRT_append` — a chain is the nesting of its two halves;
* `chain_norm` — the normal form of the profile of a chain of nodes with a common label is `normF` of that label, the
  typical sequence of the bag sizes and the normalised profiles of the kids (the junk is pruned);
* `keep_of_mem_verts`, `le_maxEntry_normF_*` — survival of a subtree containing a new vertex, and of its entries.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## profiles of `v`-free trees -/

theorem prof_insert_of_free (v : ℕ) (B : Finset ℕ) : ∀ t : RT, (∀ X ∈ t.bags, v ∉ X) →
    RT.prof (insert v B) t = RT.prof B t := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro h
    rw [RT.prof_node, RT.prof_node]
    have hX : v ∉ X := h X ((RT.bags_node X ks).2 (Or.inl rfl))
    have e : X ∩ insert v B = X ∩ B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, rfl | h2⟩
        · exact absurd h1 hX
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
    rw [e]
    congr 1
    apply List.map_congr_left
    intro k hk
    exact ih k hk (fun Y hY => h Y ((RT.bags_node X ks).2 (Or.inr ⟨k, hk, hY⟩)))

/-! ## nesting of chains -/

theorem chainToRT_append (c1 c2 : List CNode) (K : List RT) (h1 : c1 ≠ []) (h2 : c2 ≠ []) :
    AR.chainToRT (c1 ++ c2) K = AR.chainToRT c1 [AR.chainToRT c2 K] := by
  induction c1 with
  | nil => exact absurd rfl h1
  | cons n r ih =>
    cases r with
    | nil =>
      obtain ⟨m, r2, rfl⟩ := List.exists_cons_of_ne_nil h2
      simp [AR.chainToRT]
    | cons m r' =>
      have := ih (by simp)
      simp only [List.cons_append] at this ⊢
      simp only [AR.chainToRT] at this ⊢
      rw [this]

/-! ## the profile of a chain -/

theorem chain_norm (B'' ℓ : Finset ℕ) : ∀ (c : List CNode) (K : List RT), c ≠ [] →
    (∀ n ∈ c, n.bag ∩ B'' = ℓ ∧ ∀ J ∈ n.junk, keep ℓ (norm (RT.prof B'' J)) = false) →
    norm (RT.prof B'' (AR.chainToRT c K)) =
      normF ℓ (typical (csz c)) (((K.map (RT.prof B'')).map norm).filter (keep ℓ)) := by
  intro c
  induction c with
  | nil => intro K h; exact absurd rfl h
  | cons n r ih =>
    intro K _ hc
    obtain ⟨hn1, hn2⟩ := hc n (by simp)
    have hjunk : (((n.junk.map (RT.prof B'')).map norm)).filter (keep ℓ) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk
      obtain ⟨k1, hk1, rfl⟩ := List.mem_map.1 hk
      obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hk1
      simp [hn2 J hJ]
    cases r with
    | nil =>
      simp only [AR.chainToRT]
      rw [RT.prof_node, norm_node', hn1]
      simp only [List.map_append, List.filter_append, hjunk, List.nil_append]
      simp [csz, typical_singleton]
    | cons m r' =>
      simp only [AR.chainToRT]
      rw [RT.prof_node, norm_node', hn1]
      have hrest := ih K (by simp) (fun n' hn' => hc n' (List.mem_cons_of_mem _ hn'))
      simp only [List.map_append, List.filter_append, hjunk, List.nil_append, List.map_cons, List.map_nil]
      rw [hrest]
      have hF : ∀ k ∈ ((K.map (RT.prof B'')).map norm).filter (keep ℓ), keep ℓ k = true :=
        fun k hk => (List.mem_filter.1 hk).2
      have := normF_merge ℓ (s := [n.bag.card]) (y := typical (csz (m :: r')))
        (by simp) hF
      have e : typical ([n.bag.card] ++ typical (csz (m :: r'))) = typical (csz (n :: m :: r')) := by
        rw [← typical_append_typical_right]; simp [csz]
      rw [this, e]

/-! ## survival -/

theorem keep_of_mem_verts {σ : Finset ℕ} {p : CT} {v : ℕ} (hv : v ∈ verts p) (hσ : v ∉ σ) :
    keep σ (norm p) = true := by
  by_contra hcon
  have hf : keep σ (norm p) = false := by simpa using hcon
  have hn := (keep_norm_false_iff σ p).1 hf
  exact hσ (nested_root_sub hn (verts_nested σ p hn hv))

theorem le_maxEntry_y {q : CT} {e : ℕ} (h : e ∈ q.y) : e ≤ maxEntry q := by
  cases q with
  | node S y ks =>
    have := (maxEntry_le_iff (S := S) (y := y) (ks := ks) (n := maxEntry (node S y ks))).1 le_rfl
    exact this.1 e h

theorem maxOf_typical_le_maxEntry {q : CT} {z : List ℕ} (hz : q.y = typical z) : maxOf z ≤ maxEntry q := by
  rw [← maxOf_typical, ← hz]
  exact maxOf_le fun e he => le_maxEntry_y he

theorem le_maxEntry_normF_kid {S : Finset ℕ} {y : List ℕ} {F : List CT} {k : CT} (hk : k ∈ F) :
    maxEntry k ≤ maxEntry (normF S y F) := by
  match F, hk with
  | [], hk => simp at hk
  | [k0], hk =>
    have : k = k0 := by simpa using hk
    subst this
    rw [normF_single]
    split_ifs with hS
    · obtain ⟨Sk, yk, kk⟩ := k
      rw [maxEntry_le_iff]
      refine ⟨fun e he => ?_, fun k' hk' => ?_⟩
      · have h1 := maxOf_typical_le_maxEntry (q := node S (typical (y ++ yk)) kk) (z := y ++ yk) rfl
        exact (le_maxOf (List.mem_append_right _ he)).trans h1
      · exact maxEntry_kid_le (q := node S (typical (y ++ yk)) kk) hk'
    · exact maxEntry_kid_le (q := node S y [k]) (by simp [CT.kids])
  | a :: b :: t, hk =>
    rw [normF_ge2]
    exact maxEntry_kid_le (q := node S y (sortKids S (a :: b :: t))) (mem_sortKids.2 hk)

theorem le_maxEntry_normF_y {S : Finset ℕ} {y : List ℕ} {F : List CT} (hF : F ≠ [] ∨ y.length ≤ 1) {e : ℕ}
    (he : e ∈ y) : e ≤ maxEntry (normF S y F) := by
  match F, hF with
  | [], hF =>
    have hy : y.length ≤ 1 := by
      rcases hF with h | h
      · exact absurd rfl h
      · exact h
    rw [normF_nil]
    apply le_maxEntry_y
    simp only [CT.y]
    rw [List.take_of_length_le hy]; exact he
  | [k0], hF =>
    rw [normF_single]
    split_ifs with hS
    · have h1 := maxOf_typical_le_maxEntry (q := node S (typical (y ++ k0.y)) k0.kids) (z := y ++ k0.y) rfl
      exact (le_maxOf (List.mem_append_left _ he)).trans h1
    · exact le_maxEntry_y (q := node S y [k0]) he
  | a :: b :: t, hF =>
    rw [normF_ge2]
    exact le_maxEntry_y (q := node S y (sortKids S (a :: b :: t))) he

theorem norm_kid_le {σ : Finset ℕ} {y : List ℕ} {K : List CT} {k : CT} (hk : k ∈ K)
    (hkeep : keep σ (norm k) = true) : maxEntry (norm k) ≤ maxEntry (norm (node σ y K)) := by
  rw [norm_node']
  apply le_maxEntry_normF_kid
  exact List.mem_filter.2 ⟨List.mem_map.2 ⟨k, hk, rfl⟩, hkeep⟩

theorem norm_y_le {σ : Finset ℕ} {y : List ℕ} {K : List CT} (hF : (∃ k ∈ K, keep σ (norm k) = true) ∨ y.length ≤ 1)
    {e : ℕ} (he : e ∈ y) : e ≤ maxEntry (norm (node σ y K)) := by
  rw [norm_node']
  apply le_maxEntry_normF_y _ he
  rcases hF with ⟨k, hk, hkeep⟩ | h
  · left
    intro hnil
    have : norm k ∈ (K.map norm).filter (keep σ) := List.mem_filter.2 ⟨List.mem_map.2 ⟨k, hk, rfl⟩, hkeep⟩
    rw [hnil] at this; simp at this
  · right; exact h

/-! ## adding one to sequences -/

theorem ext_map_inj (f : ℕ → ℕ) (hf : Function.Injective f) : ∀ {a w : List ℕ}, Ext a w → Ext (a.map f) (w.map f) := by
  intro a w
  induction w generalizing a with
  | nil => intro h; rw [ext_nil_right] at h; subst h; simp
  | cons y w ih =>
    intro h
    cases a with
    | nil => exact absurd h (ext_nil_cons _ _)
    | cons x a =>
      obtain ⟨rfl, h | h⟩ := ext_cons_cons.mp h
      · simp only [List.map_cons]
        exact ext_cons_cons.mpr ⟨rfl, Or.inl (by simpa using ih h)⟩
      · simp only [List.map_cons]
        exact ext_cons_cons.mpr ⟨rfl, Or.inr (ih h)⟩

theorem leSeq_map_succ {a b : List ℕ} (h : LeSeq a b) : LeSeq (a.map (· + 1)) (b.map (· + 1)) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h1 _ ih => exact List.Forall₂.cons (by simp only []; omega) ih

theorem dom_map_succ {a b : List ℕ} (h : Dom a b) : Dom (a.map (· + 1)) (b.map (· + 1)) := by
  obtain ⟨a', b', ha, hb, hle⟩ := h
  exact ⟨a'.map (· + 1), b'.map (· + 1), ext_map_inj _ (fun x y h => by simpa using h) ha,
    ext_map_inj _ (fun x y h => by simpa using h) hb, leSeq_map_succ hle⟩

theorem typical_plus1 (a : List ℕ) : typical (a.map (· + 1)) = plus1 (typical a) := by
  unfold plus1; exact typical_map_add a 1

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeTc` -/

section

/-!
# Connectedness by counting tops (work package C5, part 4)

`tc u t p` counts the *tops* of the occurrences of `u` in `t`: the nodes containing `u` whose parent does not (`p` says
whether the parent of the root contains `u`).  `RT.Conn t` holds iff every vertex has at most one top
(`conn_iff_tc`).  Counting is additive and insensitive to the duplication of a node (same bag), which makes the
connectedness of the realised decomposition a computation.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

mutual
/-- The number of tops of the occurrences of `u` in `t`; `p` = the parent of the root contains `u`. -/
def tc (u : ℕ) : RT → Bool → ℕ
  | .node b ks, p => (if u ∈ b ∧ p = false then 1 else 0) + tcL u ks (decide (u ∈ b))
def tcL (u : ℕ) : List RT → Bool → ℕ
  | [], _ => 0
  | k :: ks, p => tc u k p + tcL u ks p
end

theorem tcL_eq_sum (u : ℕ) : ∀ (ks : List RT) (p : Bool), tcL u ks p = (ks.map (fun k => tc u k p)).sum
  | [], p => rfl
  | k :: ks, p => by simp [tcL, tcL_eq_sum u ks p]

theorem tc_node (u : ℕ) (b : Finset ℕ) (ks : List RT) (p : Bool) :
    tc u (.node b ks) p = (if u ∈ b ∧ p = false then 1 else 0) + (ks.map (fun k => tc u k (decide (u ∈ b)))).sum := by
  rw [tc, tcL_eq_sum]

/-- No vertex outside the tree: no tops. -/
theorem tc_zero_of_notin (u : ℕ) : ∀ (t : RT) (p : Bool), u ∉ t.verts → tc u t p = 0 := by
  intro t
  induction t using RT.ind with
  | _ b ks ih =>
    intro p h
    rw [RT.verts_node] at h
    push_neg at h
    rw [tc_node]
    have h1 : ¬ (u ∈ b ∧ p = false) := fun hh => h.1 hh.1
    rw [if_neg h1, zero_add, List.sum_eq_zero]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact ih k hk _ (h.2 k hk)

theorem tc_pos (u : ℕ) : ∀ (t : RT), u ∈ t.verts → 1 ≤ tc u t false ∧ (u ∉ t.rootBag → 1 ≤ tc u t true) := by
  intro t
  induction t using RT.ind with
  | _ b ks ih =>
    intro h
    rw [RT.verts_node] at h
    by_cases hb : u ∈ b
    · refine ⟨?_, fun h' => absurd hb h'⟩
      rw [tc_node, if_pos ⟨hb, rfl⟩]; omega
    · obtain ⟨k, hk, hkv⟩ := h.resolve_left hb
      have := ih k hk hkv
      have hk1 : 1 ≤ tc u k false := this.1
      have hsum : tc u k (decide (u ∈ b)) ≤ (ks.map (fun k => tc u k (decide (u ∈ b)))).sum :=
        List.single_le_sum (fun x hx => Nat.zero_le _) _ (List.mem_map.2 ⟨k, hk, rfl⟩)
      have hdec : decide (u ∈ b) = false := by simp [hb]
      rw [hdec] at hsum
      have e1 : ¬ (u ∈ b ∧ false = false) := fun hh => hb hh.1
      have e2 : ¬ (u ∈ b ∧ true = false) := fun hh => by simp at hh
      constructor
      · rw [tc_node, if_neg (fun hh => hb hh.1), zero_add, hdec]
        omega
      · intro _
        rw [tc_node, if_neg e2, zero_add, hdec]
        omega

/-! ## the per-vertex connectedness condition -/

mutual
/-- `u` occupies a connected set of nodes of `t`. -/
def CU (u : ℕ) : RT → Prop
  | .node b ks => CUL u ks ∧ (u ∈ b → ∀ k ∈ ks, u ∈ k.verts → u ∈ k.rootBag) ∧
      ks.Pairwise (fun k1 k2 => u ∈ k1.verts → u ∈ k2.verts → u ∈ b)
def CUL (u : ℕ) : List RT → Prop
  | [] => True
  | k :: ks => CU u k ∧ CUL u ks
end

theorem CUL_iff (u : ℕ) : ∀ ks : List RT, CUL u ks ↔ ∀ k ∈ ks, CU u k
  | [] => by simp [CUL]
  | k :: ks => by simp [CUL, CUL_iff u ks]

theorem CU_node (u : ℕ) (b : Finset ℕ) (ks : List RT) :
    CU u (.node b ks) ↔ (∀ k ∈ ks, CU u k) ∧ (u ∈ b → ∀ k ∈ ks, u ∈ k.verts → u ∈ k.rootBag) ∧
      ks.Pairwise (fun k1 k2 => u ∈ k1.verts → u ∈ k2.verts → u ∈ b) := by
  rw [CU, CUL_iff]

theorem CU_of_notin (u : ℕ) : ∀ t : RT, u ∉ t.verts → CU u t := by
  intro t
  induction t using RT.ind with
  | _ b ks ih =>
    intro h
    rw [RT.verts_node] at h
    push_neg at h
    rw [CU_node]
    refine ⟨fun k hk => ih k hk (h.2 k hk), fun hb => absurd hb h.1, ?_⟩
    exact List.pairwise_iff_getElem.2 (fun i j hi hj hij hva => absurd hva (h.2 _ (List.getElem_mem _)))

theorem conn_iff_CU : ∀ t : RT, t.Conn ↔ ∀ u, CU u t := by
  intro t
  induction t using RT.ind with
  | _ b ks ih =>
    rw [RT.conn_node_iff]
    simp only [CU_node]
    constructor
    · rintro ⟨h1, h2, h3⟩ u
      refine ⟨fun k hk => (ih k hk).1 (h1 k hk) u, fun hu k hk hv => h2 k hk u hu hv, ?_⟩
      exact h3.imp (fun h hv1 hv2 => h u hv1 hv2)
    · intro h
      refine ⟨fun k hk => (ih k hk).2 (fun u => (h u).1 k hk), fun k hk u hu hv => (h u).2.1 hu k hk hv, ?_⟩
      -- pairwise with a universally quantified vertex
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij u hv1 hv2
      have := List.pairwise_iff_getElem.1 (h u).2.2 i j hi hj hij
      exact this hv1 hv2

/-! ## counting tops decides `CU` -/

theorem sum_le_one_iff (u : ℕ) : ∀ (ks : List RT), (∀ k ∈ ks, (tc u k false ≤ 1 ↔ CU u k)) →
    ((ks.map (fun k => tc u k false)).sum ≤ 1 ↔
      (∀ k ∈ ks, CU u k) ∧ ks.Pairwise (fun k1 k2 => u ∈ k1.verts → u ∈ k2.verts → False)) := by
  intro ks
  induction ks with
  | nil => intro _; simp
  | cons k ks ih =>
    intro hIH
    have hk := hIH k (by simp)
    have hks := ih (fun k' hk' => hIH k' (List.mem_cons_of_mem _ hk'))
    simp only [List.map_cons, List.sum_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have h1 : tc u k false ≤ 1 := by omega
      have h2 : (ks.map (fun k => tc u k false)).sum ≤ 1 := by omega
      obtain ⟨hc, hp⟩ := hks.1 h2
      refine ⟨⟨hk.1 h1, hc⟩, fun k' hk' hv1 hv2 => ?_, hp⟩
      have a1 := (tc_pos u k hv1).1
      have a2 := (tc_pos u k' hv2).1
      have a3 : tc u k' false ≤ (ks.map (fun k => tc u k false)).sum :=
        List.single_le_sum (fun x hx => Nat.zero_le _) _ (List.mem_map.2 ⟨k', hk', rfl⟩)
      omega
    · rintro ⟨⟨hc1, hc⟩, hp1, hp⟩
      have h1 := hk.2 hc1
      have h2 := hks.2 ⟨hc, hp⟩
      by_cases hv : u ∈ k.verts
      · have : (ks.map (fun k => tc u k false)).sum = 0 := by
          rw [List.sum_eq_zero]
          intro x hx
          obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hx
          apply tc_zero_of_notin
          intro hv'
          exact hp1 k' hk' hv hv'
        omega
      · have : tc u k false = 0 := tc_zero_of_notin u k false hv
        omega

theorem CU_iff_tc (u : ℕ) : ∀ t : RT,
    (CU u t ↔ tc u t false ≤ 1) ∧ ((CU u t ∧ (u ∈ t.verts → u ∈ t.rootBag)) ↔ tc u t true = 0) := by
  intro t
  induction t using RT.ind with
  | _ b ks ih =>
    rw [CU_node, tc_node, tc_node]
    show _ ∧ ((_ ∧ (u ∈ (RT.node b ks).verts → u ∈ b)) ↔ _)
    by_cases hb : u ∈ b
    · have hd : decide (u ∈ b) = true := by simp [hb]
      rw [hd]
      have e1 : (if u ∈ b ∧ false = false then 1 else 0) = 1 := if_pos ⟨hb, rfl⟩
      have e2 : (if u ∈ b ∧ true = false then 1 else 0) = 0 := if_neg (by simp)
      rw [e1, e2]
      have hsum0 : ((ks.map (fun k => tc u k true)).sum = 0) ↔
          ((∀ k ∈ ks, CU u k) ∧ ∀ k ∈ ks, u ∈ k.verts → u ∈ k.rootBag) := by
        rw [List.sum_eq_zero_iff]
        constructor
        · intro h
          have h' : ∀ k ∈ ks, CU u k ∧ (u ∈ k.verts → u ∈ k.rootBag) :=
            fun k hk => (ih k hk).2.2 (h _ (List.mem_map.2 ⟨k, hk, rfl⟩))
          exact ⟨fun k hk => (h' k hk).1, fun k hk => (h' k hk).2⟩
        · rintro ⟨h1, h2⟩ x hx
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
          exact (ih k hk).2.1 ⟨h1 k hk, h2 k hk⟩
      have hpw : ks.Pairwise (fun k1 k2 => u ∈ k1.verts → u ∈ k2.verts → u ∈ b) :=
        List.pairwise_iff_getElem.2 (fun i j hi hj hij _ _ => hb)
      constructor
      · constructor
        · rintro ⟨h1, h2, _⟩
          have := hsum0.2 ⟨h1, h2 hb⟩
          omega
        · intro h
          have := hsum0.1 (by omega)
          exact ⟨this.1, fun _ => this.2, hpw⟩
      · constructor
        · rintro ⟨⟨h1, h2, _⟩, _⟩
          have := hsum0.2 ⟨h1, h2 hb⟩
          omega
        · intro h
          have := hsum0.1 (by omega)
          exact ⟨⟨this.1, fun _ => this.2, hpw⟩, fun _ => hb⟩
    · have hd : decide (u ∈ b) = false := by simp [hb]
      rw [hd]
      have e1 : (if u ∈ b ∧ false = false then 1 else 0) = 0 := if_neg (fun h => hb h.1)
      have e2 : (if u ∈ b ∧ true = false then 1 else 0) = 0 := if_neg (by simp)
      rw [e1, e2]
      have hle := sum_le_one_iff u ks (fun k hk => (ih k hk).1.symm)
      have hCUpw : ((∀ k ∈ ks, CU u k) ∧ (u ∈ b → ∀ k ∈ ks, u ∈ k.verts → u ∈ k.rootBag) ∧
          ks.Pairwise (fun k1 k2 => u ∈ k1.verts → u ∈ k2.verts → u ∈ b)) ↔
          ((∀ k ∈ ks, CU u k) ∧ ks.Pairwise (fun k1 k2 => u ∈ k1.verts → u ∈ k2.verts → False)) := by
        constructor
        · rintro ⟨h1, _, h3⟩
          exact ⟨h1, h3.imp (fun h a b => absurd (h a b) hb)⟩
        · rintro ⟨h1, h3⟩
          exact ⟨h1, fun h => absurd h hb, h3.imp (fun h a b => (h a b).elim)⟩
      have hnv : u ∈ (RT.node b ks).verts ↔ ∃ k ∈ ks, u ∈ k.verts := by
        rw [RT.verts_node]; constructor
        · rintro (h | h)
          · exact absurd h hb
          · exact h
        · intro h; exact Or.inr h
      constructor
      · rw [zero_add, hCUpw]; exact hle.symm
      · have hz : ((ks.map (fun k => tc u k false)).sum = 0) ↔ ∀ k ∈ ks, u ∉ k.verts := by
          rw [List.sum_eq_zero_iff]
          constructor
          · intro h k hk hv
            have := h _ (List.mem_map.2 ⟨k, hk, rfl⟩)
            have := (tc_pos u k hv).1
            omega
          · intro h x hx
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
            exact tc_zero_of_notin u k false (h k hk)
        rw [zero_add, hz]
        constructor
        · rintro ⟨_, h2⟩ k hk hv
          exact hb (h2 (hnv.2 ⟨k, hk, hv⟩))
        · intro h
          have hn : u ∉ (RT.node b ks).verts := fun hv => by
            obtain ⟨k, hk, hk2⟩ := hnv.1 hv
            exact h k hk hk2
          refine ⟨?_, fun hv => absurd hv hn⟩
          have := CU_of_notin u _ hn
          rw [CU_node] at this
          exact this

theorem conn_iff_tc (t : RT) : t.Conn ↔ ∀ u, tc u t false ≤ 1 := by
  rw [conn_iff_CU]
  exact forall_congr' (fun u => (CU_iff_tc u t).1)

/-! ## chains -/

theorem chainToRT_cons_of_ne (n : CNode) {l : List CNode} (hl : l ≠ []) (K : List RT) :
    AR.chainToRT (n :: l) K = .node n.bag (n.junk ++ [AR.chainToRT l K]) := by
  obtain ⟨m, r, rfl⟩ := List.exists_cons_of_ne_nil hl
  rfl

theorem chainToRT_single (n : CNode) (K : List RT) : AR.chainToRT [n] K = .node n.bag (n.junk ++ K) := rfl

theorem dupAfter_cons_succ (j : ℕ) (n : CNode) (r : List CNode) : dupAfter (j + 1) (n :: r) = n :: dupAfter j r := by
  by_cases h : j < r.length
  · rw [dupAfter_of_lt (by simpa using h), dupAfter_of_lt h]
    simp [List.take_succ_cons, List.drop_succ_cons]
  · rw [dupAfter_of_ge (by simp; omega), dupAfter_of_ge (by omega)]

theorem dupAfter_zero (n : CNode) (r : List CNode) : dupAfter 0 (n :: r) = n :: ⟨n.bag, []⟩ :: r := by
  rw [dupAfter_of_lt (by simp)]
  simp

theorem tc_chain_dup (u : ℕ) : ∀ (ns : List CNode) (i : ℕ) (K : List RT) (p : Bool),
    tc u (AR.chainToRT (dupAfter i ns) K) p = tc u (AR.chainToRT ns K) p := by
  intro ns
  induction ns with
  | nil => intro i K p; rw [dupAfter_of_ge (i := i) (ns := []) (by simp)]
  | cons n r ih =>
    intro i K p
    cases i with
    | zero =>
      rw [dupAfter_zero]
      cases r with
      | nil =>
        simp only [AR.chainToRT, tc_node, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, List.nil_append]
        simp
      | cons m r' =>
        simp only [AR.chainToRT, tc_node, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, List.nil_append]
        simp
    | succ j =>
      rw [dupAfter_cons_succ]
      cases r with
      | nil => rw [dupAfter_of_ge (i := j) (ns := []) (by simp)]
      | cons m r' =>
        have hne : dupAfter j (m :: r') ≠ [] := by
          by_cases hj : j < (m :: r').length
          · rw [dupAfter_of_lt hj]; simp
          · rw [dupAfter_of_ge (by omega)]; simp
        rw [chainToRT_cons_of_ne _ hne, chainToRT_cons_of_ne _ (by simp)]
        simp only [tc_node, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, ih j K]

theorem tc_chain_dupOf (u : ℕ) {ns ns' : List CNode} (h : DupOf ns ns') (K : List RT) (p : Bool) :
    tc u (AR.chainToRT ns' K) p = tc u (AR.chainToRT ns K) p := by
  induction h with
  | refl => rfl
  | dup i _ ih => rw [tc_chain_dup, ih]

theorem tc_chain_mapIdx (u : ℕ) : ∀ (ns : List CNode) (g : ℕ → CNode → CNode),
    (∀ i n, (u ∈ (g i n).bag ↔ u ∈ n.bag) ∧ (g i n).junk = n.junk) →
    ∀ (K : List RT) (p : Bool), tc u (AR.chainToRT (ns.mapIdx g) K) p = tc u (AR.chainToRT ns K) p := by
  intro ns
  induction ns with
  | nil => intro g hg K p; simp
  | cons n r ih =>
    intro g hg K p
    rw [List.mapIdx_cons]
    have h0 := hg 0 n
    cases r with
    | nil =>
      simp only [List.mapIdx_nil]
      rw [chainToRT_single, chainToRT_single, tc_node, tc_node, h0.2]
      simp [h0.1]
    | cons m r' =>
      have hne : (List.mapIdx (fun i => g (i + 1)) (m :: r')) ≠ [] := by simp
      rw [chainToRT_cons_of_ne _ hne, chainToRT_cons_of_ne _ (by simp)]
      have := ih (fun i => g (i + 1)) (fun i n => hg (i + 1) n) K
      simp only [tc_node, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, h0.1, h0.2, this]

/-! ## the new vertex -/

theorem tc_chain_prefix_free (v : ℕ) : ∀ (L : List CNode) (K : List RT) (p : Bool), L ≠ [] →
    (∀ n ∈ L, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts) →
    tc v (AR.chainToRT L K) p = tcL v K false := by
  intro L
  induction L with
  | nil => intro K p h; exact absurd rfl h
  | cons n r ih =>
    intro K p _ hL
    obtain ⟨hn1, hn2⟩ := hL n (by simp)
    have hdec : decide (v ∈ n.bag) = false := by simp [hn1]
    have hjz : (n.junk.map (fun k => tc v k false)).sum = 0 := by
      rw [List.sum_eq_zero]
      intro x hx
      obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hx
      exact tc_zero_of_notin v J false (hn2 J hJ)
    cases r with
    | nil =>
      rw [chainToRT_single, tc_node, hdec, List.map_append, List.sum_append, hjz, if_neg (fun h => hn1 h.1),
        ← tcL_eq_sum]
      simp
    | cons m r' =>
      rw [chainToRT_cons_of_ne _ (by simp), tc_node, hdec, if_neg (fun h => hn1 h.1)]
      have := ih K false (by simp) (fun n' hn' => hL n' (List.mem_cons_of_mem _ hn'))
      simp [List.sum_append, hjz, this]

theorem tc_chain_full (v : ℕ) : ∀ (M : List CNode) (K : List RT) (p : Bool), M ≠ [] →
    (∀ n ∈ M, v ∈ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts) →
    tc v (AR.chainToRT M K) p = (if p = false then 1 else 0) + tcL v K true := by
  intro M
  induction M with
  | nil => intro K p h; exact absurd rfl h
  | cons n r ih =>
    intro K p _ hM
    obtain ⟨hn1, hn2⟩ := hM n (by simp)
    have hdec : decide (v ∈ n.bag) = true := by simp [hn1]
    have hjz : (n.junk.map (fun k => tc v k true)).sum = 0 := by
      rw [List.sum_eq_zero]
      intro x hx
      obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hx
      exact tc_zero_of_notin v J true (hn2 J hJ)
    have hif : (if v ∈ n.bag ∧ p = false then 1 else 0) = (if p = false then 1 else 0) := by
      by_cases hp : p = false <;> simp [hp, hn1]
    cases r with
    | nil =>
      rw [chainToRT_single, tc_node, hdec, List.map_append, List.sum_append, hjz, hif, ← tcL_eq_sum]
      simp
    | cons m r' =>
      rw [chainToRT_cons_of_ne _ (by simp), tc_node, hdec, hif]
      have := ih K true (by simp) (fun n' hn' => hM n' (List.mem_cons_of_mem _ hn'))
      simp [List.sum_append, hjz, this]

/-! ## vertices and bags of a chain -/

theorem mem_bags_chainToRT (K : List RT) : ∀ (n : List CNode), n ≠ [] → ∀ (Y : Finset ℕ),
    Y ∈ (AR.chainToRT n K).bags ↔ (∃ y ∈ n, Y = y.bag) ∨ (∃ y ∈ n, ∃ J ∈ y.junk, Y ∈ J.bags) ∨
      ∃ K' ∈ K, Y ∈ K'.bags := by
  intro n
  induction n with
  | nil => intro h; exact absurd rfl h
  | cons a r ih =>
    intro _ Y
    cases r with
    | nil =>
      rw [chainToRT_single, RT.bags_node]
      simp only [List.mem_append, List.mem_singleton, exists_eq_left]
      constructor
      · rintro (h | ⟨k, hk | hk, hY⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨k, hk, hY⟩)
        · exact Or.inr (Or.inr ⟨k, hk, hY⟩)
      · rintro (h | ⟨k, hk, hY⟩ | ⟨k, hk, hY⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inl hk, hY⟩
        · exact Or.inr ⟨k, Or.inr hk, hY⟩
    | cons m r' =>
      rw [chainToRT_cons_of_ne _ (by simp), RT.bags_node]
      have IH := ih (by simp) Y
      constructor
      · rintro (h | ⟨k, hk, hY⟩)
        · exact Or.inl ⟨a, List.mem_cons_self, h⟩
        · rcases List.mem_append.1 hk with hk | hk
          · exact Or.inr (Or.inl ⟨a, List.mem_cons_self, k, hk, hY⟩)
          · rw [List.mem_singleton] at hk
            subst hk
            rcases IH.1 hY with ⟨y, hy, hYy⟩ | ⟨y, hy, J, hJ, hYJ⟩ | h
            · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hYy⟩
            · exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, J, hJ, hYJ⟩)
            · exact Or.inr (Or.inr h)
      · rintro (⟨y, hy, hYy⟩ | ⟨y, hy, J, hJ, hYJ⟩ | h)
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact Or.inl hYy
          · exact Or.inr ⟨AR.chainToRT (m :: r') K, List.mem_append_right _ (List.mem_singleton_self _),
              IH.2 (Or.inl ⟨y, hy, hYy⟩)⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact Or.inr ⟨J, List.mem_append_left _ hJ, hYJ⟩
          · exact Or.inr ⟨AR.chainToRT (m :: r') K, List.mem_append_right _ (List.mem_singleton_self _),
              IH.2 (Or.inr (Or.inl ⟨y, hy, J, hJ, hYJ⟩))⟩
        · exact Or.inr ⟨AR.chainToRT (m :: r') K, List.mem_append_right _ (List.mem_singleton_self _),
            IH.2 (Or.inr (Or.inr h))⟩

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeRun` -/

section

/-!
# The topology of the realised decomposition (work package C5, part 5)

`TI v t t'` collects what the introduction of the fresh vertex `v` does to a rooted tree `t`, turning it into `t'`
(same tree up to duplicated nodes, `v` added to a connected region, junk branches attached): vertex sets, bags, and the
number of tops of every vertex other than `v`.  We prove `TI` for a chain whose middle segment receives `v`
(`chain_region_TI`) and for a chain whose kids change (`chain_kids_TI`).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

structure TI (v : ℕ) (t t' : RT) : Prop where
  vsub : ∀ x, x ∈ t'.verts → x ∈ t.verts ∨ x = v
  vsup : ∀ x, x ∈ t.verts → x ∈ t'.verts
  bnew : ∀ Y ∈ t'.bags, v ∈ Y ∨ ∃ X ∈ t.bags, Y ⊆ X
  bsup : ∀ X ∈ t.bags, ∃ Y ∈ t'.bags, X ⊆ Y
  tcne : ∀ u, u ≠ v → ∀ p, tc u t' p = tc u t p

theorem TI.refl (v : ℕ) (t : RT) : TI v t t :=
  ⟨fun x hx => Or.inl hx, fun x hx => hx, fun Y hY => Or.inr ⟨Y, hY, subset_rfl⟩, fun X hX => ⟨X, hX, subset_rfl⟩,
    fun u _ p => rfl⟩

/-! ## lists of kids -/

theorem forall2_exists_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b := by
  intro l l' h
  induction h with
  | nil => intro b hb; simp at hb
  | @cons a b l l' hab _ ih =>
    intro b' hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact ⟨a, by simp, hab⟩
    · obtain ⟨a', ha', h'⟩ := ih b' hb'
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem forall2_exists_left {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b := by
  intro l l' h
  induction h with
  | nil => intro a ha; simp at ha
  | @cons a b l l' hab _ ih =>
    intro a' ha'
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact ⟨b, by simp, hab⟩
    · obtain ⟨b', hb', h'⟩ := ih a' ha'
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

theorem tcL_of_forall2 {v : ℕ} {K K' : List RT} (h : List.Forall₂ (TI v) K K') {u : ℕ} (hu : u ≠ v) (p : Bool) :
    tcL u K' p = tcL u K p := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [tcL, hab.tcne u hu p, ih]

theorem tc_chain_kids (u : ℕ) : ∀ (ns : List CNode) (K K' : List RT), ns ≠ [] → (∀ p, tcL u K' p = tcL u K p) →
    ∀ p, tc u (AR.chainToRT ns K') p = tc u (AR.chainToRT ns K) p := by
  intro ns
  induction ns with
  | nil => intro K K' h; exact absurd rfl h
  | cons n r ih =>
    intro K K' _ hK p
    cases r with
    | nil =>
      rw [chainToRT_single, chainToRT_single, tc_node, tc_node]
      simp only [List.map_append, List.sum_append, ← tcL_eq_sum, hK]
    | cons m r' =>
      rw [chainToRT_cons_of_ne n (l := m :: r') (by simp) K', chainToRT_cons_of_ne n (l := m :: r') (by simp) K]
      simp only [tc_node, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, ih K K' (by simp) hK]

/-! ## duplicated chains -/

theorem DupOf.sub {ns ns' : List CNode} (h : DupOf ns ns') : ∀ n ∈ ns, n ∈ ns' := by
  induction h with
  | refl => intro n hn; exact hn
  | @dup ns' i _ ih =>
    intro n hn
    have := ih n hn
    by_cases hi : i < ns'.length
    · rw [dupAfter_of_lt hi]
      have h2 : n ∈ ns'.take (i + 1) ++ ns'.drop (i + 1) := by rw [List.take_append_drop]; exact this
      rcases List.mem_append.1 h2 with h3 | h3
      · exact List.mem_append_left _ (List.mem_append_left _ h3)
      · exact List.mem_append_right _ h3
    · rw [dupAfter_of_ge (by omega)]; exact this

theorem DupOf.info {ns ns2 : List CNode} (h : DupOf ns ns2) :
    ∀ n ∈ ns2, ∃ n0 ∈ ns, n.bag = n0.bag ∧ ∀ J ∈ n.junk, J ∈ n0.junk := by
  intro n hn
  rcases h.mem n hn with h1 | ⟨n0, h1, rfl⟩
  · exact ⟨n, h1, rfl, fun J hJ => hJ⟩
  · exact ⟨n0, h1, rfl, fun J hJ => by simp at hJ⟩

theorem av_bag (v : ℕ) (n : CNode) : (av v n).bag = insert v n.bag := rfl

/-! ## a chain whose middle segment receives `v` -/

theorem chain_region_TI (v : ℕ) {ns L M R : List CNode} {K K' : List RT} {chain'' : List CNode} (hns : ns ≠ [])
    (hdup : DupOf ns (L ++ M ++ R)) (hne'' : chain'' ≠ [])
    (hfree : ∀ n ∈ ns, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts)
    (hK : List.Forall₂ (TI v) K K')
    (hc1 : chain'' = L ++ M.map (av v) ++ R)
    (hmap : ∃ g : ℕ → CNode → CNode, (∀ i n, (∀ u, u ≠ v → (u ∈ (g i n).bag ↔ u ∈ n.bag)) ∧
        (g i n).junk = n.junk) ∧ chain'' = (L ++ M ++ R).mapIdx g) :
    TI v (AR.chainToRT ns K) (AR.chainToRT chain'' K') := by
  have hinfo := hdup.info
  have hsub := hdup.sub
  have hb := mem_bags_chainToRT K ns hns
  have hb' := mem_bags_chainToRT K' chain'' hne''
  -- membership in the new chain
  have hmem : ∀ y ∈ chain'', y ∈ (L ++ M ++ R) ∨ (∃ n ∈ M, y = av v n) := by
    intro y hy
    rw [hc1] at hy
    simp only [List.mem_append, List.mem_map] at hy
    rcases hy with (hy | ⟨n, hn, rfl⟩) | hy
    · exact Or.inl (by simp [hy])
    · exact Or.inr ⟨n, hn, rfl⟩
    · exact Or.inl (by simp [hy])
  have hmem' : ∀ n ∈ (L ++ M ++ R), n ∈ chain'' ∨ av v n ∈ chain'' := by
    intro n hn
    rw [hc1]
    simp only [List.mem_append] at hn ⊢
    rcases hn with (hn | hn) | hn
    · exact Or.inl (Or.inl (Or.inl hn))
    · exact Or.inr (Or.inl (Or.inr (List.mem_map.2 ⟨n, hn, rfl⟩)))
    · exact Or.inl (Or.inr hn)
  -- v-freeness of the (duplicated) nodes
  have hfree2 : ∀ n ∈ (L ++ M ++ R), v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts := by
    intro n hn
    obtain ⟨n0, hn0, hbg, hj⟩ := hinfo n hn
    obtain ⟨h1, h2⟩ := hfree n0 hn0
    exact ⟨by rw [hbg]; exact h1, fun J hJ => h2 J (hj J hJ)⟩
  have hMsub : ∀ n ∈ M, n ∈ (L ++ M ++ R) := fun n hn => by simp [hn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- vsub
    intro x hx
    rw [mem_verts_chainToRT] at hx ⊢
    rcases hx with ⟨y, hy, hxy⟩ | ⟨y, hy, J, hJ, hxJ⟩ | ⟨k', hk', hxk⟩
    · rcases hmem y hy with hn | ⟨n, hn, rfl⟩
      · obtain ⟨n0, hn0, hbg, -⟩ := hinfo y hn
        exact Or.inl (Or.inl ⟨n0, hn0, by rw [← hbg]; exact hxy⟩)
      · obtain ⟨n0, hn0, hbg, -⟩ := hinfo n (hMsub n hn)
        rw [av_bag, Finset.mem_insert] at hxy
        rcases hxy with rfl | hxy
        · exact Or.inr rfl
        · exact Or.inl (Or.inl ⟨n0, hn0, by rw [← hbg]; exact hxy⟩)
    · rcases hmem y hy with hn | ⟨n, hn, rfl⟩
      · obtain ⟨n0, hn0, hbg, hj⟩ := hinfo y hn
        exact Or.inl (Or.inr (Or.inl ⟨n0, hn0, J, hj J hJ, hxJ⟩))
      · obtain ⟨n0, hn0, hbg, hj⟩ := hinfo n (hMsub n hn)
        exact Or.inl (Or.inr (Or.inl ⟨n0, hn0, J, hj J hJ, hxJ⟩))
    · obtain ⟨k, hk, hkk⟩ := forall2_exists_right hK k' hk'
      rcases hkk.vsub x hxk with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨k, hk, h⟩))
      · exact Or.inr h
  · -- vsup
    intro x hx
    rw [mem_verts_chainToRT] at hx ⊢
    rcases hx with ⟨y, hy, hxy⟩ | ⟨y, hy, J, hJ, hxJ⟩ | ⟨k, hk, hxk⟩
    · rcases hmem' y (hsub y hy) with h | h
      · exact Or.inl ⟨y, h, hxy⟩
      · exact Or.inl ⟨av v y, h, by rw [av_bag]; exact Finset.mem_insert_of_mem hxy⟩
    · rcases hmem' y (hsub y hy) with h | h
      · exact Or.inr (Or.inl ⟨y, h, J, hJ, hxJ⟩)
      · exact Or.inr (Or.inl ⟨av v y, h, J, hJ, hxJ⟩)
    · obtain ⟨k', hk', hkk⟩ := forall2_exists_left hK k hk
      exact Or.inr (Or.inr ⟨k', hk', hkk.vsup x hxk⟩)
  · -- bnew
    intro Y hY
    rcases (hb' Y).1 hY with ⟨y, hy, hYy⟩ | ⟨y, hy, J, hJ, hYJ⟩ | ⟨k', hk', hYk⟩
    · rcases hmem y hy with hn | ⟨n, hn, rfl⟩
      · obtain ⟨n0, hn0, hbg, -⟩ := hinfo y hn
        exact Or.inr ⟨n0.bag, (hb _).2 (Or.inl ⟨n0, hn0, rfl⟩), by rw [hYy, hbg]⟩
      · left
        rw [hYy, av_bag]
        exact Finset.mem_insert_self _ _
    · rcases hmem y hy with hn | ⟨n, hn, rfl⟩
      · obtain ⟨n0, hn0, hbg, hj⟩ := hinfo y hn
        exact Or.inr ⟨Y, (hb Y).2 (Or.inr (Or.inl ⟨n0, hn0, J, hj J hJ, hYJ⟩)), subset_rfl⟩
      · obtain ⟨n0, hn0, hbg, hj⟩ := hinfo n (hMsub n hn)
        exact Or.inr ⟨Y, (hb Y).2 (Or.inr (Or.inl ⟨n0, hn0, J, hj J hJ, hYJ⟩)), subset_rfl⟩
    · obtain ⟨k, hk, hkk⟩ := forall2_exists_right hK k' hk'
      rcases hkk.bnew Y hYk with h | ⟨X, hX, hYX⟩
      · exact Or.inl h
      · exact Or.inr ⟨X, (hb X).2 (Or.inr (Or.inr ⟨k, hk, hX⟩)), hYX⟩
  · -- bsup
    intro X hX
    rcases (hb X).1 hX with ⟨y, hy, hXy⟩ | ⟨y, hy, J, hJ, hXJ⟩ | ⟨k, hk, hXk⟩
    · rcases hmem' y (hsub y hy) with h | h
      · exact ⟨y.bag, (hb' _).2 (Or.inl ⟨y, h, rfl⟩), by rw [hXy]⟩
      · exact ⟨(av v y).bag, (hb' _).2 (Or.inl ⟨av v y, h, rfl⟩),
          by rw [hXy, av_bag]; exact Finset.subset_insert _ _⟩
    · rcases hmem' y (hsub y hy) with h | h
      · exact ⟨X, (hb' _).2 (Or.inr (Or.inl ⟨y, h, J, hJ, hXJ⟩)), subset_rfl⟩
      · exact ⟨X, (hb' _).2 (Or.inr (Or.inl ⟨av v y, h, J, hJ, hXJ⟩)), subset_rfl⟩
    · obtain ⟨k', hk', hkk⟩ := forall2_exists_left hK k hk
      obtain ⟨Y, hY, hXY⟩ := hkk.bsup X hXk
      exact ⟨Y, (hb' _).2 (Or.inr (Or.inr ⟨k', hk', hY⟩)), hXY⟩
  · -- tcne
    intro u hu p
    obtain ⟨g, hg, hc2⟩ := hmap
    rw [hc2, tc_chain_mapIdx u _ g (fun i n => ⟨(hg i n).1 u hu, (hg i n).2⟩), tc_chain_dupOf u hdup]
    exact tc_chain_kids u ns K K' hns (tcL_of_forall2 hK hu) p

/-- Only the kids change. -/
theorem chain_kids_TI (v : ℕ) {ns : List CNode} {K K' : List RT} (hns : ns ≠ [])
    (hfree : ∀ n ∈ ns, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts)
    (hK : List.Forall₂ (TI v) K K') :
    TI v (AR.chainToRT ns K) (AR.chainToRT ns K') := by
  have := chain_region_TI v (ns := ns) (L := ns) (M := []) (R := []) (K := K) (K' := K') (chain'' := ns) hns
    (by simpa using DupOf.refl (ns := ns)) hns hfree hK (by simp)
    ⟨fun _ n => n, fun i n => ⟨fun u _ => Iff.rfl, rfl⟩,
      by simp only [List.append_nil]; exact (List.ext_getElem (by simp) (by intro i h1 h2; simp)).symm⟩
  exact this

/-! ## the tops of the new vertex -/

theorem tc_v_MR (v : ℕ) {M R : List CNode} {K' : List RT} (hM : M ≠ [])
    (hMj : ∀ n ∈ M, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts)
    (hR : ∀ n ∈ R, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts)
    (hK1 : R = [] → tcL v K' true = 0) (hK2 : R ≠ [] → tcL v K' false = 0) (p : Bool) :
    tc v (AR.chainToRT (M.map (av v) ++ R) K') p = if p = false then 1 else 0 := by
  have hMfull : ∀ n ∈ M.map (av v), v ∈ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn
    exact ⟨by rw [av_bag]; exact Finset.mem_insert_self _ _, (hMj m hm).2⟩
  have hMne : M.map (av v) ≠ [] := by simpa using hM
  by_cases hRe : R = []
  · subst hRe
    rw [List.append_nil, tc_chain_full v _ K' p hMne hMfull, hK1 rfl]
    simp
  · rw [chainToRT_append _ _ K' hMne hRe, tc_chain_full v _ [AR.chainToRT R K'] p hMne hMfull]
    have := tc_chain_prefix_free v R K' true hRe hR
    have h2 := hK2 hRe
    simp only [tcL, this, h2]
    simp

theorem tc_v_region (v : ℕ) {L M R : List CNode} {K' : List RT} (hM : M ≠ [])
    (hL : ∀ n ∈ L, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts)
    (hMj : ∀ n ∈ M, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts)
    (hR : ∀ n ∈ R, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts)
    (hK1 : R = [] → tcL v K' true = 0) (hK2 : R ≠ [] → tcL v K' false = 0) (p : Bool) :
    tc v (AR.chainToRT (L ++ M.map (av v) ++ R) K') p = if L = [] ∧ p = true then 0 else 1 := by
  have hMne : M.map (av v) ++ R ≠ [] := fun h => hM (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1)
  rw [List.append_assoc]
  by_cases hLe : L = []
  · subst hLe
    rw [List.nil_append, tc_v_MR v hM hMj hR hK1 hK2 p]
    by_cases hp : p = false <;> simp [hp]
  · rw [chainToRT_append _ _ K' hLe hMne, tc_chain_prefix_free v L _ p hLe hL]
    simp only [tcL]
    rw [tc_v_MR v hM hMj hR hK1 hK2 false]
    simp [hLe]

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeRegion` -/

section

/-!
# The characteristic of a chain with a region (work package C5, part 6)

`region_norm`: the normal form of the profile (with respect to `insert v B`) of a chain `L ++ M⁺ ++ R` (the middle
segment `M` with `v` added) with kids `K'` equals the normal form of the *nested* raw characteristic
`regionQ` : run `S` (sizes of `L`) above run `S ∪ {v}` (sizes of `M⁺`) above run `S` (sizes of `R`) above the kids.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem bags_free_of_verts {v : ℕ} {t : RT} (h : v ∉ t.verts) : ∀ X ∈ t.bags, v ∉ X := by
  intro X hX hv
  exact h ((RT.mem_verts_iff t v).2 ⟨X, hX, hv⟩)

/-- Junk stays prunable after adding a fresh vertex to the boundary. -/
theorem junk_keep {v : ℕ} {B S σ : Finset ℕ} {J : RT} (hJ : Jk B S J) (hv : v ∉ J.verts) (hσ : S ⊆ σ) :
    keep σ (norm (RT.prof (insert v B) J)) = false := by
  rw [prof_insert_of_free v B J (bags_free_of_verts hv)]
  have h1 : norm (RT.prof B J) = J.char B := rfl
  rw [h1, char_eq_charF, AR.keep_charF]
  obtain ⟨hleaf, hsub⟩ := hJ
  simp [hleaf, hsub.trans hσ]

/-- An unchanged kid keeps its characteristic. -/
theorem norm_prof_kid {v : ℕ} {B : Finset ℕ} {k : AR} (hk : Canon B k) (hv : v ∉ (AR.toRT k).verts) :
    norm (RT.prof (insert v B) (AR.toRT k)) = AR.charF Finset.card k := by
  rw [prof_insert_of_free v B _ (bags_free_of_verts hv)]
  have : norm (RT.prof B (AR.toRT k)) = (AR.toRT k).char B := rfl
  rw [this, char_eq_charF, analyze_toRT B k hk]

/-- The raw nested characteristic of a chain with a region. -/
def regionQ (v : ℕ) (S : Finset ℕ) (L M R : List CNode) (KQ : List CT) : CT :=
  let Rq : List CT := if R = [] then KQ else [CT.node S (typical (csz R)) KQ]
  let Mq : CT := CT.node (insert v S) (typical (csz (M.map (av v)))) Rq
  if L = [] then Mq else CT.node S (typical (csz L)) [Mq]

theorem inter_insert_of_not_mem {v : ℕ} {X B : Finset ℕ} (hv : v ∉ X) : X ∩ insert v B = X ∩ B := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨h1, rfl | h2⟩
    · exact absurd h1 hv
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩

theorem inter_insert_insert {v : ℕ} {X B : Finset ℕ} : insert v X ∩ insert v B = insert v (X ∩ B) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert]
  tauto

theorem region_norm (v : ℕ) (B S : Finset ℕ) (hvB : v ∉ B) {ns L M R : List CNode} {K' : List RT} (KQ : List CT)
    (hM : M ≠ [])
    (hinfo : ∀ n ∈ L ++ M ++ R, ∃ n0 ∈ ns, n.bag = n0.bag ∧ ∀ J ∈ n.junk, J ∈ n0.junk)
    (hbase : ∀ n0 ∈ ns, n0.bag ∩ B = S ∧ v ∉ n0.bag ∧ ∀ J ∈ n0.junk, Jk B S J ∧ v ∉ J.verts)
    (hKQ : KQ.map norm = (K'.map (RT.prof (insert v B))).map norm) :
    norm (RT.prof (insert v B) (AR.chainToRT (L ++ M.map (av v) ++ R) K')) = norm (regionQ v S L M R KQ) := by
  have hn0 : ∀ n ∈ L ++ M ++ R, n.bag ∩ B = S ∧ v ∉ n.bag ∧ ∀ J ∈ n.junk, Jk B S J ∧ v ∉ J.verts := by
    intro n hn
    obtain ⟨n0, hn0, hb, hj⟩ := hinfo n hn
    obtain ⟨h1, h2, h3⟩ := hbase n0 hn0
    exact ⟨by rw [hb]; exact h1, by rw [hb]; exact h2, fun J hJ => h3 J (hj J hJ)⟩
  have hL : ∀ n ∈ L, n.bag ∩ insert v B = S ∧ ∀ J ∈ n.junk, keep S (norm (RT.prof (insert v B) J)) = false := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hn0 n (by simp [hn])
    exact ⟨by rw [inter_insert_of_not_mem h2]; exact h1,
      fun J hJ => junk_keep (h3 J hJ).1 (h3 J hJ).2 subset_rfl⟩
  have hR : ∀ n ∈ R, n.bag ∩ insert v B = S ∧ ∀ J ∈ n.junk, keep S (norm (RT.prof (insert v B) J)) = false := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hn0 n (by simp [hn])
    exact ⟨by rw [inter_insert_of_not_mem h2]; exact h1,
      fun J hJ => junk_keep (h3 J hJ).1 (h3 J hJ).2 subset_rfl⟩
  have hMo : ∀ n ∈ M.map (av v), n.bag ∩ insert v B = insert v S ∧
      ∀ J ∈ n.junk, keep (insert v S) (norm (RT.prof (insert v B) J)) = false := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn
    obtain ⟨h1, h2, h3⟩ := hn0 m (by simp [hm])
    exact ⟨by rw [av_bag, inter_insert_insert, h1],
      fun J hJ => junk_keep (h3 J hJ).1 (h3 J hJ).2 (Finset.subset_insert _ _)⟩
  have hMne : M.map (av v) ≠ [] := by simpa using hM
  -- generic step
  have step : ∀ (C : List CNode) (ℓ : Finset ℕ) (K : List RT) (KQ' : List CT), C ≠ [] →
      (∀ n ∈ C, n.bag ∩ insert v B = ℓ ∧ ∀ J ∈ n.junk, keep ℓ (norm (RT.prof (insert v B) J)) = false) →
      KQ'.map norm = (K.map (RT.prof (insert v B))).map norm →
      norm (RT.prof (insert v B) (AR.chainToRT C K)) = norm (CT.node ℓ (typical (csz C)) KQ') := by
    intro C ℓ K KQ' hC hok hK
    rw [chain_norm (insert v B) ℓ C K hC hok, norm_node', hK]
  have hRstep : R ≠ [] → norm (RT.prof (insert v B) (AR.chainToRT R K')) =
      norm (CT.node S (typical (csz R)) KQ) := fun hRe => step R S K' KQ hRe hR hKQ
  -- the middle part
  have hMstep : norm (RT.prof (insert v B) (AR.chainToRT (M.map (av v) ++ R) K')) =
      norm (CT.node (insert v S) (typical (csz (M.map (av v)))) (if R = [] then KQ else [CT.node S (typical (csz R)) KQ])) := by
    by_cases hRe : R = []
    · subst hRe
      rw [List.append_nil, if_pos rfl]
      exact step _ _ K' KQ hMne hMo hKQ
    · rw [if_neg hRe, chainToRT_append _ _ K' hMne hRe]
      apply step _ _ [AR.chainToRT R K'] _ hMne hMo
      simp only [List.map_cons, List.map_nil, hRstep hRe]
  have hMne' : M.map (av v) ++ R ≠ [] := fun h => hMne (List.append_eq_nil_iff.1 h).1
  by_cases hLe : L = []
  · subst hLe
    rw [List.nil_append, hMstep]
    simp [regionQ]
  · rw [List.append_assoc, chainToRT_append _ _ K' hLe hMne']
    have := step L S [AR.chainToRT (M.map (av v) ++ R) K'] [CT.node (insert v S) (typical (csz (M.map (av v))))
      (if R = [] then KQ else [CT.node S (typical (csz R)) KQ])] hLe hL (by
        simp only [List.map_cons, List.map_nil, hMstep])
    rw [this]
    simp [regionQ, hLe]

/-- Everything about a chain with a region, in one statement. -/
theorem region_PRC (v : ℕ) (B S : Finset ℕ) (hvB : v ∉ B) {ns L M R : List CNode} {ks : List AR}
    {K' : List RT} (KQ : List CT) {chain'' : List CNode} (hns : ns ≠ []) (hM : M ≠ [])
    (hbase : ∀ n0 ∈ ns, n0.bag ∩ B = S ∧ v ∉ n0.bag ∧ ∀ J ∈ n0.junk, Jk B S J ∧ v ∉ J.verts)
    (hdup : DupOf ns (L ++ M ++ R)) (hchain : chain'' = L ++ M.map (av v) ++ R)
    (hmap : ∃ g : ℕ → CNode → CNode, (∀ i n, (∀ u, u ≠ v → (u ∈ (g i n).bag ↔ u ∈ n.bag)) ∧
        (g i n).junk = n.junk) ∧ chain'' = (L ++ M ++ R).mapIdx g)
    (hK : List.Forall₂ (TI v) (ks.map AR.toRT) K')
    (hK1 : R = [] → tcL v K' true = 0) (hK2 : R ≠ [] → tcL v K' false = 0)
    (hKQ : KQ.map norm = (K'.map (RT.prof (insert v B))).map norm) :
    TI v (AR.chainToRT ns (ks.map AR.toRT)) (AR.chainToRT chain'' K') ∧
    (∀ p, tc v (AR.chainToRT chain'' K') p = if L = [] ∧ p = true then 0 else 1) ∧
    norm (RT.prof (insert v B) (AR.chainToRT chain'' K')) = norm (regionQ v S L M R KQ) ∧
    (∀ Y ∈ (AR.chainToRT chain'' K').bags, v ∈ Y → (∃ m ∈ M, Y = insert v m.bag) ∨ ∃ k' ∈ K', Y ∈ k'.bags) ∧
    (∀ m ∈ M, insert v m.bag ∈ (AR.chainToRT chain'' K').bags) := by
  have hinfo := hdup.info
  have hfree : ∀ n ∈ ns, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts :=
    fun n hn => ⟨(hbase n hn).2.1, fun J hJ => ((hbase n hn).2.2 J hJ).2⟩
  have hfree2 : ∀ n ∈ (L ++ M ++ R), v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts := by
    intro n hn
    obtain ⟨n0, hn0, hbg, hj⟩ := hinfo n hn
    obtain ⟨h1, h2⟩ := hfree n0 hn0
    exact ⟨by rw [hbg]; exact h1, fun J hJ => h2 J (hj J hJ)⟩
  have hne'' : chain'' ≠ [] := by
    obtain ⟨m0, M', rfl⟩ := List.exists_cons_of_ne_nil hM
    rw [hchain]; simp
  have hb' := mem_bags_chainToRT K' chain'' hne''
  refine ⟨chain_region_TI v hns hdup hne'' hfree hK hchain hmap, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [hchain]
    exact tc_v_region v hM (fun n hn => hfree2 n (by simp [hn])) (fun n hn => hfree2 n (by simp [hn]))
      (fun n hn => hfree2 n (by simp [hn])) hK1 hK2 p
  · rw [hchain]
    exact region_norm v B S hvB KQ hM hinfo hbase hKQ
  · intro Y hY hvY
    rcases (hb' Y).1 hY with ⟨y, hy, rfl⟩ | ⟨y, hy, J, hJ, hYJ⟩ | ⟨k', hk', hYk⟩
    · rw [hchain] at hy
      simp only [List.mem_append, List.mem_map] at hy
      rcases hy with (hy | ⟨m, hm, rfl⟩) | hy
      · exact absurd hvY (hfree2 y (by simp [hy])).1
      · exact Or.inl ⟨m, hm, rfl⟩
      · exact absurd hvY (hfree2 y (by simp [hy])).1
    · rw [hchain] at hy
      simp only [List.mem_append, List.mem_map] at hy
      have hJv : v ∈ J.verts := (RT.mem_verts_iff J v).2 ⟨Y, hYJ, hvY⟩
      rcases hy with (hy | ⟨m, hm, rfl⟩) | hy
      · exact absurd hJv ((hfree2 y (by simp [hy])).2 J hJ)
      · exact absurd hJv ((hfree2 m (by simp [hm])).2 J hJ)
      · exact absurd hJv ((hfree2 y (by simp [hy])).2 J hJ)
    · exact Or.inr ⟨k', hk', hYk⟩
  · intro m hm
    rw [hb']
    left
    exact ⟨av v m, by rw [hchain]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hm)), rfl⟩

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeWin` -/

section

/-!
# The region step `processRun` realises `winPlans` (work package C5, part 7)

Definitions of the run-level invariants (`RunOk`, `PRC`, `KC`) and the plan-level lemmas.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- A canonical analysed run, disjoint from the fresh vertex. -/
structure RunOk (v : ℕ) (B : Finset ℕ) (x : AR) : Prop where
  canon : Canon B x
  free : v ∉ (AR.toRT x).verts

theorem runOk_run {v : ℕ} {B S : Finset ℕ} {ns : List CNode} {ks : List AR} (h : RunOk v B (.run S ns ks)) :
    ns ≠ [] ∧ (∀ n0 ∈ ns, n0.bag ∩ B = S ∧ v ∉ n0.bag ∧ ∀ J ∈ n0.junk, Jk B S J ∧ v ∉ J.verts) ∧
    (∀ k ∈ ks, RunOk v B k) ∧ (ks = [] → ns.length = 1) ∧ (∀ k ∈ ks, prunedB S k = false) ∧ S ⊆ B ∧
    (∀ k ∈ ks, v ∉ (AR.toRT k).verts) := by
  obtain ⟨hc, hf⟩ := h
  rw [canon_run] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
  rw [AR.toRT_run, mem_verts_chainToRT] at hf
  push_neg at hf
  obtain ⟨hf1, hf2, hf3⟩ := hf
  have hkf : ∀ k ∈ ks, v ∉ (AR.toRT k).verts := fun k hk => hf3 _ (List.mem_map.2 ⟨k, hk, rfl⟩)
  refine ⟨h1, fun n0 hn0 => ⟨(h2 n0 hn0).1, hf1 n0 hn0, fun J hJ => ⟨(h2 n0 hn0).2 J hJ, hf2 n0 hn0 J hJ⟩⟩,
    fun k hk => ⟨h7 k hk, hkf k hk⟩, h6, h3, ?_, hkf⟩
  obtain ⟨n0, hn0⟩ := List.exists_mem_of_ne_nil ns h1
  rw [← (h2 n0 hn0).1]; exact Finset.inter_subset_right

theorem verts_charF_sub {B : Finset ℕ} : ∀ x : AR, Canon B x → CT.verts (AR.charF Finset.card x) ⊆ B := by
  intro x
  induction x using AR.ind with
  | _ S c ks ih =>
    intro h
    rw [canon_run] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    rw [AR.charF_run, CT.verts_node]
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨n0, hn0⟩ := List.exists_mem_of_ne_nil c h1
      have := (h2 n0 hn0).1
      rw [← this] at hy
      exact (Finset.mem_inter.1 hy).2
    · obtain ⟨k, hk, hyk⟩ := (CT.mem_vertsL).1 hy
      obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk
      exact ih k0 hk0 (h7 k0 hk0) hyk

theorem nested_ins {v : ℕ} {B : Finset ℕ} (hv : v ∉ B) (p : CT) (σ : Finset ℕ) (hb : CT.verts p ⊆ B)
    (h : Nested (insert v σ) p) : Nested σ p := by
  cases p with
  | node S y ks =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, h2⟩
    intro x hx
    have := h1 hx
    rcases Finset.mem_insert.1 this with rfl | h3
    · exact absurd (hb (by simp [CT.verts_node, hx])) hv
    · exact h3

/-! ## kid choices -/

theorem kidChoices_forall2 (v : ℕ) : ∀ (ks : List CT) (combo : List (Option WPlan × CT × Finset ℕ)),
    combo ∈ kidChoices v ks ↔
      List.Forall₂ (fun k o => (o.1 = none ∧ o.2.1 = k ∧ o.2.2 = ∅) ∨
        (∃ wp, o.1 = some wp ∧ (wp, o.2.1, o.2.2) ∈ winPlans v 0 k)) ks combo := by
  intro ks
  induction ks with
  | nil =>
    intro combo
    simp only [kidChoices, List.mem_singleton]
    constructor
    · rintro rfl; exact List.Forall₂.nil
    · intro h; cases h; rfl
  | cons k ks ih =>
    intro combo
    simp only [kidChoices, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨o, ho, combo', hc', rfl⟩
      refine List.Forall₂.cons ?_ ((ih combo').1 hc')
      rcases List.mem_cons.1 ho with rfl | ho
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
        exact Or.inr ⟨p.1, rfl, hp⟩
    · intro h
      cases h with
      | cons hk hrest =>
        rename_i o combo'
        refine ⟨o, ?_, combo', (ih combo').2 hrest, rfl⟩
        rcases hk with ⟨h1, h2, h3⟩ | ⟨wp, h1, h2⟩
        · apply List.mem_cons.2; left
          obtain ⟨o1, o2, o3⟩ := o
          simp only at h1 h2 h3
          subst h1; subst h2; subst h3; rfl
        · apply List.mem_cons_of_mem
          obtain ⟨o1, o2, o3⟩ := o
          simp only at h1 h2
          subst h1
          exact List.mem_map.2 ⟨(wp, o2, o3), h2, rfl⟩

/-! ## small lemmas -/

theorem dom_maxOf_le {a b : List ℕ} (h : Dom a b) : maxOf a ≤ maxOf b := by
  obtain ⟨a', b', ha, hb, hle⟩ := h
  have key : ∀ (a' b' : List ℕ), LeSeq a' b' → ∀ x ∈ a', x ≤ maxOf b' := by
    intro a' b' hle
    induction hle with
    | nil => intro x hx; simp at hx
    | @cons x y l1 l2 hxy _ ih =>
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy.trans (le_maxOf (List.mem_cons_self))
      · exact (ih z hz).trans (by rw [maxOf_cons]; exact le_max_right _ _)
  have h1 : maxOf a ≤ maxOf a' := maxOf_le fun x hx => le_maxOf ((ha.mem).2 hx)
  have h2 : maxOf b' ≤ maxOf b := maxOf_le fun x hx => le_maxOf ((hb.mem).1 hx)
  refine h1.trans ((maxOf_le fun x hx => key a' b' hle x hx).trans h2)

theorem csz_map_av {v : ℕ} {M : List CNode} (h : ∀ n ∈ M, v ∉ n.bag) : csz (M.map (av v)) = (csz M).map (· + 1) := by
  unfold csz
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro n hn
  simp [av_bag, Finset.card_insert_of_notMem (h n hn)]

theorem mem_csz {ns : List CNode} {n : CNode} (h : n ∈ ns) : n.bag.card ∈ csz ns :=
  List.mem_map.2 ⟨n, h, rfl⟩

/-! ## the invariant of a processed run -/

/-- What `processRun` achieves on a run: topology, new vertex, coverage, characteristic, width. -/
structure PRC (v : ℕ) (B : Finset ℕ) (x x' : AR) (rep : CT) (cov : Finset ℕ) (hasPre : Bool) : Prop where
  ti : TI v (AR.toRT x) (AR.toRT x')
  tcv : ∀ p, tc v (AR.toRT x') p = if hasPre = false ∧ p = true then 0 else 1
  vin : v ∈ (AR.toRT x').verts
  cov : ∀ u ∈ cov, ∃ Y ∈ (AR.toRT x').bags, v ∈ Y ∧ u ∈ Y
  chr : ∃ Q, norm (RT.prof (insert v B) (AR.toRT x')) = norm Q ∧ DomC Q rep
  wid : ∀ Y ∈ (AR.toRT x').bags, v ∈ Y → Y.card ≤ maxEntry (norm rep)
  vrep : v ∈ CT.verts rep
  nest : hasPre = false → ∀ σ, ¬ Nested σ (AR.charF Finset.card x) → ¬ Nested (insert v σ) rep

/-- The same for a kid of a region run (processed or not). -/
structure KC (v : ℕ) (B : Finset ℕ) (k k' : AR) (rep : CT) (cov : Finset ℕ) : Prop where
  ti : TI v (AR.toRT k) (AR.toRT k')
  tcv : tc v (AR.toRT k') true = 0
  cov : ∀ u ∈ cov, ∃ Y ∈ (AR.toRT k').bags, v ∈ Y ∧ u ∈ Y
  chr : ∃ Q, norm (RT.prof (insert v B) (AR.toRT k')) = norm Q ∧ DomC Q rep
  wid : ∀ Y ∈ (AR.toRT k').bags, v ∈ Y → Y.card ≤ maxEntry (norm rep)
  nest : ∀ σ, ¬ Nested σ (AR.charF Finset.card k) → ¬ Nested (insert v σ) rep

theorem PRC.kc {v : ℕ} {B : Finset ℕ} {x x' : AR} {rep : CT} {cov : Finset ℕ} (h : PRC v B x x' rep cov false) :
    KC v B x x' rep cov :=
  ⟨h.ti, by simpa using h.tcv true, h.cov, h.chr, h.wid, h.nest rfl⟩

theorem kc_unchanged {v : ℕ} {B : Finset ℕ} {k : AR} (hv : v ∉ B) (hk : RunOk v B k) :
    KC v B k k (AR.charF Finset.card k) ∅ := by
  have hn := norm_prof_kid hk.canon hk.free
  refine ⟨TI.refl v _, tc_zero_of_notin v _ true hk.free, by simp, ⟨AR.charF Finset.card k, ?_, DomC.refl _⟩,
    ?_, ?_⟩
  · rw [hn]
    have : norm (AR.charF Finset.card k) = AR.charF Finset.card k := by
      rw [← hn, norm_idem]
    rw [this]
  · intro Y hY hvY
    exact absurd ((RT.mem_verts_iff _ v).2 ⟨Y, hY, hvY⟩) hk.free
  · intro σ hσ hN
    exact hσ (nested_ins hv _ σ (verts_charF_sub k hk.canon) hN)

theorem addV_map (v s : ℕ) (e : Option ℕ) (ns : List CNode) :
    ∃ g : ℕ → CNode → CNode, (∀ i n, (∀ u, u ≠ v → (u ∈ (g i n).bag ↔ u ∈ n.bag)) ∧ (g i n).junk = n.junk) ∧
      addV v s e ns = ns.mapIdx g := by
  refine ⟨fun i n => if decide (s ≤ i) && e.elim true (fun e => decide (i ≤ e)) then ⟨insert v n.bag, n.junk⟩ else n,
    ?_, rfl⟩
  intro i n
  dsimp only
  split_ifs
  · refine ⟨fun u hu => ?_, rfl⟩
    simp [Finset.mem_insert, hu]
  · exact ⟨fun u _ => Iff.rfl, rfl⟩

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeEnd` -/

section

/-!
# The end-case of the region step (work package C5, part 8)

`pr_end`: `processRun v pre (endAt c₂)` realises the plan `top pre (endAt c₂)`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- The replacement subtree of a plan with an optional pre-cut. -/
def topRep (S : Finset ℕ) (y : List ℕ) : Option Cut → CT → CT
  | none, X => X
  | some c, X => CT.node S (y.take (cHi c + 1)) [X]

def preLo : Option Cut → ℕ
  | none => 0
  | some c => cLo c

theorem kid_keep {v : ℕ} {B S : Finset ℕ} {k : AR} (hk : RunOk v B k) (hp : prunedB S k = false) :
    keep S (norm (AR.charF Finset.card k)) = true := by
  have hn := norm_prof_kid hk.canon hk.free
  have : norm (AR.charF Finset.card k) = AR.charF Finset.card k := by rw [← hn, norm_idem]
  rw [this, AR.keep_charF]
  have : (k.isLeaf && decide (k.S ⊆ S)) = false := hp
  simp [this]

theorem processRun_endAt_eq (v : ℕ) (pre : Option Cut) (c : Cut) (S : Finset ℕ) (ns : List CNode) (ks : List AR) :
    processRun v pre (.endAt c) (.run S ns ks) =
      .run S (processRun v pre (.endAt c) (.run S ns ks)).chain ks := by
  rw [processRun_chain_eq, processRun_eq]

theorem toRT_processRun_endAt (v : ℕ) (pre : Option Cut) (c : Cut) (S : Finset ℕ) (ns : List CNode) (ks : List AR) :
    AR.toRT (processRun v pre (.endAt c) (.run S ns ks)) =
      AR.chainToRT (processRun v pre (.endAt c) (.run S ns ks)).chain (ks.map AR.toRT) := by
  conv_lhs => rw [processRun_endAt_eq]
  rw [AR.toRT_run]

theorem kids_norm_prof {v : ℕ} {B : Finset ℕ} {ks : List AR} (hk : ∀ k ∈ ks, RunOk v B k) :
    (ks.map (AR.charF Finset.card)).map norm = ((ks.map AR.toRT).map (RT.prof (insert v B))).map norm := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro k hkk
  have hn := norm_prof_kid (hk k hkk).canon (hk k hkk).free
  simp only [Function.comp]
  rw [← hn, norm_idem]

theorem pr_end (v : ℕ) (B S : Finset ℕ) (ns : List CNode) (ks : List AR) (hvB : v ∉ B)
    (hx : RunOk v B (.run S ns ks)) (pre : Option Cut) (c2 : Cut)
    (hpre : PreOk (typical (csz ns)).length pre) (hc2 : c2.Valid (typical (csz ns)).length)
    (hlh : LoHi pre (.endAt c2)) :
    PRC v B (.run S ns ks) (processRun v pre (.endAt c2) (.run S ns ks))
      (topRep S (typical (csz ns)) pre
        (CT.node (insert v S) (plus1 (((typical (csz ns)).take (cHi c2 + 1)).drop (preLo pre)))
          [CT.node S ((typical (csz ns)).drop (cLo c2)) (ks.map (AR.charF Finset.card))]))
      S pre.isSome := by
  obtain ⟨hns, hbase, hkids, hleaf, hkp, hSB, hkfree⟩ := runOk_run hx
  have hs : csz ns ≠ [] := by
    intro h; apply hns; unfold csz at h; exact List.map_eq_nil_iff.1 h
  have hlenw : (witnesses (csz ns)).length = (typical (csz ns)).length := (witnesses_cover (csz ns)).len
  have hp' : PreOk (witnesses (csz ns)).length pre := by rw [hlenw]; exact hpre
  have hw' : WOk (witnesses (csz ns)).length (.endAt c2) := by
    show c2.Valid _; rw [hlenw]; exact hc2
  obtain ⟨L, M, R, ns2, st, re, hdup, hns2, hchainA, hchain, hcL, hcM, hcR, hMne, hL0, hL1, hRw, hRe⟩ :=
    processRun_chain v pre (.endAt c2) S ns ks hns hp' hw' hlh
  have hRne : R ≠ [] := hRe c2 rfl
  have hinfo := hdup.info
  have hMsub : ∀ m ∈ M, m ∈ (L ++ M ++ R) := fun n hn => by simp [hn]
  -- kids
  have hK : List.Forall₂ (TI v) (ks.map AR.toRT) (ks.map AR.toRT) := List.forall₂_same.2 (fun k _ => TI.refl v k)
  have hKQ := kids_norm_prof (v := v) (B := B) hkids
  have hK1 : R = [] → tcL v (ks.map AR.toRT) true = 0 := fun h => absurd h hRne
  have hK2 : R ≠ [] → tcL v (ks.map AR.toRT) false = 0 := by
    intro _
    rw [tcL_eq_sum, List.sum_eq_zero]
    intro x hx'
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hx'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
    exact tc_zero_of_notin v _ false (hkfree k hk)
  obtain ⟨hTI, htc, hnorm, hvb, hmb⟩ := region_PRC v B S hvB (ns := ns) (L := L) (M := M) (R := R) (ks := ks)
    (K' := ks.map AR.toRT) (ks.map (AR.charF Finset.card)) (chain'' := (processRun v pre (.endAt c2) (.run S ns ks)).chain)
    hns hMne hbase (by rw [← hns2]; exact hdup) hchain (by
      obtain ⟨g, hg, he⟩ := addV_map v st re ns2
      exact ⟨g, hg, by rw [hchainA, he, hns2]⟩) hK hK1 hK2 hKQ
  rw [hchain] at hTI htc hnorm hvb hmb
  have hxt : AR.toRT (processRun v pre (.endAt c2) (.run S ns ks)) =
      AR.chainToRT (L ++ M.map (av v) ++ R) (ks.map AR.toRT) := by
    rw [toRT_processRun_endAt, hchain]
  have hxo : AR.toRT (.run S ns ks) = AR.chainToRT ns (ks.map AR.toRT) := AR.toRT_run S ns ks
  have hMfree : ∀ m ∈ M, v ∉ m.bag := by
    intro m hm
    obtain ⟨n0, hn0, hb, -⟩ := hinfo m (by rw [hns2]; exact hMsub m hm)
    rw [hb]; exact (hbase n0 hn0).2.1
  have hc2' : c2.Valid (witnesses (csz ns)).length := by rw [hlenw]; exact hc2
  -- dominance of the three pieces
  have hM : Dom (typical (csz M)) (((typical (csz ns)).take (cHi c2 + 1)).drop (preLo pre)) := by
    rw [hcM]
    cases pre with
    | none =>
      have := dom_left hs hc2'
      simpa [preAB, endAB, preLo] using this
    | some c1 =>
      have hc1' : c1.Valid (witnesses (csz ns)).length := hp'
      have := (dom_mid hs hc1' hc2' hlh).2
      simpa [preAB, endAB, preLo] using this
  have hR : Dom (typical (csz R)) ((typical (csz ns)).drop (cLo c2)) := by
    rw [hcR]; exact dom_right hs hc2'
  have hMq : Dom (typical (csz (M.map (av v)))) (plus1 (((typical (csz ns)).take (cHi c2 + 1)).drop (preLo pre))) := by
    rw [csz_map_av hMfree, typical_plus1]
    unfold plus1
    exact dom_map_succ hM
  -- the region
  have hwin : DomC (CT.node (insert v S) (typical (csz (M.map (av v)))) [CT.node S (typical (csz R)) (ks.map (AR.charF Finset.card))])
      (CT.node (insert v S) (plus1 (((typical (csz ns)).take (cHi c2 + 1)).drop (preLo pre)))
          [CT.node S ((typical (csz ns)).drop (cLo c2)) (ks.map (AR.charF Finset.card))]) :=
    ⟨rfl, hMq, ⟨⟨rfl, hR, DomCL.refl _⟩, trivial⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxt, hxo]; exact hTI
  · intro p
    rw [hxt, htc p]
    cases pre with
    | none => simp [hL0 rfl]
    | some c1 => simp [hL1 (by simp)]
  · rw [hxt]
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil M hMne
    exact (RT.mem_verts_iff _ v).2 ⟨insert v m.bag, hmb m hm, Finset.mem_insert_self _ _⟩
  · intro u hu
    rw [hxt]
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil M hMne
    obtain ⟨n0, hn0, hb, -⟩ := hinfo m (by rw [hns2]; exact hMsub m hm)
    refine ⟨insert v m.bag, hmb m hm, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ?_⟩
    have : u ∈ n0.bag ∩ B := by rw [(hbase n0 hn0).1]; exact hu
    rw [hb]; exact (Finset.mem_inter.1 this).1
  · -- chr
    refine ⟨regionQ v S L M R (ks.map (AR.charF Finset.card)), by rw [hxt]; exact hnorm, ?_⟩
    cases pre with
    | none =>
      simp only [regionQ, if_neg hRne, hL0 rfl, if_true, topRep]
      exact hwin
    | some c1 =>
      have hc1' : c1.Valid (witnesses (csz ns)).length := hp'
      have hL : Dom (typical (csz L)) ((typical (csz ns)).take (cHi c1 + 1)) := by
        rw [hcL]; simpa [preAB] using dom_left hs hc1'
      have hLne : L ≠ [] := hL1 (by simp)
      simp only [regionQ, if_neg hRne, if_neg hLne, topRep]
      exact ⟨rfl, hL, ⟨hwin, trivial⟩⟩
  · -- wid
    intro Y hY hvY
    rw [hxt] at hY
    have hkeep : (∃ k ∈ [CT.node S ((typical (csz ns)).drop (cLo c2)) (ks.map (AR.charF Finset.card))],
        keep (insert v S) (norm k) = true) ∨
        (plus1 (((typical (csz ns)).take (cHi c2 + 1)).drop (preLo pre))).length ≤ 1 := by
      by_cases hka : ks = []
      · right
        have h1 : ns.length = 1 := hleaf hka
        have hy1 : (typical (csz ns)).length ≤ 1 := by
          obtain ⟨x0, hx0⟩ : ∃ x0, csz ns = [x0] := by
            have : (csz ns).length = 1 := by rw [csz_length]; exact h1
            exact List.length_eq_one_iff.1 this
          rw [hx0, typical_singleton]; simp
        simp only [plus1, List.length_map, List.length_drop, List.length_take]
        omega
      · left
        obtain ⟨k0, hk0⟩ := List.exists_mem_of_ne_nil ks hka
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        by_contra hcon
        have hf : keep (insert v S) (norm (CT.node S ((typical (csz ns)).drop (cLo c2))
            (ks.map (AR.charF Finset.card)))) = false := by simpa using hcon
        have hnest := (keep_norm_false_iff _ _).1 hf
        obtain ⟨-, hL⟩ := hnest
        have h1 := (nestedL_iff_keep S _).2 hL (AR.charF Finset.card k0) (List.mem_map.2 ⟨k0, hk0, rfl⟩)
        have h2 := kid_keep (hkids k0 hk0) (hkp k0 hk0)
        rw [h1] at h2
        exact absurd h2 (by simp)
    have hwidwin : Y.card ≤ maxEntry (norm (CT.node (insert v S)
        (plus1 (((typical (csz ns)).take (cHi c2 + 1)).drop (preLo pre)))
        [CT.node S ((typical (csz ns)).drop (cLo c2)) (ks.map (AR.charF Finset.card))])) := by
      rcases hvb Y hY hvY with ⟨m, hm, rfl⟩ | ⟨k', hk', hYk⟩
      · have h1 : (insert v m.bag).card ∈ csz (M.map (av v)) := mem_csz (List.mem_map_of_mem hm)
        have h2 := le_maxOf h1
        rw [← maxOf_typical] at h2
        refine h2.trans ((dom_maxOf_le hMq).trans (maxOf_le fun e he => norm_y_le hkeep he))
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
        exact absurd ((RT.mem_verts_iff _ v).2 ⟨Y, hYk, hvY⟩) (hkfree k hk)
    cases pre with
    | none => exact hwidwin
    | some c1 =>
      refine hwidwin.trans (norm_kid_le (K := [_]) (List.mem_singleton_self _) ?_)
      exact keep_of_mem_verts (by simp [CT.verts_node]) (fun h => hvB (hSB h))
  · -- vrep
    cases pre with
    | none => simp [topRep, CT.verts_node]
    | some c1 =>
      simp only [topRep]
      exact CT.mem_verts.2 (Or.inr ⟨_, List.mem_singleton_self _,
        CT.mem_verts.2 (Or.inl (Finset.mem_insert_self _ _))⟩)
  · -- nest
    intro hpre σ hσ hN
    have hpre' : pre = none := by cases pre <;> simp_all
    subst hpre'
    simp only [topRep] at hN
    obtain ⟨h1, h2, -⟩ := hN
    apply hσ
    rw [AR.charF_run]
    refine ⟨?_, h2.2⟩
    intro z hz
    have := h1 (Finset.mem_insert_of_mem hz)
    rcases Finset.mem_insert.1 this with rfl | h3
    · exact absurd (hSB hz) hvB
    · exact h3

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeWhole` -/

section

/-!
# The whole-case of the region step (work package C5, part 9)

`kc_agg`: the aggregated invariants of a list of kids, processed or not; `pr_whole`: `processRun v pre (whole ps)`
realises the plan `top pre (whole ps)`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

section Agg

variable {v : ℕ} {B : Finset ℕ}

theorem kc_agg {ks : List AR} {combo : List (Option WPlan × CT × Finset ℕ)}
    (hkc : List.Forall₂ (fun k o => KC v B k (applyOpt v o.1 k) o.2.1 o.2.2) ks combo) :
    List.Forall₂ (TI v) (ks.map AR.toRT) ((applyKids v (combo.map (·.1)) ks).map AR.toRT) ∧
    tcL v ((applyKids v (combo.map (·.1)) ks).map AR.toRT) true = 0 ∧
    (∃ Qs : List CT, Qs.map norm = (((applyKids v (combo.map (·.1)) ks).map AR.toRT).map (RT.prof (insert v B))).map norm ∧
      DomCL Qs (combo.map (·.2.1))) ∧
    (∀ Y (k' : AR), k' ∈ applyKids v (combo.map (·.1)) ks → Y ∈ (AR.toRT k').bags → v ∈ Y →
      ∃ r ∈ combo.map (·.2.1), Y.card ≤ maxEntry (norm r)) ∧
    (∀ u ∈ combo.foldl (fun a c => a ∪ c.2.2) ∅,
      ∃ k' ∈ applyKids v (combo.map (·.1)) ks, ∃ Y ∈ (AR.toRT k').bags, v ∈ Y ∧ u ∈ Y) ∧
    List.Forall₂ (fun k r => ∀ σ, ¬ Nested σ (AR.charF Finset.card k) → ¬ Nested (insert v σ) r) ks (combo.map (·.2.1)) := by
  induction hkc with
  | nil =>
    simp only [List.map_nil, applyKids]
    refine ⟨List.Forall₂.nil, rfl, ⟨[], rfl, trivial⟩, ?_, ?_, List.Forall₂.nil⟩
    · intro Y k' hk'; simp at hk'
    · intro u hu; simp at hu
  | @cons k o ks combo hk hrest ih =>
    obtain ⟨ih1, ih2, ⟨Qs, ih3, ih3'⟩, ih4, ih5, ih6⟩ := ih
    simp only [List.map_cons, applyKids]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.Forall₂.cons hk.ti ih1
    · rw [tcL, hk.tcv, ih2]
    · obtain ⟨Q, hQ1, hQ2⟩ := hk.chr
      refine ⟨Q :: Qs, ?_, ⟨hQ2, ih3'⟩⟩
      simp only [List.map_cons]
      rw [hQ1, ih3]
    · intro Y k' hk' hY hvY
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exact ⟨o.2.1, List.mem_cons_self, hk.wid Y hY hvY⟩
      · obtain ⟨r, hr, h⟩ := ih4 Y k' hk' hY hvY
        exact ⟨r, List.mem_cons_of_mem _ hr, h⟩
    · intro u hu
      rw [List.foldl_cons] at hu
      have hfold : ∀ (S0 : Finset ℕ) (l : List (Option WPlan × CT × Finset ℕ)),
          l.foldl (fun a c => a ∪ c.2.2) S0 = S0 ∪ l.foldl (fun a c => a ∪ c.2.2) ∅ := by
        intro S0 l
        induction l generalizing S0 with
        | nil => simp
        | cons c l ih' =>
          simp only [List.foldl_cons]
          rw [ih' (S0 ∪ c.2.2), ih' (∅ ∪ c.2.2)]
          simp [Finset.union_assoc]
      rw [hfold] at hu
      simp only [Finset.empty_union, Finset.mem_union] at hu
      rcases hu with hu | hu
      · obtain ⟨Y, hY, hvY, huY⟩ := hk.cov u hu
        exact ⟨applyOpt v o.1 k, List.mem_cons_self, Y, hY, hvY, huY⟩
      · obtain ⟨k', hk', h⟩ := ih5 u (by simpa using hu)
        exact ⟨k', List.mem_cons_of_mem _ hk', h⟩
    · exact List.Forall₂.cons hk.nest ih6

theorem nestedL_of_forall2 {S : Finset ℕ} {ks : List AR} {rs : List CT}
    (h : List.Forall₂ (fun k r => ∀ σ, ¬ Nested σ (AR.charF Finset.card k) → ¬ Nested (insert v σ) r) ks rs)
    (hN : NestedL (insert v S) rs) : NestedL S (ks.map (AR.charF Finset.card)) := by
  induction h with
  | nil => trivial
  | @cons k r ks rs hkr _ ih =>
    obtain ⟨h1, h2⟩ := hN
    refine ⟨?_, ih h2⟩
    by_contra hcon
    exact hkr S hcon h1

end Agg

theorem toRT_processRun_whole (v : ℕ) (pre : Option Cut) (ps : List (Option WPlan)) (S : Finset ℕ) (ns : List CNode)
    (ks : List AR) :
    AR.toRT (processRun v pre (.whole ps) (.run S ns ks)) =
      AR.chainToRT (processRun v pre (.whole ps) (.run S ns ks)).chain ((applyKids v ps ks).map AR.toRT) := by
  have h : processRun v pre (.whole ps) (.run S ns ks) =
      .run S (processRun v pre (.whole ps) (.run S ns ks)).chain (applyKids v ps ks) := by
    rw [processRun_chain_eq, processRun_eq]
  conv_lhs => rw [h]
  rw [AR.toRT_run]

theorem pr_whole (v : ℕ) (B S : Finset ℕ) (ns : List CNode) (ks : List AR) (hvB : v ∉ B)
    (hx : RunOk v B (.run S ns ks)) (pre : Option Cut) (combo : List (Option WPlan × CT × Finset ℕ))
    (hpre : PreOk (typical (csz ns)).length pre)
    (hkc : List.Forall₂ (fun k o => KC v B k (applyOpt v o.1 k) o.2.1 o.2.2) ks combo) :
    PRC v B (.run S ns ks) (processRun v pre (.whole (combo.map (·.1))) (.run S ns ks))
      (topRep S (typical (csz ns)) pre
        (CT.node (insert v S) (plus1 ((typical (csz ns)).drop (preLo pre))) (combo.map (·.2.1))))
      (combo.foldl (fun a c => a ∪ c.2.2) S) pre.isSome := by
  obtain ⟨hns, hbase, hkids, hleaf, hkp, hSB, hkfree⟩ := runOk_run hx
  have hs : csz ns ≠ [] := by
    intro h; apply hns; unfold csz at h; exact List.map_eq_nil_iff.1 h
  have hlenw : (witnesses (csz ns)).length = (typical (csz ns)).length := (witnesses_cover (csz ns)).len
  have hp' : PreOk (witnesses (csz ns)).length pre := by rw [hlenw]; exact hpre
  have hw' : WOk (witnesses (csz ns)).length (.whole (combo.map (·.1))) := trivial
  have hlh : LoHi pre (.whole (combo.map (·.1))) := by cases pre <;> exact trivial
  obtain ⟨L, M, R, ns2, st, re, hdup, hns2, hchainA, hchain, hcL, hcM, hcR, hMne, hL0, hL1, hRw, hRe⟩ :=
    processRun_chain v pre (.whole (combo.map (·.1))) S ns ks hns hp' hw' hlh
  have hR0 : R = [] := hRw _ rfl
  subst hR0
  have hinfo := hdup.info
  have hMsub : ∀ m ∈ M, m ∈ (L ++ M ++ []) := fun n hn => by simp [hn]
  obtain ⟨hA1, hA2, ⟨Qs, hA3, hA3'⟩, hA4, hA5, hA6⟩ := kc_agg hkc
  obtain ⟨hTI, htc, hnorm, hvb, hmb⟩ := region_PRC v B S hvB (ns := ns) (L := L) (M := M) (R := []) (ks := ks)
    (K' := (applyKids v (combo.map (·.1)) ks).map AR.toRT) Qs
    (chain'' := (processRun v pre (.whole (combo.map (·.1))) (.run S ns ks)).chain)
    hns hMne hbase (by rw [← hns2]; exact hdup) hchain (by
      obtain ⟨g, hg, he⟩ := addV_map v st re ns2
      exact ⟨g, hg, by rw [hchainA, he, hns2]⟩) hA1 (fun _ => hA2) (fun h => absurd rfl h) hA3
  rw [hchain] at hTI htc hnorm hvb hmb
  have hxt : AR.toRT (processRun v pre (.whole (combo.map (·.1))) (.run S ns ks)) =
      AR.chainToRT (L ++ M.map (av v) ++ []) ((applyKids v (combo.map (·.1)) ks).map AR.toRT) := by
    rw [toRT_processRun_whole, hchain]
  have hxo : AR.toRT (.run S ns ks) = AR.chainToRT ns (ks.map AR.toRT) := AR.toRT_run S ns ks
  have hMfree : ∀ m ∈ M, v ∉ m.bag := by
    intro m hm
    obtain ⟨n0, hn0, hb, -⟩ := hinfo m (by rw [hns2]; exact hMsub m hm)
    rw [hb]; exact (hbase n0 hn0).2.1
  -- dominance of the pieces
  have hM : Dom (typical (csz M)) ((typical (csz ns)).drop (preLo pre)) := by
    rw [hcM]
    cases pre with
    | none =>
      simp only [preAB, endAB, preLo, List.drop_zero, Nat.sub_zero, List.take_length]
      exact Dom.refl _
    | some c1 =>
      have hc1' : c1.Valid (witnesses (csz ns)).length := hp'
      have := dom_right hs hc1'
      have e : (csz ns).length - cB (csz ns) c1 = ((csz ns).drop (cB (csz ns) c1)).length := by simp
      simp only [preAB, endAB, preLo]
      rw [e, List.take_length]
      exact this
  have hMq : Dom (typical (csz (M.map (av v)))) (plus1 ((typical (csz ns)).drop (preLo pre))) := by
    rw [csz_map_av hMfree, typical_plus1]
    unfold plus1
    exact dom_map_succ hM
  have hwin : DomC (CT.node (insert v S) (typical (csz (M.map (av v)))) Qs)
      (CT.node (insert v S) (plus1 ((typical (csz ns)).drop (preLo pre))) (combo.map (·.2.1))) :=
    ⟨rfl, hMq, hA3'⟩
  -- kept kids
  have hkeepr : ∀ r ∈ combo.map (·.2.1), keep (insert v S) (norm r) = true := by
    intro r hr
    obtain ⟨k, hk, hkr⟩ := forall2_exists_right hA6 r hr
    have hkk := kid_keep (hkids k hk) (hkp k hk)
    have hnn : ¬ Nested S (AR.charF Finset.card k) := by
      intro hN
      have := (keep_norm_false_iff S _).2 hN
      rw [this] at hkk; exact absurd hkk (by simp)
    by_contra hcon
    have hf : keep (insert v S) (norm r) = false := by simpa using hcon
    exact hkr S hnn ((keep_norm_false_iff _ _).1 hf)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxt, hxo]; simpa using hTI
  · intro p
    rw [hxt, htc p]
    cases pre with
    | none => simp [hL0 rfl]
    | some c1 => simp [hL1 (by simp)]
  · rw [hxt]
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil M hMne
    exact (RT.mem_verts_iff _ v).2 ⟨insert v m.bag, by simpa using hmb m hm, Finset.mem_insert_self _ _⟩
  · intro u hu
    rw [hxt]
    have hfold : ∀ (S0 : Finset ℕ) (l : List (Option WPlan × CT × Finset ℕ)),
        l.foldl (fun a c => a ∪ c.2.2) S0 = S0 ∪ l.foldl (fun a c => a ∪ c.2.2) ∅ := by
      intro S0 l
      induction l generalizing S0 with
      | nil => simp
      | cons c l ih' =>
        simp only [List.foldl_cons]
        rw [ih' (S0 ∪ c.2.2), ih' (∅ ∪ c.2.2)]
        simp [Finset.union_assoc]
    rw [hfold, Finset.mem_union] at hu
    rcases hu with hu | hu
    · obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil M hMne
      obtain ⟨n0, hn0, hb, -⟩ := hinfo m (by rw [hns2]; exact hMsub m hm)
      refine ⟨insert v m.bag, by simpa using hmb m hm, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ?_⟩
      have : u ∈ n0.bag ∩ B := by rw [(hbase n0 hn0).1]; exact hu
      rw [hb]; exact (Finset.mem_inter.1 this).1
    · obtain ⟨k', hk', Y, hY, hvY, huY⟩ := hA5 u hu
      refine ⟨Y, ?_, hvY, huY⟩
      have hne'' : (L ++ M.map (av v) ++ []) ≠ [] := by
        obtain ⟨m0, M', rfl⟩ := List.exists_cons_of_ne_nil hMne
        simp
      rw [mem_bags_chainToRT _ _ hne'']
      exact Or.inr (Or.inr ⟨AR.toRT k', List.mem_map.2 ⟨k', hk', rfl⟩, hY⟩)
  · -- chr
    refine ⟨regionQ v S L M [] Qs, by rw [hxt]; exact hnorm, ?_⟩
    cases pre with
    | none =>
      simp only [regionQ, hL0 rfl, topRep]
      simpa using hwin
    | some c1 =>
      have hc1' : c1.Valid (witnesses (csz ns)).length := hp'
      have hL : Dom (typical (csz L)) ((typical (csz ns)).take (cHi c1 + 1)) := by
        rw [hcL]; simpa [preAB] using dom_left hs hc1'
      have hLne : L ≠ [] := hL1 (by simp)
      simp only [regionQ, if_neg hLne, topRep]
      simp only [if_true]
      exact ⟨rfl, hL, ⟨hwin, trivial⟩⟩
  · -- wid
    intro Y hY hvY
    rw [hxt] at hY
    have hkeep : (∃ k ∈ combo.map (·.2.1), keep (insert v S) (norm k) = true) ∨
        (plus1 ((typical (csz ns)).drop (preLo pre))).length ≤ 1 := by
      by_cases hka : ks = []
      · right
        have h1 : ns.length = 1 := hleaf hka
        have hy1 : (typical (csz ns)).length ≤ 1 := by
          obtain ⟨x0, hx0⟩ : ∃ x0, csz ns = [x0] := by
            have : (csz ns).length = 1 := by rw [csz_length]; exact h1
            exact List.length_eq_one_iff.1 this
          rw [hx0, typical_singleton]; simp
        simp only [plus1, List.length_map, List.length_drop]
        omega
      · left
        have hlen := hkc.length_eq
        have hne : combo.map (·.2.1) ≠ [] := by
          intro h
          have : combo = [] := by simpa using h
          rw [this] at hlen
          exact hka (List.length_eq_zero_iff.1 hlen)
        obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
        exact ⟨r, hr, hkeepr r hr⟩
    have hwidwin : Y.card ≤ maxEntry (norm (CT.node (insert v S)
        (plus1 ((typical (csz ns)).drop (preLo pre))) (combo.map (·.2.1)))) := by
      rcases hvb Y hY hvY with ⟨m, hm, rfl⟩ | ⟨k', hk', hYk⟩
      · have h1 : (insert v m.bag).card ∈ csz (M.map (av v)) := mem_csz (List.mem_map_of_mem hm)
        have h2 := le_maxOf h1
        rw [← maxOf_typical] at h2
        refine h2.trans ((dom_maxOf_le hMq).trans (maxOf_le fun e he => norm_y_le hkeep he))
      · obtain ⟨k'', hk'', rfl⟩ := List.mem_map.1 hk'
        obtain ⟨r, hr, hle⟩ := hA4 Y k'' hk'' hYk hvY
        exact hle.trans (norm_kid_le hr (hkeepr r hr))
    cases pre with
    | none => exact hwidwin
    | some c1 =>
      refine hwidwin.trans (norm_kid_le (K := [_]) (List.mem_singleton_self _) ?_)
      exact keep_of_mem_verts (by simp [CT.verts_node]) (fun h => hvB (hSB h))
  · -- vrep
    cases pre with
    | none => simp [topRep, CT.verts_node]
    | some c1 =>
      simp only [topRep]
      exact CT.mem_verts.2 (Or.inr ⟨_, List.mem_singleton_self _,
        CT.mem_verts.2 (Or.inl (Finset.mem_insert_self _ _))⟩)
  · -- nest
    intro hpre σ hσ hN
    have hpre' : pre = none := by cases pre <;> simp_all
    subst hpre'
    simp only [topRep] at hN
    obtain ⟨h1, h2⟩ := hN
    apply hσ
    rw [AR.charF_run]
    refine ⟨?_, nestedL_of_forall2 hA6 h2⟩
    intro z hz
    have := h1 (Finset.mem_insert_of_mem hz)
    rcases Finset.mem_insert.1 this with rfl | h3
    · exact absurd (hSB hz) hvB
    · exact h3

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeWinClaim` -/

section

/-!
# `winPlans` is realised by `processRun` (work package C5, part 10)
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem forall2_imp_mem {α β : Type} {R R' : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (hi : ∀ a ∈ l, ∀ b, R a b → R' a b) : List.Forall₂ R' l l' := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b l l' hab _ ih =>
    exact List.Forall₂.cons (hi a List.mem_cons_self b hab) (ih (fun a' ha' b' h' => hi a' (List.mem_cons_of_mem _ ha') b' h'))

theorem win_claim (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) : ∀ x : AR, RunOk v B x →
    ∀ (pre : Option Cut) (w : WPlan) (rep : CT) (cov : Finset ℕ),
      PreOk (typical (csz x.chain)).length pre →
      (w, rep, cov) ∈ winPlans v (preLo pre) (AR.charF Finset.card x) →
      PRC v B x (processRun v pre w x) (topRep x.S (typical (csz x.chain)) pre rep) cov pre.isSome := by
  intro x
  induction x using AR.ind with
  | _ S ns ks ih =>
    intro hx pre w rep cov hpre hmem
    have hc : AR.charF Finset.card (.run S ns ks) =
        CT.node S (typical (csz ns)) (ks.map (AR.charF Finset.card)) := AR.charF_run _ _ _ _
    rw [hc] at hmem
    simp only [AR.S, AR.chain] at *
    simp only [winPlans, List.mem_append, List.mem_map] at hmem
    rcases hmem with (⟨f, hf, h⟩ | ⟨f, hf, h⟩) | ⟨combo, hcombo, h⟩
    · -- end, first type
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [List.mem_range'_1] at hf
      have hv : (Cut.t1 f).Valid (typical (csz ns)).length := by simp only [CT.Cut.Valid]; omega
      have hlh : LoHi pre (.endAt (Cut.t1 f)) := by
        cases pre with
        | none => trivial
        | some c1 => show cLo c1 ≤ f; have : preLo (some c1) = cLo c1 := rfl; omega
      exact pr_end v B S ns ks hvB hx pre (Cut.t1 f) hpre hv hlh
    · -- end, second type
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [List.mem_range'_1] at hf
      have hv : (Cut.t2 f).Valid (typical (csz ns)).length := by simp only [CT.Cut.Valid]; omega
      have hlh : LoHi pre (.endAt (Cut.t2 f)) := by
        cases pre with
        | none => trivial
        | some c1 => show cLo c1 ≤ f; have : preLo (some c1) = cLo c1 := rfl; omega
      exact pr_end v B S ns ks hvB hx pre (Cut.t2 f) hpre hv hlh
    · -- whole
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hkids := (runOk_run hx).2.2.1
      have h2 := (kidChoices_forall2 v _ _).1 hcombo
      rw [List.forall₂_map_left_iff] at h2
      have hkc : List.Forall₂ (fun k o => KC v B k (applyOpt v o.1 k) o.2.1 o.2.2) ks combo := by
        refine forall2_imp_mem h2 ?_
        intro k hk o ho
        rcases ho with ⟨h1, h2, h3⟩ | ⟨wp, h1, h2⟩
        · rw [h1, applyOpt, h2, h3]
          exact kc_unchanged hvB (hkids k hk)
        · rw [h1, applyOpt]
          have := ih k hk (hkids k hk) none wp o.2.1 o.2.2 (by simp [PreOk]) (by simpa [preLo] using h2)
          simpa [topRep] using this.kc
      exact pr_whole v B S ns ks hvB hx pre combo hpre hkc

end Lax689794Proofs.Chars

end

end SourceModule36

-- Lax689794Proofs.Chars.Forget
section SourceModule37

/-!
# Forget (work package C1/C2a): `forgetC_wf`, `char_forget`

* `forgetC_wf` : `Wf B kmax c → Wf (B.erase x) kmax (forgetC x c)` (**new statement**).
* `char_forget` : the characteristic of a *connected* rooted tree relative to `B.erase x` is `forgetC x` of its
  characteristic relative to `B`.  (**Repaired statement**: the hypothesis `t.Conn` is necessary — without it the
  sorting of `norm` is not canonical and the equation is false; counterexample in the module docstring of
  `NormConfl`/the delivery report.)
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Trees.RT

open Lax689794Proofs.Chars

theorem profL_eq_map (B : Finset ℕ) (ks : List RT) : profL B ks = ks.map (prof B) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [profL, ih]

mutual
theorem mem_verts_prof_rec (B : Finset ℕ) : ∀ (t : RT) (v : ℕ), v ∈ CT.verts (prof B t) ↔ v ∈ t.verts ∧ v ∈ B
  | .node X ks, v => by
    rw [prof, CT.verts_node, RT.verts, Finset.mem_union, Finset.mem_union, Finset.mem_inter,
      mem_vertsL_profL_rec B ks v]
    tauto
theorem mem_vertsL_profL_rec (B : Finset ℕ) : ∀ (ks : List RT) (v : ℕ),
    v ∈ CT.vertsL (profL B ks) ↔ v ∈ RT.vertsL ks ∧ v ∈ B
  | [], v => by simp [profL, CT.vertsL, RT.vertsL]
  | k :: ks, v => by
    rw [profL, CT.vertsL, RT.vertsL, Finset.mem_union, Finset.mem_union, mem_verts_prof_rec B k v,
      mem_vertsL_profL_rec B ks v]
    tauto
end

theorem mem_verts_prof_pair : (type_of% @mem_verts_prof_rec) ∧ (type_of% @mem_vertsL_profL_rec) :=
  ⟨@mem_verts_prof_rec, @mem_vertsL_profL_rec⟩

theorem mem_verts_prof : type_of% @mem_verts_prof_rec := mem_verts_prof_pair.1

theorem S_prof (B : Finset ℕ) (t : RT) : (prof B t).S = t.rootBag ∩ B := by
  cases t; rfl

mutual
theorem conn_prof_rec (B : Finset ℕ) : ∀ t : RT, t.Conn → CT.Conn (prof B t)
  | .node X ks, h => by
    rw [prof, CT.conn_node]
    obtain ⟨h1, h2, h3⟩ := (RT.conn_node_iff X ks).1 h
    refine ⟨?_, ?_, ?_⟩
    · exact connL_profL_rec B ks h1
    · intro k hk v hv hvk
      rw [profL_eq_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk
      rw [Finset.mem_inter] at hv
      rw [mem_verts_prof] at hvk
      rw [S_prof, Finset.mem_inter]
      exact ⟨h2 k0 hk0 v hv.1 hvk.1, hv.2⟩
    · rw [profL_eq_map, List.pairwise_map]
      refine h3.imp ?_
      intro a b hab v hva hvb
      rw [mem_verts_prof] at hva hvb
      rw [Finset.mem_inter]
      exact ⟨hab v hva.1 hvb.1, hva.2⟩
theorem connL_profL_rec (B : Finset ℕ) : ∀ ks : List RT, (∀ k ∈ ks, k.Conn) → CT.ConnL (profL B ks)
  | [], _ => trivial
  | k :: ks, h => ⟨conn_prof_rec B k (h k (by simp)), connL_profL_rec B ks (fun j hj => h j (by simp [hj]))⟩
end

theorem conn_prof_pair : (type_of% @conn_prof_rec) ∧ (type_of% @connL_profL_rec) :=
  ⟨@conn_prof_rec, @connL_profL_rec⟩

theorem conn_prof : type_of% @conn_prof_rec := conn_prof_pair.1

end Lax689794Proofs.Trees.RT

end SourceModule37

-- Lax689794Proofs.Chars.Extract
section SourceModule42

/-! ### `Lax689794Proofs.Chars.RealizeBranch` -/

section

/-!
# The new branch of an attach plan (work package C5, part 11)

`branchRT v chain M` (a chain of nested bags ending in the leaf `M ∪ {v}`) versus `pathSubtree v chain M`: profile,
vertices, tops, entries.  `Nest chain M top` says the chain is nested inside `top` and ends above `M`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- `chain` is a nested sequence of subsets of `top`, ending above `M`. -/
def Nest : List (Finset ℕ) → Finset ℕ → Finset ℕ → Prop
  | [], M, top => M ⊆ top
  | X :: rest, M, top => X ⊆ top ∧ Nest rest M X

theorem nest_of_chain {M : Finset ℕ} : ∀ (chain : List (Finset ℕ)) (top : Finset ℕ),
    chain.IsChain (fun X Y => Y ⊂ X) → (∀ X ∈ chain.head?, X ⊆ top) → M ⊆ chain.getLastD top →
    Nest chain M top := by
  intro chain
  induction chain with
  | nil => intro top _ _ hM; simpa [Nest] using hM
  | cons X rest ih =>
    intro top hc h0 hM
    refine ⟨h0 X rfl, ?_⟩
    rw [List.isChain_cons] at hc
    apply ih X hc.2
    · intro Y hY
      exact (hc.1 Y hY).subset
    · rw [List.getLastD_cons] at hM; exact hM

theorem branchRT_cons (v : ℕ) (X : Finset ℕ) (rest : List (Finset ℕ)) (M : Finset ℕ) :
    branchRT v (X :: rest) M = RT.node X [branchRT v rest M] := by
  simp [branchRT, List.foldr_cons]

theorem branchRT_nil (v : ℕ) (M : Finset ℕ) : branchRT v [] M = RT.node (insert v M) [] := by
  simp [branchRT]

/-- The profile of the new branch is the raw characteristic `pathSubtree`. -/
theorem prof_branch {v : ℕ} {B : Finset ℕ} (hv : v ∉ B) : ∀ (chain : List (Finset ℕ)) (M : Finset ℕ),
    (∀ X ∈ chain, X ⊆ B) → M ⊆ B → RT.prof (insert v B) (branchRT v chain M) = pathSubtree v chain M := by
  intro chain M
  induction chain with
  | nil =>
    intro _ hM
    rw [branchRT_nil, RT.prof_node, pathSubtree_nil]
    have e : insert v M ∩ insert v B = insert v M := by
      apply Finset.inter_eq_left.2
      exact Finset.insert_subset_insert v hM
    rw [e, Finset.card_insert_of_notMem (fun h => hv (hM h))]
    rfl
  | cons X rest ih =>
    intro hX hM
    rw [branchRT_cons, RT.prof_node, pathSubtree_cons]
    have e : X ∩ insert v B = X := Finset.inter_eq_left.2 (fun x hx => Finset.mem_insert_of_mem (hX X List.mem_cons_self hx))
    rw [e]
    simp only [List.map_cons, List.map_nil]
    rw [ih (fun Y hY => hX Y (List.mem_cons_of_mem _ hY)) hM]

theorem verts_pathSubtree_v (v : ℕ) : ∀ (chain : List (Finset ℕ)) (M : Finset ℕ),
    v ∈ CT.verts (pathSubtree v chain M) := by
  intro chain M
  induction chain with
  | nil => simp [pathSubtree_nil, CT.verts_node]
  | cons X rest ih =>
    rw [pathSubtree_cons]
    exact CT.mem_verts.2 (Or.inr ⟨_, List.mem_singleton_self _, ih⟩)

/-- Entries of the branch survive. -/
theorem entry_pathSubtree {v : ℕ} {top : Finset ℕ} (hv : v ∉ top) : ∀ (chain : List (Finset ℕ)) (M : Finset ℕ),
    Nest chain M top → (∀ X ∈ chain, v ∉ X) → M.card + 1 ≤ maxEntry (norm (pathSubtree v chain M)) := by
  intro chain M
  induction chain generalizing top with
  | nil =>
    intro _ _
    rw [pathSubtree_nil]
    have := norm_y_le (σ := insert v M) (y := [M.card + 1]) (K := ([] : List CT)) (Or.inr (by simp)) (e := M.card + 1) (by simp)
    exact this
  | cons X rest ih =>
    intro hN hX
    rw [pathSubtree_cons]
    have hvX : v ∉ X := hX X List.mem_cons_self
    have h1 := ih (top := X) hvX hN.2 (fun Y hY => hX Y (List.mem_cons_of_mem _ hY))
    have h2 := norm_kid_le (σ := X) (y := [X.card]) (K := [pathSubtree v rest M]) (List.mem_singleton_self _)
      (keep_of_mem_verts (verts_pathSubtree_v v rest M) hvX)
    exact h1.trans h2

/-! ## tops -/

theorem tc_branch (v u : ℕ) (hu : u ≠ v) : ∀ (chain : List (Finset ℕ)) (M top : Finset ℕ), Nest chain M top →
    ∀ p : Bool, (u ∈ top → p = true) → tc u (branchRT v chain M) p = 0 := by
  intro chain M
  induction chain with
  | nil =>
    intro top hN p hp
    rw [branchRT_nil, tc_node]
    have : ¬ (u ∈ insert v M ∧ p = false) := by
      rintro ⟨h1, h2⟩
      rcases Finset.mem_insert.1 h1 with rfl | h1
      · exact hu rfl
      · have := hp (hN h1)
        rw [this] at h2; exact absurd h2 (by simp)
    rw [if_neg this]; simp
  | cons X rest ih =>
    intro top hN p hp
    rw [branchRT_cons, tc_node]
    have h1 : ¬ (u ∈ X ∧ p = false) := by
      rintro ⟨h1, h2⟩
      have := hp (hN.1 h1)
      rw [this] at h2; exact absurd h2 (by simp)
    simp only [if_neg h1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    exact ih X hN.2 _ (fun h => by simp [h])

theorem tc_branch_v (v : ℕ) : ∀ (chain : List (Finset ℕ)) (M : Finset ℕ), (∀ X ∈ chain, v ∉ X) → chain ≠ [] →
    ∀ p : Bool, tc v (branchRT v chain M) p = 1 := by
  intro chain M
  induction chain with
  | nil => intro _ h; exact absurd rfl h
  | cons X rest ih =>
    intro hX _ p
    have hvX : v ∉ X := hX X List.mem_cons_self
    rw [branchRT_cons, tc_node]
    have hdec : decide (v ∈ X) = false := by simp [hvX]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hdec]
    rw [if_neg (fun h => hvX h.1), zero_add]
    cases rest with
    | nil =>
      rw [branchRT_nil, tc_node]
      have : v ∈ insert v M := Finset.mem_insert_self _ _
      simp [this]
    | cons Y rest' => exact ih (fun Z hZ => hX Z (List.mem_cons_of_mem _ hZ)) (by simp) false

theorem tc_branch_v_nil (v : ℕ) (M : Finset ℕ) (p : Bool) :
    tc v (branchRT v [] M) p = if p = false then 1 else 0 := by
  rw [branchRT_nil, tc_node]
  simp

/-! ## vertices and bags -/

theorem mem_verts_branch (v : ℕ) : ∀ (chain : List (Finset ℕ)) (M top : Finset ℕ), Nest chain M top →
    ∀ x ∈ (branchRT v chain M).verts, x = v ∨ x ∈ top := by
  intro chain M
  induction chain with
  | nil =>
    intro top hN x hx
    rw [branchRT_nil, RT.verts_node] at hx
    rcases hx with hx | ⟨k, hk, _⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (hN hx)
    · simp at hk
  | cons X rest ih =>
    intro top hN x hx
    rw [branchRT_cons, RT.verts_node] at hx
    rcases hx with hx | ⟨k, hk, hxk⟩
    · exact Or.inr (hN.1 hx)
    · rw [List.mem_singleton] at hk; subst hk
      rcases ih X hN.2 x hxk with h | h
      · exact Or.inl h
      · exact Or.inr (hN.1 h)

theorem mem_bags_branch (v : ℕ) : ∀ (chain : List (Finset ℕ)) (M top : Finset ℕ), Nest chain M top →
    ∀ Y ∈ (branchRT v chain M).bags, v ∈ Y ∨ Y ⊆ top := by
  intro chain M
  induction chain with
  | nil =>
    intro top hN Y hY
    rw [branchRT_nil, RT.bags_node] at hY
    rcases hY with rfl | ⟨k, hk, _⟩
    · exact Or.inl (Finset.mem_insert_self _ _)
    · simp at hk
  | cons X rest ih =>
    intro top hN Y hY
    rw [branchRT_cons, RT.bags_node] at hY
    rcases hY with rfl | ⟨k, hk, hYk⟩
    · exact Or.inr hN.1
    · rw [List.mem_singleton] at hk; subst hk
      rcases ih X hN.2 Y hYk with h | h
      · exact Or.inl h
      · exact Or.inr (h.trans hN.1)

theorem leaf_mem_bags_branch (v : ℕ) : ∀ (chain : List (Finset ℕ)) (M : Finset ℕ),
    insert v M ∈ (branchRT v chain M).bags := by
  intro chain M
  induction chain with
  | nil => rw [branchRT_nil, RT.bags_node]; exact Or.inl rfl
  | cons X rest ih =>
    rw [branchRT_cons, RT.bags_node]
    exact Or.inr ⟨_, List.mem_singleton_self _, ih⟩

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeAttChain` -/

section

/-!
# Attaching the branch to a chain (work package C5, part 12)

Lemmas about `addJunk` and the topology `TI` of a chain with an attached branch.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem addJunk_nil (x : ℕ) (br : RT) : addJunk x br [] = [] := by rfl

theorem addJunk_cons_zero (br : RT) (n : CNode) (r : List CNode) :
    addJunk 0 br (n :: r) = ⟨n.bag, n.junk ++ [br]⟩ :: r := by
  unfold addJunk
  rw [List.mapIdx_cons, if_pos rfl]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_mapIdx]

theorem addJunk_cons_succ (x : ℕ) (br : RT) (n : CNode) (r : List CNode) :
    addJunk (x + 1) br (n :: r) = n :: addJunk x br r := by
  unfold addJunk
  rw [List.mapIdx_cons, if_neg (by omega)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_mapIdx]

theorem length_addJunk (x : ℕ) (br : RT) (ns : List CNode) : (addJunk x br ns).length = ns.length := by
  unfold addJunk; simp

theorem addJunk_append_left (br : RT) : ∀ (L R : List CNode) (i : ℕ), i < L.length →
    addJunk i br (L ++ R) = addJunk i br L ++ R := by
  intro L
  induction L with
  | nil => intro R i h; simp at h
  | cons n r ih =>
    intro R i h
    cases i with
    | zero => simp [addJunk_cons_zero]
    | succ j =>
      simp only [List.cons_append, addJunk_cons_succ]
      rw [ih R j (by simpa using h)]

theorem chainToRT_addJunk_last (br : RT) : ∀ (c : List CNode) (K : List RT), c ≠ [] →
    AR.chainToRT (addJunk (c.length - 1) br c) K = AR.chainToRT c (br :: K) := by
  intro c
  induction c with
  | nil => intro K h; exact absurd rfl h
  | cons n r ih =>
    intro K _
    cases r with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self]
      rw [addJunk_cons_zero, chainToRT_single, chainToRT_single]
      simp
    | cons m r' =>
      have hl : (n :: m :: r').length - 1 = (m :: r').length - 1 + 1 := by simp
      rw [hl, addJunk_cons_succ]
      have hne : addJunk ((m :: r').length - 1) br (m :: r') ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [length_addJunk] at this; simp at this
      rw [chainToRT_cons_of_ne _ hne, chainToRT_cons_of_ne _ (by simp), ih K (by simp)]

/-- Nodes of the chain with a branch attached. -/
theorem mem_addJunk (br : RT) : ∀ (ns : List CNode) (x : ℕ) (y : CNode), y ∈ addJunk x br ns →
    y ∈ ns ∨ ∃ n ∈ ns, y = ⟨n.bag, n.junk ++ [br]⟩ := by
  intro ns
  induction ns with
  | nil => intro x y h; simp [addJunk_nil] at h
  | cons n r ih =>
    intro x y h
    cases x with
    | zero =>
      rw [addJunk_cons_zero] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr ⟨n, List.mem_cons_self, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
    | succ j =>
      rw [addJunk_cons_succ] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl List.mem_cons_self
      · rcases ih j y h with h1 | ⟨n', hn', rfl⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨n', List.mem_cons_of_mem _ hn', rfl⟩

theorem mem_addJunk_conv (br : RT) : ∀ (ns : List CNode) (x : ℕ) (n : CNode), n ∈ ns →
    n ∈ addJunk x br ns ∨ (⟨n.bag, n.junk ++ [br]⟩ : CNode) ∈ addJunk x br ns := by
  intro ns
  induction ns with
  | nil => intro x n h; simp at h
  | cons m r ih =>
    intro x n h
    cases x with
    | zero =>
      rw [addJunk_cons_zero]
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_cons_of_mem _ h)
    | succ j =>
      rw [addJunk_cons_succ]
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl List.mem_cons_self
      · rcases ih j n h with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem br_mem_addJunk (br : RT) : ∀ (ns : List CNode) (x : ℕ) (hx : x < ns.length),
    ∃ y ∈ addJunk x br ns, br ∈ y.junk ∧ ∃ n ∈ ns, y.bag = n.bag ∧ n = ns[x]'hx := by
  intro ns
  induction ns with
  | nil => intro x h; simp at h
  | cons n r ih =>
    intro x h
    cases x with
    | zero =>
      rw [addJunk_cons_zero]
      exact ⟨_, List.mem_cons_self, by simp, n, List.mem_cons_self, rfl, rfl⟩
    | succ j =>
      rw [addJunk_cons_succ]
      obtain ⟨y, hy, h1, n', hn', h2, h3⟩ := ih j (by simpa using h)
      exact ⟨y, List.mem_cons_of_mem _ hy, h1, n', List.mem_cons_of_mem _ hn', h2, by simpa using h3⟩

theorem tc_addJunk (u : ℕ) (br : RT) : ∀ (ns : List CNode) (i : ℕ) (K : List RT) (p : Bool) (h : i < ns.length),
    tc u (AR.chainToRT (addJunk i br ns) K) p =
      tc u (AR.chainToRT ns K) p + tc u br (decide (u ∈ (ns[i]'h).bag)) := by
  intro ns
  induction ns with
  | nil => intro i K p h; simp at h
  | cons n r ih =>
    intro i K p h
    cases i with
    | zero =>
      rw [addJunk_cons_zero]
      cases r with
      | nil =>
        simp only [List.getElem_cons_zero]
        rw [chainToRT_single, chainToRT_single, tc_node, tc_node]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      | cons m r' =>
        simp only [List.getElem_cons_zero]
        rw [chainToRT_cons_of_ne (⟨n.bag, n.junk ++ [br]⟩ : CNode) (l := m :: r') (by simp) K,
          chainToRT_cons_of_ne n (l := m :: r') (by simp) K, tc_node, tc_node]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
    | succ j =>
      rw [addJunk_cons_succ]
      have hj : j < r.length := by simpa using h
      cases r with
      | nil => simp at hj
      | cons m r' =>
        have hne : addJunk j br (m :: r') ≠ [] := by
          intro hh
          have := congrArg List.length hh
          rw [length_addJunk] at this; simp at this
        rw [chainToRT_cons_of_ne n hne K, chainToRT_cons_of_ne n (l := m :: r') (by simp) K, tc_node, tc_node]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have := ih j K (decide (u ∈ n.bag)) hj
        simp only [List.getElem_cons_succ]
        omega

theorem nest_sub : ∀ {chain : List (Finset ℕ)} {M top : Finset ℕ}, Nest chain M top →
    (∀ X ∈ chain, X ⊆ top) ∧ M ⊆ top := by
  intro chain
  induction chain with
  | nil => intro M top h; exact ⟨fun X hX => by simp at hX, h⟩
  | cons X rest ih =>
    intro M top h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih h2
    refine ⟨fun Y hY => ?_, ih2.trans h1⟩
    rcases List.mem_cons.1 hY with rfl | hY
    · exact h1
    · exact (ih1 Y hY).trans h1

theorem chain_att_TI (v : ℕ) {ns ns2 : List CNode} {K K' : List RT} {i : ℕ} {chain : List (Finset ℕ)}
    {M S : Finset ℕ} (hns : ns ≠ []) (hdup : DupOf ns ns2) (hi : i < ns2.length)
    (hfree : ∀ n ∈ ns, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts)
    (hS : S ⊆ (ns2[i]'hi).bag) (hN : Nest chain M S) (hvS : v ∉ S)
    (hK : List.Forall₂ (TI v) K K') (hKz : tcL v K' false = 0) :
    TI v (AR.chainToRT ns K) (AR.chainToRT (addJunk i (branchRT v chain M) ns2) K') ∧
    ∀ p, tc v (AR.chainToRT (addJunk i (branchRT v chain M) ns2) K') p = 1 := by
  set br := branchRT v chain M with hbr
  have hinfo := hdup.info
  have hsub := hdup.sub
  have hne'' : addJunk i br ns2 ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [length_addJunk] at this
    have h0 : ns2.length = 0 := by simpa using this
    omega
  have hns2 : ns2 ≠ [] := by intro h; rw [h] at hi; simp at hi
  have hb := mem_bags_chainToRT K ns hns
  have hb' := mem_bags_chainToRT K' _ hne''
  obtain ⟨ni, hni, hnib, hnij⟩ := hinfo (ns2[i]'hi) (List.getElem_mem hi)
  have hSni : S ⊆ ni.bag := by rw [← hnib]; exact hS
  have hbagn : ∀ y ∈ addJunk i br ns2, ∃ n0 ∈ ns, y.bag = n0.bag := by
    intro y hy
    rcases mem_addJunk br ns2 i y hy with h | ⟨n, hn, rfl⟩
    · obtain ⟨n0, hn0, hb0, -⟩ := hinfo y h
      exact ⟨n0, hn0, hb0⟩
    · obtain ⟨n0, hn0, hb0, -⟩ := hinfo n hn
      exact ⟨n0, hn0, hb0⟩
  have hjunk : ∀ y ∈ addJunk i br ns2, ∀ J ∈ y.junk, J = br ∨ ∃ n0 ∈ ns, J ∈ n0.junk := by
    intro y hy J hJ
    rcases mem_addJunk br ns2 i y hy with h | ⟨n, hn, rfl⟩
    · obtain ⟨n0, hn0, -, hj0⟩ := hinfo y h
      exact Or.inr ⟨n0, hn0, hj0 J hJ⟩
    · obtain ⟨n0, hn0, -, hj0⟩ := hinfo n hn
      rcases List.mem_append.1 hJ with hJ | hJ
      · exact Or.inr ⟨n0, hn0, hj0 J hJ⟩
      · exact Or.inl (List.mem_singleton.1 hJ)
  have hbrv : ∀ x ∈ br.verts, x = v ∨ x ∈ S := mem_verts_branch v chain M S hN
  have hbrb : ∀ Y ∈ br.bags, v ∈ Y ∨ Y ⊆ S := mem_bags_branch v chain M S hN
  have hSold : ∀ x ∈ S, x ∈ (AR.chainToRT ns K).verts := fun x hx =>
    (mem_verts_chainToRT K ns x).2 (Or.inl ⟨ni, hni, hSni hx⟩)
  have hfree2 : ∀ n ∈ ns2, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts := by
    intro n hn
    obtain ⟨n0, hn0, hbg, hj⟩ := hinfo n hn
    obtain ⟨h1, h2⟩ := hfree n0 hn0
    exact ⟨by rw [hbg]; exact h1, fun J hJ => h2 J (hj J hJ)⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- vsub
    intro x hx
    rw [mem_verts_chainToRT] at hx
    rcases hx with ⟨y, hy, hxy⟩ | ⟨y, hy, J, hJ, hxJ⟩ | ⟨k', hk', hxk⟩
    · obtain ⟨n0, hn0, hb0⟩ := hbagn y hy
      exact Or.inl ((mem_verts_chainToRT K ns x).2 (Or.inl ⟨n0, hn0, by rw [← hb0]; exact hxy⟩))
    · rcases hjunk y hy J hJ with rfl | ⟨n0, hn0, hJ0⟩
      · rcases hbrv x hxJ with h | h
        · exact Or.inr h
        · exact Or.inl (hSold x h)
      · exact Or.inl ((mem_verts_chainToRT K ns x).2 (Or.inr (Or.inl ⟨n0, hn0, J, hJ0, hxJ⟩)))
    · obtain ⟨k, hk, hkk⟩ := forall2_exists_right hK k' hk'
      rcases hkk.vsub x hxk with h | h
      · exact Or.inl ((mem_verts_chainToRT K ns x).2 (Or.inr (Or.inr ⟨k, hk, h⟩)))
      · exact Or.inr h
  · -- vsup
    intro x hx
    rw [mem_verts_chainToRT] at hx ⊢
    rcases hx with ⟨y, hy, hxy⟩ | ⟨y, hy, J, hJ, hxJ⟩ | ⟨k, hk, hxk⟩
    · rcases mem_addJunk_conv br ns2 i y (hsub y hy) with h | h
      · exact Or.inl ⟨y, h, hxy⟩
      · exact Or.inl ⟨_, h, hxy⟩
    · rcases mem_addJunk_conv br ns2 i y (hsub y hy) with h | h
      · exact Or.inr (Or.inl ⟨y, h, J, hJ, hxJ⟩)
      · exact Or.inr (Or.inl ⟨_, h, J, List.mem_append_left _ hJ, hxJ⟩)
    · obtain ⟨k', hk', hkk⟩ := forall2_exists_left hK k hk
      exact Or.inr (Or.inr ⟨k', hk', hkk.vsup x hxk⟩)
  · -- bnew
    intro Y hY
    rcases (hb' Y).1 hY with ⟨y, hy, hYy⟩ | ⟨y, hy, J, hJ, hYJ⟩ | ⟨k', hk', hYk⟩
    · obtain ⟨n0, hn0, hb0⟩ := hbagn y hy
      exact Or.inr ⟨n0.bag, (hb _).2 (Or.inl ⟨n0, hn0, rfl⟩), by rw [hYy, hb0]⟩
    · rcases hjunk y hy J hJ with rfl | ⟨n0, hn0, hJ0⟩
      · rcases hbrb Y hYJ with h | h
        · exact Or.inl h
        · exact Or.inr ⟨ni.bag, (hb _).2 (Or.inl ⟨ni, hni, rfl⟩), h.trans hSni⟩
      · exact Or.inr ⟨Y, (hb Y).2 (Or.inr (Or.inl ⟨n0, hn0, J, hJ0, hYJ⟩)), subset_rfl⟩
    · obtain ⟨k, hk, hkk⟩ := forall2_exists_right hK k' hk'
      rcases hkk.bnew Y hYk with h | ⟨X, hX, hYX⟩
      · exact Or.inl h
      · exact Or.inr ⟨X, (hb X).2 (Or.inr (Or.inr ⟨k, hk, hX⟩)), hYX⟩
  · -- bsup
    intro X hX
    rcases (hb X).1 hX with ⟨y, hy, hXy⟩ | ⟨y, hy, J, hJ, hXJ⟩ | ⟨k, hk, hXk⟩
    · rcases mem_addJunk_conv br ns2 i y (hsub y hy) with h | h
      · exact ⟨X, (hb' X).2 (Or.inl ⟨y, h, hXy⟩), subset_rfl⟩
      · exact ⟨X, (hb' X).2 (Or.inl ⟨_, h, hXy⟩), subset_rfl⟩
    · rcases mem_addJunk_conv br ns2 i y (hsub y hy) with h | h
      · exact ⟨X, (hb' X).2 (Or.inr (Or.inl ⟨y, h, J, hJ, hXJ⟩)), subset_rfl⟩
      · exact ⟨X, (hb' X).2 (Or.inr (Or.inl ⟨_, h, J, List.mem_append_left _ hJ, hXJ⟩)), subset_rfl⟩
    · obtain ⟨k', hk', hkk⟩ := forall2_exists_left hK k hk
      obtain ⟨Y, hY, hXY⟩ := hkk.bsup X hXk
      exact ⟨Y, (hb' Y).2 (Or.inr (Or.inr ⟨k', hk', hY⟩)), hXY⟩
  · -- tcne
    intro u hu p
    rw [tc_addJunk u br ns2 i K' p hi]
    have h0 : tc u br (decide (u ∈ (ns2[i]'hi).bag)) = 0 :=
      tc_branch v u hu chain M S hN _ (fun h => by simp [hS h])
    rw [h0, add_zero, tc_chain_dupOf u hdup]
    exact tc_chain_kids u ns K K' hns (tcL_of_forall2 hK hu) p
  · -- tcv
    intro p
    rw [tc_addJunk v br ns2 i K' p hi, tc_chain_prefix_free v ns2 K' p hns2 hfree2, hKz, zero_add]
    have hdec : decide (v ∈ (ns2[i]'hi).bag) = false := by simp [(hfree2 _ (List.getElem_mem hi)).1]
    rw [hdec]
    by_cases hc : chain = []
    · subst hc
      rw [tc_branch_v_nil]; simp
    · exact tc_branch_v v chain M (fun X hX hvX => hvS ((nest_sub hN).1 X hX hvX)) hc false

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeAtt` -/

section

/-!
# The attach step realises `attachPlans` (work package C5, part 13)
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- Moving the new branch from the front to the back does not change the normal form (its key is fresh). -/
theorem norm_att_swap {S : Finset ℕ} {y : List ℕ} {ka : List CT} {b : CT} (hk : KidsConn S ka)
    (hb : keep S (norm b) = true) (hbk : ∀ z ∈ ka, key S z ≠ key S b) :
    norm (CT.node S y (b :: ka)) = norm (CT.node S y (ka ++ [b])) := by
  rw [norm_node', norm_node']
  simp only [List.map_cons, List.map_append, List.map_nil, List.filter_append]
  rw [List.filter_cons_of_pos hb]
  have hb2 : [norm b].filter (keep S) = [norm b] := by simp [hb]
  rw [hb2]
  apply normF_perm
  · exact List.perm_append_singleton _ _ |>.symm
  · rw [List.pairwise_append]
    refine ⟨survivors_keys_distinct hk, List.pairwise_singleton _ _, ?_⟩
    intro z hz b' hb'
    rw [List.mem_singleton] at hb'
    subst hb'
    obtain ⟨hz0, hz1⟩ := List.mem_filter.1 hz
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hz0
    rw [key_norm, key_norm]
    exact hbk k hk'

theorem verts_pathSubtree_sub (v : ℕ) : ∀ (chain : List (Finset ℕ)) (M top : Finset ℕ), Nest chain M top →
    ∀ x ∈ CT.verts (pathSubtree v chain M), x = v ∨ x ∈ top := by
  intro chain M
  induction chain with
  | nil =>
    intro top hN x hx
    rw [pathSubtree_nil, CT.verts_node] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (hN hx)
    · simp [CT.vertsL] at hx
  | cons X rest ih =>
    intro top hN x hx
    rw [pathSubtree_cons, CT.verts_node] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Or.inr (hN.1 hx)
    · obtain ⟨k, hk, hxk⟩ := CT.mem_vertsL.1 hx
      rw [List.mem_singleton] at hk; subst hk
      rcases ih X hN.2 x hxk with h | h
      · exact Or.inl h
      · exact Or.inr (hN.1 h)

theorem key_pathSubtree {v : ℕ} {S : Finset ℕ} (hvS : v ∉ S) {chain : List (Finset ℕ)} {M : Finset ℕ}
    (hN : Nest chain M S) : key S (pathSubtree v chain M) = (v : WithTop ℕ) := by
  have : CT.verts (pathSubtree v chain M) \ S = {v} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases verts_pathSubtree_sub v chain M S hN x h1 with h | h
      · exact h
      · exact absurd h h2
    · rintro rfl
      exact ⟨verts_pathSubtree_v x chain M, hvS⟩
  unfold key
  rw [this]
  simp

theorem mem_bags_branch_v {v : ℕ} {S : Finset ℕ} (hvS : v ∉ S) : ∀ (chain : List (Finset ℕ)) (M : Finset ℕ),
    Nest chain M S → ∀ Y ∈ (branchRT v chain M).bags, v ∈ Y → Y = insert v M := by
  intro chain M
  induction chain generalizing S with
  | nil =>
    intro hN Y hY hvY
    rw [branchRT_nil, RT.bags_node] at hY
    rcases hY with rfl | ⟨k, hk, _⟩
    · rfl
    · simp at hk
  | cons X rest ih =>
    intro hN Y hY hvY
    rw [branchRT_cons, RT.bags_node] at hY
    rcases hY with rfl | ⟨k, hk, hYk⟩
    · exact absurd (hN.1 hvY) hvS
    · rw [List.mem_singleton] at hk; subst hk
      exact ih (fun h => hvS (hN.1 h)) hN.2 Y hYk hvY

/-- The generic normal-form step of a chain (as inside `region_norm`). -/
theorem chain_step (v : ℕ) (B : Finset ℕ) (C : List CNode) (ℓ : Finset ℕ) (K : List RT) (KQ' : List CT)
    (hC : C ≠ []) (hok : ∀ n ∈ C, n.bag ∩ insert v B = ℓ ∧
      ∀ J ∈ n.junk, keep ℓ (norm (RT.prof (insert v B) J)) = false)
    (hK : KQ'.map norm = (K.map (RT.prof (insert v B))).map norm) :
    norm (RT.prof (insert v B) (AR.chainToRT C K)) = norm (CT.node ℓ (typical (csz C)) KQ') := by
  rw [chain_norm (insert v B) ℓ C K hC hok, norm_node', hK]

theorem csz_exists_two {ns : List CNode} {A Bb : List ℕ} (h : csz ns = A ++ Bb) :
    ∃ L R, ns = L ++ R ∧ csz L = A ∧ csz R = Bb := by
  unfold csz at h
  obtain ⟨L, R, rfl, hL, hR⟩ := List.map_eq_append_iff.1 h
  exact ⟨L, R, rfl, hL, hR⟩

/-- What the realisation of a plan achieves at the run of the plan. -/
structure IRC (v : ℕ) (B : Finset ℕ) (x x' : AR) (r : CT) (N : Finset ℕ) : Prop where
  ti : TI v (AR.toRT x) (AR.toRT x')
  tcv : tc v (AR.toRT x') false = 1
  vin : v ∈ (AR.toRT x').verts
  cov : ∀ u ∈ N, ∃ Y ∈ (AR.toRT x').bags, v ∈ Y ∧ u ∈ Y
  chr : ∃ Q, norm (RT.prof (insert v B) (AR.toRT x')) = norm Q ∧ DomC Q r
  wid : ∀ Y ∈ (AR.toRT x').bags, v ∈ Y → Y.card ≤ maxEntry (norm r)
  vrep : v ∈ CT.verts r

theorem att_topo (v : ℕ) (B S : Finset ℕ) (ns : List CNode) (ks : List AR) (hvB : v ∉ B)
    (hx : RunOk v B (.run S ns ks)) {ns2 : List CNode} {i : ℕ} (hdup : DupOf ns ns2) (hi : i < ns2.length)
    (hSbag : S ⊆ (ns2[i]'hi).bag) {chain : List (Finset ℕ)} {M N : Finset ℕ} (hN : Nest chain M S)
    (hNM : N ⊆ M) :
    TI v (AR.chainToRT ns (ks.map AR.toRT)) (AR.chainToRT (addJunk i (branchRT v chain M) ns2) (ks.map AR.toRT)) ∧
    tc v (AR.chainToRT (addJunk i (branchRT v chain M) ns2) (ks.map AR.toRT)) false = 1 ∧
    v ∈ (AR.chainToRT (addJunk i (branchRT v chain M) ns2) (ks.map AR.toRT)).verts ∧
    (∀ u ∈ N, ∃ Y ∈ (AR.chainToRT (addJunk i (branchRT v chain M) ns2) (ks.map AR.toRT)).bags, v ∈ Y ∧ u ∈ Y) ∧
    (∀ Y ∈ (AR.chainToRT (addJunk i (branchRT v chain M) ns2) (ks.map AR.toRT)).bags, v ∈ Y → Y = insert v M) := by
  obtain ⟨hns, hbase, hkids, hleaf, hkp, hSB, hkfree⟩ := runOk_run hx
  have hvS : v ∉ S := fun h => hvB (hSB h)
  have hfree : ∀ n ∈ ns, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts :=
    fun n hn => ⟨(hbase n hn).2.1, fun J hJ => ((hbase n hn).2.2 J hJ).2⟩
  have hK : List.Forall₂ (TI v) (ks.map AR.toRT) (ks.map AR.toRT) := List.forall₂_same.2 (fun k _ => TI.refl v k)
  have hKz : tcL v (ks.map AR.toRT) false = 0 := by
    rw [tcL_eq_sum, List.sum_eq_zero]
    intro x hx'
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hx'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
    exact tc_zero_of_notin v _ false (hkfree k hk)
  obtain ⟨hTI, htc⟩ := chain_att_TI v hns hdup hi hfree hSbag hN hvS hK hKz
  have hinfo := hdup.info
  have hne'' : addJunk i (branchRT v chain M) ns2 ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [length_addJunk] at this
    have h0 : ns2.length = 0 := by simpa using this
    omega
  have hb' := mem_bags_chainToRT (ks.map AR.toRT) _ hne''
  obtain ⟨y, hy, hbrj, -⟩ := br_mem_addJunk (branchRT v chain M) ns2 i hi
  have hleaf' : insert v M ∈ (AR.chainToRT (addJunk i (branchRT v chain M) ns2) (ks.map AR.toRT)).bags :=
    (hb' _).2 (Or.inr (Or.inl ⟨y, hy, _, hbrj, leaf_mem_bags_branch v chain M⟩))
  refine ⟨hTI, htc false, ?_, ?_, ?_⟩
  · exact (RT.mem_verts_iff _ v).2 ⟨insert v M, hleaf', Finset.mem_insert_self _ _⟩
  · intro u hu
    exact ⟨insert v M, hleaf', Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hNM hu)⟩
  · intro Y hY hvY
    rcases (hb' Y).1 hY with ⟨y, hy, hYy⟩ | ⟨y, hy, J, hJ, hYJ⟩ | ⟨k', hk', hYk⟩
    · exfalso
      rcases mem_addJunk (branchRT v chain M) ns2 i y hy with h | ⟨n, hn, rfl⟩
      · obtain ⟨n0, hn0, hb0, -⟩ := hinfo y h
        exact (hfree n0 hn0).1 (by rw [← hb0, ← hYy]; exact hvY)
      · obtain ⟨n0, hn0, hb0, -⟩ := hinfo n hn
        exact (hfree n0 hn0).1 (by rw [← hb0]; rw [hYy] at hvY; exact hvY)
    · have hJv : v ∈ J.verts := (RT.mem_verts_iff J v).2 ⟨Y, hYJ, hvY⟩
      rcases mem_addJunk (branchRT v chain M) ns2 i y hy with h | ⟨n, hn, rfl⟩
      · obtain ⟨n0, hn0, -, hj0⟩ := hinfo y h
        exact absurd hJv ((hfree n0 hn0).2 J (hj0 J hJ))
      · obtain ⟨n0, hn0, -, hj0⟩ := hinfo n hn
        rcases List.mem_append.1 hJ with hJ | hJ
        · exact absurd hJv ((hfree n0 hn0).2 J (hj0 J hJ))
        · rw [List.mem_singleton] at hJ; subst hJ
          exact mem_bags_branch_v hvS chain M hN Y hYJ hvY
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
      exact absurd ((RT.mem_verts_iff _ v).2 ⟨Y, hYk, hvY⟩) (hkfree k hk)

theorem applyAt_att_none (v : ℕ) (chain : List (Finset ℕ)) (M S : Finset ℕ) (ns : List CNode) (ks : List AR) :
    applyAt v (.att none chain M) (.run S ns ks) =
      .run S (addJunk (ns.length - 1) (branchRT v chain M) ns) ks := rfl

theorem applyAt_att_some (v : ℕ) (chain : List (Finset ℕ)) (M S : Finset ℕ) (ns : List CNode) (ks : List AR)
    (c : Cut) :
    applyAt v (.att (some c) chain M) (.run S ns ks) =
      .run S (addJunk (cutAt (typical (csz ns)) (witnesses (csz ns)) c ns).2 (branchRT v chain M)
        (cutAt (typical (csz ns)) (witnesses (csz ns)) c ns).1) ks := rfl

/-- Old nodes stay prunable-junk-clean after adding `v` to the boundary. -/
theorem chain_ok_of_base {v : ℕ} {B S : Finset ℕ} {ns C : List CNode}
    (hbase : ∀ n0 ∈ ns, n0.bag ∩ B = S ∧ v ∉ n0.bag ∧ ∀ J ∈ n0.junk, Jk B S J ∧ v ∉ J.verts)
    (hC : ∀ n ∈ C, ∃ n0 ∈ ns, n.bag = n0.bag ∧ ∀ J ∈ n.junk, J ∈ n0.junk) :
    ∀ n ∈ C, n.bag ∩ insert v B = S ∧ ∀ J ∈ n.junk, keep S (norm (RT.prof (insert v B) J)) = false := by
  intro n hn
  obtain ⟨n0, hn0, hb, hj⟩ := hC n hn
  obtain ⟨h1, h2, h3⟩ := hbase n0 hn0
  exact ⟨by rw [hb, inter_insert_of_not_mem h2]; exact h1,
    fun J hJ => junk_keep (h3 J (hj J hJ)).1 (h3 J (hj J hJ)).2 subset_rfl⟩

theorem att_none (v : ℕ) (B S : Finset ℕ) (ns : List CNode) (ks : List AR) (hvB : v ∉ B)
    (hx : RunOk v B (.run S ns ks)) (hcn : CT.Conn (CT.node S (typical (csz ns)) (ks.map (AR.charF Finset.card))))
    {chain : List (Finset ℕ)} {M N : Finset ℕ} (hN : Nest chain M S) (hNM : N ⊆ M) :
    IRC v B (.run S ns ks) (applyAt v (.att none chain M) (.run S ns ks))
      (CT.node S (typical (csz ns)) (ks.map (AR.charF Finset.card) ++ [pathSubtree v chain M])) N := by
  obtain ⟨hns, hbase, hkids, hleaf, hkp, hSB, hkfree⟩ := runOk_run hx
  have hvS : v ∉ S := fun h => hvB (hSB h)
  have hi : ns.length - 1 < ns.length := by
    have := List.length_pos_of_ne_nil hns; omega
  have hSbag : S ⊆ (ns[ns.length - 1]'hi).bag := by
    have := (hbase _ (List.getElem_mem hi)).1
    rw [← this]; exact Finset.inter_subset_left
  obtain ⟨hTI, htc, hvin, hcov, hvb⟩ := att_topo v B S ns ks hvB hx (DupOf.refl (ns := ns)) hi hSbag hN hNM
  rw [applyAt_att_none]
  have hxt : AR.toRT (.run S (addJunk (ns.length - 1) (branchRT v chain M) ns) ks) =
      AR.chainToRT (addJunk (ns.length - 1) (branchRT v chain M) ns) (ks.map AR.toRT) := AR.toRT_run _ _ _
  have hxo : AR.toRT (.run S ns ks) = AR.chainToRT ns (ks.map AR.toRT) := AR.toRT_run S ns ks
  have hnS := nest_sub hN
  have hbrQ : RT.prof (insert v B) (branchRT v chain M) = pathSubtree v chain M :=
    prof_branch hvB chain M (fun X hX => (hnS.1 X hX).trans hSB) (hnS.2.trans hSB)
  have hKQ := kids_norm_prof (v := v) (B := B) hkids
  have hkeep : keep S (norm (pathSubtree v chain M)) = true :=
    keep_of_mem_verts (verts_pathSubtree_v v chain M) hvS
  have hnorm : norm (RT.prof (insert v B) (AR.chainToRT ns (branchRT v chain M :: ks.map AR.toRT))) =
      norm (CT.node S (typical (csz ns)) (ks.map (AR.charF Finset.card) ++ [pathSubtree v chain M])) := by
    rw [chain_step v B ns S _ (pathSubtree v chain M :: ks.map (AR.charF Finset.card)) hns
      (chain_ok_of_base hbase (fun n hn => ⟨n, hn, rfl, fun J hJ => hJ⟩)) (by
        simp only [List.map_cons, hbrQ]
        rw [hKQ])]
    apply norm_att_swap ((CT.conn_node).1 hcn) hkeep
    intro z hz hkey
    rw [key_pathSubtree hvS hN] at hkey
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
    have := Finset.mem_of_min hkey
    exact hvB (verts_charF_sub k (hkids k hk).canon (Finset.mem_sdiff.1 this).1)
  have hmem : pathSubtree v chain M ∈ ks.map (AR.charF Finset.card) ++ [pathSubtree v chain M] := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxt, hxo]; exact hTI
  · rw [hxt]; exact htc
  · rw [hxt]; exact hvin
  · rw [hxt]; exact hcov
  · refine ⟨_, ?_, DomC.refl _⟩
    rw [hxt, chainToRT_addJunk_last _ _ _ hns]
    exact hnorm
  · intro Y hY hvY
    rw [hxt] at hY
    have := hvb Y hY hvY
    rw [this, Finset.card_insert_of_notMem (fun h => hvB (hSB (hnS.2 h)))]
    exact (entry_pathSubtree hvS chain M hN (fun X hX hvX => hvS (hnS.1 X hX hvX))).trans
      (norm_kid_le (K := ks.map (AR.charF Finset.card) ++ [pathSubtree v chain M]) hmem hkeep)
  · exact CT.mem_verts.2 (Or.inr ⟨_, hmem, verts_pathSubtree_v v chain M⟩)

theorem att_some (v : ℕ) (B S : Finset ℕ) (ns : List CNode) (ks : List AR) (hvB : v ∉ B)
    (hx : RunOk v B (.run S ns ks)) {chain : List (Finset ℕ)} {M N : Finset ℕ} (hN : Nest chain M S)
    (hNM : N ⊆ M) (c : Cut) (hc : c.Valid (typical (csz ns)).length) :
    IRC v B (.run S ns ks) (applyAt v (.att (some c) chain M) (.run S ns ks))
      (CT.node S ((typical (csz ns)).take (cHi c + 1))
        [pathSubtree v chain M, CT.node S ((typical (csz ns)).drop (cLo c)) (ks.map (AR.charF Finset.card))]) N := by
  obtain ⟨hns, hbase, hkids, hleaf, hkp, hSB, hkfree⟩ := runOk_run hx
  have hvS : v ∉ S := fun h => hvB (hSB h)
  have hs : csz ns ≠ [] := by
    intro h; apply hns; unfold csz at h; exact List.map_eq_nil_iff.1 h
  have hlenw : (witnesses (csz ns)).length = (typical (csz ns)).length := (witnesses_cover (csz ns)).len
  have hc' : c.Valid (witnesses (csz ns)).length := by rw [hlenw]; exact hc
  have hdup : DupOf ns (cutAt (typical (csz ns)) (witnesses (csz ns)) c ns).1 := DupOf_cutAt DupOf.refl _ _ c
  have hcsz := csz_cutAt hs hc' (ns := ns) (by simp [csz])
  obtain ⟨L, R, hns2, hcL, hcR⟩ := csz_exists_two hcsz
  have hidx := cutAt_snd (s := csz ns) c ns
  have hla : L.length = cA (csz ns) c := by
    rw [← csz_length L, hcL]
    have := cA_le hs hc'
    simp [List.length_take]; omega
  have hLne : L ≠ [] := by
    intro h; rw [h] at hla; have := cA_pos (s := csz ns) c; simp at hla; omega
  have hRne : R ≠ [] := by
    intro h; rw [h] at hcR
    have hb := cB_lt hs hc'
    have h2 : ((csz ns).drop (cB (csz ns) c)).length = 0 := by rw [← hcR]; simp [csz]
    simp only [List.length_drop] at h2
    omega
  have hi : L.length - 1 < (L ++ R).length := by
    have := List.length_pos_of_ne_nil hLne; simp; omega
  have hidx' : (cutAt (typical (csz ns)) (witnesses (csz ns)) c ns).2 = L.length - 1 := by omega
  have hdup' : DupOf ns (L ++ R) := by rw [← hns2]; exact hdup
  have hinfo := hdup'.info
  have hSbag : S ⊆ ((L ++ R)[L.length - 1]'hi).bag := by
    obtain ⟨n0, hn0, hb0, -⟩ := hinfo _ (List.getElem_mem hi)
    rw [hb0, ← (hbase n0 hn0).1]; exact Finset.inter_subset_left
  obtain ⟨hTI, htc, hvin, hcov, hvb⟩ := att_topo v B S ns ks hvB hx hdup' hi hSbag hN hNM
  rw [applyAt_att_some, hns2, hidx']
  have hxt : AR.toRT (.run S (addJunk (L.length - 1) (branchRT v chain M) (L ++ R)) ks) =
      AR.chainToRT (addJunk (L.length - 1) (branchRT v chain M) (L ++ R)) (ks.map AR.toRT) := AR.toRT_run _ _ _
  have hxo : AR.toRT (.run S ns ks) = AR.chainToRT ns (ks.map AR.toRT) := AR.toRT_run S ns ks
  have hnS := nest_sub hN
  have hbrQ : RT.prof (insert v B) (branchRT v chain M) = pathSubtree v chain M :=
    prof_branch hvB chain M (fun X hX => (hnS.1 X hX).trans hSB) (hnS.2.trans hSB)
  have hKQ := kids_norm_prof (v := v) (B := B) hkids
  have hkeep : keep S (norm (pathSubtree v chain M)) = true :=
    keep_of_mem_verts (verts_pathSubtree_v v chain M) hvS
  have hokL := chain_ok_of_base hbase (C := L) (fun n hn => hinfo n (by simp [hn]))
  have hokR := chain_ok_of_base hbase (C := R) (fun n hn => hinfo n (by simp [hn]))
  have hRnorm : norm (RT.prof (insert v B) (AR.chainToRT R (ks.map AR.toRT))) =
      norm (CT.node S (typical (csz R)) (ks.map (AR.charF Finset.card))) :=
    chain_step v B R S _ _ hRne hokR hKQ
  have hcL' : csz L = (csz ns).take (cA (csz ns) c) := hcL
  have hdomL : Dom (typical (csz L)) ((typical (csz ns)).take (cHi c + 1)) := by
    rw [hcL]; exact dom_left hs hc'
  have hdomR : Dom (typical (csz R)) ((typical (csz ns)).drop (cLo c)) := by
    rw [hcR]; exact dom_right hs hc'
  have hmem : pathSubtree v chain M ∈ [pathSubtree v chain M,
      CT.node S ((typical (csz ns)).drop (cLo c)) (ks.map (AR.charF Finset.card))] := List.mem_cons_self
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxt, hxo]; exact hTI
  · rw [hxt]; exact htc
  · rw [hxt]; exact hvin
  · rw [hxt]; exact hcov
  · refine ⟨CT.node S (typical (csz L)) [pathSubtree v chain M,
      CT.node S (typical (csz R)) (ks.map (AR.charF Finset.card))], ?_, ⟨rfl, hdomL, DomC.refl _, ⟨rfl, hdomR, DomCL.refl _⟩, trivial⟩⟩
    rw [hxt, addJunk_append_left _ L R _ (by have := List.length_pos_of_ne_nil hLne; omega)]
    have hne1 : addJunk (L.length - 1) (branchRT v chain M) L ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [length_addJunk] at this
      exact hLne (List.length_eq_zero_iff.1 (by simpa using this))
    rw [chainToRT_append _ _ _ hne1 hRne, chainToRT_addJunk_last _ _ _ hLne]
    rw [chain_step v B L S _ [pathSubtree v chain M,
      CT.node S (typical (csz R)) (ks.map (AR.charF Finset.card))] hLne hokL (by
        simp only [List.map_cons, List.map_nil, hbrQ, hRnorm])]
  · intro Y hY hvY
    rw [hxt] at hY
    have := hvb Y (by rw [hxt] at *; exact hY) hvY
    rw [this, Finset.card_insert_of_notMem (fun h => hvB (hSB (hnS.2 h)))]
    exact (entry_pathSubtree hvS chain M hN (fun X hX hvX => hvS (hnS.1 X hX hvX))).trans
      (norm_kid_le (K := [pathSubtree v chain M, CT.node S ((typical (csz ns)).drop (cLo c)) (ks.map (AR.charF Finset.card))])
        hmem hkeep)
  · exact CT.mem_verts.2 (Or.inr ⟨_, hmem, verts_pathSubtree_v v chain M⟩)

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeIR` -/

section

/-!
# The realisation of an introduce plan along a path (work package C5, part 14)

`ir_claim`: every plan of `introPlans v N (charF x)` is realised by `applyRun v plan path x`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem PRC.irc {v : ℕ} {B : Finset ℕ} {x x' : AR} {rep : CT} {cov N : Finset ℕ} {hp : Bool}
    (h : PRC v B x x' rep cov hp) (hN : N ⊆ cov) : IRC v B x x' rep N :=
  ⟨h.ti, by simpa using h.tcv false, h.vin, fun u hu => h.cov u (hN hu), h.chr, h.wid, h.vrep⟩

theorem wtop_claim (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) (N : Finset ℕ) :
    ∀ (S : Finset ℕ) (ns : List CNode) (ks : List AR), RunOk v B (.run S ns ks) →
    ∀ (p : Plan) (rep : CT) (cov : Finset ℕ),
      (p, rep, cov) ∈ wtopPlans v (AR.charF Finset.card (.run S ns ks)) → N ⊆ cov →
      IRC v B (.run S ns ks) (applyAt v p (.run S ns ks)) rep N := by
  intro S ns ks hx p rep cov hmem hN
  have hc : AR.charF Finset.card (.run S ns ks) =
      CT.node S (typical (csz ns)) (ks.map (AR.charF Finset.card)) := AR.charF_run _ _ _ _
  rw [hc] at hmem
  simp only [wtopPlans, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hmem
  rcases hmem with (⟨⟨w, r0, c0⟩, hp, h⟩ | ⟨f, hf, ⟨w, r0, c0⟩, hp, h⟩) | ⟨f, hf, ⟨w, r0, c0⟩, hp, h⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have := win_claim v B hvB (.run S ns ks) hx none w r0 c0 (by simp [PreOk]) (by rw [hc]; simpa [preLo] using hp)
    exact this.irc hN
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hv : PreOk (typical (csz ns)).length (some (Cut.t1 f)) := by simp only [PreOk, CT.Cut.Valid]; exact hf
    have := win_claim v B hvB (.run S ns ks) hx (some (Cut.t1 f)) w r0 c0 hv (by rw [hc]; simpa [preLo, cLo] using hp)
    exact this.irc hN
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hv : PreOk (typical (csz ns)).length (some (Cut.t2 f)) := by simp only [PreOk, CT.Cut.Valid]; omega
    have := win_claim v B hvB (.run S ns ks) hx (some (Cut.t2 f)) w r0 c0 hv (by rw [hc]; simpa [preLo, cLo] using hp)
    exact this.irc hN

theorem att_claim (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) (N : Finset ℕ) :
    ∀ (S : Finset ℕ) (ns : List CNode) (ks : List AR), RunOk v B (.run S ns ks) →
    CT.Conn (CT.node S (typical (csz ns)) (ks.map (AR.charF Finset.card))) →
    ∀ (p : Plan) (r : CT),
      (p, r) ∈ attachPlans v N (AR.charF Finset.card (.run S ns ks)) →
      IRC v B (.run S ns ks) (applyAt v p (.run S ns ks)) r N := by
  intro S ns ks hx hcn p r hmem
  have hc : AR.charF Finset.card (.run S ns ks) =
      CT.node S (typical (csz ns)) (ks.map (AR.charF Finset.card)) := AR.charF_run _ _ _ _
  rw [hc] at hmem
  simp only [attachPlans, List.mem_flatMap, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
  obtain ⟨⟨chain, M⟩, hcm, hp⟩ := hmem
  obtain ⟨h1, h2, h3, h4⟩ := mem_allChains.1 hcm
  have hN : Nest chain M S := nest_of_chain chain S h2 (fun X hX => (h1 X (List.mem_of_mem_head? hX)).2) h4
  rcases hp with (h | ⟨f, hf, h⟩) | ⟨f, hf, h⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact att_none v B S ns ks hvB hx hcn hN h3
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hv : (Cut.t1 f).Valid (typical (csz ns)).length := by simp only [CT.Cut.Valid]; exact hf
    exact att_some v B S ns ks hvB hx hN h3 (Cut.t1 f) hv
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hv : (Cut.t2 f).Valid (typical (csz ns)).length := by simp only [CT.Cut.Valid]; omega
    exact att_some v B S ns ks hvB hx hN h3 (Cut.t2 f) hv

/-! ## descending through a kid -/

theorem forall2_TI_mid {v : ℕ} {a b : RT} (h : TI v a b) : ∀ l1 l2 : List RT,
    List.Forall₂ (TI v) (l1 ++ a :: l2) (l1 ++ b :: l2) := by
  intro l1 l2
  induction l1 with
  | nil => exact List.Forall₂.cons h (List.forall₂_same.2 (fun k _ => TI.refl v k))
  | cons k l1 ih => exact List.Forall₂.cons (TI.refl v k) ih

theorem domCL_mid {a b : CT} (h : DomC a b) : ∀ l1 l2 : List CT, DomCL (l1 ++ a :: l2) (l1 ++ b :: l2) := by
  intro l1 l2
  induction l1 with
  | nil => exact ⟨h, DomCL.refl _⟩
  | cons k l1 ih => exact ⟨DomC.refl _, ih⟩

theorem tcL_mid (u : ℕ) (a : RT) (p : Bool) : ∀ l1 l2 : List RT, (∀ z ∈ l1 ++ l2, u ∉ z.verts) →
    tcL u (l1 ++ a :: l2) p = tc u a p := by
  intro l1 l2 h
  rw [tcL_eq_sum, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have h1 : (l1.map (fun k => tc u k p)).sum = 0 := by
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact tc_zero_of_notin u k p (h k (by simp [hk]))
  have h2 : (l2.map (fun k => tc u k p)).sum = 0 := by
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact tc_zero_of_notin u k p (h k (by simp [hk]))
  rw [h1, h2]; simp

theorem modifyNth_mid {α : Type} (f : α → α) : ∀ (l1 : List α) (a : α) (l2 : List α),
    modifyNth f l1.length (l1 ++ a :: l2) = l1 ++ f a :: l2 := by
  intro l1
  induction l1 with
  | nil => intro a l2; rfl
  | cons k l1 ih => intro a l2; simp only [List.length_cons, List.cons_append, modifyNth]; rw [ih]

theorem kid_descent (v : ℕ) (B S : Finset ℕ) (ns : List CNode) (hvB : v ∉ B)
    (ks1 : List AR) (k0 : AR) (ks2 : List AR) (hx : RunOk v B (.run S ns (ks1 ++ k0 :: ks2)))
    (k0' : AR) (r' : CT) (N : Finset ℕ) (hk : IRC v B k0 k0' r' N) :
    IRC v B (.run S ns (ks1 ++ k0 :: ks2)) (.run S ns (ks1 ++ k0' :: ks2))
      (CT.node S (typical (csz ns)) (ks1.map (AR.charF Finset.card) ++ r' :: ks2.map (AR.charF Finset.card))) N := by
  obtain ⟨hns, hbase, hkids, hleaf, hkp, hSB, hkfree⟩ := runOk_run hx
  have hvS : v ∉ S := fun h => hvB (hSB h)
  have hfree : ∀ n ∈ ns, v ∉ n.bag ∧ ∀ J ∈ n.junk, v ∉ J.verts :=
    fun n hn => ⟨(hbase n hn).2.1, fun J hJ => ((hbase n hn).2.2 J hJ).2⟩
  have hkfree1 : ∀ k ∈ ks1, v ∉ (AR.toRT k).verts := fun k hk' => hkfree k (by simp [hk'])
  have hkfree2 : ∀ k ∈ ks2, v ∉ (AR.toRT k).verts := fun k hk' => hkfree k (by simp [hk'])
  have hxt : AR.toRT (.run S ns (ks1 ++ k0' :: ks2)) =
      AR.chainToRT ns ((ks1 ++ k0' :: ks2).map AR.toRT) := AR.toRT_run _ _ _
  have hxo : AR.toRT (.run S ns (ks1 ++ k0 :: ks2)) =
      AR.chainToRT ns ((ks1 ++ k0 :: ks2).map AR.toRT) := AR.toRT_run _ _ _
  have hmapK : ∀ k, (ks1 ++ k :: ks2).map AR.toRT = ks1.map AR.toRT ++ AR.toRT k :: ks2.map AR.toRT := by
    intro k; simp
  rw [hmapK] at hxt hxo
  have hK : List.Forall₂ (TI v) (ks1.map AR.toRT ++ AR.toRT k0 :: ks2.map AR.toRT)
      (ks1.map AR.toRT ++ AR.toRT k0' :: ks2.map AR.toRT) := forall2_TI_mid hk.ti _ _
  have hfreeL : ∀ z ∈ ks1.map AR.toRT ++ ks2.map AR.toRT, v ∉ z.verts := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hz; exact hkfree1 k hk'
    · obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hz; exact hkfree2 k hk'
  have hne'' : ns ≠ [] := hns
  have hb' := mem_bags_chainToRT (ks1.map AR.toRT ++ AR.toRT k0' :: ks2.map AR.toRT) ns hns
  have hkmem : AR.toRT k0' ∈ ks1.map AR.toRT ++ AR.toRT k0' :: ks2.map AR.toRT := by simp
  have hkeep : keep S (norm r') = true := keep_of_mem_verts hk.vrep hvS
  have hmemr : r' ∈ ks1.map (AR.charF Finset.card) ++ r' :: ks2.map (AR.charF Finset.card) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxt, hxo]; exact chain_kids_TI v hns hfree hK
  · rw [hxt, tc_chain_prefix_free v ns _ false hns hfree, tcL_mid v _ false _ _ hfreeL]; exact hk.tcv
  · rw [hxt, mem_verts_chainToRT]
    exact Or.inr (Or.inr ⟨_, hkmem, hk.vin⟩)
  · intro u hu
    obtain ⟨Y, hY, hvY, huY⟩ := hk.cov u hu
    rw [hxt]
    exact ⟨Y, (hb' Y).2 (Or.inr (Or.inr ⟨_, hkmem, hY⟩)), hvY, huY⟩
  · obtain ⟨Q0, hQ0, hdom⟩ := hk.chr
    refine ⟨CT.node S (typical (csz ns)) (ks1.map (AR.charF Finset.card) ++ Q0 :: ks2.map (AR.charF Finset.card)),
      ?_, ⟨rfl, Dom.refl _, domCL_mid hdom _ _⟩⟩
    rw [hxt]
    refine (chain_step v B ns S _ _ hns (chain_ok_of_base hbase (fun n hn => ⟨n, hn, rfl, fun J hJ => hJ⟩)) ?_)
    simp only [List.map_append, List.map_cons]
    rw [hQ0]
    have h1 := kids_norm_prof (v := v) (B := B) (ks := ks1) (fun k hk' => hkids k (by simp [hk']))
    have h2 := kids_norm_prof (v := v) (B := B) (ks := ks2) (fun k hk' => hkids k (by simp [hk']))
    simp only [List.map_map] at h1 h2 ⊢
    rw [h1, h2]
  · intro Y hY hvY
    rw [hxt] at hY
    rcases (hb' Y).1 hY with ⟨y, hy, hYy⟩ | ⟨y, hy, J, hJ, hYJ⟩ | ⟨k', hk'', hYk⟩
    · exact absurd (hYy ▸ hvY) (hfree y hy).1
    · exact absurd ((RT.mem_verts_iff J v).2 ⟨Y, hYJ, hvY⟩) ((hfree y hy).2 J hJ)
    · rcases List.mem_append.1 hk'' with hk3 | hk3
      · obtain ⟨k, hk4, rfl⟩ := List.mem_map.1 hk3
        exact absurd ((RT.mem_verts_iff _ v).2 ⟨Y, hYk, hvY⟩) (hkfree1 k hk4)
      · rcases List.mem_cons.1 hk3 with rfl | hk3
        · exact (hk.wid Y hYk hvY).trans (norm_kid_le hmemr hkeep)
        · obtain ⟨k, hk4, rfl⟩ := List.mem_map.1 hk3
          exact absurd ((RT.mem_verts_iff _ v).2 ⟨Y, hYk, hvY⟩) (hkfree2 k hk4)
  · exact CT.mem_verts.2 (Or.inr ⟨_, hmemr, hk.vrep⟩)

theorem introKids_ctx (v : ℕ) (N S : Finset ℕ) (y : List ℕ) : ∀ (kids pre0 : List CT) (path : List ℕ) (plan : Plan) (r : CT),
    (path, plan, r) ∈ introKids v N S y pre0 kids →
    ∃ pre1 k post rest r', kids = pre1 ++ k :: post ∧ path = (pre0 ++ pre1).length :: rest ∧
      (rest, plan, r') ∈ introPlans v N k ∧ r = CT.node S y (pre0 ++ pre1 ++ r' :: post) := by
  intro kids
  induction kids with
  | nil => intro pre0 path plan r h; simp [introKids] at h
  | cons k post ih =>
    intro pre0 path plan r h
    simp only [introKids, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨rest, pl, r'⟩, hp, h⟩ | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨[], k, post, rest, r', by simp, by simp, hp, by simp⟩
    · obtain ⟨pre1, k', post', rest, r', h1, h2, h3, h4⟩ := ih (pre0 ++ [k]) path plan r h
      refine ⟨k :: pre1, k', post', rest, r', by rw [h1]; rfl, ?_, h3, ?_⟩
      · rw [h2]; simp
      · rw [h4]; simp

theorem ir_claim (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) (N : Finset ℕ) : ∀ x : AR, RunOk v B x →
    CT.Conn (AR.charF Finset.card x) → ∀ (path : List ℕ) (plan : Plan) (r : CT),
      (path, plan, r) ∈ introPlans v N (AR.charF Finset.card x) →
      IRC v B x (applyRun v plan path x) r N := by
  intro x
  induction x using AR.ind with
  | _ S ns ks ih =>
    intro hx hcn path plan r hmem
    have hc : AR.charF Finset.card (.run S ns ks) =
        CT.node S (typical (csz ns)) (ks.map (AR.charF Finset.card)) := AR.charF_run _ _ _ _
    rw [hc] at hmem hcn
    have hmem' := hmem
    simp only [introPlans, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem'
    rcases hmem' with (⟨⟨p, r0, c0⟩, ⟨hp, hNc⟩, h⟩ | h) | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := wtop_claim v B hvB N S ns ks hx p r0 c0 (by rw [hc]; exact hp) hNc
      simpa [applyRun] using this
    · split_ifs at h with hNS
      · simp only [List.mem_map, Prod.mk.injEq] at h
        obtain ⟨⟨p, r0⟩, hp, rfl, rfl, rfl⟩ := h
        have := att_claim v B hvB N S ns ks hx hcn p r0 (by rw [hc]; exact hp)
        simpa [applyRun] using this
      · simp at h
    · obtain ⟨pre1, k, post, rest, r', h1, h2, h3, h4⟩ := introKids_ctx v N S _ _ [] path plan r h
      simp only [List.nil_append] at h2 h4
      -- lift the decomposition of the kids to the analysis
      obtain ⟨ks1, ks3, rfl, hks1, hks3⟩ := List.map_eq_append_iff.1 h1
      obtain ⟨k0, ks2, rfl, hk0, hks2⟩ := List.map_eq_cons_iff.1 hks3
      subst hk0 hks1 hks2
      have hkids := (runOk_run hx).2.2.1
      have hk0 : k0 ∈ ks1 ++ k0 :: ks2 := by simp
      have hcn' : CT.Conn (AR.charF Finset.card k0) := by
        have := ((CT.ConnL_iff).1 (CT.conn_node.1 hcn).1) (AR.charF Finset.card k0)
          (List.mem_map.2 ⟨k0, hk0, rfl⟩)
        exact this
      have hIH := ih k0 hk0 (hkids k0 hk0) hcn' rest plan r' h3
      have hd := kid_descent v B S ns hvB ks1 k0 ks2 hx (applyRun v plan rest k0) r' N hIH
      have hlen : (ks1.map (AR.charF Finset.card)).length = ks1.length := by simp
      rw [hlen] at h2
      subst h2
      subst h4
      simp only [applyRun]
      rw [modifyNth_mid]
      exact hd

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeFinal` -/

section

/-!
# `applyPlan_spec`, `realIntro_spec`, `realize_intro` (work package C5)

The realisation of an introduce plan.  **Repair**: all three statements get the hypothesis
`hs : ∀ u ∈ c.under, adj u v = true → adj v u = true` (the neighbours of `v` below are read through `adj v ·` in
`NT.Good`, but the graph of the tree decomposition is the *symmetric* closure `Adj.graph`; without `hs` an edge
`{v, w}` present only as `adj w v` would need a bag containing `v` and `w ∉ c.bag`, which no realisation provides).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem verified_applyPlan_spec {adj : Adj} {v : ℕ} {c : NT} {k : ℕ} {t : RT} (hg : (NT.intro v c).Good adj)
    (hs : ∀ u ∈ c.under, adj u v = true → adj v u = true)
    (h : PTD adj c k t) {path : List ℕ} {p : Plan} {r : CT}
    (hr : (path, p, r) ∈ CT.introPlans v (nbrs adj v c.bag) (t.char c.bag))
    (hk : (CT.norm r).maxEntry ≤ k + 1) :
    PTD adj (.intro v c) k (applyPlan v (nbrs adj v c.bag) c.bag path p t) ∧
      DomC ((applyPlan v (nbrs adj v c.bag) c.bag path p t).char (insert v c.bag)) (CT.norm r) := by
  have hg' : v ∉ c.bag ∧ (∀ u ∈ c.under, adj v u = true → u ∈ c.bag) ∧ v ∉ c.under ∧ NT.Good adj c := hg
  obtain ⟨hvB, hclos, hvU, hgc⟩ := hg'
  set B := c.bag with hB
  set A := analyze B t with hA
  have hverts : (AR.toRT A).verts = c.under := by rw [hA, verts_toRT_analyze, h.1.verts_eq]
  have hfree : v ∉ (AR.toRT A).verts := by rw [hverts]; exact hvU
  have hx : RunOk v B A := ⟨analyze_canon B t, hfree⟩
  have hchar : t.char B = AR.charF Finset.card A := char_eq_charF B t
  have hcn : CT.Conn (AR.charF Finset.card A) := by
    rw [← hchar]
    exact conn_norm _ (RT.conn_prof B t h.1.conn)
  rw [hchar] at hr
  have hir := ir_claim v B hvB (nbrs adj v B) A hx hcn path p r hr
  unfold applyPlan
  rw [← hA]
  set x' := applyRun v p path A with hx'
  have hti := hir.ti
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · -- vertices
    ext z
    change z ∈ (AR.toRT x').verts ↔ z ∈ insert v c.under
    rw [Finset.mem_insert]
    constructor
    · intro hz
      rcases hti.vsub z hz with h1 | h1
      · rw [hverts] at h1; exact Or.inr h1
      · exact Or.inl h1
    · rintro (rfl | hz)
      · exact hir.vin
      · exact hti.vsup z (by rw [hverts]; exact hz)
  · -- edges
    intro u w huw hu hw
    have hu' : u ∈ insert v c.under := hu
    have hw' : w ∈ insert v c.under := hw
    have hadj : u ≠ w ∧ (adj u w = true ∨ adj w u = true) := by
      simpa [Adj.graph, SimpleGraph.fromRel_adj] using huw
    have hnbr : ∀ z ∈ c.under, adj v z = true → z ∈ nbrs adj v B := by
      intro z hz hvz
      exact Finset.mem_filter.2 ⟨hclos z hz hvz, hvz⟩
    by_cases huv : u = v
    · subst huv
      have hwU : w ∈ c.under := by
        rcases Finset.mem_insert.1 hw' with rfl | h1
        · exact absurd rfl hadj.1
        · exact h1
      have hvw : adj u w = true := by
        rcases hadj.2 with h1 | h1
        · exact h1
        · exact hs w hwU h1
      obtain ⟨Y, hY, hvY, hwY⟩ := hir.cov w (hnbr w hwU hvw)
      exact ⟨Y, hY, hvY, hwY⟩
    · by_cases hwv : w = v
      · subst hwv
        have huU : u ∈ c.under := by
          rcases Finset.mem_insert.1 hu' with rfl | h1
          · exact absurd rfl huv
          · exact h1
        have hvu : adj w u = true := by
          rcases hadj.2 with h1 | h1
          · exact hs u huU h1
          · exact h1
        obtain ⟨Y, hY, hvY, huY⟩ := hir.cov u (hnbr u huU hvu)
        exact ⟨Y, hY, huY, hvY⟩
      · have huU : u ∈ c.under := (Finset.mem_insert.1 hu').resolve_left huv
        have hwU : w ∈ c.under := (Finset.mem_insert.1 hw').resolve_left hwv
        obtain ⟨X, hX, hxu, hxw⟩ := h.1.edges u w huw huU hwU
        obtain ⟨Y, hY, hXY⟩ := hti.bsup X ((mem_bags_toRT_analyze B t X).2 hX)
        exact ⟨Y, hY, hXY hxu, hXY hxw⟩
  · -- connectedness
    rw [conn_iff_tc]
    intro u
    by_cases huv : u = v
    · subst huv; rw [hir.tcv]
    · rw [hti.tcne u huv false]
      exact (conn_iff_tc _).1 (conn_toRT_analyze B t h.1.conn) u
  · -- width
    intro Y hY
    rcases hti.bnew Y hY with hvY | ⟨X, hX, hYX⟩
    · exact (hir.wid Y hY hvY).trans hk
    · exact (Finset.card_le_card hYX).trans (width_toRT_analyze B h.2 X hX)
  · -- the characteristic
    obtain ⟨Q, hQ, hdom⟩ := hir.chr
    have : (AR.toRT x').char (insert v B) = norm (RT.prof (insert v B) (AR.toRT x')) := rfl
    show DomC (RT.char (insert v B) (AR.toRT x')) (norm r)
    unfold RT.char
    rw [hQ]
    exact norm_mono hdom

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.TablesSound` -/

/-! ### `Lax689794Proofs.Chars.Extract` -/

end SourceModule42


theorem solution : type_of% @Lax689794Proofs.Chars.verified_applyPlan_spec := @Lax689794Proofs.Chars.verified_applyPlan_spec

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
