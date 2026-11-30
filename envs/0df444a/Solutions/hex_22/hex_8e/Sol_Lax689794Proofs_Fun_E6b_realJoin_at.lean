-- Prove2me | solution 1 for Lax689794Proofs.Fun.E6b.realJoin_at
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:12:16.825898+00:00
-- url     : https://prove2.me/submissions/a8f287c9-cec7-4922-8cfc-3bc9af68afe3

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_cb.hex_e4.Def_BodlaenderKloks_FunctionalMachine
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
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
import Theorems.hex_ec.hex_9a.Thm_Lax689794Proofs_Chars_ir_aux
import Theorems.hex_9e.hex_9b.Thm_Lax689794Proofs_Chars_length_le_of_nodup
import Theorems.hex_28.hex_00.Thm_Lax689794Proofs_Fun_E1A_typical_runs
import Theorems.hex_16.hex_18.Thm_Lax689794Proofs_Fun_E1D_findPath_runs
import Theorems.hex_89.hex_07.Thm_Lax689794Proofs_Fun_E2_joinC_runs_e12
import Theorems.hex_a7.hex_f3.Thm_Lax689794Proofs_Fun_E2_norm_runs
import Theorems.hex_07.hex_e3.Thm_Lax689794Proofs_Fun_E2_verts_runs_le
import Theorems.hex_63.hex_65.Thm_Lax689794Proofs_Fun_E5D_mergeChain_runs
import Theorems.hex_0a.hex_98.Thm_Lax689794Proofs_Seq_nf_length_le

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

-- Lax689794Proofs.Trees.Basic
section SourceModule0

/-!
# Decompositions as inductive rooted trees, nice trees (definitions; the two bridges live in `Trees/Bridge1`, `Trees/Bridge2`)

**Representation decision (PLAN §a).**  All the algorithmic mathematics lives on *inductive rooted trees with
`Finset ℕ` bags* (`RT`), and on *nice trees* (`NT`).  Validity is a recursive predicate (no `SimpleGraph` tree
structure, no node types).  There are exactly two bridges, both proved once and used only at the two ends:

* `RT ↔ Lax228581.Treewidth.TreeDecomposition`   (`hasTreewidthAtMost_iff_rt`)  — the *statement* of the
  concept (`¬ HasTreewidthAtMost` for the negative answer);
* `NT ↔ GraphWords.NiceDecomposition`            (`niceDecomposition_encode`, `niceDecomposition_parse`) — the
  *word format* of input and output.

Every vertex is a natural number; a graph on `Fin n` is lifted along `Fin.val`.
-/

namespace Lax689794Proofs.Trees

open Lax228581.Treewidth

/-! ## rooted decomposition trees -/

namespace RT

mutual
/-- Number of nodes. -/
def size : RT → ℕ
  | node _ ks => 1 + sizeL ks
def sizeL : List RT → ℕ
  | [] => 0
  | k :: ks => size k + sizeL ks
end

end RT

/-! ## nice trees -/

/-! ### The word format (`GraphWords`) -/

end Lax689794Proofs.Trees

end SourceModule0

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

/-- Iterating the operations. -/
abbrev Reach : List ℕ → List ℕ → Prop := Relation.ReflTransGen Red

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

theorem Red.append_right (c : List ℕ) {a b : List ℕ} (h : Red a b) : Red (a ++ c) (b ++ c) := by
  cases h with
  | dup l x r => simpa [List.append_assoc] using Red.dup l x (r ++ c)
  | typ l x m y r hm hz => simpa [List.append_assoc] using Red.typ l x m y (r ++ c) hm hz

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

/-- `count ≤ M(b)` for a characteristic on `b` boundary vertices: at most `b` non-root leaf runs (each owns a
vertex), at most `b` branching runs, and at most `2b + 1` runs on a path of single-kid runs (each vertex enters and
leaves once): `count ≤ (2b + 2)(2b + 2)`. -/
def runBound (b : ℕ) : ℕ := (2 * b + 2) * (2 * b + 2)

end CT

end Lax689794Proofs.Chars

/-! ## the characteristic of a real rooted decomposition -/

end SourceModule7

-- Lax689794Proofs.Chars.Alg
section SourceModule8

/-! ## graphs, partial decompositions -/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## phase A: the tables -/

/-! ## phase B: analysis of a real tree -/

/-! ## phase B: surgery on the analysis -/

/-! ## phase B: merging two real trees along lattice paths (join) -/

/-! ## phase B: extraction -/

/-! ## Kloks: from a rooted decomposition to a nice one -/

/-! ## T1 and T2 -/

/-! ## counting (BP6) -/

/-- The bound on the number of characteristics. -/
def charBound (b kmax : ℕ) : ℕ := 2 ^ (16 * (b + 1) ^ 2 * (b + kmax + 2))

end Lax689794Proofs.Chars

end SourceModule8

-- Lax689794Proofs.Seq.Concat
section SourceModule9

/-!
# Concatenation and splits (Lemmas 3.17–3.20, Def. 3.10)

Concatenation `∘ab` of the paper is `a ++ b`.
-/

namespace Lax689794Proofs.Seq

/-! ### Splits (Def. 3.10) -/

/-- A split of the first type: `δ₁ = (a₁..a_f)`, `δ₂ = (a_f..a_n)` (`1 ≤ f ≤ n`). -/
def Split1 (a d1 d2 : List ℕ) : Prop :=
  ∃ f, 1 ≤ f ∧ f ≤ a.length ∧ d1 = a.take f ∧ d2 = a.drop (f - 1)

/-- A split of the second type: `δ₁ = (a₁..a_f)`, `δ₂ = (a_{f+1}..a_n)` (`1 ≤ f < n`, so that
`δ₂` is a sequence). -/
def Split2 (a d1 d2 : List ℕ) : Prop :=
  ∃ f, 1 ≤ f ∧ f < a.length ∧ d1 = a.take f ∧ d2 = a.drop f

theorem mem_splits1 {a d1 d2 : List ℕ} : (d1, d2) ∈ splits1 a ↔ Split1 a d1 d2 := by
  unfold splits1 Split1
  simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨f, h1, h2, rfl, rfl⟩
  · rintro ⟨f, h1, h2, rfl, rfl⟩; exact ⟨f, ⟨h1, h2⟩, rfl, rfl⟩

theorem mem_splits2 {a d1 d2 : List ℕ} : (d1, d2) ∈ splits2 a ↔ Split2 a d1 d2 := by
  unfold splits2 Split2
  simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨f, h1, h2, rfl, rfl⟩
  · rintro ⟨f, h1, h2, rfl, rfl⟩; exact ⟨f, ⟨h1, h2⟩, rfl, rfl⟩

theorem mem_splits {a d1 d2 : List ℕ} :
    (d1, d2) ∈ splits a ↔ Split1 a d1 d2 ∨ Split2 a d1 d2 := by
  unfold splits; rw [Finset.mem_union, mem_splits1, mem_splits2]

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

/-- (H3) for subtraction, when the constant is below every entry. -/
theorem typical_map_sub (a : List ℕ) (c : ℕ) (h : ∀ x ∈ a, c ≤ x) :
    typical (a.map (· - c)) = (typical a).map (· - c) := by
  have h1 : (a.map (· - c)).map (· + c) = a := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id a]
    apply List.map_congr_left
    intro x hx; simp [Nat.sub_add_cancel (h x hx)]
  have h2 := typical_map_add (a.map (· - c)) c
  rw [h1] at h2
  have h3 : (typical a).map (· - c) = typical (a.map (· - c)) := by
    rw [h2, List.map_map]
    have : ((fun x => x - c) ∘ fun x => x + c) = id := by funext x; simp
    rw [this, List.map_id]
  exact h3.symm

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

/-! ### Windows and repetitions at the level of lists -/

/-! ### The spiral lemma -/

/-! ### Extremes of a normal form -/

/-! ### Lemma 3.3 (ii): the length bound -/

/-- The bounded form of Lemma 3.3 (ii). -/
theorem typical_length_le' {a : List ℕ} {L : ℕ} (h : ∀ x ∈ a, x ≤ L) :
    (typical a).length ≤ 2 * L + 1 :=
  nf_length_le (nf_typical a) ((typical_upper_iff a L).2 h)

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

theorem prof_node (B X : Finset ℕ) (ks : List RT) :
    prof B (.node X ks) = .node (X ∩ B) [X.card] (ks.map (prof B)) := by
  have h : ∀ ks : List RT, profL B ks = ks.map (prof B) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp [profL, ih]
  simp [prof, h]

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

/-! ## the sorting commutes with `charF` -/

/-! ## the case analysis of `analyzeNode` -/

/-- The three cases of `analyzeNode`, as a function of the surviving kids. -/
def mkNode (S X : Finset ℕ) (junk : List RT) : List AR → AR
  | [] => .run S [⟨X, junk⟩] []
  | [k] => if k.S = S then .run S (⟨X, junk⟩ :: k.chain) k.kids else .run S [⟨X, junk⟩] [k]
  | a :: b :: t => .run S [⟨X, junk⟩] (sortAR S (a :: b :: t))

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

end Lax689794Proofs.Chars

end SourceModule13

-- Lax689794Proofs.Seq.RingTyp
section SourceModule15

/-!
# Lattice paths and the computable ring sum (Lemma 3.15, `ringTyp`)

`pathSums a b` is the finite set of sums along the monotone lattice paths
`(0,0) → (|a|-1,|b|-1)` with steps `(1,0)`, `(0,1)`, `(1,1)` (Althaus–Ziegler, P5).  Every
element of `a ⊕ b` can be shortened (removing repeated pairs) to a path sum without changing the
typical sequence: this is Lemma 3.15, and gives the computable `ringTyp`.
-/

namespace Lax689794Proofs.Seq

/-- Sums along monotone lattice paths. -/
def pathSums : List ℕ → List ℕ → Finset (List ℕ)
  | [], _ => ∅
  | _ :: _, [] => ∅
  | x :: a, y :: b =>
    (if a = [] ∧ b = [] then {[x + y]} else ∅) ∪
      (pathSums a (y :: b) ∪ pathSums (x :: a) b ∪ pathSums a b).image (List.cons (x + y))
termination_by l1 l2 => l1.length + l2.length

theorem pathSums_cons_cons (x y : ℕ) (a b : List ℕ) :
    pathSums (x :: a) (y :: b) =
      (if a = [] ∧ b = [] then {[x + y]} else ∅) ∪
      (pathSums a (y :: b) ∪ pathSums (x :: a) b ∪ pathSums a b).image (List.cons (x + y)) := by
  rw [pathSums]

@[simp] theorem pathSums_nil_left (b : List ℕ) : pathSums [] b = ∅ := by
  rw [pathSums]

@[simp] theorem pathSums_nil_right (a : List ℕ) : pathSums a [] = ∅ := by
  cases a <;> simp [pathSums]

theorem mem_pathSums_cons_cons {x y : ℕ} {a b c : List ℕ} :
    c ∈ pathSums (x :: a) (y :: b) ↔
      (a = [] ∧ b = [] ∧ c = [x + y]) ∨
      ∃ p, (p ∈ pathSums a (y :: b) ∨ p ∈ pathSums (x :: a) b ∨ p ∈ pathSums a b) ∧
        c = (x + y) :: p := by
  rw [pathSums_cons_cons]
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨p, hp, rfl⟩)
    · split_ifs at h with hc
      · simp at h; exact Or.inl ⟨hc.1, hc.2, h⟩
      · simp at h
    · exact Or.inr ⟨p, by tauto, rfl⟩
  · rintro (⟨h1, h2, rfl⟩ | ⟨p, hp, rfl⟩)
    · left; rw [if_pos ⟨h1, h2⟩]; simp
    · right; exact ⟨p, by tauto, rfl⟩

/-- The typical sequences of the ring sum, as a computable finite set. -/
def ringTyp (a b : List ℕ) : Finset (List ℕ) := (pathSums a b).image typical

end Lax689794Proofs.Seq

end SourceModule15

-- Lax689794Proofs.Chars.Lattice
section SourceModule16

/-!
# The lattice dynamic programme `latticeStates` (C3, part 2)

`latticeStates a b` is the state list of the final cell of the DP of `Chars/Defs.lean`: one state per typical ring
sum, with one witnessing lattice path (reversed).  We prove

* `latticeStates_sound / _complete / _nodup`;
* `mem_ringTypList` (the DP computes `ringTyp`);
* `findPath_spec`, `findPath_complete`.

The proof is by a semantic invariant `Cell a b i j C` on the state lists of the cell `(i,j)`; `cell_step` (one
cell), `rowCells_ok` (one row) and `latticeRows_ok` (the rows) establish it.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq CT

/-- A monotone lattice path from `(0,0)` to `(|a|-1,|b|-1)` (steps `(1,0)`, `(0,1)`, `(1,1)`). -/
def IsLatticePath (a b : List ℕ) (P : List (ℕ × ℕ)) : Prop :=
  P.head? = some (0, 0) ∧ P.getLast? = some (a.length - 1, b.length - 1) ∧
    P.IsChain (fun p q => (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨
      (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1))

/-- The sums along a path. -/
def pathSum (a b : List ℕ) (P : List (ℕ × ℕ)) : List ℕ := P.map (fun p => a.getD p.1 0 + b.getD p.2 0)

/-- One lattice step. -/
def LStep (p q : ℕ × ℕ) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1)

/-- A lattice path from `(0,0)` to `(i,j)`. -/
def PathTo (i j : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  P.head? = some (0, 0) ∧ P.getLast? = some (i, j) ∧ P.IsChain LStep

theorem PathTo.snoc {i j : ℕ} {P : List (ℕ × ℕ)} (h : PathTo i j P) {q : ℕ × ℕ} (hq : LStep (i, j) q) :
    PathTo q.1 q.2 (P ++ [q]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by simp, ?_⟩
  · rcases P with _ | ⟨p, P⟩
    · simp at h1
    · simpa using h1
  · rw [List.isChain_append]
    refine ⟨h3, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    rw [h2] at hx
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy
    exact hq

theorem pathTo_zero : PathTo 0 0 [(0, 0)] := ⟨rfl, rfl, List.isChain_singleton _⟩

theorem PathTo.split {i j : ℕ} {P : List (ℕ × ℕ)} (h : PathTo i j P) :
    (i = 0 ∧ j = 0 ∧ P = [(0, 0)]) ∨
    ∃ P' p, P = P' ++ [(i, j)] ∧ PathTo p.1 p.2 P' ∧ LStep p (i, j) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases List.eq_nil_or_concat P with rfl | ⟨P', x, rfl⟩
  · simp at h1
  · simp only [List.concat_eq_append] at h1 h2 h3 ⊢
    have hx : x = (i, j) := by simpa using h2
    subst hx
    rcases P' with _ | ⟨p, P''⟩
    · simp at h1
      obtain ⟨rfl, rfl⟩ := h1
      left; exact ⟨rfl, rfl, rfl⟩
    · right
      have hc := (List.isChain_append.1 h3)
      have hl : (p :: P'').getLast? = some ((p :: P'').getLast (by simp)) :=
        List.getLast?_eq_some_getLast (by simp)
      refine ⟨p :: P'', (p :: P'').getLast (by simp), rfl, ⟨by simpa using h1, ?_, hc.1⟩, ?_⟩
      · rw [hl]
      · exact hc.2.2 _ (by rw [hl]; rfl) _ (by simp)

/-! ## the cell invariant -/

/-- Semantic description of the state list `C` of the cell `(i,j)`. -/
def Cell (a b : List ℕ) (i j : ℕ) (C : List LState) : Prop :=
  (∀ s ∈ C, PathTo i j s.2.reverse ∧ s.1 = typical (pathSum a b s.2.reverse)) ∧
  (∀ P, PathTo i j P → ∃ s ∈ C, s.1 = typical (pathSum a b P)) ∧
  (C.map Prod.fst).Nodup

def UpOk (a b : List ℕ) (i j : ℕ) (up : List LState) : Prop :=
  (i = 0 → up = []) ∧ ∀ i', i = i' + 1 → Cell a b i' j up

def LeftOk (a b : List ℕ) (i j : ℕ) (left : List LState) : Prop :=
  (j = 0 → left = []) ∧ ∀ j', j = j' + 1 → Cell a b i j' left

def DiagOk (a b : List ℕ) (i j : ℕ) (diag : List LState) : Prop :=
  (i = 0 ∧ j = 0 → diag = [([], [])]) ∧ ((i = 0 ∨ j = 0) → ¬ (i = 0 ∧ j = 0) → diag = []) ∧
    ∀ i' j', i = i' + 1 → j = j' + 1 → Cell a b i' j' diag

/-! ## `dedupKey` -/

theorem dedup_fold (l : List LState) :
    ∀ acc : List LState, (acc.map Prod.fst).Nodup →
      ((l.foldl (fun acc s => if acc.any (fun t => decide (t.1 = s.1)) then acc else acc ++ [s]) acc).map
          Prod.fst).Nodup ∧
      (∀ s ∈ l.foldl (fun acc s => if acc.any (fun t => decide (t.1 = s.1)) then acc else acc ++ [s]) acc,
          s ∈ acc ∨ s ∈ l) ∧
      (∀ s ∈ acc ++ l, ∃ s' ∈ l.foldl
          (fun acc s => if acc.any (fun t => decide (t.1 = s.1)) then acc else acc ++ [s]) acc, s'.1 = s.1) := by
  induction l with
  | nil =>
    intro acc h
    refine ⟨h, fun s hs => Or.inl hs, fun s hs => ⟨s, ?_, rfl⟩⟩
    simpa using hs
  | cons s l ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    by_cases hany : acc.any (fun t => decide (t.1 = s.1)) = true
    · rw [if_pos hany]
      obtain ⟨h1, h2, h3⟩ := ih acc hacc
      refine ⟨h1, fun x hx => ?_, fun x hx => ?_⟩
      · rcases h2 x hx with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_append.1 hx with hx | hx
        · exact h3 x (List.mem_append_left _ hx)
        · rcases List.mem_cons.1 hx with rfl | hx
          · obtain ⟨t, ht, ht'⟩ := List.any_eq_true.1 hany
            obtain ⟨s', hs', e⟩ := h3 t (List.mem_append_left _ ht)
            exact ⟨s', hs', by rw [e]; simpa using ht'⟩
          · exact h3 x (List.mem_append_right _ hx)
    · rw [if_neg hany]
      have hnd : ((acc ++ [s]).map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hacc, by rw [List.map_singleton]; exact List.nodup_singleton _, ?_⟩
        intro x hx y hy
        simp only [List.map_singleton, List.mem_singleton] at hy
        subst hy
        intro hxy
        apply hany
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        exact List.any_eq_true.2 ⟨t, ht, by simpa using hxy⟩
      obtain ⟨h1, h2, h3⟩ := ih (acc ++ [s]) hnd
      refine ⟨h1, fun x hx => ?_, fun x hx => ?_⟩
      · rcases h2 x hx with h | h
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl h
          · exact Or.inr (by simp at h; simp [h])
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_append.1 hx with hx | hx
        · exact h3 x (List.mem_append_left _ (List.mem_append_left _ hx))
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact h3 x (List.mem_append_left _ (List.mem_append_right _ (by simp)))
          · exact h3 x (List.mem_append_right _ hx)

theorem dedupKey_nodup (l : List LState) : ((dedupKey l).map Prod.fst).Nodup :=
  (dedup_fold l [] (by simp)).1

theorem dedupKey_sub {l : List LState} {s : LState} (h : s ∈ dedupKey l) : s ∈ l := by
  rcases (dedup_fold l [] (by simp)).2.1 s h with h | h
  · simp at h
  · exact h

theorem dedupKey_cover {l : List LState} {s : LState} (h : s ∈ l) : ∃ s' ∈ dedupKey l, s'.1 = s.1 :=
  (dedup_fold l [] (by simp)).2.2 s (by simpa using h)

/-! ## `typical` along paths -/

theorem typical_snoc (l : List ℕ) (z : ℕ) : typical (l ++ [z]) = push (typical l) z := by
  simp [typical, List.foldl_append]

theorem pathSum_snoc (a b : List ℕ) (P : List (ℕ × ℕ)) (i j : ℕ) :
    pathSum a b (P ++ [(i, j)]) = pathSum a b P ++ [a.getD i 0 + b.getD j 0] := by
  simp [pathSum]

theorem typical_pathSum_snoc (a b : List ℕ) (P : List (ℕ × ℕ)) (i j : ℕ) :
    typical (pathSum a b (P ++ [(i, j)])) = push (typical (pathSum a b P)) (a.getD i 0 + b.getD j 0) := by
  rw [pathSum_snoc, typical_snoc]

/-! ## one cell -/

theorem mem_cellOf {i j z : ℕ} {up left diag : List LState} {s : LState}
    (h : s ∈ cellOf i j z up left diag) :
    ∃ t ∈ up ++ left ++ diag, s = (push t.1 z, (i, j) :: t.2) := by
  unfold cellOf at h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (dedupKey_sub h)
  exact ⟨t, ht, rfl⟩

theorem cell_step {a b : List ℕ} {i j : ℕ} {up left diag : List LState}
    (hup : UpOk a b i j up) (hleft : LeftOk a b i j left) (hdiag : DiagOk a b i j diag) :
    Cell a b i j (cellOf i j (a.getD i 0 + b.getD j 0) up left diag) := by
  set z := a.getD i 0 + b.getD j 0 with hz
  refine ⟨?_, ?_, dedupKey_nodup _⟩
  · -- soundness
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_cellOf hs
    have hrev : ((push t.1 z, (i, j) :: t.2) : LState).2.reverse = t.2.reverse ++ [(i, j)] := by simp
    have hty : ∀ P : List (ℕ × ℕ), t.1 = typical (pathSum a b P) → P = t.2.reverse →
        (push t.1 z, (i, j) :: t.2).1 = typical (pathSum a b (t.2.reverse ++ [(i, j)])) := by
      intro P hP hPe
      subst hPe
      simp only
      rw [typical_pathSum_snoc, ← hP]
    rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · -- up
        have hi : i ≠ 0 := by
          intro h0; rw [hup.1 h0] at ht; simp at ht
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        obtain ⟨hp, hs⟩ := (hup.2 i' rfl).1 t ht
        rw [hrev]
        exact ⟨hp.snoc (Or.inl ⟨rfl, rfl⟩), hty _ hs rfl⟩
      · -- left
        have hj : j ≠ 0 := by
          intro h0; rw [hleft.1 h0] at ht; simp at ht
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        obtain ⟨hp, hs⟩ := (hleft.2 j' rfl).1 t ht
        rw [hrev]
        exact ⟨hp.snoc (Or.inr (Or.inl ⟨rfl, rfl⟩)), hty _ hs rfl⟩
    · -- diag
      by_cases h00 : i = 0 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := h00
        rw [hdiag.1 ⟨rfl, rfl⟩] at ht
        simp only [List.mem_singleton] at ht
        subst ht
        rw [hrev]
        refine ⟨by simpa using pathTo_zero, ?_⟩
        simp [typical, pathSum, push_nil, hz]
      · have hne : ¬ (i = 0 ∨ j = 0) := by
          intro h0; rw [hdiag.2.1 h0 h00] at ht; simp at ht
        push Not at hne
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne.1
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne.2
        obtain ⟨hp, hs⟩ := (hdiag.2.2 i' j' rfl rfl).1 t ht
        rw [hrev]
        exact ⟨hp.snoc (Or.inr (Or.inr ⟨rfl, rfl⟩)), hty _ hs rfl⟩
  · -- completeness
    intro P hP
    have hcover : ∀ (P' : List (ℕ × ℕ)) (t : LState), t ∈ up ++ left ++ diag →
        t.1 = typical (pathSum a b P') →
        ∃ s ∈ cellOf i j z up left diag, s.1 = typical (pathSum a b (P' ++ [(i, j)])) := by
      intro P' t ht htt
      have hmem : ((push t.1 z, (i, j) :: t.2) : LState) ∈
          (up ++ left ++ diag).map (fun s => (push s.1 z, (i, j) :: s.2)) := List.mem_map.2 ⟨t, ht, rfl⟩
      obtain ⟨s', hs', e⟩ := dedupKey_cover hmem
      refine ⟨s', hs', ?_⟩
      rw [e]
      simp only
      rw [typical_pathSum_snoc, ← htt]
    rcases hP.split with ⟨rfl, rfl, rfl⟩ | ⟨P', p, rfl, hp, hstep⟩
    · have hd := hdiag.1 ⟨rfl, rfl⟩
      have hmem : (([], []) : LState) ∈ up ++ left ++ diag := by rw [hd]; simp
      obtain ⟨s, hs, e⟩ := hcover [] _ hmem (by simp [typical, pathSum])
      exact ⟨s, hs, by simpa using e⟩
    · obtain ⟨p1, p2⟩ := p
      simp only at hp
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2
        subst h1; subst h2
        obtain ⟨s, hs, e⟩ := (hup.2 p1 rfl).2.1 P' hp
        exact hcover P' s (List.mem_append_left _ (List.mem_append_left _ hs)) e
      · simp only at h1 h2
        subst h1; subst h2
        obtain ⟨s, hs, e⟩ := (hleft.2 p2 rfl).2.1 P' hp
        exact hcover P' s (List.mem_append_left _ (List.mem_append_right _ hs)) e
      · simp only at h1 h2
        subst h1; subst h2
        obtain ⟨s, hs, e⟩ := (hdiag.2.2 p1 p2 rfl rfl).2.1 P' hp
        exact hcover P' s (List.mem_append_right _ hs) e

/-! ## rows -/

theorem tail_getD (ups : List (List LState)) (m : ℕ) : ups.tail.getD m [] = ups.getD (m + 1) [] := by
  cases ups <;> simp

theorem headD_eq (ups : List (List LState)) : ups.headD [] = ups.getD 0 [] := by
  cases ups <;> simp

theorem rowCells_ok (a b : List ℕ) (i : ℕ) : ∀ (bl : List ℕ) (j : ℕ) (ups : List (List LState))
    (diag left : List LState), bl = b.drop j →
    (∀ m, m < bl.length → UpOk a b i (j + m) (ups.getD m [])) → DiagOk a b i j diag → LeftOk a b i j left →
    (rowCells i (a.getD i 0) bl j ups diag left).length = bl.length ∧
    ∀ m, m < bl.length → Cell a b i (j + m) ((rowCells i (a.getD i 0) bl j ups diag left).getD m []) := by
  intro bl
  induction bl with
  | nil => intro j ups diag left _ _ _ _; simp [rowCells]
  | cons y rest ih =>
    intro j ups diag left hbl hup hdiag hleft
    have hj : b.getD j 0 = y := by
      have : (b.drop j)[0]? = some y := by rw [← hbl]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at this
      simp [List.getD_eq_getElem?_getD, this]
    have hrest : rest = b.drop (j + 1) := by
      have h1 : (b.drop j).drop 1 = rest := by rw [← hbl]; rfl
      rw [List.drop_drop] at h1
      rw [← h1, Nat.add_comm]
    have hc : Cell a b i j (cellOf i j (a.getD i 0 + y) (ups.headD []) left diag) := by
      have := cell_step (a := a) (b := b) (i := i) (j := j) (up := ups.headD []) (left := left) (diag := diag)
        (by rw [headD_eq]; simpa using hup 0 (by simp)) hleft hdiag
      rwa [hj] at this
    have hrec := ih (j + 1) ups.tail (ups.headD []) (cellOf i j (a.getD i 0 + y) (ups.headD []) left diag) hrest
      (by
        intro m hm
        rw [tail_getD]
        have := hup (m + 1) (by simpa using hm)
        rwa [show j + (m + 1) = j + 1 + m by omega] at this)
      (by
        have h0 : UpOk a b i j (ups.getD 0 []) := by simpa using hup 0 (by simp)
        rw [headD_eq]
        refine ⟨by rintro ⟨_, h⟩; omega, fun h1 h2 => ?_, fun i' j' hi hj' => ?_⟩
        · rcases h1 with h1 | h1
          · exact h0.1 h1
          · omega
        · have := h0.2 i' hi
          have hjj : j = j' := by omega
          subst hjj; exact this)
      (by
        refine ⟨fun h => by omega, fun j' hj' => ?_⟩
        have : j' = j := by omega
        subst this; exact hc)
    simp only [rowCells]
    refine ⟨by rw [List.length_cons, List.length_cons, hrec.1], fun m hm => ?_⟩
    cases m with
    | zero => simpa using hc
    | succ m =>
      have := hrec.2 m (by simpa using hm)
      rw [show j + (m + 1) = j + 1 + m by omega]
      simpa using this

theorem latticeRows_ok (a b : List ℕ) : ∀ (al : List ℕ) (i : ℕ) (prev : List (List LState)),
    al = a.drop i → al ≠ [] → (∀ m, m < b.length → UpOk a b i m (prev.getD m [])) →
    (latticeRows b i al prev).length = b.length ∧
    ∀ m, m < b.length → Cell a b (a.length - 1) m ((latticeRows b i al prev).getD m []) := by
  intro al
  induction al with
  | nil => intro i prev _ h; exact absurd rfl h
  | cons x al' ih =>
    intro i prev hal _ hup
    have hi : i < a.length := by
      by_contra hcon
      rw [List.drop_of_length_le (by omega)] at hal
      exact absurd hal (by simp)
    have hx : a.getD i 0 = x := by
      have : (a.drop i)[0]? = some x := by rw [← hal]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at this
      simp [List.getD_eq_getElem?_getD, this]
    have hal' : al' = a.drop (i + 1) := by
      have h1 : (a.drop i).drop 1 = al' := by rw [← hal]; rfl
      rw [List.drop_drop] at h1
      rw [← h1, Nat.add_comm]
    have hrow := rowCells_ok a b i b 0 prev (if i = 0 then [([], [])] else []) [] (by simp)
      (by simpa using hup)
      ⟨fun h => by simp [h.1], fun h1 h2 => by
          rcases h1 with h1 | h1
          · exact absurd ⟨h1, rfl⟩ h2
          · have hne : i ≠ 0 := fun h => h2 ⟨h, rfl⟩
            simp [hne], fun i' j' _ h => by omega⟩
      ⟨fun _ => rfl, fun j' h => by omega⟩
    rw [hx] at hrow
    simp only [latticeRows]
    by_cases hnil : al' = []
    · subst hnil
      have : a.length = i + 1 := by
        have h1 : a.drop (i + 1) = [] := hal'.symm
        rw [List.drop_eq_nil_iff] at h1
        omega
      simp only [latticeRows]
      refine ⟨hrow.1, fun m hm => ?_⟩
      have e : a.length - 1 = i := by omega
      rw [e]
      simpa using hrow.2 m hm
    · exact ih (i + 1) _ hal' hnil (by
        intro m hm
        refine ⟨fun h => by omega, fun i' hi' => ?_⟩
        have : i' = i := by omega
        subst this
        simpa using hrow.2 m hm)

/-! ## the final cell -/

theorem latticeStates_cell {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ []) :
    Cell a b (a.length - 1) (b.length - 1) (latticeStates a b) := by
  obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha
  obtain ⟨y, b', rfl⟩ := List.exists_cons_of_ne_nil hb
  have hrows := latticeRows_ok (x :: a') (y :: b') (x :: a') 0 [] (by simp) (by simp)
    (by intro m hm; exact ⟨fun _ => by simp, fun i' h => by omega⟩)
  have : latticeStates (x :: a') (y :: b') =
      (latticeRows (y :: b') 0 (x :: a') []).getD ((y :: b').length - 1) [] := by
    show (latticeRows (y :: b') 0 (x :: a') []).getLast?.getD [] = _
    rw [List.getLast?_eq_getElem?, hrows.1, List.getD_eq_getElem?_getD]
  rw [this]
  exact hrows.2 _ (by simp)

@[simp] theorem latticeStates_nil_left (b : List ℕ) : latticeStates [] b = [] := by
  simp [latticeStates]

@[simp] theorem latticeStates_nil_right (a : List ℕ) : latticeStates a [] = [] := by
  cases a <;> simp [latticeStates]

/-- **NEW** soundness of `latticeStates`: every state is `τ` of the sums along its recorded path (reversed). -/
theorem latticeStates_sound {a b : List ℕ} {s : LState} (h : s ∈ latticeStates a b) :
    IsLatticePath a b s.2.reverse ∧ s.1 = typical (pathSum a b s.2.reverse) := by
  have ha : a ≠ [] := by rintro rfl; simp at h
  have hb : b ≠ [] := by rintro rfl; simp at h
  exact (latticeStates_cell ha hb).1 s h

/-- **NEW** completeness of `latticeStates`: the `τ` of the sums along every lattice path is a state. -/
theorem latticeStates_complete {a b : List ℕ} {P : List (ℕ × ℕ)} (hP : IsLatticePath a b P) (ha : a ≠ [])
    (hb : b ≠ []) : ∃ s ∈ latticeStates a b, s.1 = typical (pathSum a b P) :=
  (latticeStates_cell ha hb).2.1 P hP

/-! ## `findPath` -/

/-! ## lattice paths versus `pathSums` -/

theorem chain_le_last : ∀ (P : List (ℕ × ℕ)) (p : ℕ × ℕ), (p :: P).IsChain LStep →
    ∀ x ∈ (p :: P).getLast?, p.1 ≤ x.1 ∧ p.2 ≤ x.2 := by
  intro P
  induction P with
  | nil => intro p _ x hx; simp at hx; subst hx; exact ⟨le_rfl, le_rfl⟩
  | cons q P ih =>
    intro p hc x hx
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hx
    obtain ⟨h1, h2⟩ := ih q hc.2 x hx
    rcases hc.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega

theorem mem_pathSums_of_path (a b : List ℕ) : ∀ (P : List (ℕ × ℕ)) (i j : ℕ),
    P.head? = some (i, j) → P.getLast? = some (a.length - 1, b.length - 1) → P.IsChain LStep →
    i < a.length → j < b.length → pathSum a b P ∈ pathSums (a.drop i) (b.drop j) := by
  intro P
  induction P with
  | nil => intro i j h; simp at h
  | cons p P ih =>
    intro i j h1 h2 h3 hi hj
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hgx : a.getD i 0 = a[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hgy : b.getD j 0 = b[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have hgx' : a[i]?.getD 0 = a[i] := by simp [hi]
    have hgy' : b[j]?.getD 0 = b[j] := by simp [hj]
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, mem_pathSums_cons_cons]
    cases P with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at h2
      left
      refine ⟨List.drop_of_length_le (by omega), List.drop_of_length_le (by omega), ?_⟩
      simp [pathSum, hgx', hgy']
    | cons q P' =>
      rw [List.isChain_cons_cons] at h3
      rw [List.getLast?_cons_cons] at h2
      have hlast := chain_le_last P' q h3.2 _ (by rw [h2]; rfl)
      simp only at hlast
      have hq1 : q.1 < a.length := by omega
      have hq2 : q.2 < b.length := by omega
      have hIH := ih q.1 q.2 (by simp) h2 h3.2 hq1 hq2
      right
      have hps : pathSum a b ((i, j) :: q :: P') = (a[i] + b[j]) :: pathSum a b (q :: P') := by
        simp [pathSum, hgx', hgy']
      refine ⟨pathSum a b (q :: P'), ?_, hps⟩
      rcases h3.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · simp only at e1 e2
        rw [e1, e2] at hIH
        rw [List.drop_eq_getElem_cons hj] at hIH
        exact Or.inl hIH
      · simp only at e1 e2
        rw [e1, e2] at hIH
        rw [List.drop_eq_getElem_cons hi] at hIH
        exact Or.inr (Or.inl hIH)
      · simp only at e1 e2
        rw [e1, e2] at hIH
        exact Or.inr (Or.inr hIH)

theorem path_of_mem_pathSums (a b : List ℕ) : ∀ (n i j : ℕ) (c : List ℕ),
    (a.length - i) + (b.length - j) = n → i < a.length → j < b.length →
    c ∈ pathSums (a.drop i) (b.drop j) →
    ∃ P : List (ℕ × ℕ), P.head? = some (i, j) ∧ P.getLast? = some (a.length - 1, b.length - 1) ∧
      P.IsChain LStep ∧ c = pathSum a b P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j c hn hi hj hc
    have hgx : a.getD i 0 = a[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hgy : b.getD j 0 = b[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have hgx' : a[i]?.getD 0 = a[i] := by simp [hi]
    have hgy' : b[j]?.getD 0 = b[j] := by simp [hj]
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, mem_pathSums_cons_cons] at hc
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨p, hp, rfl⟩
    · have h1' := List.drop_eq_nil_iff.1 h1
      have h2' := List.drop_eq_nil_iff.1 h2
      refine ⟨[(i, j)], rfl, ?_, List.isChain_singleton _, ?_⟩
      · simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq]; omega
      · simp [pathSum, hgx', hgy']
    · have hnext : ∀ i' j', i < a.length → j < b.length → (i' = i + 1 ∨ i' = i) → (j' = j + 1 ∨ j' = j) →
          (i' ≠ i ∨ j' ≠ j) → p ∈ pathSums (a.drop i') (b.drop j') →
          ∃ P : List (ℕ × ℕ), P.head? = some (i, j) ∧ P.getLast? = some (a.length - 1, b.length - 1) ∧
            P.IsChain LStep ∧ (a[i] + b[j]) :: p = pathSum a b P := by
        intro i' j' _ _ hi' hj' hne hpm
        have hi2 : i' < a.length := by
          by_contra hcon
          rw [List.drop_of_length_le (l := a) (i := i') (by omega)] at hpm
          simp at hpm
        have hj2 : j' < b.length := by
          by_contra hcon
          rw [List.drop_of_length_le (l := b) (i := j') (by omega)] at hpm
          simp at hpm
        obtain ⟨P', hh, hl, hch, rfl⟩ := ih ((a.length - i') + (b.length - j')) (by omega) i' j' p rfl hi2 hj2 hpm
        cases P' with
        | nil => simp at hh
        | cons q Q =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          refine ⟨(i, j) :: (i', j') :: Q, rfl, ?_, ?_, ?_⟩
          · rw [List.getLast?_cons_cons]; exact hl
          · rw [List.isChain_cons_cons]
            refine ⟨?_, hch⟩
            unfold LStep
            simp only
            omega
          · simp [pathSum, hgx', hgy']
      rcases hp with hp | hp | hp
      · rw [← List.drop_eq_getElem_cons hj] at hp
        exact hnext (i + 1) j hi hj (Or.inl rfl) (Or.inr rfl) (Or.inl (by omega)) hp
      · rw [← List.drop_eq_getElem_cons hi] at hp
        exact hnext i (j + 1) hi hj (Or.inr rfl) (Or.inl rfl) (Or.inr (by omega)) hp
      · exact hnext (i + 1) (j + 1) hi hj (Or.inl rfl) (Or.inl rfl) (Or.inl (by omega)) hp

theorem mem_pathSums_iff {a b c : List ℕ} (ha : a ≠ []) (hb : b ≠ []) :
    c ∈ pathSums a b ↔ ∃ P, IsLatticePath a b P ∧ c = pathSum a b P := by
  have hi : 0 < a.length := List.length_pos_iff.2 ha
  have hj : 0 < b.length := List.length_pos_iff.2 hb
  constructor
  · intro h
    obtain ⟨P, h1, h2, h3, h4⟩ := path_of_mem_pathSums a b _ 0 0 c rfl hi hj (by simpa using h)
    exact ⟨P, ⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨P, ⟨h1, h2, h3⟩, rfl⟩
    simpa using mem_pathSums_of_path a b P 0 0 h1 h2 h3 hi hj

/-- (BP3 `mem_ringTypList`) the lattice DP computes `ringTyp`. -/
theorem mem_ringTypList {a b d : List ℕ} : d ∈ ringTypList a b ↔ d ∈ ringTyp a b := by
  by_cases ha : a = []
  · subst ha; simp [ringTypList, ringTyp]
  by_cases hb : b = []
  · subst hb; simp [ringTypList, ringTyp]
  unfold ringTypList ringTyp
  simp only [List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hpath, hty⟩ := latticeStates_sound hs
    exact ⟨pathSum a b s.2.reverse, (mem_pathSums_iff ha hb).2 ⟨_, hpath, rfl⟩, hty.symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨P, hP, rfl⟩ := (mem_pathSums_iff ha hb).1 hc
    obtain ⟨s, hs, e⟩ := latticeStates_complete hP ha hb
    exact ⟨s, hs, e⟩

end Lax689794Proofs.Chars

end SourceModule16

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
theorem domCB_iff_aux_rec : ∀ (a b : CT), domCB a b = true ↔ DomC a b
  | node S y ks, node S' y' ks' => by
    simp only [domCB, DomC, Bool.and_eq_true, decide_eq_true_eq, ← dom_iff_domB, and_assoc]
    rw [domCBL_iff_aux_rec ks ks']
theorem domCBL_iff_aux_rec : ∀ (a b : List CT), domCBL a b = true ↔ DomCL a b
  | [], [] => by simp [domCBL, DomCL]
  | [], _ :: _ => by simp [domCBL, DomCL]
  | _ :: _, [] => by simp [domCBL, DomCL]
  | k :: ks, k' :: ks' => by
    simp only [domCBL, DomCL, Bool.and_eq_true]
    rw [domCB_iff_aux_rec k k', domCBL_iff_aux_rec ks ks']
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

/-! ## the join of one analysis -/

theorem joinKids_charF (kmax : ℕ) (f1 f2 f3 : Finset ℕ → ℕ) : ∀ ks : List AR,
    (∀ k ∈ ks, ∃ c ∈ joinC kmax (AR.charF f1 k) (AR.charF f2 k), DomC c (AR.charF f3 k)) →
    ∃ kk ∈ joinKids kmax (ks.map (AR.charF f1)) (ks.map (AR.charF f2)), DomCL kk (ks.map (AR.charF f3)) := by
  intro ks
  induction ks with
  | nil => intro _; exact ⟨[], by simp [joinKids], trivial⟩
  | cons k ks ih =>
    intro h
    obtain ⟨c, hc, hdc⟩ := h k (by simp)
    obtain ⟨kk, hkk, hdk⟩ := ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    refine ⟨c :: kk, ?_, hdc, hdk⟩
    simp only [List.map_cons, joinKids, List.mem_flatMap, List.mem_map]
    exact ⟨c, hc, kk, hkk, rfl⟩

/-! ## `char_join_dom` -/

theorem NT.bag_subset_under : ∀ t : NT, t.bag ⊆ t.under := by
  intro t
  induction t with
  | leaf => simp [NT.bag, NT.under]
  | intro v c ih =>
    intro x hx
    simp only [NT.bag, Finset.mem_insert] at hx
    simp only [NT.under, Finset.mem_insert]
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (ih hx)
  | forget v c ih =>
    intro x hx
    exact ih (Finset.mem_of_mem_erase hx)
  | join a b iha ihb =>
    intro x hx
    simp only [NT.bag] at hx
    simp only [NT.under, Finset.mem_union]
    exact Or.inl (iha hx)

/-! ## `joinC_mono` -/

end Lax689794Proofs.Chars

end SourceModule21

-- Lax689794Proofs.Chars.CountRuns
section SourceModule23

/-!
# Counting characteristics (1): a well-formed characteristic has at most `(2b+2)²` runs

`CT.Wf.count_le : t.count ≤ runBound B.card` (`PLAN.md §d`).  The proof is by a potential argument on the run tree:

* `leaves t` is the number of leaf runs.  A non-root leaf run owns a vertex (`Good`: its label is not inside its
  parent's), the kids of a run own disjoint sets of vertices (`Conn`): `leaves t ≤ |verts t \ t.S|` for a
  non-leaf run `t` (`leaves_le_of_kids_ne_nil`);
* `φ t = |verts t| + |verts t \ t.S|` never increases when going to a kid, and **strictly decreases** when
  going to the only kid of a run (`Good`: its label differs; a vertex leaves, or a vertex enters), because
  `v ∈ S`, `v ∈ verts k` ⇒ `v ∈ k.S` (`Conn`);
* by induction, `count t + (p + 1) ≤ 2 · leaves t · (p + 1)` for all `p ≥ φ t` (`count_add_le`), i.e.
  `count t ≤ (2 L − 1)(φ + 1)`; with `L ≤ b`, `φ ≤ 2b` this is `count ≤ 2b (2b + 1) ≤ (2b + 2)²`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## an induction principle and the list views -/

/-- Structural induction over the nested inductive `CT`. -/
theorem ind {P : CT → Prop} (h : ∀ S y ks, (∀ k ∈ ks, P k) → P (.node S y ks)) (t : CT) : P t := by
  refine CT.rec (motive_1 := P) (motive_2 := fun ks => ∀ k ∈ ks, P k) ?_ ?_ ?_ t
  · intro S y ks ih
    exact h S y ks ih
  · intro k hk
    simp at hk
  · intro k ks ihk ihks x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ihk
    · exact ihks x hx

theorem mem_verts_node {S : Finset ℕ} {y : List ℕ} {ks : List CT} {v : ℕ} :
    v ∈ verts (.node S y ks) ↔ v ∈ S ∨ ∃ k ∈ ks, v ∈ verts k := by
  simp [verts, mem_vertsL]

theorem subset_verts (t : CT) : t.S ⊆ t.verts := by
  cases t with
  | node S y ks => intro v hv; exact mem_verts_node.2 (Or.inl hv)

theorem verts_subset_of_mem {S : Finset ℕ} {y : List ℕ} {ks : List CT} {k : CT} (hk : k ∈ ks) :
    k.verts ⊆ (CT.node S y ks).verts := by
  intro v hv
  exact mem_verts_node.2 (Or.inr ⟨k, hk, hv⟩)

theorem goodL_iff {B : Finset ℕ} {ks : List CT} : GoodL B ks ↔ ∀ k ∈ ks, Good B k := by
  induction ks with
  | nil => simp [GoodL]
  | cons k ks ih => simp [GoodL, ih]

theorem connL_iff {ks : List CT} : ConnL ks ↔ ∀ k ∈ ks, Conn k := by
  induction ks with
  | nil => simp [ConnL]
  | cons k ks ih => simp [ConnL, ih]

/-- The local facts of `Good` that the counting uses. -/
theorem Good.leaf_kids {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    ∀ k ∈ ks, k.kids = [] → ¬ k.S ⊆ S := by
  unfold Good at h; exact h.2.2.2.2.2.1

theorem Good.single_kid {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    ∀ k, ks = [k] → k.S ≠ S := by
  unfold Good at h; exact h.2.2.2.2.2.2.1

theorem Good.kids {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    ∀ k ∈ ks, Good B k := by
  unfold Good at h; exact goodL_iff.1 h.2.2.2.2.2.2.2.2

theorem Good.label_sub {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) : S ⊆ B := by
  unfold Good at h; exact h.1

theorem Conn.kids {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Conn (.node S y ks)) :
    ∀ k ∈ ks, Conn k := by
  unfold Conn at h; exact connL_iff.1 h.1

theorem Conn.down {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Conn (.node S y ks)) :
    ∀ k ∈ ks, ∀ v ∈ S, v ∈ verts k → v ∈ k.S := by
  unfold Conn at h; exact h.2.1

theorem Conn.disj {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Conn (.node S y ks)) :
    ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ S) := by
  unfold Conn at h; exact h.2.2

/-! ## leaves -/

mutual
/-- Number of leaf runs. -/
def leaves : CT → ℕ
  | node _ _ ks => if ks.isEmpty then 1 else leavesL ks
def leavesL : List CT → ℕ
  | [] => 0
  | k :: ks => leaves k + leavesL ks
end

theorem leaves_pos (t : CT) : 1 ≤ leaves t := by
  induction t using ind with
  | h S y ks ih =>
    unfold leaves
    cases ks with
    | nil => simp
    | cons k ks =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, leavesL]
      have := ih k (by simp)
      omega

theorem leaves_node_nil (S : Finset ℕ) (y : List ℕ) : leaves (.node S y []) = 1 := by
  simp [leaves]

theorem leaves_node_single (S : Finset ℕ) (y : List ℕ) (k : CT) : leaves (.node S y [k]) = leaves k := by
  simp [leaves, leavesL]

theorem leaves_node_ne_nil (S : Finset ℕ) (y : List ℕ) (ks : List CT) (h : ks ≠ []) :
    leaves (.node S y ks) = leavesL ks := by
  cases ks with
  | nil => exact absurd rfl h
  | cons k ks => simp [leaves]

/-! ### the number of leaves -/

theorem leavesL_le {S : Finset ℕ} : ∀ {ks : List CT},
    ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ S) →
    (∀ k ∈ ks, leaves k ≤ (k.verts \ S).card) → leavesL ks ≤ ((vertsL ks) \ S).card
  | [], _, _ => by simp [leavesL, vertsL]
  | k :: ks, hp, hl => by
    have hp' := List.pairwise_cons.1 hp
    have h1 := hl k (by simp)
    have h2 := leavesL_le hp'.2 (fun k' hk' => hl k' (by simp [hk']))
    have hdisj : Disjoint (k.verts \ S) ((vertsL ks) \ S) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_sdiff] at hv1 hv2
      obtain ⟨k', hk', hv'⟩ := mem_vertsL.1 hv2.1
      exact hv1.2 (hp'.1 k' hk' v hv1.1 hv')
    have hunion : (vertsL (k :: ks)) \ S = (k.verts \ S) ∪ ((vertsL ks) \ S) := by
      simp [vertsL, Finset.union_sdiff_distrib]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    simp only [leavesL]
    omega

/-- A kid of a run with label `S` has at most as many leaves as vertices it owns. -/
theorem leaves_le_owned {B S : Finset ℕ} {k : CT}
    (hg : Good B k) (hc : Conn k) (hleaf : k.kids = [] → ¬ k.S ⊆ S)
    (hdown : ∀ v ∈ S, v ∈ verts k → v ∈ k.S)
    (hrec : k.kids ≠ [] → leaves k ≤ (k.verts \ k.S).card) :
    leaves k ≤ (k.verts \ S).card := by
  by_cases hk : k.kids = []
  · have hn := hleaf hk
    rw [Finset.subset_iff] at hn
    push Not at hn
    obtain ⟨v, hv, hvS⟩ := hn
    have : 1 ≤ (k.verts \ S).card := by
      apply Finset.card_pos.2
      exact ⟨v, Finset.mem_sdiff.2 ⟨subset_verts k hv, hvS⟩⟩
    have hl : leaves k = 1 := by
      cases k with
      | node S' y ks => simp only [kids] at hk; subst hk; exact leaves_node_nil _ _
    omega
  · refine le_trans (hrec hk) (Finset.card_le_card ?_)
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    exact ⟨hv.1, fun hS => hv.2 (hdown v hS hv.1)⟩

/-- **Leaves are owned**: a non-leaf run has at most as many leaf runs as vertices outside its label. -/
theorem leaves_le_of_kids_ne_nil {B : Finset ℕ} (t : CT) :
    Good B t → Conn t → t.kids ≠ [] → leaves t ≤ (t.verts \ t.S).card := by
  induction t using ind with
  | h S y ks ih =>
    intro hg hc hne
    have hne' : ks ≠ [] := hne
    rw [leaves_node_ne_nil S y ks hne']
    have hkids := fun k hk => leaves_le_owned (S := S) (hg.kids k hk) (hc.kids k hk) (hg.leaf_kids k hk)
      (hc.down k hk) (fun hne2 => ih k hk (hg.kids k hk) (hc.kids k hk) hne2)
    refine le_trans (leavesL_le hc.disj hkids) ?_
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    refine ⟨?_, hv.2⟩
    obtain ⟨k, hk, hvk⟩ := mem_vertsL.1 hv.1
    exact verts_subset_of_mem hk hvk

/-! ## the potential -/

/-- `φ t = |verts t| + |verts t \ t.S|`. -/
def phi (t : CT) : ℕ := t.verts.card + (t.verts \ t.S).card

theorem phi_kid_le {S : Finset ℕ} {y : List ℕ} {ks : List CT} (hc : Conn (.node S y ks)) {k : CT} (hk : k ∈ ks) :
    phi k ≤ phi (.node S y ks) := by
  unfold phi
  have h1 : k.verts.card ≤ (CT.node S y ks).verts.card := Finset.card_le_card (verts_subset_of_mem hk)
  have h2 : (k.verts \ k.S).card ≤ ((CT.node S y ks).verts \ (CT.node S y ks).S).card := by
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    refine ⟨verts_subset_of_mem hk hv.1, fun hS => hv.2 (hc.down k hk v hS hv.1)⟩
  omega

theorem phi_single_lt {S : Finset ℕ} {y : List ℕ} {k : CT} (hc : Conn (.node S y [k])) (hne : k.S ≠ S) :
    phi k < phi (.node S y [k]) := by
  have hk : k ∈ [k] := by simp
  have hdown := hc.down k hk
  have hsub2 : k.verts \ k.S ⊆ (CT.node S y [k]).verts \ S := by
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    exact ⟨verts_subset_of_mem hk hv.1, fun hS => hv.2 (hdown v hS hv.1)⟩
  have h1 : k.verts.card ≤ (CT.node S y [k]).verts.card := Finset.card_le_card (verts_subset_of_mem hk)
  unfold phi
  show k.verts.card + (k.verts \ k.S).card <
    (CT.node S y [k]).verts.card + ((CT.node S y [k]).verts \ S).card
  by_cases hout : ∃ v ∈ S, v ∉ k.S
  · obtain ⟨v, hv, hvk⟩ := hout
    have hvt : v ∈ (CT.node S y [k]).verts := mem_verts_node.2 (Or.inl hv)
    have hnk : v ∉ k.verts := fun hvv => hvk (hdown v hv hvv)
    have : k.verts.card < (CT.node S y [k]).verts.card :=
      Finset.card_lt_card ⟨verts_subset_of_mem hk, fun hh => hnk (hh hvt)⟩
    have h2 := Finset.card_le_card hsub2
    omega
  · push Not at hout
    have : ∃ v ∈ k.S, v ∉ S := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.Subset.antisymm hcon hout)
    obtain ⟨v, hvk, hvS⟩ := this
    have hvt : v ∈ (CT.node S y [k]).verts \ S :=
      Finset.mem_sdiff.2 ⟨verts_subset_of_mem hk (subset_verts k hvk), hvS⟩
    have hnk : v ∉ k.verts \ k.S := fun hh => (Finset.mem_sdiff.1 hh).2 hvk
    have : (k.verts \ k.S).card < ((CT.node S y [k]).verts \ S).card :=
      Finset.card_lt_card ⟨hsub2, fun hh => hnk (hh hvt)⟩
    omega

/-! ## the count -/

theorem count_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) : count (.node S y ks) = 1 + countL ks := rfl

theorem countL_add_le {q : ℕ} : ∀ {ks : List CT}, (∀ k ∈ ks, count k + q ≤ 2 * leaves k * q) →
    countL ks + ks.length * q ≤ 2 * leavesL ks * q
  | [], _ => by simp [countL, leavesL]
  | k :: ks, h => by
    have h1 := h k (by simp)
    have h2 := countL_add_le (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    simp only [countL, leavesL, List.length_cons]
    nlinarith

theorem arith_single {c L p : ℕ} (hL : 1 ≤ L) (_hp : 1 ≤ p) (h : c + p ≤ 2 * L * p) :
    1 + c + (p + 1) ≤ 2 * L * (p + 1) := by
  nlinarith

theorem arith_branch {c L p r : ℕ} (hr : 2 ≤ r) (h : c + r * (p + 1) ≤ 2 * L * (p + 1)) :
    1 + c + (p + 1) ≤ 2 * L * (p + 1) := by
  nlinarith

theorem count_add_le {B : Finset ℕ} (t : CT) :
    Good B t → Conn t → ∀ p, phi t ≤ p → count t + (p + 1) ≤ 2 * leaves t * (p + 1) := by
  induction t using ind with
  | h S y ks ih =>
    intro hg hc p hp
    rw [count_node]
    match ks, ih, hg, hc, hp with
    | [], _, _, _, _ =>
      simp only [countL, leaves_node_nil]
      omega
    | [k], ih, hg, hc, hp =>
      have hne := hg.single_kid k rfl
      have hlt := phi_single_lt hc hne
      have hp1 : 1 ≤ p := by omega
      have := ih k (by simp) (hg.kids k (by simp)) (hc.kids k (by simp)) (p - 1) (by omega)
      have hp' : p - 1 + 1 = p := by omega
      rw [hp'] at this
      rw [leaves_node_single]
      simp only [countL]
      exact arith_single (leaves_pos k) hp1 (by omega)
    | k₁ :: k₂ :: ks, ih, hg, hc, hp =>
      have hall : ∀ k ∈ k₁ :: k₂ :: ks, count k + (p + 1) ≤ 2 * leaves k * (p + 1) := by
        intro k hk
        exact ih k hk (hg.kids k hk) (hc.kids k hk) p
          (le_trans (phi_kid_le hc hk) hp)
      have hsum := countL_add_le hall
      rw [leaves_node_ne_nil _ _ _ (by simp)]
      exact arith_branch (r := (k₁ :: k₂ :: ks).length) (by simp) hsum

theorem Wf.count_le_aux {B : Finset ℕ} {kmax : ℕ} {t : CT} (h : Wf B kmax t) :
    t.count + (t.phi + 1) ≤ 2 * leaves t * (t.phi + 1) :=
  count_add_le t h.good h.conn _ le_rfl

theorem arith_final {c L p b : ℕ} (hL : L ≤ b) (hp : p ≤ 2 * b) (h : c + (p + 1) ≤ 2 * L * (p + 1)) :
    c ≤ runBound b := by
  unfold runBound
  have h1 : 2 * L * (p + 1) ≤ 2 * b * (2 * b + 1) := by
    apply Nat.mul_le_mul
    · omega
    · omega
  nlinarith

/-- **Counting the runs.**  A well-formed characteristic over a boundary of `b` vertices has at most `(2b+2)²`
runs. -/
theorem Wf.count_le {B : Finset ℕ} {kmax : ℕ} {t : CT} (h : Wf B kmax t) : t.count ≤ runBound B.card := by
  by_cases hk : t.kids = []
  · have hc : t.count = 1 := by
      cases t with
      | node S y ks => simp only [kids] at hk; subst hk; simp [count, countL]
    rw [hc]
    unfold runBound
    nlinarith
  · have hL : leaves t ≤ B.card := by
      refine le_trans (leaves_le_of_kids_ne_nil (B := B) t h.good h.conn hk) ?_
      rw [← h.verts_eq]
      exact le_trans (Finset.card_le_card Finset.sdiff_subset) le_rfl
    have hp : t.phi ≤ 2 * B.card := by
      unfold phi
      have h1 : (t.verts \ t.S).card ≤ t.verts.card := Finset.card_le_card Finset.sdiff_subset
      rw [h.verts_eq] at h1 ⊢
      omega
    exact arith_final hL hp h.count_le_aux

end CT

end Lax689794Proofs.Chars

end SourceModule23

-- Lax689794Proofs.Chars.CountTables
section SourceModule24

/-! ### `Lax689794Proofs.Seq.Count` -/

/-!
# Lemma 3.5: the number of typical sequences (Bodlaender–Kloks)

`typicalSeqs L` is the finite set of non-empty typical sequences with entries in `{0, …, L}`
(the sequences `τ a` for non-empty `a` over `{0, …, L}`).  It is computable: all lists over
`{0, …, L}` of length `≤ 2 L + 1` are enumerated (this is complete by Lemma 3.3 (ii)) and
filtered by `typical l = l`.

`card_typicalSeqs_le : 3 * (typicalSeqs L).card ≤ 8 * 4 ^ L` (the paper: at most `8/3 · 2^{2L}`).
The proof follows the paper's idea: a non-empty normal form `n` contains its minimum `m` exactly
once, `n = P ++ m :: Q`, or its maximum exactly once; then `n` is determined by `m` together with
the *sets* of values of `P` and `Q` (uniqueness of spirals), which gives an injection into a set
of cardinality `Σ_m 4^{L-m}` (resp. `Σ_M 4^M`).
-/

/-! ### The enumeration -/

/-! ### The injection -/

/-! ### Remark 3.4: the bound of Lemma 3.3 (ii) is sharp

The sequence `… (L-2) 2 (L-1) 1 L 0 L 1 (L-1) 2 (L-2) …` is a normal form of length `2 L + 1`
with maximum `L`.  Position `i ≤ 2 L` has distance `d = |i - L|` from the centre and value
`d / 2` if `d` is even, `L - (d - 1) / 2` if `d` is odd. -/

/-! ### `Lax689794Proofs.Chars.CountCard` -/

section

/-!
# Counting characteristics (2): the number of well-formed characteristics

`wf_finite` and `card_wf_le : #{t | Wf B kmax t} ≤ charBound |B| kmax`.

A characteristic is written as a **bracket word** over the alphabet `Tok = Option (label × sequence)`:
`enc (node S y ks) = some (S, y) :: (enc ks ++ [none])`, i.e. a run opens with its data and closes with `none`.
This is a prefix code (`enc_prefix`), so `enc` is injective.  A well-formed characteristic has `≤ M = (2b+2)²` runs
(`Wf.count_le`), hence its word has length `≤ 2M`, over the alphabet `none`, or `some (S, y)` with `S ⊆ B` and `y` a
non-empty typical sequence with entries `≤ kmax`.  There are at most `(2^b · (8/3) 4^kmax + 2)^{2M}` such words, and
`2^b·(8/3)·4^kmax + 2 ≤ 2^{2b + 2kmax + 4}` gives `charBound` (with room to spare).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## lists of bounded length over a finite alphabet -/

/-! ## bracket words of characteristics -/

namespace CT

/-! ## the alphabet -/

theorem maxEntry_le_maxEntryL : ∀ {ks : List CT} {k : CT}, k ∈ ks → maxEntry k ≤ maxEntryL ks
  | [], k, h => by simp at h
  | k' :: ks, k, h => by
    simp only [maxEntryL]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (maxEntry_le_maxEntryL h) (le_max_right _ _)

theorem Good.typical_eq {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    typical y = y := by
  unfold Good at h; exact h.2.1

/-! ## the numeric bound -/

end CT

/-! ## the theorems -/

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.CountTables` -/

section

/-!
# Counting characteristics (3): table sizes and the closed form of `charBound`

* `charBound_le : charBound (l+1) (k+1) ≤ 2^(720 l³)` for `k < l`, `1 ≤ l` (the exponent is
  `16 (l+2)² (l+k+4) ≤ 16 · 9 l² · 5 l`);
* `tables_length_le`, `tables_length_le_of_width`: every table has at most `charBound (l+1) (k+1)` entries, because it is
  duplicate-free and consists of well-formed characteristics.  The latter fact (`tables_wf`, preservation of `CT.Wf` by
  `forgetC`/`joinC`/`introC`) is proved elsewhere; here it is the explicit hypothesis `TablesWf`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## `charBound` -/

/-! ## tables -/

theorem bag_card_le_of_width {nt : NT} {l : ℕ} (hw : nt.toRT.Width l) : nt.bag.card ≤ l + 1 :=
  hw nt.bag (by cases nt <;> simp [NT.toRT, RT.bags, NT.bag])

end Lax689794Proofs.Chars

end

end SourceModule24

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

theorem verts_relabel_erase (x : ℕ) (q : CT) :
    verts (relabel (fun S => S.erase x) q) = (verts q).erase x := by
  ext v; rw [mem_verts_relabel_erase, Finset.mem_erase]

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

theorem conn_relabel_erase_pair : (type_of% @conn_relabel_erase_rec) ∧ (type_of% @connL_relabelL_erase_rec) :=
  ⟨@conn_relabel_erase_rec, @connL_relabelL_erase_rec⟩

theorem conn_relabel_erase : type_of% @conn_relabel_erase_rec := conn_relabel_erase_pair.1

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

mutual
theorem loc_of_good_rec {B : Finset ℕ} : ∀ q : CT, Good B q → Loc B q
  | node S y ks, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, locL_of_goodL_rec ks h.2.2.2.2.2.2.2.2⟩
theorem locL_of_goodL_rec {B : Finset ℕ} : ∀ ks : List CT, GoodL B ks → LocL B ks
  | [], _ => trivial
  | k :: ks, h => ⟨loc_of_good_rec k h.1, locL_of_goodL_rec ks h.2⟩
end

theorem loc_of_good_pair : (type_of% @loc_of_good_rec) ∧ (type_of% @locL_of_goodL_rec) :=
  ⟨@loc_of_good_rec, @locL_of_goodL_rec⟩

theorem loc_of_good : type_of% @loc_of_good_rec := loc_of_good_pair.1

mutual
theorem loc_relabel_erase_rec {B : Finset ℕ} (x : ℕ) : ∀ q : CT, Loc B q → Loc (B.erase x) (relabel (fun S => S.erase x) q)
  | node S y ks, h => by
    refine ⟨Finset.erase_subset_erase x h.1, h.2.1, h.2.2.1, fun e he => ?_, ?_⟩
    · exact (Finset.card_erase_le).trans (h.2.2.2.1 e he)
    · exact locL_relabel_erase_rec x ks h.2.2.2.2
theorem locL_relabel_erase_rec {B : Finset ℕ} (x : ℕ) : ∀ ks : List CT, LocL B ks →
    LocL (B.erase x) (relabelL (fun S => S.erase x) ks)
  | [], _ => trivial
  | k :: ks, h => ⟨loc_relabel_erase_rec x k h.1, locL_relabel_erase_rec x ks h.2⟩
end

theorem loc_relabel_erase_pair : (type_of% @loc_relabel_erase_rec) ∧ (type_of% @locL_relabel_erase_rec) :=
  ⟨@loc_relabel_erase_rec, @locL_relabel_erase_rec⟩

theorem loc_relabel_erase : type_of% @loc_relabel_erase_rec := loc_relabel_erase_pair.1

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

mutual
theorem good_norm_rec {B : Finset ℕ} : ∀ q : CT, Loc B q → Conn q → Good B (norm q)
  | node S y ks, h, hc => by
    rw [norm_node']
    apply good_normF h.1 h.2.1 h.2.2.1 h.2.2.2.1
    · intro n hn
      obtain ⟨hn1, hn2⟩ := List.mem_filter.1 hn
      refine ⟨?_, keep_eq_true_iff.1 hn2⟩
      have := goodL_normL_rec ks h.2.2.2.2 hc.1
      rw [normL_eq_map, GoodL_iff] at this
      exact this n hn1
    · exact survivors_keys_distinct hc
theorem goodL_normL_rec {B : Finset ℕ} : ∀ ks : List CT, LocL B ks → ConnL ks → GoodL B (normL ks)
  | [], _, _ => trivial
  | k :: ks, h, hc => ⟨good_norm_rec k h.1 hc.1, goodL_normL_rec ks h.2 hc.2⟩
end

theorem good_norm_pair : (type_of% @good_norm_rec) ∧ (type_of% @goodL_normL_rec) :=
  ⟨@good_norm_rec, @goodL_normL_rec⟩

theorem good_norm : type_of% @good_norm_rec := good_norm_pair.1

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

theorem maxEntry_normF_le {S : Finset ℕ} {y : List ℕ} {K : List CT} {n : ℕ}
    (hy : ∀ e ∈ y, e ≤ n) (hK : ∀ k ∈ K, maxEntry k ≤ n) : maxEntry (normF S y (K.filter (keep S))) ≤ n := by
  have hF : ∀ k ∈ K.filter (keep S), maxEntry k ≤ n := fun k hk => hK k (List.mem_filter.1 hk).1
  generalize K.filter (keep S) = F at hF
  match F, hF with
  | [], _ =>
    rw [normF_nil, maxEntry_le_iff]
    exact ⟨fun e he => hy e (List.mem_of_mem_take he), by simp⟩
  | [k], hF =>
    rw [normF_single]
    split_ifs with hS
    · obtain ⟨Sk, yk, kk⟩ := k
      have hk := maxEntry_le_iff.1 (hF (node Sk yk kk) (by simp))
      rw [maxEntry_le_iff]
      refine ⟨fun e he => ?_, hk.2⟩
      rcases List.mem_append.1 (mem_of_mem_typical he) with h | h
      · exact hy e h
      · exact hk.1 e h
    · rw [maxEntry_le_iff]
      refine ⟨hy, fun j hj => ?_⟩
      simp at hj; subst hj; exact hF _ (by simp)
  | a :: b :: t, hF =>
    rw [normF_ge2, maxEntry_le_iff]
    exact ⟨hy, fun k hk => hF k (mem_sortKids.1 hk)⟩

mutual
theorem maxEntry_norm_le_rec : ∀ q : CT, maxEntry (norm q) ≤ maxEntry q
  | node S y ks => by
    have h := (maxEntry_le_iff (n := maxEntry (node S y ks))).1 le_rfl
    have hL := maxEntryL_norm_le_rec ks
    rw [norm_node']
    apply maxEntry_normF_le h.1
    intro k hk
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk
    exact (maxEntry_norm_le_mem_rec ks k0 hk0).trans (h.2 k0 hk0)
theorem maxEntryL_norm_le_rec : ∀ ks : List CT, maxEntryL (normL ks) ≤ maxEntryL ks
  | [] => le_rfl
  | k :: ks => by
    simp only [normL, maxEntryL]
    exact max_le_max (maxEntry_norm_le_rec k) (maxEntryL_norm_le_rec ks)
theorem maxEntry_norm_le_mem_rec : ∀ (ks : List CT), ∀ k ∈ ks, maxEntry (norm k) ≤ maxEntry k
  | [], k, hk => by simp at hk
  | k' :: ks, k, hk => by
    rcases List.mem_cons.1 hk with e | hk
    · rw [e]; exact maxEntry_norm_le_rec k'
    · exact maxEntry_norm_le_mem_rec ks k hk
end

theorem maxEntry_norm_le_triple : (type_of% @maxEntry_norm_le_rec) ∧ (type_of% @maxEntryL_norm_le_rec) ∧ (type_of% @maxEntry_norm_le_mem_rec) :=
  ⟨@maxEntry_norm_le_rec, @maxEntryL_norm_le_rec, @maxEntry_norm_le_mem_rec⟩

theorem maxEntry_norm_le : type_of% @maxEntry_norm_le_rec := maxEntry_norm_le_triple.1

mutual
theorem maxEntry_relabel_rec (f : Finset ℕ → Finset ℕ) : ∀ q : CT, maxEntry (relabel f q) = maxEntry q
  | node S y ks => by simp only [relabel, maxEntry, maxEntryL_relabelL_rec f ks]
theorem maxEntryL_relabelL_rec (f : Finset ℕ → Finset ℕ) : ∀ ks : List CT, maxEntryL (relabelL f ks) = maxEntryL ks
  | [] => rfl
  | k :: ks => by simp only [relabelL, maxEntryL, maxEntry_relabel_rec f k, maxEntryL_relabelL_rec f ks]
end

theorem maxEntry_relabel_pair : (type_of% @maxEntry_relabel_rec) ∧ (type_of% @maxEntryL_relabelL_rec) :=
  ⟨@maxEntry_relabel_rec, @maxEntryL_relabelL_rec⟩

theorem maxEntry_relabel : type_of% @maxEntry_relabel_rec := maxEntry_relabel_pair.1

end CT

end Lax689794Proofs.Chars

end SourceModule28

-- Lax689794Proofs.Chars.IntroPlansMem
section SourceModule31

/-!
# The options of `introPlans`, as inductively described result sets (work package C4, part 3)

`introPlans v N t` enumerates triples `(path, plan, result)`; only the *results* matter for the exact and typical
layers.  Here the set of results is described by recursive propositions in terms of `Seq.splits` (the enumeration by
`Cut`s and `List.range`s is turned into membership in `splits`):

* `WinR v t r c` — `(r, c)` is the replacement subtree and covered vertex set of a region `W` containing the first
  tree node of the run `t` (`winPlans v 0 t`);
* `KidR v ks kids c` — per kid: leave it, or continue into it;
* `WtopR v t r c` — `W` has its topmost node inside the run (`wtopPlans v t`);
* `AttR v N t r` — a new branch hangs at a node of the run (`attachPlans v N t`);
* `IR v N t r` — the results of `introPlans v N t` (inductive family: at the run, or inside a kid).

`mem_introPlans : (∃ path plan, (path, plan, r) ∈ introPlans v N t) ↔ IR v N t r`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## splits, with indices -/

theorem mem_splits_iff {y d1 d2 : List ℕ} : (d1, d2) ∈ splits y ↔
    (∃ f, f < y.length ∧ d1 = y.take (f + 1) ∧ d2 = y.drop f) ∨
    (∃ f, f + 1 < y.length ∧ d1 = y.take (f + 1) ∧ d2 = y.drop (f + 1)) := by
  rw [mem_splits]
  constructor
  · rintro (⟨f, h1, h2, rfl, rfl⟩ | ⟨f, h1, h2, rfl, rfl⟩)
    · left; exact ⟨f - 1, by omega, by congr 1; omega, by congr 1⟩
    · right; exact ⟨f - 1, by omega, by congr 1; omega, by congr 1; omega⟩
  · rintro (⟨f, h1, rfl, rfl⟩ | ⟨f, h1, rfl, rfl⟩)
    · left; exact ⟨f + 1, by omega, by omega, rfl, by congr 1⟩
    · right; exact ⟨f + 1, by omega, by omega, rfl, rfl⟩

/-- Splits of a dropped sequence, in terms of the indices of the whole sequence. -/
theorem mem_splits_drop {y d1 d2 : List ℕ} {lo : ℕ} : (d1, d2) ∈ splits (y.drop lo) ↔
    (∃ f, lo ≤ f ∧ f < y.length ∧ d1 = (y.take (f + 1)).drop lo ∧ d2 = y.drop f) ∨
    (∃ f, lo ≤ f ∧ f + 1 < y.length ∧ d1 = (y.take (f + 1)).drop lo ∧ d2 = y.drop (f + 1)) := by
  rw [mem_splits_iff]
  simp only [List.length_drop]
  constructor
  · rintro (⟨f, h1, rfl, rfl⟩ | ⟨f, h1, rfl, rfl⟩)
    · left
      have e : lo + f + 1 - lo = f + 1 := by omega
      refine ⟨lo + f, by omega, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]
    · right
      have e : lo + f + 1 + 1 - lo = f + 1 + 1 := by omega
      have e' : lo + f + 1 - lo = f + 1 := by omega
      refine ⟨lo + f, by omega, by omega, ?_, ?_⟩
      · rw [List.drop_take, e']
      · rw [List.drop_drop]; congr 1
  · rintro (⟨f, hlo, h1, rfl, rfl⟩ | ⟨f, hlo, h1, rfl, rfl⟩)
    · left
      have e : f + 1 - lo = f - lo + 1 := by omega
      refine ⟨f - lo, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]; congr 1; omega
    · right
      have e : f + 1 - lo = f - lo + 1 := by omega
      refine ⟨f - lo, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]; congr 1; omega

/-! ## the descriptions -/

/-! ## `winPlans` and `kidChoices` -/

theorem foldl_union_cov (S : Finset ℕ) (l : List (Option WPlan × CT × Finset ℕ)) :
    l.foldl (fun a c => a ∪ c.2.2) S = S ∪ l.foldl (fun a c => a ∪ c.2.2) ∅ := by
  induction l generalizing S with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons]
    rw [ih (S ∪ c.2.2), ih (∅ ∪ c.2.2)]
    simp [Finset.union_assoc]

mutual
theorem winPlans_mem_rec (v : ℕ) (lo : ℕ) : ∀ (t : CT) (r : CT) (c : Finset ℕ),
    (∃ w, (w, r, c) ∈ winPlans v lo t) ↔ WinR v (node t.S (t.y.drop lo) t.kids) r c
  | node S y ks, r, c => by
    simp only [CT.S, CT.y, CT.kids, winPlans, List.mem_append, List.mem_map, WinR]
    constructor
    · rintro ⟨w, ((⟨f, hf, h⟩ | ⟨f, hf, h⟩) | ⟨combo, hcombo, h⟩)⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        rw [List.mem_range'_1] at hf
        refine ⟨_, _, ?_, rfl, rfl⟩
        rw [mem_splits_drop]; left; exact ⟨f, hf.1, by omega, rfl, rfl⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        rw [List.mem_range'_1] at hf
        refine ⟨_, _, ?_, rfl, rfl⟩
        rw [mem_splits_drop]; right; exact ⟨f, hf.1, by omega, rfl, rfl⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact ⟨combo.map (·.2.1), combo.foldl (fun a c => a ∪ c.2.2) ∅,
          (kidChoices_mem_rec v ks _ _).1 ⟨combo, hcombo, rfl, rfl⟩, rfl, foldl_union_cov _ _⟩
    · rintro (⟨d1, d2, hd, rfl, rfl⟩ | ⟨kids, cv, hk, rfl, rfl⟩)
      · rw [mem_splits_drop] at hd
        rcases hd with ⟨f, hlo, hf, rfl, rfl⟩ | ⟨f, hlo, hf, rfl, rfl⟩
        · exact ⟨_, Or.inl (Or.inl ⟨f, List.mem_range'_1.2 ⟨hlo, by omega⟩, rfl⟩)⟩
        · exact ⟨_, Or.inl (Or.inr ⟨f, List.mem_range'_1.2 ⟨hlo, by omega⟩, rfl⟩)⟩
      · obtain ⟨combo, hcombo, rfl, rfl⟩ := (kidChoices_mem_rec v ks kids cv).2 hk
        exact ⟨_, Or.inr ⟨combo, hcombo, by rw [foldl_union_cov]⟩⟩
theorem kidChoices_mem_rec (v : ℕ) : ∀ (ks : List CT) (kids : List CT) (cv : Finset ℕ),
    (∃ combo ∈ kidChoices v ks, combo.map (·.2.1) = kids ∧ combo.foldl (fun a c => a ∪ c.2.2) ∅ = cv) ↔
      KidR v ks kids cv
  | [], kids, cv => by
    simp only [kidChoices, List.mem_singleton, KidR]
    constructor
    · rintro ⟨combo, rfl, rfl, rfl⟩; simp
    · rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, rfl, rfl⟩
  | k :: ks, kids, cv => by
    simp only [kidChoices, List.mem_flatMap, List.mem_map, KidR]
    constructor
    · rintro ⟨combo, ⟨o, ho, combo', hcombo', rfl⟩, rfl, rfl⟩
      have hrec := (kidChoices_mem_rec v ks (combo'.map (·.2.1)) (combo'.foldl (fun a c => a ∪ c.2.2) ∅)).1
        ⟨combo', hcombo', rfl, rfl⟩
      refine ⟨o.2.1, combo'.map (·.2.1), o.2.2, combo'.foldl (fun a c => a ∪ c.2.2) ∅, rfl, ?_, ?_, hrec⟩
      · simp only [List.foldl_cons]
        rw [foldl_union_cov]; simp
      · rcases List.mem_cons.1 ho with rfl | ho2
        · left; exact ⟨rfl, rfl⟩
        · right
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho2
          have := (winPlans_mem_rec v 0 k p.2.1 p.2.2).1 ⟨p.1, hp⟩
          cases k with
          | node Sk yk kk => exact this
    · rintro ⟨k', kids', c1, c2, rfl, rfl, hk, hrec⟩
      obtain ⟨combo', hcombo', rfl, rfl⟩ := (kidChoices_mem_rec v ks kids' c2).2 hrec
      rcases hk with ⟨hk1, rfl⟩ | hw
      · subst hk1
        refine ⟨(none, k', ∅) :: combo', ⟨(none, k', ∅), by simp, combo', hcombo', rfl⟩, rfl, ?_⟩
        simp only [List.foldl_cons]
        rw [foldl_union_cov]; simp
      · obtain ⟨w, hw'⟩ := (winPlans_mem_rec v 0 k k' c1).2 (by cases k with | node Sk yk kk => exact hw)
        refine ⟨(some w, k', c1) :: combo', ⟨(some w, k', c1), ?_, combo', hcombo', rfl⟩, rfl, ?_⟩
        · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨(w, k', c1), hw', rfl⟩)
        · simp only [List.foldl_cons]
          rw [foldl_union_cov]; simp
end

theorem winPlans_mem_pair : (type_of% @winPlans_mem_rec) ∧ (type_of% @kidChoices_mem_rec) :=
  ⟨@winPlans_mem_rec, @kidChoices_mem_rec⟩

theorem winPlans_mem : type_of% @winPlans_mem_rec := winPlans_mem_pair.1

/-! ## `wtopPlans` and `attachPlans` -/

theorem winPlans_mem0 (v : ℕ) (k : CT) (r : CT) (c : Finset ℕ) :
    (∃ w, (w, r, c) ∈ winPlans v 0 k) ↔ WinR v k r c := by
  rw [winPlans_mem]
  cases k with
  | node Sk yk kk => exact Iff.rfl

theorem wtopPlans_mem (v : ℕ) (t : CT) (r : CT) (c : Finset ℕ) :
    (∃ p, (p, r, c) ∈ wtopPlans v t) ↔ WtopR v t r c := by
  cases t with
  | node S y ks =>
    simp only [wtopPlans, WtopR, List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨pl, ((⟨⟨w, r0, c0⟩, hp, h⟩ | ⟨f, hf, ⟨w, r0, c0⟩, hp, h⟩) | ⟨f, hf, ⟨w, r0, c0⟩, hp, h⟩)⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact (winPlans_mem0 v (node S y ks) r0 c0).1 ⟨w, hp⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        refine ⟨_, _, r0, ?_, (winPlans_mem v f (node S y ks) r0 c0).1 ⟨w, hp⟩, rfl⟩
        rw [mem_splits_iff]; left; exact ⟨f, List.mem_range.1 hf, rfl, rfl⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        refine ⟨_, _, r0, ?_, (winPlans_mem v (f + 1) (node S y ks) r0 c0).1 ⟨w, hp⟩, rfl⟩
        have := List.mem_range.1 hf
        rw [mem_splits_iff]; right; exact ⟨f, by omega, rfl, rfl⟩
    · rintro (hw | ⟨d1, d2, X, hd, hw, rfl⟩)
      · obtain ⟨w, hp⟩ := (winPlans_mem0 v (node S y ks) r c).2 hw
        exact ⟨_, Or.inl (Or.inl ⟨(w, r, c), hp, rfl⟩)⟩
      · rw [mem_splits_iff] at hd
        rcases hd with ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
        · obtain ⟨w, hp⟩ := (winPlans_mem v f (node S y ks) X c).2 hw
          exact ⟨_, Or.inl (Or.inr ⟨f, List.mem_range.2 hf, (w, X, c), hp, rfl⟩)⟩
        · obtain ⟨w, hp⟩ := (winPlans_mem v (f + 1) (node S y ks) X c).2 hw
          exact ⟨_, Or.inr ⟨f, List.mem_range.2 (by omega), (w, X, c), hp, rfl⟩⟩

theorem attachPlans_mem (v : ℕ) (N : Finset ℕ) (t : CT) (r : CT) :
    (∃ p, (p, r) ∈ attachPlans v N t) ↔ AttR v N t r := by
  cases t with
  | node S y ks =>
    simp only [attachPlans, AttR, List.mem_flatMap, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨pl, ⟨chain, M⟩, hcm, ((h | ⟨f, hf, h⟩) | ⟨f, hf, h⟩)⟩
      · refine ⟨chain, M, hcm, Or.inl ?_⟩
        simp only [Prod.mk.injEq] at h
        exact h.2
      · refine ⟨chain, M, hcm, Or.inr ⟨y.take (f + 1), y.drop f, ?_, ?_⟩⟩
        · rw [mem_splits_iff]; left; exact ⟨f, List.mem_range.1 hf, rfl, rfl⟩
        · simp only [Prod.mk.injEq] at h
          exact h.2.symm
      · refine ⟨chain, M, hcm, Or.inr ⟨y.take (f + 1), y.drop (f + 1), ?_, ?_⟩⟩
        · have := List.mem_range.1 hf
          rw [mem_splits_iff]; right; exact ⟨f, by omega, rfl, rfl⟩
        · simp only [Prod.mk.injEq] at h
          exact h.2.symm
    · rintro ⟨chain, M, hcm, (rfl | ⟨d1, d2, hd, rfl⟩)⟩
      · exact ⟨_, (chain, M), hcm, Or.inl (Or.inl rfl)⟩
      · rw [mem_splits_iff] at hd
        rcases hd with ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
        · exact ⟨_, (chain, M), hcm, Or.inl (Or.inr ⟨f, List.mem_range.2 hf, rfl⟩)⟩
        · exact ⟨_, (chain, M), hcm, Or.inr ⟨f, List.mem_range.2 (by omega), rfl⟩⟩

/-! ## `introPlans` -/

theorem IR_to_introKids (v : ℕ) (N : Finset ℕ) (S : Finset ℕ) (y : List ℕ) (k : CT) (r' : CT)
    (hk : ∃ path plan, (path, plan, r') ∈ introPlans v N k) :
    ∀ (pre0 pre post : List CT),
      ∃ path plan, (path, plan, node S y (pre0 ++ pre ++ r' :: post)) ∈ introKids v N S y pre0 (pre ++ k :: post) := by
  intro pre0 pre
  induction pre generalizing pre0 with
  | nil =>
    intro post
    obtain ⟨path, plan, hp⟩ := hk
    refine ⟨pre0.length :: path, plan, ?_⟩
    simp only [introKids, List.mem_append, List.mem_map, List.nil_append, List.append_nil]
    left
    exact ⟨(path, plan, r'), hp, rfl⟩
  | cons k0 pre ih =>
    intro post
    obtain ⟨path, plan, hp⟩ := ih (pre0 ++ [k0]) post
    refine ⟨path, plan, ?_⟩
    simp only [introKids, List.cons_append, List.mem_append]
    right
    simpa [List.append_assoc] using hp

mutual
theorem introPlans_toIR_rec (v : ℕ) (N : Finset ℕ) : ∀ (t : CT) (r : CT),
    (∃ path plan, (path, plan, r) ∈ introPlans v N t) → IR v N t r
  | node S y ks, r, h => by
    obtain ⟨pa, pl, h⟩ := h
    simp only [introPlans, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
    rcases h with (⟨⟨p, r0, c0⟩, ⟨hp, hN⟩, h⟩ | h) | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact IR.top ((wtopPlans_mem v (node S y ks) r0 c0).1 ⟨p, hp⟩) hN
    · split_ifs at h with hNS
      · simp only [List.mem_map, Prod.mk.injEq] at h
        obtain ⟨⟨p, r0⟩, hp, -, -, rfl⟩ := h
        exact IR.att hNS ((attachPlans_mem v N (node S y ks) r0).1 ⟨p, hp⟩)
      · simp at h
    · obtain ⟨pre2, k, post, r', rfl, hk, rfl⟩ := introKids_toIR_rec v N S y ks [] r ⟨pa, pl, h⟩
      simpa using IR.kid (pre := pre2) (post := post) hk
theorem introKids_toIR_rec (v : ℕ) (N : Finset ℕ) (S : Finset ℕ) (y : List ℕ) :
    ∀ (ks pre : List CT) (r : CT), (∃ path plan, (path, plan, r) ∈ introKids v N S y pre ks) →
      ∃ pre2 k post r', ks = pre2 ++ k :: post ∧ IR v N k r' ∧ r = node S y (pre ++ pre2 ++ r' :: post)
  | [], pre, r, h => by obtain ⟨pa, pl, h⟩ := h; simp [introKids] at h
  | k :: post, pre, r, h => by
    obtain ⟨pa, pl, h⟩ := h
    simp only [introKids, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨path, plan, r'⟩, hp, h⟩ | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact ⟨[], k, post, r', rfl, introPlans_toIR_rec v N k r' ⟨path, plan, hp⟩, by simp⟩
    · obtain ⟨pre2, k2, post2, r2, rfl, hk, rfl⟩ := introKids_toIR_rec v N S y post (pre ++ [k]) r ⟨pa, pl, h⟩
      exact ⟨k :: pre2, k2, post2, r2, by simp, hk, by simp⟩
end

theorem introPlans_toIR_pair : (type_of% @introPlans_toIR_rec) ∧ (type_of% @introKids_toIR_rec) :=
  ⟨@introPlans_toIR_rec, @introKids_toIR_rec⟩

theorem introPlans_toIR : type_of% @introPlans_toIR_rec := introPlans_toIR_pair.1

theorem IR_toPlans (v : ℕ) (N : Finset ℕ) {t r : CT} (h : IR v N t r) :
    ∃ path plan, (path, plan, r) ∈ introPlans v N t := by
  induction h with
  | @top S y ks r c hw hN =>
    obtain ⟨p, hp⟩ := (wtopPlans_mem v (node S y ks) r c).2 hw
    refine ⟨[], p, ?_⟩
    simp only [introPlans, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact Or.inl (Or.inl ⟨(p, r, c), ⟨hp, hN⟩, rfl⟩)
  | @att S y ks r hNS ha =>
    obtain ⟨p, hp⟩ := (attachPlans_mem v N (node S y ks) r).2 ha
    refine ⟨[], p, ?_⟩
    simp only [introPlans, List.mem_append, if_pos hNS]
    exact Or.inl (Or.inr (List.mem_map.2 ⟨(p, r), hp, rfl⟩))
  | @kid S y pre k post r' hk ih =>
    obtain ⟨path, plan, hp⟩ := IR_to_introKids v N S y k r' ih [] pre post
    refine ⟨path, plan, ?_⟩
    simp only [introPlans, List.mem_append]
    right
    simpa using hp

end Lax689794Proofs.Chars

end SourceModule31

-- Lax689794Proofs.Chars.IntroMono
section SourceModule32

/-!
# `introC_mono` (work package C4, part 4)

The options of the introduction are monotone for `DomC`: `IR_mono` says that for `DomC t t'` every option `r'` of
`t'` is `DomC`-dominated by an option `r` of `t` (raw results, before `norm`); `introC_mono` follows by `norm_mono`.

The engine is the split transport of `Seq/Transport.lean`: a cut of the (longer, larger) sequence `y'` is an `IsSplit`
of it, `split_up_of_dom` produces a split of `y` whose parts dominate the two parts.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- Membership in `introC` in terms of the described results. -/
theorem mem_introC {kmax v : ℕ} {N : Finset ℕ} {t c : CT} :
    c ∈ introC kmax v N t ↔ ∃ r, IR v N t r ∧ norm r = c ∧ c.maxEntry ≤ kmax := by
  unfold introC
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨⟨path, plan, r⟩, hp, rfl⟩, hk⟩
    exact ⟨r, introPlans_toIR v N t r ⟨path, plan, hp⟩, rfl, by simpa using hk⟩
  · rintro ⟨r, hr, rfl, hk⟩
    obtain ⟨path, plan, hp⟩ := IR_toPlans v N hr
    exact ⟨⟨⟨path, plan, r⟩, hp, rfl⟩, by simpa using hk⟩

end Lax689794Proofs.Chars

end SourceModule32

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

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-- **`forgetC` preserves well-formedness.** -/
theorem forgetC_wf {B : Finset ℕ} {kmax : ℕ} {x : ℕ} {c : CT} (h : Wf B kmax c) :
    Wf (B.erase x) kmax (forgetC x c) := by
  have hc := conn_relabel_erase x c h.conn
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold forgetC; rw [verts_norm, verts_relabel_erase, h.verts_eq]
  · exact good_norm _ (loc_relabel_erase x c (loc_of_good c h.good)) hc
  · exact conn_norm _ hc
  · exact (maxEntry_norm_le _).trans (by rw [maxEntry_relabel]; exact h.bounded)

end CT

end Lax689794Proofs.Chars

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

-- Lax689794Proofs.Chars.TablesComplete
section SourceModule39

/-! ### `Lax689794Proofs.Chars.IntroMainR` -/

/-!
# The induction step at a flagged node (work package C4, part 10)

`step_R`: `P = node S e true ks` (its region `W` contains the root).  The plan is the *whole* plan: every kept kid is
left alone (unoccupied) or entered (flagged); in the *merge* shape of the source the region continues into, or ends
at, the merged run.
-/

/-! ### `Lax689794Proofs.Chars.IntroMainI` -/

/-!
# The induction step at an unflagged node (work package C4, part 11)

`step_I`: `P = node S e false (pre ++ K0 :: post)` with `K0` the unique occupied kid.  If `K0` is kept on the source side
the option is found inside `K0` (or, in the *merge* shape, inside the merged run); if `K0` is junk on the source side
the new branch is hung at the node (`att`; in the merge shape with the cut at the junction).
-/

/-! ### `Lax689794Proofs.Chars.IntroMain` -/

section

/-!
# `char_intro_dom` (work package C4, part 12)

`main_intro` — the FT-level statement (one induction on the flagged profile tree); `mkFT` — the flagged profile tree of
a real decomposition; `char_intro_dom` — the assembly.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## the flagged profile tree of a real decomposition -/

theorem maxEntry_prof_le (B : Finset ℕ) {k : ℕ} : ∀ t : RT, t.Width k → maxEntry (RT.prof B t) ≤ k + 1 := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro hw
    rw [RT.prof_node, maxEntry_le_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact hw X ((RT.bags_node X ks).2 (Or.inl rfl))
    · intro k' hk'
      obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk'
      exact ih k0 hk0 (fun Y hY => hw Y ((RT.bags_node X ks).2 (Or.inr ⟨k0, hk0, hY⟩)))

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.TablesComplete` -/

/-!
# `tables_complete` (work package C6a)

Every partial decomposition of a good nice tree is dominated (in the characteristic order) by an entry of `tables`.
Induction over the nice tree: leaf (`char_leaf`), forget (`char_forget`, `forgetC_mono`), join (`char_join_dom`,
`joinC_mono`, restriction), introduce (`char_intro_dom`, `introC_mono`, restriction).
-/

end SourceModule39

-- Lax689794Proofs.Chars.TablesJoin
section SourceModule43

/-!
# `joinC` preserves well-formedness (work package C6a, part 1)

`joinC_wf : Wf B kmax a → Wf B kmax b → c ∈ joinC kmax a b → Wf B kmax c`.

The shape of a join option is the shape of `a` (labels, vertex sets, leaf-ness are unchanged; only the run sequences
change), so `Good`/`Conn` transport along the relation `JR`; the run sequences are `τ` of ring sums minus `|S|`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## ring sums -/

theorem pathSums_prop : ∀ (n : ℕ) (a b c : List ℕ), a.length + b.length = n → c ∈ pathSums a b →
    c ≠ [] ∧ ∀ e ∈ c, ∃ x ∈ a, ∃ y ∈ b, e = x + y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn hc
    cases a with
    | nil => simp at hc
    | cons x a =>
      cases b with
      | nil => simp at hc
      | cons y b =>
        simp only [List.length_cons] at hn
        rcases mem_pathSums_cons_cons.mp hc with ⟨rfl, rfl, rfl⟩ | ⟨p, hp, rfl⟩
        · refine ⟨by simp, ?_⟩
          intro e he
          simp at he; subst he
          exact ⟨x, by simp, y, by simp, rfl⟩
        · refine ⟨by simp, ?_⟩
          intro e he
          rw [List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨x, by simp, y, by simp, rfl⟩
          · rcases hp with hp | hp | hp
            · obtain ⟨-, h⟩ := ih (a.length + (y :: b).length) (by simp only [List.length_cons]; omega) a (y :: b) p rfl hp
              obtain ⟨x', hx', y', hy', rfl⟩ := h e he
              exact ⟨x', by simp [hx'], y', hy', rfl⟩
            · obtain ⟨-, h⟩ := ih ((x :: a).length + b.length) (by simp only [List.length_cons]; omega) (x :: a) b p rfl hp
              obtain ⟨x', hx', y', hy', rfl⟩ := h e he
              exact ⟨x', hx', y', by simp [hy'], rfl⟩
            · obtain ⟨-, h⟩ := ih (a.length + b.length) (by omega) a b p rfl hp
              obtain ⟨x', hx', y', hy', rfl⟩ := h e he
              exact ⟨x', by simp [hx'], y', by simp [hy'], rfl⟩

theorem pathSums_single {x y : ℕ} {c : List ℕ} (h : c ∈ pathSums [x] [y]) : c = [x + y] := by
  rcases mem_pathSums_cons_cons.mp h with ⟨-, -, rfl⟩ | ⟨p, hp, rfl⟩
  · rfl
  · simp at hp

/-- The typical ring sums: non-empty, typical, entries are sums; singletons give a singleton. -/
theorem ringTyp_prop {a b d : List ℕ} (hd : d ∈ ringTyp a b) :
    d ≠ [] ∧ typical d = d ∧ (∀ e ∈ d, ∃ x ∈ a, ∃ y ∈ b, e = x + y) ∧
      (∀ x y, a = [x] → b = [y] → d = [x + y]) := by
  unfold ringTyp at hd
  rw [Finset.mem_image] at hd
  obtain ⟨p, hp, rfl⟩ := hd
  obtain ⟨hne, hsum⟩ := pathSums_prop _ a b p rfl hp
  refine ⟨typical_ne_nil hne, typical_typical p, ?_, ?_⟩
  · intro e he; exact hsum e (mem_of_mem_typical he)
  · rintro x y rfl rfl
    rw [pathSums_single hp, typical_singleton]

/-! ## the shape relation -/

/-- `c` has the shape of `k`: same label, same vertices, leaf iff leaf. -/
def JR (k c : CT) : Prop := c.S = k.S ∧ verts c = verts k ∧ (c.kids = [] ↔ k.kids = [])

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h t, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, h⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_right t b hb
      exact ⟨a, by simp [ha], hr⟩

theorem forall₂_pairwise {α β : Type} {R : α → β → Prop} {P : α → α → Prop} {P' : β → β → Prop}
    (hR : ∀ a b a' b', R a a' → R b b' → P a b → P' a' b') :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → l.Pairwise P → l'.Pairwise P'
  | _, _, .nil, _ => List.Pairwise.nil
  | _, _, .cons (a := a) (b := a') h t, hp => by
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun y' hy' => ?_, forall₂_pairwise hR t hp.2⟩
    obtain ⟨y, hy, hry⟩ := forall₂_mem_right t y' hy'
    exact hR _ _ _ _ h hry (hp.1 y hy)

theorem key_of_JR (S : Finset ℕ) {k c : CT} (h : JR k c) : key S c = key S k := by
  unfold key; rw [h.2.1]

theorem kidsConn_transport {S : Finset ℕ} {ks kk : List CT} (hF : List.Forall₂ JR ks kk) (hc : ConnL kk)
    (h : KidsConn S ks) : KidsConn S kk := by
  refine ⟨hc, ?_, ?_⟩
  · intro c hcm u hu huc
    obtain ⟨k, hk, hr⟩ := forall₂_mem_right hF c hcm
    rw [hr.2.1] at huc
    rw [hr.1]
    exact h.2.1 k hk u hu huc
  · refine forall₂_pairwise ?_ hF h.2.2
    intro a b a' b' ha hb hab u hu1 hu2
    rw [ha.2.1] at hu1; rw [hb.2.1] at hu2
    exact hab u hu1 hu2

theorem vertsL_of_forall₂ {ks kk : List CT} (hF : List.Forall₂ JR ks kk) : vertsL kk = vertsL ks := by
  induction hF with
  | nil => rfl
  | cons h _ ih => rw [vertsL, vertsL, h.2.1, ih]

/-! ## the main induction -/

mutual
theorem joinC_aux_rec (B : Finset ℕ) (kmax : ℕ) : ∀ (a b c : CT), Good B a → Good B b → c ∈ joinC kmax a b →
    Good B c ∧ JR a c ∧ maxEntry c ≤ kmax ∧ (Conn a → Conn c)
  | node S y ks, node S' y' ks', c, ha, hb, hc => by
    rw [joinC] at hc
    split_ifs at hc with hcond
    · obtain ⟨rfl, hlen⟩ := hcond
      rw [List.mem_flatMap] at hc
      obtain ⟨kk, hkk, hc⟩ := hc
      rw [List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      rw [List.mem_filter, List.mem_dedup, List.mem_map] at hd
      obtain ⟨⟨d0, hd0, rfl⟩, hdk⟩ := hd
      rw [mem_ringTypList] at hd0
      obtain ⟨hGa1, hGa2, hGa3, hGa4, hGa5, hGa6, hGa7, hGa8, hGa9⟩ := ha
      obtain ⟨hGb1, hGb2, hGb3, hGb4, hGb5, hGb6, hGb7, hGb8, hGb9⟩ := hb
      obtain ⟨hne0, hty0, hsum0, hsing⟩ := ringTyp_prop hd0
      obtain ⟨hGK, hF, hbK, hCK⟩ := joinKids_aux_rec B kmax ks ks' kk hGa9 hGb9 hkk
      have hge : ∀ e ∈ d0, 2 * S.card ≤ e := by
        intro e he
        obtain ⟨x, hx, z, hz, rfl⟩ := hsum0 e he
        have := hGa4 x hx; have := hGb4 z hz; omega
      have hlenkk : kk.length = ks.length := (hF.length_eq).symm
      refine ⟨⟨hGa1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hGK⟩, ⟨rfl, ?_, ?_⟩, ?_, ?_⟩
      · rw [typical_map_sub d0 S.card (fun e he => by have := hge e he; omega), hty0]
      · simpa using hne0
      · intro e he
        rw [List.mem_map] at he
        obtain ⟨z, hz, rfl⟩ := he
        have := hge z hz; omega
      · intro hkk0
        have hks0 : ks = [] := List.length_eq_zero_iff.1 (by rw [← hlenkk, hkk0]; rfl)
        have hks0' : ks' = [] := List.length_eq_zero_iff.1 (by rw [← hlen, hks0]; rfl)
        have h1 := hGa5 hks0
        have h2 := hGb5 hks0'
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h1
        obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 h2
        rw [hsing x z rfl rfl]
        simp
      · intro k hk hkl
        obtain ⟨k0, hk0, hr⟩ := forall₂_mem_right hF k hk
        rw [hr.1]
        exact hGa6 k0 hk0 (hr.2.2.1 hkl)
      · intro k hkk
        obtain ⟨k0, l, hr, hl, rfl⟩ := List.forall₂_cons_right_iff.1 (hkk ▸ hF)
        rw [hr.1]
        exact hGa7 k0 (by rw [List.forall₂_nil_right_iff.1 hl])
      · exact forall₂_pairwise (P := fun a b => key S a < key S b) (fun a b a' b' ha hb h => by
          rw [key_of_JR S ha, key_of_JR S hb]; exact h) hF hGa8
      · rw [verts, verts, vertsL_of_forall₂ hF]
      · show kk = [] ↔ ks = []
        rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hlenkk]
      · rw [maxEntry_le_iff]
        refine ⟨?_, hbK⟩
        intro e he
        rw [List.mem_map] at he
        obtain ⟨z, hz, rfl⟩ := he
        have := List.all_eq_true.1 hdk (z - S.card) (List.mem_map.2 ⟨z, hz, rfl⟩)
        simpa using this
      · intro hcn
        exact kidsConn_transport hF (hCK hcn.1) hcn
    · simp at hc
theorem joinKids_aux_rec (B : Finset ℕ) (kmax : ℕ) : ∀ (ks ks' kk : List CT), GoodL B ks → GoodL B ks' →
    kk ∈ joinKids kmax ks ks' →
    GoodL B kk ∧ List.Forall₂ JR ks kk ∧ (∀ k ∈ kk, maxEntry k ≤ kmax) ∧ (ConnL ks → ConnL kk)
  | [], [], kk, _, _, h => by
    simp only [joinKids, List.mem_singleton] at h
    subst h
    exact ⟨trivial, List.Forall₂.nil, by simp, fun _ => trivial⟩
  | [], _ :: _, kk, _, _, h => by simp [joinKids] at h
  | _ :: _, [], kk, _, _, h => by simp [joinKids] at h
  | k :: ks, k' :: ks', kk, ha, hb, h => by
    simp only [joinKids, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, l, hl, rfl⟩ := h
    obtain ⟨hg1, hj1, hm1, hcn1⟩ := joinC_aux_rec B kmax k k' c ha.1 hb.1 hc
    obtain ⟨hg2, hj2, hm2, hcn2⟩ := joinKids_aux_rec B kmax ks ks' l ha.2 hb.2 hl
    refine ⟨⟨hg1, hg2⟩, List.Forall₂.cons hj1 hj2, ?_, fun hcn => ⟨hcn1 hcn.1, hcn2 hcn.2⟩⟩
    intro k'' hk''
    rcases List.mem_cons.1 hk'' with rfl | hk''
    · exact hm1
    · exact hm2 _ hk''
end

theorem joinC_aux_pair : (type_of% @joinC_aux_rec) ∧ (type_of% @joinKids_aux_rec) :=
  ⟨@joinC_aux_rec, @joinKids_aux_rec⟩

theorem joinC_aux : type_of% @joinC_aux_rec := joinC_aux_pair.1

/-- **`joinC` preserves well-formedness.** -/
theorem joinC_wf {B : Finset ℕ} {kmax : ℕ} {a b c : CT} (ha : Wf B kmax a) (hb : Wf B kmax b)
    (hc : c ∈ joinC kmax a b) : Wf B kmax c := by
  obtain ⟨g, j, m, cn⟩ := joinC_aux B kmax a b c ha.good hb.good hc
  exact ⟨j.2.1.trans ha.verts_eq, g, cn ha.conn, m⟩

end CT

end Lax689794Proofs.Chars

end SourceModule43

-- Lax689794Proofs.Fun.ToVal
section SourceModule45

/-!
# typed views of values (`ToVal`), sizes `sz`, and maximal naturals `mx`

`toVal : α → Val` is injective.  Conventions: lists end in `nat 0`; `Bool` is `nat 0/1`; `Option`: `none = nat 0`,
`some a = cons (nat 1) (toVal a)`; products are `cons`; `Finset ℕ` is the strictly sorted list of its elements.
-/

namespace Lax689794Proofs.Fun

open ToVal

instance : ToVal Bool := ⟨fun b => .nat (if b then 1 else 0), by
  intro a b h
  cases a <;> cases b <;> simp_all⟩

/-! ### the `simp` set for `toVal` -/

section simps

variable {α β : Type} [ToVal α] [ToVal β]

@[simp] theorem toVal_bool (b : Bool) : toVal b = Val.nat (if b then 1 else 0) := by rfl

@[simp] theorem toVal_true : toVal true = Val.nat 1 := by rfl

@[simp] theorem toVal_false : toVal false = Val.nat 0 := by rfl

@[simp] theorem toVal_nil : toVal ([] : List α) = Val.nat 0 := by rfl

@[simp] theorem toVal_cons (a : α) (l : List α) : toVal (a :: l) = Val.cons (toVal a) (toVal l) := by rfl

@[simp] theorem toVal_pair (a : α) (b : β) : toVal (a, b) = Val.cons (toVal a) (toVal b) := by rfl

@[simp] theorem toVal_none : toVal (none : Option α) = Val.nat 0 := by rfl

@[simp] theorem toVal_some (a : α) : toVal (some a) = Val.cons (Val.nat 1) (toVal a) := by rfl

theorem toVal_finset (S : Finset ℕ) : toVal S = toVal (S.sort (· ≤ ·)) := rfl

@[simp] theorem toVal_empty_finset : toVal (∅ : Finset ℕ) = Val.nat 0 := by
  rw [toVal_finset]; simp

end simps

/-! ### sizes and maximal naturals -/

theorem Val.size_pos (v : Val) : 0 < v.size := by cases v <;> simp [Val.size]

section sizes

variable {α β : Type} [ToVal α] [ToVal β]

theorem sz_pos (a : α) : 0 < sz a := Val.size_pos _

@[simp] theorem sz_nat (n : ℕ) : sz n = 1 := by rfl

@[simp] theorem sz_nil : sz ([] : List α) = 1 := by rfl

theorem sz_cons (a : α) (l : List α) : sz (a :: l) = sz a + sz l + 1 := rfl

theorem sz_pair (a : α) (b : β) : sz (a, b) = sz a + sz b + 1 := by rfl

/-- size of a list: one terminal cell, plus one cons cell and the element size per element. -/
theorem sz_list (l : List α) : sz l = 1 + l.length + (l.map sz).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sz_cons, ih, List.length_cons, List.map_cons, List.sum_cons]; omega

theorem sz_list_nat (l : List ℕ) : sz l = 2 * l.length + 1 := by
  rw [sz_list]
  have : (l.map sz).sum = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  omega

theorem length_le_sz (l : List α) : l.length ≤ sz l := by rw [sz_list]; omega

theorem sz_le_of_mem {a : α} {l : List α} (h : a ∈ l) : sz a ≤ sz l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [sz_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem sz_tail_lt (a : α) (l : List α) : sz l < sz (a :: l) := by rw [sz_cons]; omega

theorem sz_head_lt (a : α) (l : List α) : sz a < sz (a :: l) := by rw [sz_cons]; have := sz_pos l; omega

theorem sz_append (l₁ l₂ : List α) : sz (l₁ ++ l₂) + 1 = sz l₁ + sz l₂ := by
  induction l₁ with
  | nil => simp; omega
  | cons a l ih => simp only [List.cons_append, sz_cons]; omega

theorem sz_finset (S : Finset ℕ) : sz S = 2 * S.card + 1 := by
  have : sz S = sz (S.sort (· ≤ ·)) := rfl
  rw [this, sz_list_nat, Finset.length_sort]

theorem sz_pair_le {a : α} {b : β} : sz a ≤ sz (a, b) ∧ sz b ≤ sz (a, b) := by
  simp only [sz_pair]; omega

end sizes

end Lax689794Proofs.Fun

end SourceModule45

-- Lax689794Proofs.Fun.Kit
section SourceModule46

/-! ### `Lax689794Proofs.Fun.Meta` -/

section

/-!
# meta-theory of `Ev` / `EvL` / `Runs`

* determinism (value and cost),
* weakening in the bound `B` and in the function table `Δ` (`Δ ⊑ Δ'`),
* environment extension,
* `EvLe` (evaluation within a cost *bound*) and its constructor lemmas — the working interface of `ev_step`,
* congruence of `Runs` (`Runs.mono`, `Runs.mono_B`, `Runs.bind`, …).
-/

namespace Lax689794Proofs.Fun



theorem Ext.trans {Δ₁ Δ₂ Δ₃ : ℕ → Option Tm} (h₁ : Δ₁ ⊑ Δ₂) (h₂ : Δ₂ ⊑ Δ₃) : Δ₁ ⊑ Δ₃ :=
  fun f b h => h₂ f b (h₁ f b h)

theorem Ext.layer {base : ℕ → Option Tm} {lo : ℕ} (tbl : ℕ → Option Tm) (h : ∀ f b, base f = some b → f < lo) :
    base ⊑ layerΔ base lo tbl := by
  intro f b hf
  have := h f b hf
  simp [layerΔ, Nat.not_le.mpr this, hf]

theorem layerΔ_ge {base : ℕ → Option Tm} {lo f : ℕ} (tbl : ℕ → Option Tm) (hf : lo ≤ f) :
    layerΔ base lo tbl f = tbl f := by simp [layerΔ, hf]

theorem lookupL_mem {es : List (ℕ × Tm)} {f : ℕ} {b : Tm} (h : lookupL es f = some b) : ∃ p ∈ es, p.1 = f := by
  induction es with
  | nil => simp [lookupL] at h
  | cons e es ih =>
    obtain ⟨i, t⟩ := e
    by_cases hi : i = f
    · exact ⟨(i, t), by simp, hi⟩
    · simp only [lookupL, hi, if_false] at h
      obtain ⟨p, hp, hpf⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, hpf⟩

theorem lookupL_lt {es : List (ℕ × Tm)} {size : ℕ} (hes : ∀ p ∈ es, p.1 < size) {f : ℕ} {b : Tm}
    (h : lookupL es f = some b) : f < size := by
  obtain ⟨p, hp, rfl⟩ := lookupL_mem h
  exact hes p hp

/-! ### weakening -/

/-! ### determinism -/

/-! ### environment extension -/

/-! ### evaluation within a cost bound -/

/-- `t` evaluates to `v` in at most `c` steps. -/
def EvLe (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (t : Tm) (v : Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, Ev Δ B ρ t v c'

/-- The argument list evaluates to `vs` in at most `c` steps. -/
def EvLL (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (ts : List Tm) (vs : List Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, EvL Δ B ρ ts vs c'

theorem Ev.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {t : Tm} {v : Val} {c : ℕ} (h : Ev Δ B ρ t v c) :
    EvLe Δ B ρ t v c := ⟨c, Nat.le_refl _, h⟩

theorem EvL.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {ts : List Tm} {vs : List Val} {c : ℕ}
    (h : EvL Δ B ρ ts vs c) : EvLL Δ B ρ ts vs c := ⟨c, Nat.le_refl _, h⟩

namespace EvLe

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem mono {t : Tm} {v : Val} {c c' : ℕ} (h : EvLe Δ B ρ t v c) (hc : c ≤ c') : EvLe Δ B ρ t v c' := by
  obtain ⟨d, hd, e⟩ := h; exact ⟨d, Nat.le_trans hd hc, e⟩

theorem lit {n : ℕ} {v : Val} (h : n < B) (hv : v = .nat n) : EvLe Δ B ρ (.lit n) v 1 := hv ▸ (Ev.lit h).le

theorem var {i : ℕ} {v : Val} (h : ρ[i]? = some v) : EvLe Δ B ρ (.var i) v 1 := (Ev.var h).le

theorem add {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m + n < B) (hv : v = .nat (m + n)) :
    EvLe Δ B ρ (.add a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .add e₁ e₂ hm⟩

theorem sub {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (m - n)) :
    EvLe Δ B ρ (.sub a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .sub e₁ e₂⟩

theorem mul {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m * n < B) (hv : v = .nat (m * n)) :
    EvLe Δ B ρ (.mul a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .mul e₁ e₂ hm⟩

theorem lt {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m < n then 1 else 0)) :
    EvLe Δ B ρ (.lt a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .lt e₁ e₂⟩

theorem eq {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m = n then 1 else 0)) :
    EvLe Δ B ρ (.eq a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .eq e₁ e₂⟩

theorem cons {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B ρ b v c₂) :
    EvLe Δ B ρ (.cons a b) (.cons u v) (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .cons e₁ e₂⟩

theorem fst {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.fst a) u (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .fst e⟩

theorem snd {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.snd a) v (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .snd e⟩

theorem isNatT {a : Tm} {n c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat n) c) (hv : v = .nat 1) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatT e⟩

theorem isNatF {a : Tm} {u w : Val} {c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.cons u w) c) (hv : v = .nat 0) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatF e⟩

theorem iteT {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n ≠ 0)
    (ht : EvLe Δ B ρ t v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := ht
  exact ⟨d₁ + d₂ + 1, by omega, .iteT e₁ hn e₂⟩

theorem iteF {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n = 0)
    (he : EvLe Δ B ρ e v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  subst hn
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := he
  exact ⟨d₁ + d₂ + 1, by omega, .iteF e₁ e₂⟩

theorem letE {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B (u :: ρ) b v c₂) :
    EvLe Δ B ρ (.letE a b) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .letE e₁ e₂⟩

theorem call {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₁ c₂ : ℕ}
    (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body) (hb : EvLe Δ B vs body v c₂) :
    EvLe Δ B ρ (.call f args) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .call e₁ hf e₂⟩

theorem callv {ft : Tm} {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₀ c₁ c₂ : ℕ}
    (hft : EvLe Δ B ρ ft (.nat f) c₀) (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body)
    (hb : EvLe Δ B vs body v c₂) : EvLe Δ B ρ (.callv ft args) v (c₀ + c₁ + c₂ + 1) := by
  obtain ⟨d₀, h₀, e₀⟩ := hft; obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₀ + d₁ + d₂ + 1, by omega, .callv e₀ e₁ hf e₂⟩

end EvLe

namespace EvLL

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem nil : EvLL Δ B ρ [] [] 0 := EvL.nil.le

theorem cons {t : Tm} {ts : List Tm} {v : Val} {vs : List Val} {c₁ c₂ : ℕ} (ht : EvLe Δ B ρ t v c₁)
    (hts : EvLL Δ B ρ ts vs c₂) : EvLL Δ B ρ (t :: ts) (v :: vs) (c₁ + c₂) := by
  obtain ⟨d₁, h₁, e₁⟩ := ht; obtain ⟨d₂, h₂, e₂⟩ := hts
  exact ⟨d₁ + d₂, by omega, .cons e₁ e₂⟩

end EvLL

/-! ### `Runs` -/

namespace Runs

variable {Δ : ℕ → Option Tm} {B f : ℕ} {xs : List Val} {y : Val} {c : ℕ}

theorem mk {body : Tm} (hf : Δ f = some body) (h : EvLe Δ B xs body y c) : Runs Δ B f xs y c :=
  ⟨body, hf, h⟩

theorem mono {c' : ℕ} (h : Runs Δ B f xs y c) (hc : c ≤ c') : Runs Δ B f xs y c' := by
  obtain ⟨b, hb, d, hd, e⟩ := h; exact ⟨b, hb, d, Nat.le_trans hd hc, e⟩

/-- the call of a function inside a term. -/
theorem evle {ρ : List Val} {args : List Tm} {c₁ : ℕ} (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.call f args) y (c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.call hargs hb h

theorem evle_v {ρ : List Val} {ft : Tm} {args : List Tm} {c₀ c₁ : ℕ} (hft : EvLe Δ B ρ ft (.nat f) c₀)
    (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.callv ft args) y (c₀ + c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.callv hft hargs hb h

end Runs

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Kit` -/

/-!
# The `ev_*` tactic kit

Goals of the form `EvLe Δ B ρ t v c` (term `t` evaluates to `v` within cost `c`) are discharged by

* `ev_start` : replaces the cost bound `c` by a metavariable (the exact cost, assembled bottom-up) and leaves
  the side goal `?c ≤ c` **last** (close it with `omega`/`nlinarith` after everything else);
* `ev_step`  : one construct — `lit var add sub mul lt eq cons fst snd isNat(T/F) ite(T/F) letE`, and argument lists;
* `ev_run`   : `repeat' ev_step`, leaving only side goals (`n < B`, `ρ[i]? = some v`, `n ≠ 0`, …);
* `ev_side`  : closes the standard side goals (`rfl`, `simp`, `omega`, `decide`);
* `ev_call h`, `ev_callv h` : a call of a function whose behaviour is a `Runs` fact `h`.

`ite` needs the branch: `ev_iteT` / `ev_iteF`.
-/

end SourceModule46

-- Lax689794Proofs.Fun.Lib1
section SourceModule47

/-!
# F1, layer 1: first-order list combinators as F-functions

Function ids `0 … 63` are reserved for the library (layer 1: `0 … 31`).  Every function is a `Tm` body over the
argument list (de Bruijn: `var 0` is the first argument).  Lemmas are stated for every table `Δ` extending
`Lib1.Δ` (`Lib1.Δ ⊑ Δ`).  Costs are upper bounds on the number of constructs evaluated by the *body*
(the `Runs` convention).  Naturals produced must be `< B`; the hypotheses say how large `B` must be.
-/

namespace Lax689794Proofs.Fun

namespace Lib1

open ToVal

/-- The layer-1 function table. -/
def Δ : ℕ → Option Tm := fun f =>
  match f with
  | 0 => some appendTm | 1 => some lengthTm | 2 => some nthTm | 3 => some takeTm | 4 => some dropTm
  | 5 => some mapTm | 6 => some filterTm | 7 => some foldlTm | 8 => some flatMapTm | 9 => some anyTm
  | 10 => some allTm | 11 => some rangeAuxTm | 12 => some rangeTm | 13 => some zipTm | 14 => some eqVTm
  | 15 => some memTm | 16 => some minTm | 17 => some maxTm
  | _ => none

/-- the layer occupies exactly the ids below `size`. -/
abbrev size : ℕ := 18

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 18 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ; split <;> first | rfl | omega
  rw [this] at h; cases h

variable {Δ' : ℕ → Option Tm}

theorem Δ_append : Δ fAppend = some appendTm := rfl

theorem Δ_length : Δ fLength = some lengthTm := rfl

theorem Δ_map : Δ fMap = some mapTm := rfl

theorem Δ_filter : Δ fFilter = some filterTm := rfl

theorem Δ_eqV : Δ fEqV = some eqVTm := rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem append_runs (xs ys : List α) :
    Runs Δ' B fAppend [toVal xs, toVal ys] (toVal (xs ++ ys)) (10 * xs.length + 4) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs6167_9 ?hrun6167_9);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp; omega

theorem length_runs (xs : List α) (hB : 8 * xs.length + 8 < B) :
    Runs Δ' B fLength [toVal xs] (toVal xs.length) (8 * xs.length + 5) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a xs ih =>
    simp only [List.length_cons] at hB
    have ih := ih (by omega)
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.add;
       apply Runs.evle ?hargs6600_7 ?hrun6600_7; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.lit; omega; rfl; omega; rfl)
    · simp; omega

theorem map_runs (fid : ℕ) (ctx : Val) (g : α → β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fMap [.nat fid, ctx, toVal l] (toVal (l.map g)) (20 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle_v ?hft8204_7 ?hargs8204_7 ?hrun8204_7; (on_goal 6 => apply EvLe.var);
       (on_goal 5 => rfl); (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption);
       apply Runs.evle ?hargs8204_19 ?hrun8204_19; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp; omega

theorem filter_runs (fid : ℕ) (ctx : Val) (p : α → Bool) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (p a)) (cf a)) :
    Runs Δ' B fFilter [.nat fid, ctx, toVal l] (toVal (l.filter p)) (24 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_filter) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_filter) ?_
    rcases Bool.eq_false_or_eq_true (p a) with hp | hp
    · simp only [hp] at h1
      simp only [List.filter_cons, hp, if_true]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle_v ?hft8950_7 ?hargs8950_7 ?hrun8950_7; (on_goal 7 => apply EvLe.var);
         (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.cons; apply EvLe.fst;
         apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs8950_23 ?hrun8950_23);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
         (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
      · simp; omega
    · simp only [hp] at h1
      simp only [List.filter_cons, hp]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle_v ?hft9069_7 ?hargs9069_7 ?hrun9069_7; (on_goal 7 => apply EvLe.var);
         (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl;
         apply Runs.evle ?hargs9069_20 ?hrun9069_20; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp; omega

/-- structural equality of values, for any Boolean `b` recording the answer. -/
theorem eqV_runs (hB : 1 < B) (u : Val) : ∀ (v : Val) (b : Bool), (b = true ↔ u = v) →
    Runs Δ' B fEqV [u, v] (toVal b) (30 * min u.size v.size) := by
  induction u with
  | nat m =>
    intro v b hb
    refine Runs.mk (hΔ _ _ Δ_eqV) ?_
    cases v with
    | nat n =>
      cases b with
      | true =>
        have : m = n := by simpa using hb.1 rfl
        subst this
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.eq; apply EvLe.var;
           (on_goal 2 => apply EvLe.var); rfl; rfl; simp)
        · simp [Val.size]
      | false =>
        have : m ≠ n := fun h => by simpa using hb.2 (by rw [h])
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.eq; apply EvLe.var;
           (on_goal 2 => apply EvLe.var); rfl; rfl; simp [ * ])
        · simp [Val.size]
    | cons c d =>
      cases b with
      | true => exact absurd (hb.1 rfl) (by simp)
      | false =>
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.lit; omega; rfl)
        · simp [Val.size]
  | cons a b iha ihb =>
    intro v bb hb
    refine Runs.mk (hΔ _ _ Δ_eqV) ?_
    cases v with
    | nat n =>
      cases bb with
      | true => exact absurd (hb.1 rfl) (by simp)
      | false =>
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
        · simp [Val.size]
    | cons c d =>
      classical
      by_cases hac : a = c
      · subst hac
        have h1 := iha a true (by simp)
        have h2 := ihb d bb (by simpa using hb)
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
           apply Runs.evle ?hargs14102_13 ?hrun14102_13; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
           apply Runs.evle ?hargs14102_25 ?hrun14102_25; (on_goal 4 => apply EvLL.cons);
           (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
           (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
           (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
           (on_goal 2 => rfl); (on_goal 2 => assumption))
        · simp [Val.size]; omega
      · have hbb : bb = false := by
          cases bb
          · rfl
          · exact absurd (Val.cons.inj (hb.1 rfl)).1 hac
        subst hbb
        have h1 := iha c false (by simpa using hac)
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply Runs.evle ?hargs14372_13 ?hrun14372_13; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
        · simp [Val.size]; omega

theorem eqV_runs_typed (hB : 1 < B) (a b : α) (bb : Bool) (hb : bb = true ↔ a = b) :
    Runs Δ' B fEqV [toVal a, toVal b] (toVal bb) (30 * min (sz a) (sz b)) :=
  eqV_runs hΔ B hB (toVal a) (toVal b) bb (by rw [hb]; exact ⟨fun h => h ▸ rfl, fun h => ToVal.inj h⟩)

end proofs

end Lib1

end Lax689794Proofs.Fun

end SourceModule47

-- Lax689794Proofs.Fun.Lib2
section SourceModule48

/-!
# F1, layer 2: `foldr`, `reverse`, `dedup`, insertion sort (= `List.mergeSort` on total preorders)

Ids `32 …`.  Extends `Lib1.Δ` through `layerΔ`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib2

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 32 => some foldrTm | 33 => some revAuxTm | 34 => some reverseTm | 35 => some dedupTm
  | 36 => some insTm | 37 => some isortTm | _ => none

/-- The layer-2 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib1.Δ 32 tbl

abbrev size : ℕ := 38

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 38 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have : ¬ 32 ≤ f → Lib1.Δ f = none := fun h32 => by omega
    by_cases h32 : 32 ≤ f
    · simp only [h32, if_true]; unfold tbl; split <;> first | rfl | omega
    · omega
  rw [this] at h; cases h

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib1.Δ_lt h; simp [Lib1.size] at this; omega)

theorem Δ_ins : Δ fIns = some insTm := by simp [Δ, layerΔ_ge tbl (show 32 ≤ fIns by decide)]; rfl

theorem Δ_isort : Δ fISort = some isortTm := by simp [Δ, layerΔ_ge tbl (show 32 ≤ fISort by decide)]; rfl

/-- the relation of a Boolean comparator -/
abbrev rOf {α : Type} (le : α → α → Bool) : α → α → Prop := fun a b => le a b = true

/-- `List.mergeSort` on a total preorder is the insertion sort. -/
theorem mergeSort_eq_insertionSort {α : Type} (le : α → α → Bool)
    (trans : ∀ (a b c : α), le a b → le b c → le a c) (total : ∀ (a b : α), le a b || le b a) :
    ∀ l : List α, l.mergeSort le = l.insertionSort (rOf le)
  | [] => by simp
  | a :: l => by
    obtain ⟨l₁, l₂, h1, h2, h3⟩ := List.mergeSort_cons trans total a l
    have ih := mergeSort_eq_insertionSort le trans total l
    have hs := List.pairwise_mergeSort trans total (a :: l)
    rw [h1] at hs
    rw [List.insertionSort_cons, ← ih, h2, h1]
    clear h1 h2 ih
    have key : ∀ l₁ : List α, List.Pairwise (fun a b => le a b = true) (l₁ ++ a :: l₂) →
        (∀ b ∈ l₁, (!le a b) = true) → (l₁ ++ l₂).orderedInsert (rOf le) a = l₁ ++ a :: l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro hs _
        cases l₂ with
        | nil => simp
        | cons c l₂ =>
          have : le a c = true := (List.pairwise_cons.mp hs).1 c (by simp)
          simp [List.orderedInsert_cons, rOf, this]
      | cons b l₁ ih =>
        intro hs h3
        have hb : ¬ rOf le a b := by simpa [rOf] using h3 b (by simp)
        have := ih (List.pairwise_cons.mp hs).2 (fun x hx => h3 x (List.mem_cons_of_mem _ hx))
        simp only [List.cons_append, List.orderedInsert_cons, hb, if_false, this]
    exact (key l₁ hs h3).symm

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem ins_runs (fid : ℕ) (ctx : Val) (le : α → α → Bool) (cf : ℕ) (a : α) (l : List α)
    (hf : ∀ x ∈ l, Runs Δ' B fid [ctx, toVal a, toVal x] (toVal (le a x)) cf) :
    Runs Δ' B fIns [.nat fid, ctx, toVal a, toVal l] (toVal (l.orderedInsert (rOf le) a))
      ((cf + 20) * (l.length + 1) + 8) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_ins) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · simp
  | cons x l ih =>
    have ih := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    have h1 := hf x (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_ins) ?_
    rcases Bool.eq_false_or_eq_true (le a x) with hp | hp
    · simp only [hp] at h1
      simp only [List.orderedInsert_cons, rOf, hp, if_true]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle_v ?hft9218_7 ?hargs9218_7 ?hrun9218_7; (on_goal 7 => apply EvLe.var);
         (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
         apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
      · simp only [List.length_cons]; nlinarith [Nat.zero_le cf, Nat.zero_le l.length]
    · simp only [hp] at h1
      simp only [List.orderedInsert_cons, rOf, hp, if_false, Bool.false_eq_true]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle_v ?hft9446_7 ?hargs9446_7 ?hrun9446_7; (on_goal 7 => apply EvLe.var);
         (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); rfl;
         apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply Runs.evle ?hargs9446_26 ?hrun9446_26);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
         (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl);
         (on_goal 4 => assumption); rfl)
      · simp only [List.length_cons]; nlinarith [Nat.zero_le cf, Nat.zero_le l.length]

theorem isort_runs (fid : ℕ) (ctx : Val) (le : α → α → Bool) (cf : ℕ) (l : List α)
    (hf : ∀ x ∈ l, ∀ y ∈ l, Runs Δ' B fid [ctx, toVal x, toVal y] (toVal (le x y)) cf) :
    Runs Δ' B fISort [.nat fid, ctx, toVal l] (toVal (l.insertionSort (rOf le)))
      ((cf + 60) * (l.length + 1) ^ 2 + 8) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_isort) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have h2 := ins_runs hΔ B fid ctx le cf a (l.insertionSort (rOf le)) (fun x hx =>
      hf a (List.mem_cons_self ..) x (List.mem_cons_of_mem _ ((List.mem_insertionSort _).mp hx)))
    rw [List.length_insertionSort] at h2
    refine Runs.mk (hΔ _ _ Δ_isort) ?_
    rw [List.insertionSort_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs10413_6 ?hrun10413_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply Runs.evle ?hargs10413_15 ?hrun10413_15);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.var);
       (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
       (on_goal 10 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 8 => rfl);
       (on_goal 8 => rfl); (on_goal 8 => rfl); (on_goal 8 => assumption);
       (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [List.length_cons]
      nlinarith [Nat.zero_le cf, Nat.zero_le l.length, Nat.zero_le (cf * l.length)]

/-- Lean's `List.mergeSort` (a stable merge sort) on a total preorder, computed by insertion sort. -/
theorem mergeSort_runs (fid : ℕ) (ctx : Val) (le : α → α → Bool) (cf : ℕ)
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a) (l : List α)
    (hf : ∀ x ∈ l, ∀ y ∈ l, Runs Δ' B fid [ctx, toVal x, toVal y] (toVal (le x y)) cf) :
    Runs Δ' B fISort [.nat fid, ctx, toVal l] (toVal (l.mergeSort le))
      ((cf + 60) * (l.length + 1) ^ 2 + 8) := by
  rw [mergeSort_eq_insertionSort le trans total]
  exact isort_runs hΔ B fid ctx le cf l hf

end proofs

end Lib2

end Lax689794Proofs.Fun

end SourceModule48

-- Lax689794Proofs.Fun.Lib4
section SourceModule49

/-! ### `Lax689794Proofs.Fun.Lib3` -/

section

/-!
# F1, layer 3: `Finset ℕ` as strictly sorted lists — membership, insert, erase, union, inter, diff, subset

Ids `48 …`.  The functions run on raw lists (`unionL`, …, no sortedness needed for the *cost*); on strictly sorted lists
they implement the `Finset` operations (`toVal (S ∪ T)` etc.).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib3

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 48 => some memSTm | 49 => some insertSTm | 50 => some eraseSTm | 51 => some unionSTm
  | 52 => some interSTm | 53 => some diffSTm | 54 => some subsetSTm | _ => none

/-- The layer-3 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib2.Δ 48 tbl

abbrev size : ℕ := 55

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 55 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h48 : 48 ≤ f := by omega
    simp only [h48, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib2.Δ_lt h; simp [Lib2.size] at this; omega)

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib2.ext1 ext2

theorem Δ_unionS : Δ fUnionS = some unionSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fUnionS by decide)]; rfl

theorem Δ_interS : Δ fInterS = some interSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fInterS by decide)]; rfl

theorem Δ_diffS : Δ fDiffS = some diffSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fDiffS by decide)]; rfl

theorem Δ_subsetS : Δ fSubsetS = some subsetSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fSubsetS by decide)]; rfl

/-! ### the list-level functions (same recursion as the F bodies) -/

def unionL : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if x < y then x :: unionL xs (y :: ys) else if y < x then y :: unionL (x :: xs) ys else x :: unionL xs ys
termination_by xs ys => xs.length + ys.length

def interL : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, y :: ys =>
    if x < y then interL xs (y :: ys) else if y < x then interL (x :: xs) ys else x :: interL xs ys
termination_by xs ys => xs.length + ys.length

def diffL : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if x < y then x :: diffL xs (y :: ys) else if y < x then diffL (x :: xs) ys else diffL xs ys
termination_by xs ys => xs.length + ys.length

def subsetL : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then false else if y < x then subsetL (x :: xs) ys else subsetL xs ys
termination_by xs ys => xs.length + ys.length

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem unionL_runs (xs ys : List ℕ) :
    Runs Δ' B fUnionS [toVal xs, toVal ys] (toVal (unionL xs ys)) (60 * (xs.length + ys.length) + 20) := by
  fun_induction unionL xs ys with
  | case1 ys =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case2 x xs =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case3 x xs y ys hxy ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6448_25 ?hrun6448_25);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega
  | case4 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6594_35 ?hrun6594_35);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega
  | case5 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_unionS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs6740_35 ?hrun6740_35);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

theorem interL_runs (xs ys : List ℕ) :
    Runs Δ' B fInterS [toVal xs, toVal ys] (toVal (interL xs ys)) (60 * (xs.length + ys.length) + 20) := by
  fun_induction interL xs ys with
  | case1 ys =>
    refine Runs.mk (hΔ _ _ Δ_interS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case2 x xs =>
    refine Runs.mk (hΔ _ _ Δ_interS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case3 x xs y ys hxy ih =>
    refine Runs.mk (hΔ _ _ Δ_interS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs7263_22 ?hrun7263_22; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega
  | case4 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_interS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs7409_32 ?hrun7409_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega
  | case5 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_interS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs7555_35 ?hrun7555_35);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

theorem diffL_runs (xs ys : List ℕ) :
    Runs Δ' B fDiffS [toVal xs, toVal ys] (toVal (diffL xs ys)) (60 * (xs.length + ys.length) + 20) := by
  fun_induction diffL xs ys with
  | case1 ys =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case2 x xs =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case3 x xs y ys hxy ih =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs8071_25 ?hrun8071_25);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega
  | case4 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs8216_32 ?hrun8216_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega
  | case5 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_diffS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs8361_32 ?hrun8361_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega

theorem subsetL_runs (hB : 1 < B) (xs ys : List ℕ) :
    Runs Δ' B fSubsetS [toVal xs, toVal ys] (toVal (subsetL xs ys)) (60 * (xs.length + ys.length) + 20) := by
  fun_induction subsetL xs ys with
  | case1 ys =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | case2 x xs =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | case3 x xs y ys hxy =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.lit; omega; rfl)
    · simp
  | case4 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs9017_32 ?hrun9017_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega
  | case5 x xs y ys hxy hyx ih =>
    refine Runs.mk (hΔ _ _ Δ_subsetS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.lt;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply Runs.evle ?hargs9164_32 ?hrun9164_32; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega

end proofs

theorem interL_sublist (xs ys : List ℕ) : (interL xs ys).Sublist xs := by
  fun_induction interL xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys hxy ih => exact ih.trans (List.sublist_cons_self _ _)
  | case4 x xs y ys hxy hyx ih => exact ih
  | case5 x xs y ys hxy hyx ih => exact ih.cons_cons _

theorem mem_interL (xs ys : List ℕ) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) (a : ℕ) :
    a ∈ interL xs ys ↔ a ∈ xs ∧ a ∈ ys := by
  fun_induction interL xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys hxy ih =>
    have hx' := List.pairwise_cons.mp hx
    rw [ih hx'.2 hy]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases List.mem_cons.mp h1 with rfl | h1
      · exfalso
        rcases List.mem_cons.mp h2 with rfl | h2
        · omega
        · have := (List.pairwise_cons.mp hy).1 a h2; omega
      · exact ⟨h1, h2⟩
  | case4 x xs y ys hxy hyx ih =>
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx hy'.2]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, List.mem_cons_of_mem _ h2⟩
    · rintro ⟨h1, h2⟩
      rcases List.mem_cons.mp h2 with rfl | h2
      · exfalso
        rcases List.mem_cons.mp h1 with rfl | h1
        · omega
        · have := (List.pairwise_cons.mp hx).1 a h1; omega
      · exact ⟨h1, h2⟩
  | case5 x xs y ys hxy hyx ih =>
    have : x = y := by omega
    subst this
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [List.mem_cons, ih hx'.2 hy'.2]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
      · exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
    · rintro ⟨h1, h2⟩
      rcases List.mem_cons.mp h1 with e1 | h1'
      · exact Or.inl e1
      · rcases List.mem_cons.mp h2 with e2 | h2'
        · exfalso; have := hx'.1 _ h1'; omega
        · exact Or.inr ⟨h1', h2'⟩

theorem diffL_sublist (xs ys : List ℕ) : (diffL xs ys).Sublist xs := by
  fun_induction diffL xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys hxy ih => exact ih.cons_cons _
  | case4 x xs y ys hxy hyx ih => exact ih
  | case5 x xs y ys hxy hyx ih => exact ih.trans (List.sublist_cons_self _ _)

theorem mem_diffL (xs ys : List ℕ) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) (a : ℕ) :
    a ∈ diffL xs ys ↔ a ∈ xs ∧ a ∉ ys := by
  fun_induction diffL xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys hxy ih =>
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [List.mem_cons, ih hx'.2 hy]
    have h1 := hx'.1 a
    have h2 := hy'.1 a
    simp only [List.mem_cons, not_or]
    by_cases hA : a ∈ xs <;> by_cases hB : a ∈ ys <;> simp [hA, hB] <;> first | omega | (have := h1 hA; omega) | (have := h2 hB; omega)
  | case4 x xs y ys hxy hyx ih =>
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx hy'.2]
    have h1 := hx'.1 a
    have h2 := hy'.1 a
    simp only [List.mem_cons, not_or]
    by_cases hA : a ∈ xs <;> by_cases hB : a ∈ ys <;> simp [hA, hB] <;> first | omega | (have := h1 hA; omega) | (have := h2 hB; omega)
  | case5 x xs y ys hxy hyx ih =>
    have : x = y := by omega
    subst this
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx'.2 hy'.2]
    have h1 := hx'.1 a
    have h2 := hy'.1 a
    simp only [List.mem_cons, not_or]
    by_cases hA : a ∈ xs <;> by_cases hB : a ∈ ys <;> simp [hA, hB] <;> first | omega | (have := h1 hA; omega) | (have := h2 hB; omega)

theorem subsetL_iff (xs ys : List ℕ) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    subsetL xs ys = true ↔ ∀ a ∈ xs, a ∈ ys := by
  fun_induction subsetL xs ys with
  | case1 ys => simp
  | case2 x xs =>
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd (h x (by simp)) (by simp)
  | case3 x xs y ys hxy =>
    have hy' := List.pairwise_cons.mp hy
    simp only [Bool.false_eq_true, false_iff, not_forall]
    refine ⟨x, List.mem_cons_self .., fun h => ?_⟩
    rcases List.mem_cons.mp h with h | h
    · omega
    · have := hy'.1 x h; omega
  | case4 x xs y ys hxy hyx ih =>
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx hy'.2]
    constructor
    · intro h a ha; exact List.mem_cons_of_mem _ (h a ha)
    · intro h a ha
      rcases List.mem_cons.mp (h a ha) with e | h'
      · exfalso
        rcases List.mem_cons.mp ha with e' | ha'
        · omega
        · have := (List.pairwise_cons.mp hx).1 a ha'; omega
      · exact h'
  | case5 x xs y ys hxy hyx ih =>
    have : x = y := by omega
    subst this
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    rw [ih hx'.2 hy'.2]
    constructor
    · intro h a ha
      rcases List.mem_cons.mp ha with e | ha'
      · subst e; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h a ha')
    · intro h a ha
      rcases List.mem_cons.mp (h a (List.mem_cons_of_mem _ ha)) with e | h'
      · exfalso; have := hx'.1 a ha; omega
      · exact h'

/-! ### the `Finset` operations -/

theorem sorted_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort S (· ≤ ·)
  have h2 := Finset.sort_nodup S (· ≤ ·)
  have := (List.pairwise_and_iff.mpr ⟨h1, List.nodup_iff_pairwise_ne.mp h2⟩)
  exact this.imp (fun ⟨a, b⟩ => lt_of_le_of_ne a b)

/-- a strictly sorted list with the members of `S` is the view of `S`. -/
theorem toVal_finset_of_sorted {S : Finset ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) (h : ∀ a, a ∈ S ↔ a ∈ l) :
    toVal S = toVal l := by
  have hS : S = l.toFinset := by ext a; simp [h]
  have hnd : l.Nodup := hl.imp (fun h => ne_of_lt h)
  have hs : S.sort (· ≤ ·) = l := by
    rw [hS]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr (hl.imp (fun h => le_of_lt h))
  rw [toVal_finset, hs]

theorem toVal_sort_mem (S : Finset ℕ) (a : ℕ) : a ∈ S.sort (· ≤ ·) ↔ a ∈ S := Finset.mem_sort _

section proofs2

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem inter_runs (S T : Finset ℕ) :
    Runs Δ' B fInterS [toVal S, toVal T] (toVal (S ∩ T)) (60 * (S.card + T.card) + 20) := by
  have h := interL_runs hΔ B (S.sort (· ≤ ·)) (T.sort (· ≤ ·))
  rw [Finset.length_sort, Finset.length_sort] at h
  have e : toVal (S ∩ T) = toVal (interL (S.sort (· ≤ ·)) (T.sort (· ≤ ·))) :=
    toVal_finset_of_sorted ((sorted_sort S).sublist (interL_sublist _ _))
      (fun a => by simp [mem_interL _ _ (sorted_sort S) (sorted_sort T)])
  rw [e]; exact h

theorem sdiff_runs (S T : Finset ℕ) :
    Runs Δ' B fDiffS [toVal S, toVal T] (toVal (S \ T)) (60 * (S.card + T.card) + 20) := by
  have h := diffL_runs hΔ B (S.sort (· ≤ ·)) (T.sort (· ≤ ·))
  rw [Finset.length_sort, Finset.length_sort] at h
  have e : toVal (S \ T) = toVal (diffL (S.sort (· ≤ ·)) (T.sort (· ≤ ·))) :=
    toVal_finset_of_sorted ((sorted_sort S).sublist (diffL_sublist _ _))
      (fun a => by simp [mem_diffL _ _ (sorted_sort S) (sorted_sort T)])
  rw [e]; exact h

theorem subset_runs (hB : 1 < B) (S T : Finset ℕ) (b : Bool) (hb : b = true ↔ S ⊆ T) :
    Runs Δ' B fSubsetS [toVal S, toVal T] (toVal b) (60 * (S.card + T.card) + 20) := by
  have h := subsetL_runs hΔ B hB (S.sort (· ≤ ·)) (T.sort (· ≤ ·))
  rw [Finset.length_sort, Finset.length_sort] at h
  have e : subsetL (S.sort (· ≤ ·)) (T.sort (· ≤ ·)) = b := by
    have h1 := subsetL_iff _ _ (sorted_sort S) (sorted_sort T)
    simp only [toVal_sort_mem] at h1
    exact Bool.eq_iff_iff.mpr (h1.trans (by rw [hb, Finset.subset_iff]))
  rw [e] at h; exact h

end proofs2

end Lib3

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Lib4` -/

section

/-!
# F1, layer 4: `find?`, `findSome?`, `filterMap`, `sum`, `head?`, `toFinset`, `sublists`, `card`

Ids `64 …`.  `Option`: `none = nat 0`, `some a = cons (nat 1) (toVal a)`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib4

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 64 => some findTm | 65 => some findSomeTm | 66 => some filterMapTm | 67 => some sumTm
  | 68 => some headTm | 69 => some toFinsetTm | 70 => some sublistsTm | 71 => some pairUpTm | _ => none

/-- The layer-4 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib3.Δ 64 tbl

abbrev size : ℕ := 72

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 72 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h64 : 64 ≤ f := by omega
    simp only [h64, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib3.Δ_lt h; simp [Lib3.size] at this; omega)

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.trans Lib3.ext2 ext3

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib3.ext1 ext3

theorem Δ_find : Δ fFind = some findTm := by simp [Δ, layerΔ_ge tbl (show 64 ≤ fFind by decide)]; rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem find_runs (fid : ℕ) (ctx : Val) (p : α → Bool) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (p a)) (cf a)) (hB : 1 < B) :
    Runs Δ' B fFind [.nat fid, ctx, toVal l] (toVal (l.find? p)) (24 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_find) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_find) ?_
    rcases Bool.eq_false_or_eq_true (p a) with hp | hp
    · simp only [hp] at h1
      simp only [List.find?_cons, hp]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle_v ?hft27865_7 ?hargs27865_7 ?hrun27865_7;
         (on_goal 7 => apply EvLe.var); (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); simp; apply EvLe.cons; apply EvLe.lit;
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var); omega; rfl; rfl)
      · simp; omega
    · simp only [hp] at h1
      simp only [List.find?_cons, hp]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle_v ?hft27983_7 ?hargs27983_7 ?hrun27983_7;
         (on_goal 7 => apply EvLe.var); (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); rfl; apply Runs.evle ?hargs27983_20 ?hrun27983_20;
         (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp; omega

theorem card_runs (S : Finset ℕ) (hB : 8 * S.card + 8 < B) :
    Runs Δ' B Lib1.fLength [toVal S] (toVal S.card) (8 * S.card + 5) := by
  have h := Lib1.length_runs (Ext.trans ext1 hΔ) B (S.sort (· ≤ ·)) (by rw [Finset.length_sort]; exact hB)
  rw [Finset.length_sort] at h
  exact h

end proofs

end Lib4

end Lax689794Proofs.Fun

end

end SourceModule49

-- Lax689794Proofs.Fun.Lib
section SourceModule50

/-! ### `Lax689794Proofs.Fun.Embeds` -/

/-! ### `Fits` -/

/-! ### term-level embeddings -/

/-! ### `Lax689794Proofs.Fun.Lib` -/

section

/-!
# The F library as one table

`Lib.entries` is the library as a finite association list (ids `0 … 71`; **ids `0 … 127` are reserved for the
library**), `Lib.Δ = lookupL Lib.entries`.  Algorithm-specific functions use ids `≥ 128`:

    def eTbl : ℕ → Option Tm := …            -- ids ≥ 128 only
    def algΔ : ℕ → Option Tm := layerΔ Lib.Δ 128 eTbl       -- `Lib.Δ ⊑ algΔ`   (`Lib.ext_layer`)

Several owners: give each a disjoint id range and a table `eTbl₁, eTbl₂ : ℕ → Option Tm`; the assembly uses
`layerΔ Lib.Δ 128 (orElseΔ eTbl₁ eTbl₂)` and `Ext.layer_mono (Ext.orElse_left …)` /
`Ext.layer_mono (Ext.orElse_right …)` to see that it extends each owner's own `layerΔ Lib.Δ 128 eTbl_i`.
All library lemmas take `hΔ : Lib_i.Δ ⊑ Δ'`; `Lib.ext1 … Lib.ext4` turn `Lib.Δ ⊑ Δ'` into that.
-/

namespace Lax689794Proofs.Fun

namespace Lib

open Lib1 Lib2 Lib3 Lib4

theorem entries_lt : ∀ p ∈ entries, p.1 < reserved := by
  unfold entries; decide

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < reserved := lookupL_lt entries_lt h

/-- the layered tables of the individual files are all contained in the library table -/
theorem ext4 : Lib4.Δ ⊑ Δ := by
  intro f b h
  have hf : f < Lib4.size := Lib4.Δ_lt h
  have h72 : f < 72 := hf
  interval_cases f <;> first | (rw [← h]; rfl) | (exfalso; simp [Lib4.Δ, layerΔ, Lib3.Δ, Lib2.Δ, Lib1.Δ, Lib4.tbl, Lib3.tbl, Lib2.tbl] at h)

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.trans Lib4.ext3 ext4

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.trans Lib4.ext2 ext4

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib4.ext1 ext4

theorem ext_extend (tbl : ℕ → Option Tm) : Δ ⊑ extend tbl := Ext.layer tbl (fun _ _ h => Δ_lt h)

end Lib

end Lax689794Proofs.Fun

end

end SourceModule50

-- Lax689794Proofs.Fun.E1Seq
section SourceModule51

/-!
# E1 (layer A): the typical-sequence stack algorithm and `domB` as F-functions

Ids `128 …`.  `inR`, `allInR`, `cut`, `push`, `typical`, `domB` (the lattice-path recursion, exponential in the length
exactly as the Lean function).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1A

open ToVal Lib1 Lax689794Proofs.Seq

abbrev size : ℕ := 137

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 137 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h128 : 128 ≤ f := by omega
    simp only [h128, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem Δ_domB : Δ fDomB = some domBTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fDomB by decide)]; rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

omit hΔ in
theorem length_cut_le : ∀ (t : List ℕ) (y : ℕ), (cut t y).length ≤ t.length
  | [], _ => by simp [cut]
  | x :: t, y => by
    unfold cut
    split_ifs with h1 h2
    · simp
    · simp
    · have := length_cut_le t y
      simp only [List.length_cons]; omega

theorem domBRest_ev (hB : 1 < B) (x y : ℕ) (a b : List ℕ) (dA dB dC : Bool) (cA cB cC : ℕ)
    (hA : Runs Δ' B fDomB [toVal a, toVal (y :: b)] (toVal dA) cA)
    (hB' : Runs Δ' B fDomB [toVal (x :: a), toVal b] (toVal dB) cB)
    (hC : Runs Δ' B fDomB [toVal a, toVal b] (toVal dC) cC) :
    EvLe Δ' B [toVal (x :: a), toVal (y :: b)] domBRest (toVal (dA || dB || dC))
      (cA + cB + cC + 20) := by
  cases dA <;> cases dB <;> cases dC <;>
  · simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or] at *
    unfold domBRest
    apply EvLe.mono
    · (first
       | ((apply EvLe.iteF; apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
            (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
            (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
            (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
            (on_goal 3 => assumption); rfl; apply EvLe.iteF;
            apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
            (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
            (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
            (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
            (on_goal 3 => assumption); rfl; apply Runs.evle ?_ ?_;
            (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.snd);
            (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
            (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
            (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
            (on_goal 2 => assumption)) <;> assumption)
       | ((apply EvLe.iteF; apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
            (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
            (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
            (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
            (on_goal 3 => assumption); rfl; apply EvLe.iteT;
            apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
            (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
            (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
            (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
            (on_goal 3 => assumption); simp; apply EvLe.lit; omega; rfl) <;> assumption)
       | ((apply EvLe.iteT; apply Runs.evle ?_ ?_; (on_goal 5 => apply EvLL.cons);
            (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
            (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
            (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
            (on_goal 3 => assumption); simp; apply EvLe.lit; omega; rfl) <;> assumption))
    · omega

theorem domB_runs (hB : 1 < B) : ∀ (n : ℕ) (a b : List ℕ), a.length + b.length = n →
    Runs Δ' B fDomB [toVal a, toVal b] (toVal (domB a b)) (60 * 3 ^ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn
    have hp : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by omega)
    refine Runs.mk (hΔ _ _ Δ_domB) ?_
    cases a with
    | nil =>
      cases b with
      | nil =>
        simp only [domB]
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
        · omega
      | cons y b =>
        simp only [domB]
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.lit; omega; rfl)
        · omega
    | cons x a =>
      cases b with
      | nil =>
        simp only [domB]
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
        · omega
      | cons y b =>
        simp only [List.length_cons] at hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨a.length + b.length, by omega⟩
        have hA := ih (m + 1) (by omega) a (y :: b) (by simp; omega)
        have hB' := ih (m + 1) (by omega) (x :: a) b (by simp; omega)
        have hC := ih m (by omega) a b (by omega)
        have hpm : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by omega)
        have e1 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
        have e2 : 3 ^ (m + 2) = 9 * 3 ^ m := by rw [pow_succ, pow_succ]; ring
        rw [e1] at hA hB'
        rw [e2]
        have hrest := domBRest_ev hΔ B hB x y a b _ _ _ _ _ _ hA hB' hC
        clear ih hA hB' hC
        by_cases hxy : x ≤ y
        · have hxy' : ¬ y < x := by omega
          rw [domB_cons_cons]
          by_cases hab : a = [] ∧ b = []
          · obtain ⟨rfl, rfl⟩ := hab
            simp only [hxy, decide_true, List.isEmpty_nil, Bool.and_self, Bool.true_or, Bool.true_and]
            apply EvLe.mono
            · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
               apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
               apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
               (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
               (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var); omega; rfl;
               rfl; rfl; rfl; rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.mul;
               apply EvLe.isNatT; apply EvLe.snd; apply EvLe.var; rfl;
               (on_goal 2 => apply EvLe.isNatT); (on_goal 2 => apply EvLe.snd);
               (on_goal 2 => apply EvLe.var); (on_goal 2 => rfl); rfl; rfl; omega; rfl;
               simp; apply EvLe.lit; omega; rfl)
            · omega
          · have hab' : (a.isEmpty && b.isEmpty) = false := by
              cases a <;> cases b <;> simp_all
            simp only [hxy, decide_true, hab', Bool.false_or, Bool.true_and]
            rcases a with _ | ⟨w, a'⟩ <;> rcases b with _ | ⟨u, b'⟩
            · exact absurd ⟨rfl, rfl⟩ hab
            all_goals
              apply EvLe.mono
              · (first
                 | ((apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
                      apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
                      apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
                      (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
                      (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var); omega;
                      rfl; rfl; rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.mul;
                      apply EvLe.isNatT; apply EvLe.snd; apply EvLe.var; rfl;
                      (on_goal 2 => apply EvLe.isNatF); (on_goal 2 => apply EvLe.snd);
                      (on_goal 2 => apply EvLe.var); (on_goal 2 => rfl); rfl; rfl; omega;
                      rfl; rfl) <;> assumption)
                 | ((apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
                      apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
                      apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
                      (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
                      (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var); omega;
                      rfl; rfl; rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.mul;
                      apply EvLe.isNatF; apply EvLe.snd; apply EvLe.var; rfl;
                      (on_goal 2 => apply EvLe.isNatT); (on_goal 2 => apply EvLe.snd);
                      (on_goal 2 => apply EvLe.var); (on_goal 2 => rfl); rfl; rfl; omega;
                      rfl; rfl) <;> assumption)
                 | ((apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
                      apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
                      apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
                      (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
                      (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var); omega;
                      rfl; rfl; rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.mul;
                      apply EvLe.isNatF; apply EvLe.snd; apply EvLe.var; rfl;
                      (on_goal 2 => apply EvLe.isNatF); (on_goal 2 => apply EvLe.snd);
                      (on_goal 2 => apply EvLe.var); (on_goal 2 => rfl); rfl; rfl; omega;
                      rfl; rfl) <;> assumption))
              · omega
        · have hxy' : y < x := by omega
          simp only [domB_cons_cons, hxy, decide_false, Bool.false_and]
          apply EvLe.mono
          · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
             apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
             apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
             (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
             (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var); omega; rfl;
             rfl; rfl; rfl; rfl; simp [ * ]; apply EvLe.lit; omega; rfl)
          · omega

end proofs

end E1A

end Lax689794Proofs.Fun

end SourceModule51

-- Lax689794Proofs.Size.Alph
section SourceModule52

/-!
# Size bounds (P1), part 1: counting trees by their number of runs

`CountCard` counts the well-formed characteristics via the bracket word `enc`; the count there uses the global bound
`count ≤ runBound |B|`.  Here the same injection is used with an arbitrary bound `m` on the number of runs and *no*
`Wf`/`Conn` hypothesis (only `Good B`, `maxEntry ≤ kmax`): the number of such trees is at most
`(2^{2b+2kmax+4})^{2m}` (`ncard_good_le`), and any duplicate-free list of them has at most `cbound b kmax m` elements.
This is what bounds `joinKids` (whose kids are *not* `Wf B`, but are `Good B`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem cbound_mono {b b' k k' m m' : ℕ} (hb : b ≤ b') (hk : k ≤ k') (hm : m ≤ m') :
    cbound b k m ≤ cbound b' k' m' := by
  unfold cbound
  apply Nat.pow_le_pow_right (by norm_num)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem charBound_eq_cbound (b kmax : ℕ) : charBound b kmax = cbound b kmax (runBound b) := by
  unfold charBound cbound runBound
  congr 1
  ring

/-! ## list-length helpers -/

end Lax689794Proofs.Chars

end SourceModule52

-- Lax689794Proofs.Size.Join
section SourceModule53

/-!
# Size bounds (P1), part 2: `joinC`, `joinKids`, `ringTypList`

* `joinC_nodup`  (unconditional): `joinC` produces a duplicate-free list; `joinKids` too;
* `joinC_count`  : every result of `joinC a b` has the shape (number of runs) of `a`;
* `joinC_length_le_good` : for `Good B a`, `Good B b`, `maxEntry a ≤ kmax`:
  `|joinC kmax a b| ≤ cbound |B| kmax (count a)`; likewise `joinKids`;
* `joinC_length_le` : for `Wf B kmax a`, `Wf B kmax b`: `|joinC kmax a b| ≤ charBound |B| kmax ≤ 2^{16 (|B|+kmax+2)^3}`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

theorem joinKids_nodup (kmax : ℕ) : ∀ (ks ks' : List CT), (∀ k ∈ ks, ∀ b, (joinC kmax k b).Nodup) →
    (joinKids kmax ks ks').Nodup
  | [], [], _ => by simp [joinKids]
  | [], _ :: _, _ => by simp [joinKids]
  | _ :: _, [], _ => by simp [joinKids]
  | k :: ks, k' :: ks', h => by
    simp only [joinKids]
    rw [List.nodup_flatMap]
    have hrest := joinKids_nodup kmax ks ks' (fun k1 hk1 => h k1 (List.mem_cons_of_mem _ hk1))
    refine ⟨fun c _ => hrest.map (fun a b hab => by simpa using hab), ?_⟩
    refine (h k (by simp) k').imp ?_
    intro c c' hne
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨l', _, hl'⟩ := List.mem_map.1 hx'
    exact hne (List.cons.inj hl'.symm).1

theorem joinC_nodup (kmax : ℕ) : ∀ (a b : CT), (joinC kmax a b).Nodup := by
  intro a
  induction a using CT.ind with
  | h S y ks ih =>
    intro b
    cases b with
    | node S' y' ks' =>
      rw [joinC]
      split_ifs with hc
      · rw [List.nodup_flatMap]
        have hkk := joinKids_nodup kmax ks ks' ih
        refine ⟨fun kk _ => ?_, ?_⟩
        · exact (List.Nodup.filter _ (List.nodup_dedup _)).map (fun a b hab => by simpa using hab)
        · refine hkk.imp ?_
          intro kk kk' hne
          rw [Function.onFun, List.disjoint_left]
          intro x hx hx'
          obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
          obtain ⟨d', _, hd'⟩ := List.mem_map.1 hx'
          have := CT.node.inj hd'
          exact hne this.2.2.symm
      · exact List.nodup_nil

theorem joinKids_count (kmax : ℕ) : ∀ (ks ks' kk : List CT),
    (∀ k ∈ ks, ∀ b c, c ∈ joinC kmax k b → count c = count k) → kk ∈ joinKids kmax ks ks' →
    countL kk = countL ks
  | [], [], kk, _, h => by
    simp only [joinKids, List.mem_singleton] at h
    subst h; rfl
  | [], _ :: _, kk, _, h => by simp [joinKids] at h
  | _ :: _, [], kk, _, h => by simp [joinKids] at h
  | k :: ks, k' :: ks', kk, hk, h => by
    simp only [joinKids, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, l, hl, rfl⟩ := h
    have h1 := hk k (by simp) k' c hc
    have h2 := joinKids_count kmax ks ks' l (fun k1 hk1 => hk k1 (List.mem_cons_of_mem _ hk1)) hl
    simp only [countL, h1, h2]

theorem joinC_count (kmax : ℕ) : ∀ (a b c : CT), c ∈ joinC kmax a b → count c = count a := by
  intro a
  induction a using CT.ind with
  | h S y ks ih =>
    intro b c hc
    cases b with
    | node S' y' ks' =>
      rw [joinC] at hc
      split_ifs at hc with hcond
      · rw [List.mem_flatMap] at hc
        obtain ⟨kk, hkk, hc⟩ := hc
        obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
        have := joinKids_count kmax ks ks' kk ih hkk
        simp only [count, this]
      · simp at hc

theorem joinC_length_le_good {B : Finset ℕ} {kmax : ℕ} {a b : CT} (ha : Good B a) (hb : Good B b) :
    (joinC kmax a b).length ≤ cbound B.card kmax (count a) := by
  refine length_le_of_nodup (joinC_nodup kmax a b) ?_
  intro c hc
  obtain ⟨g, -, m, -⟩ := joinC_aux B kmax a b c ha hb hc
  exact ⟨g, m, (joinC_count kmax a b c hc).le⟩

/-- **`joinC` on well-formed characteristics**: at most `charBound |B| kmax` results. -/
theorem joinC_length_le_charBound {B : Finset ℕ} {kmax : ℕ} {a b : CT} (ha : Wf B kmax a) (hb : Wf B kmax b) :
    (joinC kmax a b).length ≤ charBound B.card kmax := by
  rw [charBound_eq_cbound]
  exact le_trans (joinC_length_le_good ha.good hb.good) (cbound_mono le_rfl le_rfl ha.count_le)

theorem charBound_le_pow (b k : ℕ) : charBound b k ≤ 2 ^ (16 * (b + k + 2) ^ 3) := by
  unfold charBound
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : (b + 1) ^ 2 ≤ (b + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : b + k + 2 ≤ b + k + 2 := le_rfl
  calc 16 * (b + 1) ^ 2 * (b + k + 2) ≤ 16 * (b + k + 2) ^ 2 * (b + k + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2
    _ = 16 * (b + k + 2) ^ 3 := by ring

/-- **`joinC_length_le`** (Machine.lean's statement, with the sharper constant 16). -/
theorem joinC_length_le {B : Finset ℕ} {kmax : ℕ} {a b : CT} (ha : Wf B kmax a) (hb : Wf B kmax b) :
    (joinC kmax a b).length ≤ 2 ^ (16 * (B.card + kmax + 2) ^ 3) :=
  le_trans (joinC_length_le_charBound ha hb) (charBound_le_pow _ _)

end CT

end Lax689794Proofs.Chars

end SourceModule53

-- Lax689794Proofs.Fun.E1
section SourceModule55

/-! ### `Lax689794Proofs.Fun.E1Wit` -/

section

/-!
# E1 (layer B): `witnesses` (the witness positions of the typical sequence)

Ids `137 …`: `allInRP`, `wpush`, `witnessesAux`, `sndF`, `witnesses`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1B

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars E1A

abbrev size : ℕ := 142

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 142 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h137 : 137 ≤ f := by omega
    simp only [h137, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extA : E1A.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E1A.Δ_lt h; simp [E1A.size] at this; omega)

end E1B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1Lat` -/

section

/-!
# E1 (layer C): the lattice dynamic programme `latticeStates` / `ringTypList`

Ids `142 …`.  The functions are the Lean ones (`dedupKey`, `cellOf`, `rowCells`, `latticeRows`, `latticeStates`,
`ringTypList`); the cost is stated in terms of the bounds `4^(L₁+L₂+1)` (number of states of a cell,
`Size/Lattice.lean`) and `2(L₁+L₂)+1` (length of a state's typical sequence), `L₁, L₂` bounding the entries of `a`, `b`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1C

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Chars.CT E1A E1B

abbrev size : ℕ := 154

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 154 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h142 : 142 ≤ f := by omega
    simp only [h142, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extB : E1B.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E1B.Δ_lt h; simp [E1B.size] at this; omega)

theorem extA : E1A.Δ ⊑ Δ := Ext.trans E1B.extA extB

/-! ### the size bounds of the cells of the DP (from `Size/Lattice.lean`) -/

end E1C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1Path` -/

section

/-!
# E1 (layer D): `findPath`

Ids `154 …`: `subC`, `predDom`, `findPath`, and the pair-argument form `findPathP`.
`findPath sa sb c want` = the first state of `latticeStates sa sb` (in DP order) whose `τ`-sum, minus `c`, is dominated by
`want` (`domB`), returning its lattice path.  Cost: the lattice DP plus (number of states) × (a `domB` run, exponential in
the length of the state's sequence plus `|want|`, exactly as in Lean).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1D

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Chars.CT E1A E1B E1C

abbrev size : ℕ := 158

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 158 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h154 : 154 ≤ f := by omega
    simp only [h154, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extC : E1C.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E1C.Δ_lt h; simp [E1C.size] at this; omega)

theorem extA : E1A.Δ ⊑ Δ := Ext.trans E1C.extA extC

theorem pathTo_length_le : ∀ (n i j : ℕ) (P : List (ℕ × ℕ)), i + j = n → PathTo i j P → P.length ≤ i + j + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j P hn hP
    rcases hP.split with ⟨rfl, rfl, rfl⟩ | ⟨P', p, rfl, hp, hstep⟩
    · simp
    · have hlt : p.1 + p.2 < n := by
        simp only [LStep] at hstep
        omega
      have := ih (p.1 + p.2) hlt p.1 p.2 P' rfl hp
      simp only [List.length_append, List.length_singleton]
      simp only [LStep] at hstep
      omega

theorem latticeStates_path_length {a b : List ℕ} {s : LState} (h : s ∈ latticeStates a b) :
    s.2.length ≤ a.length + b.length := by
  obtain ⟨hp, -⟩ := latticeStates_sound h
  have := pathTo_length_le _ _ _ _ rfl hp
  simp only [List.length_reverse] at this
  have ha : a ≠ [] := by rintro rfl; simp at h
  have hb : b ≠ [] := by rintro rfl; simp at h
  have h1 : 0 < a.length := List.length_pos_iff.mpr ha
  have h2 : 0 < b.length := List.length_pos_iff.mpr hb
  omega

end E1D

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1` -/

section

/-!
# E1: the table `e1Tbl` (ids `128 … 157`) and the `Embeds` statements of the sequence layer

`e1Tbl : ℕ → Option Tm` has the functions of layers A–D of `E1Seq / E1Wit / E1Lat / E1Path`;
`e1Δ = Lib.extend e1Tbl = layerΔ Lib.Δ 128 e1Tbl`.  Every `Runs`/`Embeds` theorem of E1 is stated for an arbitrary
extension `Δ'` of the layer table of the file it lives in; `E1.ext : E1D.Δ ⊑ e1Δ` (and hence, by `Ext.trans`, every
layer's table is contained in `e1Δ` and in any larger assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl …)`, see
`E1.ext_orElse_left`).

| function | id | file | `Runs` lemma (cost) | unary `Embeds` |
|---|---|---|---|---|
| `Seq.typical` | `fTypical = 134` | `E1Seq` | `typical_runs` `110 (n+1)^3` | `embeds_typical`, `embeds_typical_os` (`osCost 3`) |
| `Seq.cut`, `Seq.push` | `130`, `131` (`132`: `foldl` convention) | `E1Seq` | `cut_runs` `60 (n+1)^2`, `push_runs` `80 (n+1)^2` | — |
| `Seq.domB` | `fDomB = 135` (`fDomBP = 136`, pair) | `E1Seq` | `domB_runs` `60·3^(|a|+|b|)` (exponential, as the Lean recursion) | `embeds_domB` |
| `Chars.witnesses` (`wpush`, `witnessesAux`) | `fWitnesses = 141` (`138`, `139`) | `E1Wit` | `witnesses_runs` `150 (n+1)^3` | `embeds_witnesses`, `_os` |
| `Chars.dedupKey`, `cellOf`, `rowCells`, `latticeRows` | `144, 146, 147, 148` | `E1Lat` | `dedupKey_runs`, `cellOf_runs`, `rowCells_runs`, `latRows_runs` | — |
| `Chars.latticeStates` | `fLatticeStates = 150` | `E1Lat` | `latticeStates_runs` | — |
| `CT.ringTypList` | `fRingTypList = 152` (`fRingTypListP = 153`, pair) | `E1Lat` | `ringTypList_runs` `6000 (|a|+1)(|b|+1)(4^(L₁+L₂+1)+1)^2 (2(L₁+L₂)+3)^2`, entries `≤ L₁, L₂` | `embeds_ringTypList` (`ringCost`, `L = maxOf`) |
| `Chars.findPath` | `fFindPath = 156` (`fFindPathP = 157`, 4-tuple) | `E1Path` | `findPath_runs` (lattice DP + `4^(L+1)` many `domB`s) | `embeds_findPath` (`findPathCost`) |
-/

namespace Lax689794Proofs.Fun

namespace E1

theorem e1Tbl_lt {f : ℕ} {b : Tm} (h : e1Tbl f = some b) : f < 158 := by
  by_contra hf
  have : 154 ≤ f := by omega
  simp only [e1Tbl, this, if_true] at h
  have h2 : E1D.Δ f = some b := by
    simp [E1D.Δ, layerΔ, this, h]
  have := E1D.Δ_lt h2
  simp [E1D.size] at this
  omega

/-- every layer table is contained in `e1Δ`. -/
theorem ext : E1D.Δ ⊑ e1Δ := by
  intro f b h
  unfold e1Δ Lib.extend layerΔ
  unfold E1D.Δ layerΔ at h
  by_cases h1 : 154 ≤ f
  · simp only [h1, if_true] at h
    have : 128 ≤ f := by omega
    simp [this, e1Tbl, h1, h]
  · simp only [h1, if_false] at h
    unfold E1C.Δ layerΔ at h
    by_cases h2 : 142 ≤ f
    · simp only [h2, if_true] at h
      have : 128 ≤ f := by omega
      simp [this, e1Tbl, h1, h2, h]
    · simp only [h2, if_false] at h
      unfold E1B.Δ layerΔ at h
      by_cases h3 : 137 ≤ f
      · simp only [h3, if_true] at h
        have : 128 ≤ f := by omega
        simp [this, e1Tbl, h1, h2, h3, h]
      · simp only [h3, if_false] at h
        unfold E1A.Δ layerΔ at h
        by_cases h4 : 128 ≤ f
        · simp only [h4, if_true] at h
          simp [h4, e1Tbl, h1, h2, h3, h]
        · simp only [h4, if_false] at h
          simp [h4, h]

theorem extA : E1A.Δ ⊑ e1Δ := Ext.trans E1D.extA ext

theorem extLib : Lib.Δ ⊑ e1Δ := Lib.ext_extend e1Tbl

/-! ### the statements for the assembled table `e1Δ` (use `Embeds.ext` to pass to a larger table) -/

end E1

end Lax689794Proofs.Fun

end

end SourceModule55

-- Lax689794Proofs.Fun.ToValAlg
section SourceModule60

/-!
# `ToVal` instances for the data types of the algorithm

Types that flow through `tables`, `extract`, `realIntro`, `realJoin`, `niceOf`, `compress`, `NT.addEverywhere`,
`NT.encode`, `improveC`, `decomposeC`, `introPlans`, `joinC`, `ringTypList`, `mergeReal`, `analyze`:

| type | view |
|---|---|
| `CT` (`node S y ks`) | `cons (S) (cons (y) (ks))`, `ks` the ordinary list view |
| `RT` (`node X ks`) | `cons (X) (ks)` |
| `NT` | `leaf = 0`, `intro v c = (1, (v, c))`, `forget v c = (2, (v, c))`, `join a b = (3, (a, b))` (right-nested `cons`) |
| `CNode` | `cons bag junk` |
| `AR` (`run S chain ks`) | `cons S (cons chain ks)` |
| `Cut` | `t1 f = (1, f)`, `t2 f = (2, f)` |
| `WPlan` | `endAt c = (1, c)`, `whole ps = (2, ps)` |
| `Plan` | `att c chain M = (1, (c, (chain, M)))`, `top pre w = (2, (pre, w))` |
| `WithTop ℕ` (`CT.key`) | as `Option ℕ` (`⊤ = 0`, `↑n = (1, n)`) |

Everything else is already an instance of `Prod/List/Option/ℕ/Bool/Finset ℕ`: `LState = List ℕ × List (ℕ × ℕ)`,
`List (List ℕ × Plan × CT)` (`introPlans`), `Option RT`, `Option (List AR)`, lattice paths `List (ℕ × ℕ)`, …
`Adj` (a function) is *not* a value: the machine receives the graph word `x` and reads adjacency off it (`adjOfWord`).

Injectivity of the nested ones is proved by mutual structural recursion.  After each instance a `toVal_*` simp lemma
gives the view in terms of the *ordinary* list/option views (`encCTL ks = toVal ks` etc.).
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## `CT` -/

theorem encCTL_eq : ∀ ks : List CT, encCTL ks = toVal ks
  | [] => rfl
  | k :: ks => by simp only [encCTL, toVal_cons]; rw [encCTL_eq ks]; rfl

@[simp] theorem toVal_ct (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    toVal (CT.node S y ks) = Val.cons (toVal S) (Val.cons (toVal y) (toVal ks)) := by
  show encCT _ = _
  simp only [encCT, encCTL_eq]

/-! ## `RT` -/

theorem encRTL_eq : ∀ ks : List RT, encRTL ks = toVal ks
  | [] => rfl
  | k :: ks => by simp only [encRTL, toVal_cons]; rw [encRTL_eq ks]; rfl

@[simp] theorem toVal_rt (X : Finset ℕ) (ks : List RT) :
    toVal (RT.node X ks) = Val.cons (toVal X) (toVal ks) := by
  show encRT _ = _
  simp only [encRT, encRTL_eq]

/-! ## `NT` -/

/-! ## `CNode`, `AR` -/

@[simp] theorem toVal_cnode (b : Finset ℕ) (j : List RT) :
    toVal (CNode.mk b j) = Val.cons (toVal b) (toVal j) := by rfl

theorem encARL_eq : ∀ ks : List AR, encARL ks = toVal ks
  | [] => rfl
  | k :: ks => by simp only [encARL, toVal_cons]; rw [encARL_eq ks]; rfl

@[simp] theorem toVal_ar (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    toVal (AR.run S c ks) = Val.cons (toVal S) (Val.cons (toVal c) (toVal ks)) := by
  show encAR _ = _
  simp only [encAR, encARL_eq]

/-! ## `CT.Cut`, `CT.WPlan`, `CT.Plan` -/

/-! ## `WithTop ℕ` (the key of `CT.key`) -/

end Lax689794Proofs.Fun

end SourceModule60

-- Lax689794Proofs.Size.Plans
section SourceModule61

/-!
# Size bounds (P1), part 3: the number of introduce plans

For a run tree `t` with `Good B t` and `maxEntry t ≤ kmax` (so every run sequence has length `≤ Y := 2 kmax + 1`),
with `K := 4 kmax + 4 = 2Y + 2`:

* `winPlans v lo t` has at most `K^(2·count t − 1)` elements (`kidChoices v ks`: at most `K^(2·countL ks)`);
* `wtopPlans v t` has at most `(2Y+1)·K^(2·count t − 1)`;
* `allChains S N` has at most `(2^|S| + 1)^(|S|+2)`; `attachPlans v N t` at most `(2Y+1)` times that;
* `introPlans v N t` has at most `count t · A` elements, `A = (2Y+1)(K^(2M) + (2^b+1)^(b+2))` when `count t ≤ M`,
  `|S| ≤ b` for all labels.

With `M = runBound b`, this is `≤ 2^(64 (b+kmax+2)^3)` (`introPlans_length_le`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

/-- The run sequences of a `Good`, `≤ kmax`-bounded run have length `≤ 2 kmax + 1`. -/
theorem y_length_le {B S : Finset ℕ} {y : List ℕ} {ks : List CT} {kmax : ℕ} (hg : Good B (node S y ks))
    (hm : maxEntry (node S y ks) ≤ kmax) : y.length ≤ 2 * kmax + 1 := by
  have h1 : ∀ x ∈ y, x ≤ kmax := ((maxEntry_le_iff).1 hm).1
  have := typical_length_le' h1
  rwa [hg.typical_eq] at this

theorem kids_good {B S : Finset ℕ} {y : List ℕ} {ks : List CT} {kmax : ℕ} (hg : Good B (node S y ks))
    (hm : maxEntry (node S y ks) ≤ kmax) :
    (∀ k ∈ ks, Good B k) ∧ (∀ k ∈ ks, maxEntry k ≤ kmax) :=
  ⟨hg.kids, ((maxEntry_le_iff).1 hm).2⟩

/-! ## `allChains` -/

/-! ## `introPlans` -/

end CT

end Lax689794Proofs.Chars

end SourceModule61

-- Lax689794Proofs.Size.Tables
section SourceModule63

/-! ### `Lax689794Proofs.Chars.TablesIntroA` -/

/-!
# `introC` preserves well-formedness (work package C6a, part 2): the region results

`WinR`/`KidR` results (the replacement subtrees of a region `W`) are `Loc`, connected, and add exactly the new vertex
`v` to the vertex set (`winR_aux`, `kidR_aux`).
-/

/-! ## `Loc` is monotone in the boundary -/

/-! ## splits -/

/-! ## the region results -/

/-! ### `Lax689794Proofs.Chars.TablesIntroB` -/

/-!
# `introC` preserves well-formedness (part 3): new branches, top plans, and the whole of `IR`
-/

/-! ### `Lax689794Proofs.Chars.Tables` -/

section

/-!
# `tables_wf` (work package C6a) and the unconditional table-size bounds

* `introC_wf` : introducing a new vertex `v ∉ B` keeps characteristics well-formed (`Wf B kmax → Wf (insert v B) kmax`),
  via the description `IR` of the results and `ir_aux` (`TablesIntroB`), then `good_norm`/`conn_norm`/`verts_norm`.
* `tables_wf`, `tablesWf : TablesWf` (the hypothesis of `CountTables`), and the unconditional
  `tables_length_le'`, `tables_length_le_of_width'`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem CT.introC_wf {B : Finset ℕ} {kmax v : ℕ} {N : Finset ℕ} {a c : CT} (hvB : v ∉ B) (ha : Wf B kmax a)
    (hc : c ∈ introC kmax v N a) : Wf (insert v B) kmax c := by
  obtain ⟨r, hr, rfl, hk⟩ := mem_introC.1 hc
  have hv : v ∉ verts a := by rw [ha.verts_eq]; exact hvB
  obtain ⟨lr, cr, vr, -, -⟩ := ir_aux v B hvB N hr (loc_of_good a ha.good) ha.conn hv
  refine ⟨?_, good_norm r lr cr, conn_norm r cr, hk⟩
  rw [verts_norm]
  ext u
  rw [Finset.mem_insert, vr, ha.verts_eq]

theorem wf_start (kmax : ℕ) : CT.Wf ∅ kmax CT.start := by
  refine ⟨by simp [CT.start, verts, vertsL], ?_, ?_, by simp [CT.start, maxEntry, maxEntryL]⟩
  · refine ⟨Finset.Subset.refl _, typical_singleton 0, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [CT.start, GoodL]
  · simp [CT.start, Conn, ConnL]

/-- **The table entries are well-formed characteristics of the bag.** -/
theorem tables_wf {adj : Adj} {k : ℕ} : ∀ {nt : NT}, nt.Good adj → ∀ c ∈ tables adj k nt,
    CT.Wf nt.bag (k + 1) c
  | .leaf, _, c, hc => by
    simp only [tables, List.mem_singleton] at hc
    subst hc
    exact wf_start _
  | .forget x c, hg, q, hq => by
    simp only [tables, forgetTable, List.mem_dedup, List.mem_map] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    exact CT.forgetC_wf (tables_wf hg.2 q0 hq0)
  | .join a b, hg, q, hq => by
    have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
    obtain ⟨hab, -, hga, hgb, -⟩ := hg'
    simp only [tables, joinTable, List.mem_dedup, List.mem_flatMap] at hq
    obtain ⟨ca, hca, cb, hcb, hq⟩ := hq
    have h1 := tables_wf hga ca hca
    have h2 := tables_wf hgb cb hcb
    rw [← hab] at h2
    exact CT.joinC_wf h1 h2 hq
  | .intro v c, hg, q, hq => by
    obtain ⟨hvB, -, -, hgc⟩ := hg
    simp only [tables, introTable, List.mem_dedup, List.mem_flatMap] at hq
    obtain ⟨q0, hq0, hq⟩ := hq
    exact CT.introC_wf hvB (tables_wf hgc q0 hq0) hq

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.Tables` -/

section

/-!
# Size bounds (P1), part 4: table sizes, with the intermediate (pre-`dedup`) lists

`x := k + 2`.  For a good nice tree `nt` all of whose bags have at most `k + 2` vertices:

* `tables_length_le_pow`  : `|tables adj k nt| ≤ 2^(96 x^3)` (`tables` is duplicate-free, so this is the counting bound);
* `introC_length_le`     : `|introC (k+1) v N t| ≤ 2^(64 (b + k + 3)^3)` for `t ∈ tables adj k c`, `b = |c.bag|`;
* `forgetTable_pre_le`, `introTable_pre_le`, `joinTable_pre_le` : the lists *before* `dedup` are at most `2^(2000 x^3)`
  (the quadratic `dedup` then costs at most `2^(4000 x^3)` comparisons).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem NT.width_join_left {a b : NT} {w : ℕ} (h : (NT.join a b).toRT.Width w) : a.toRT.Width w := by
  intro X hX
  exact h X (by simp [NT.toRT, RT.bags, RT.bagsL, hX])

theorem joinC_length_le_k {k : ℕ} {B : Finset ℕ} {a b : CT} (hB : B.card ≤ k + 2) (ha : a.Wf B (k + 1))
    (hb : b.Wf B (k + 1)) : (joinC (k + 1) a b).length ≤ 2 ^ (432 * (k + 2) ^ 3) := by
  refine le_trans (joinC_length_le ha hb) (Nat.pow_le_pow_right (by norm_num) ?_)
  have h1 : B.card + (k + 1) + 2 ≤ 3 * (k + 2) := by omega
  have h2 : (B.card + (k + 1) + 2) ^ 3 ≤ (3 * (k + 2)) ^ 3 := Nat.pow_le_pow_left h1 3
  calc 16 * (B.card + (k + 1) + 2) ^ 3 ≤ 16 * (3 * (k + 2)) ^ 3 := Nat.mul_le_mul_left _ h2
    _ = 432 * (k + 2) ^ 3 := by ring

end Lax689794Proofs.Chars

end

end SourceModule63

-- Lax689794Proofs.Size.Cells
section SourceModule64

/-!
# Size bounds (P1), part 6: the size of a characteristic (its cons-tree)

`CT.vsz` is the number of cells of the cons-tree view of a characteristic used by the machine
(`encCT (node S y ks) = cons (list S) (cons (list y) (list of kids))`, a list of length `n` having `2n + 1` cells).
`RB b Y t` says every run has a label of at most `b` vertices and a sequence of at most `Y` entries; then
`vsz t + 1 ≤ count t · (2b + 2Y + 6)` (`vsz_le`).  A `Wf B kmax` characteristic has `count ≤ (2|B|+2)^2`, `Y = 2 kmax + 1`,
so its size is `≤ (2|B|+2)^2 (2|B| + 4 kmax + 8)`, a polynomial in `k` (`Wf.vsz_le`, `tables_vsz_le`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

mutual
/-- Number of cells of the cons-tree view of a characteristic (mirrors `Val.size (encCT t)` of `Machine.lean`). -/
def vsz : CT → ℕ
  | node S y ks => (2 * S.card + 1) + ((2 * y.length + 1) + vszL ks + 1) + 1
def vszL : List CT → ℕ
  | [] => 1
  | k :: ks => vsz k + vszL ks + 1
end

mutual
/-- Every run has at most `b` label vertices and at most `Y` sequence entries. -/
def RB (b Y : ℕ) : CT → Prop
  | node S y ks => S.card ≤ b ∧ y.length ≤ Y ∧ RBL b Y ks
def RBL (b Y : ℕ) : List CT → Prop
  | [] => True
  | k :: ks => RB b Y k ∧ RBL b Y ks
end

theorem RBL_iff {b Y : ℕ} : ∀ {ks : List CT}, RBL b Y ks ↔ ∀ k ∈ ks, RB b Y k
  | [] => by simp [RBL]
  | k :: ks => by simp [RBL, RBL_iff (ks := ks)]

theorem RB.kids {b Y : ℕ} {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : RB b Y (node S y ks)) :
    ∀ k ∈ ks, RB b Y k := RBL_iff.1 h.2.2

theorem RB.of_good {B : Finset ℕ} {kmax : ℕ} : ∀ {t : CT}, Good B t → maxEntry t ≤ kmax →
    RB B.card (2 * kmax + 1) t := by
  intro t
  induction t using CT.ind with
  | h S y ks ih =>
    intro hg hm
    obtain ⟨hgk, hmk⟩ := kids_good hg hm
    refine ⟨Finset.card_le_card hg.label_sub, y_length_le hg hm, RBL_iff.2 fun k hk => ih k hk (hgk k hk) (hmk k hk)⟩

theorem vsz_le {b Y : ℕ} : ∀ {t : CT}, RB b Y t → t.vsz + 1 ≤ count t * (2 * b + 2 * Y + 6) := by
  intro t
  induction t using CT.ind with
  | h S y ks ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := h
    have hk : ∀ k ∈ ks, RB b Y k := RBL_iff.1 h3
    have hL : ∀ ks' : List CT, (∀ k ∈ ks', RB b Y k) → (∀ k ∈ ks', k.vsz + 1 ≤ count k * (2 * b + 2 * Y + 6)) →
        vszL ks' ≤ 1 + countL ks' * (2 * b + 2 * Y + 6) := by
      intro ks'
      induction ks' with
      | nil => intro _ _; simp [vszL, countL]
      | cons k ks'' ihl =>
        intro hh1 hh2
        have := ihl (fun k' hk' => hh1 k' (List.mem_cons_of_mem _ hk'))
          (fun k' hk' => hh2 k' (List.mem_cons_of_mem _ hk'))
        have h0 := hh2 k (by simp)
        simp only [vszL, countL]
        nlinarith
    have := hL ks hk (fun k hk' => ih k hk' (hk k hk'))
    simp only [vsz, count]
    nlinarith

theorem count_mul_le {b Y : ℕ} {t : CT} (h : RB b Y t) : t.vsz ≤ count t * (2 * b + 2 * Y + 6) := by
  have := vsz_le h; omega

/-- **The size of a well-formed characteristic.** -/
theorem Wf.vsz_le {B : Finset ℕ} {kmax : ℕ} {t : CT} (h : Wf B kmax t) :
    t.vsz ≤ runBound B.card * (2 * B.card + 2 * (2 * kmax + 1) + 6) :=
  le_trans (count_mul_le (RB.of_good h.good h.bounded)) (Nat.mul_le_mul_right _ h.count_le)

theorem runBound_mul_le (k : ℕ) : runBound (k + 2) * (2 * (k + 2) + 2 * (2 * (k + 1) + 1) + 6) ≤ 128 * (k + 2) ^ 3 := by
  unfold runBound
  nlinarith [Nat.zero_le k, sq_nonneg k]

/-- The size of every entry of every table is `≤ 128 (k+2)^3` (bags have at most `k + 2` vertices). -/
theorem tables_vsz_le {adj : Adj} {k : ℕ} {nt : NT} (hg : nt.Good adj) (hw : nt.toRT.Width (k + 1)) :
    ∀ c ∈ tables adj k nt, c.vsz ≤ 128 * (k + 2) ^ 3 := by
  intro c hc
  have hB : nt.bag.card ≤ k + 2 := bag_card_le_of_width hw
  have h := (tables_wf hg c hc).vsz_le
  refine le_trans h (le_trans ?_ (runBound_mul_le k))
  have h1 : runBound nt.bag.card ≤ runBound (k + 2) := by
    unfold runBound; exact Nat.mul_le_mul (by omega) (by omega)
  exact Nat.mul_le_mul h1 (by omega)

end CT

end Lax689794Proofs.Chars

end SourceModule64

-- Lax689794Proofs.Size.PlanSize
section SourceModule65

/-!
# Size bounds (P1), part 12: the size of the (un-normalised) results of `introPlans`

If every run of `t` has at most `b` label vertices and at most `Y ≥ 1` sequence entries then every result `r` of
`introPlans v N t` satisfies `RB (b+1) Y r` and `count r ≤ 2·count t + b + 4`, hence
`vsz r + 1 ≤ (2·count t + b + 4)(2b + 2Y + 8)` (`introPlans_vsz_le`).  This is the size of the input of the `norm` call
inside `introC`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

theorem RB.mono {b b' Y Y' : ℕ} (hb : b ≤ b') (hY : Y ≤ Y') : ∀ {t : CT}, RB b Y t → RB b' Y' t := by
  intro t
  induction t using CT.ind with
  | h S y ks ih =>
    intro h
    exact ⟨le_trans h.1 hb, le_trans h.2.1 hY, RBL_iff.2 fun k hk => ih k hk (h.kids k hk)⟩

/-! ## chains -/

/-! ## region plans -/

/-! ## the size of the plans themselves -/

end CT

end Lax689794Proofs.Chars

end SourceModule65

-- Lax689794Proofs.Fun.ToValAlgSize
section SourceModule67

/-!
# the size bridge — `sz` and `mx` of the algorithm's data types

* **exact cell counts**: `sz c = c.vsz` (`CT`), `sz t = rvsz t` (`RT`), `sz nt = 4·nt.inner + 1` (`NT`), hence
  `2·nt.size ≤ sz nt + 1` and `sz nt + 3 ≤ 4·nt.size`; `sz w + 3 ≤ 8·CT.wsz w` for region plans;
* **lower bounds** in terms of the node counts (`count c ≤ sz c`, `t.size ≤ sz t`, `nt.size ≤ sz nt`);
* **P1 consequences in cell form** (`Wf.sz_le`, `tables_sz_le`, `sz_tables_le`, `extract_sz_le`);
* **`mx`** (largest natural in the view): `mx c ≤ M ↔ (all vertices ≤ M) ∧ maxEntry ≤ M`, `mx t ≤ M ↔ all vertices ≤ M`,
  and for `NT` the vertices mentioned by `intro`/`forget` plus the constructor tags `≤ 3`.
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## generic -/

/-! ## `CT` -/

theorem sz_ct_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    sz (CT.node S y ks) = sz S + (sz y + sz ks + 1) + 1 := by
  simp only [sz, toVal_ct, Val.size]

theorem sz_ctl_of (ks : List CT) (h : ∀ k ∈ ks, sz k = k.vsz) : sz ks = CT.vszL ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [sz_cons, h k (by simp), ih (fun k hk => h k (by simp [hk]))]
    simp [CT.vszL]

/-- **`sz` of a characteristic is P1's cell count `CT.vsz`.** -/
theorem sz_ct_eq (c : CT) : sz c = c.vsz := by
  induction c using CT.ind with
  | h S y ks ih =>
    rw [sz_ct_node, sz_finset, sz_list_nat, sz_ctl_of ks ih]
    simp only [CT.vsz]

theorem count_le_sz (c : CT) : c.count ≤ sz c := by
  have hL : ∀ ks : List CT, (∀ k ∈ ks, k.count ≤ sz k) → CT.countL ks ≤ sz ks := by
    intro ks
    induction ks with
    | nil => intro _; simp [CT.countL]
    | cons k ks ih =>
      intro h
      have := h k (by simp)
      have := ih (fun k hk => h k (by simp [hk]))
      rw [sz_cons]; simp only [CT.countL]; omega
  induction c using CT.ind with
  | h S y ks ih =>
    have := hL ks ih
    rw [sz_ct_node]; simp only [CT.count]
    have := sz_pos S; have := sz_pos y
    omega

/-- Cell form of `Wf.vsz_le`. -/
theorem CT.Wf.sz_le {B : Finset ℕ} {kmax : ℕ} {t : CT} (h : t.Wf B kmax) :
    sz t ≤ CT.runBound B.card * (2 * B.card + 2 * (2 * kmax + 1) + 6) := by
  rw [sz_ct_eq]; exact h.vsz_le

/-- Cell form of `tables_vsz_le`: every entry of every table has at most `128 (k+2)^3` cells. -/
theorem tables_sz_le {adj : Adj} {k : ℕ} {nt : NT} (hg : nt.Good adj) (hw : nt.toRT.Width (k + 1)) :
    ∀ c ∈ tables adj k nt, sz c ≤ 128 * (k + 2) ^ 3 := by
  intro c hc; rw [sz_ct_eq]; exact CT.tables_vsz_le hg hw c hc

/-! ## `RT` -/

theorem sz_rt_node (X : Finset ℕ) (ks : List RT) : sz (RT.node X ks) = sz X + sz ks + 1 := by
  simp only [sz, toVal_rt, Val.size]

theorem size_le_sz (t : RT) : t.size ≤ sz t := by
  have hL : ∀ ks : List RT, (∀ k ∈ ks, k.size ≤ sz k) → RT.sizeL ks ≤ sz ks := by
    intro ks
    induction ks with
    | nil => intro _; simp [RT.sizeL]
    | cons k ks ih =>
      intro h
      have := h k (by simp)
      have := ih (fun k hk => h k (by simp [hk]))
      rw [sz_cons]; simp only [RT.sizeL]; omega
  induction t using RT.ind with
  | h X ks ih =>
    have := hL ks ih
    rw [sz_rt_node]; simp only [RT.size]
    have := sz_pos X
    omega

/-! ## `NT` -/

/-! ## region plans (`CT.wsz` of P1) -/

theorem sz_cnode (b : Finset ℕ) (j : List RT) : sz (CNode.mk b j) = sz b + sz j + 1 := by
  simp only [sz, toVal_cnode, Val.size]

theorem sz_ar (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    sz (AR.run S c ks) = sz S + (sz c + sz ks + 1) + 1 := by
  simp only [sz, toVal_ar, Val.size]

/-! ## `mx` -/

end Lax689794Proofs.Fun

end SourceModule67

-- Lax689794Proofs.Fun.E2
section SourceModule68

/-! ### `Lax689794Proofs.Fun.E2Defs` -/

section

/-!
# E2: the table `e2Tbl` (ids `160 … 255`) — `norm`, `forgetC`, `joinC`, `domCB` as F-functions

Ids:

| id | function | arguments |
|---|---|---|
| 160 `fVerts` | `CT.verts` | `[c]` |
| 161 `fVertsL` | `CT.vertsL` | `[ks]` |
| 162 `fKeyLe` | `decide (key S a ≤ key S b)` | `[S, a, b]` |
| 163 `fSortKids` | `CT.sortKids` | `[S, ks]` |
| 164 `fKeep` | `CT.keep` | `[S, k]` |
| 165 `fNormNode` | `CT.normF`-shaped `normNode` on the *filtered/normalised* kids | `[S, y, ks]` |
| 166 `fNorm` | `CT.norm` | `[c]` |
| 167 `fNormC` | `norm` with a dummy context (calling convention of `map`) | `[ctx, c]` |
| 168 `fRelE` | `CT.relabel (·.erase x)` (also usable as a `map` callee) | `[x, c]` |
| 169 `fForgetC` | `CT.forgetC` | `[x, c]` |
| 170 `fSubC` | `e - c` (`map` callee) | `[c, e]` |
| 171 `fSubMap` | `d.map (· - c)` (`map` callee) | `[c, d]` |
| 172 `fLeK` | `decide (e ≤ kmax)` | `[kmax, e]` |
| 173 `fAllLe` | `d.all (· ≤ kmax)` | `[kmax, d]` |
| 174 `fJoinYs` | the list `ys` of `joinC` | `[S, kmax, y, y']` |
| 175 `fMkNode` | `node S d kk` (`map` callee, context `(S, kk)`) | `[(S, kk), d]` |
| 176 `fMapKK` | `ys.map (node S · kk)` (`flatMap` callee, context `(S, ys)`) | `[(S, ys), kk]` |
| 177 `fJoinC` | `CT.joinC` | `[kmax, a, b]` |
| 178 `fJoinKids` | `CT.joinKids` | `[kmax, ks, ks']` |
| 179 `fConsTo` | `c :: l` | `[c, l]` |
| 180 `fConsAll` | `rest.map (c :: ·)` (`flatMap` callee, context `rest`) | `[rest, c]` |
| 181 `fDomC` | `CT.domCB` | `[a, b]` |
| 182 `fDomCL` | `CT.domCBL` | `[ks, ks']` |

The function `ringTypList` (E1) is called through an id `rid` that the assembler chooses (`e2Tbl rid`).
-/

namespace Lax689794Proofs.Fun

namespace E2

open Lib1

theorem ext_lib (rid : ℕ) : Lib.Δ ⊑ e2Δ rid := Ext.layer (e2Tbl rid) (fun _ _ h => Lib.Δ_lt h)

theorem Δ_keyLe (rid : ℕ) : e2Δ rid fKeyLe = some keyLeTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fKeyLe by decide)]; rfl

theorem Δ_domC (rid : ℕ) : e2Δ rid fDomC = some domCTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fDomC by decide)]; rfl

theorem Δ_domCL (rid : ℕ) : e2Δ rid fDomCL = some domCLTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fDomCL by decide)]; rfl

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2Base` -/

section

/-!
# arithmetic of tree recursions, size lemmas, `verts`, `keyLe`, `sortKids`

* `wt c = 2·count c - 1`; `tree_step` : the potential argument that turns a per-node cost `C·(m+1)·s^e`
  (`m` = number of kids) into the whole-tree bound `C·wt c·s^e ≤ 2C·count·s^e`;
* `card_verts_le : |verts c| ≤ sz c`, `sz_relE_le`, `sz_norm_le`;
* `verts_runs`, `keyLe_runs`, `sortKids_runs`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E2

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lib1

/-! ## potentials -/

def wt (c : CT) : ℕ := 2 * c.count - 1

theorem count_ge_one (c : CT) : 1 ≤ c.count := by cases c; simp only [count]; omega

theorem wt_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) : wt (node S y ks) = 2 * countL ks + 1 := by
  simp [wt, count]; omega

theorem sum_wt : ∀ ks : List CT, (ks.map wt).sum + ks.length = 2 * countL ks
  | [] => by simp [countL]
  | k :: ks => by
    have h := sum_wt ks
    have h1 := count_ge_one k
    simp only [List.map_cons, List.sum_cons, List.length_cons, countL, wt]
    omega

theorem sum_le_aux {α : Type} (l : List α) (u : α → ℕ) (C e sc : ℕ) (wf : α → ℕ)
    (h : ∀ a ∈ l, u a ≤ sc) :
    (l.map (fun a => C * wf a * (u a) ^ e)).sum ≤ C * sc ^ e * (l.map wf).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 : u a ^ e ≤ sc ^ e := Nat.pow_le_pow_left (h a (List.mem_cons_self ..)) e
    simp only [List.map_cons, List.sum_cons]
    have h3 : C * wf a * u a ^ e ≤ C * sc ^ e * wf a := by
      calc C * wf a * u a ^ e = C * (wf a) * u a ^ e := rfl
        _ ≤ C * wf a * sc ^ e := Nat.mul_le_mul_left _ h2
        _ = C * sc ^ e * wf a := by ring
    nlinarith

/-- The potential argument: kids' bounds `C·wt k·(u k)^e` plus the local `C·(m+1)·sc^e` fit in `C·wt c·sc^e`. -/
theorem tree_step (ks : List CT) (u : CT → ℕ) (C e sc : ℕ) (h : ∀ k ∈ ks, u k ≤ sc) :
    (ks.map (fun k => C * wt k * (u k) ^ e)).sum + C * (ks.length + 1) * sc ^ e ≤
      C * (2 * countL ks + 1) * sc ^ e := by
  have h1 := sum_le_aux ks u C e sc wt h
  have h2 := sum_wt ks
  have h3 : C * sc ^ e * (ks.map wt).sum + C * (ks.length + 1) * sc ^ e = C * (2 * countL ks + 1) * sc ^ e := by
    rw [← h2]; ring
  omega

/-! ## sizes -/

theorem sz_finset_card (S : Finset ℕ) : S.card ≤ sz S := by rw [sz_finset]; omega

theorem sz_ct_node' (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    sz (node S y ks) = sz S + sz y + sz ks + 2 := by rw [sz_ct_node]; omega

theorem card_vertsL_le (ks : List CT) (h : ∀ k ∈ ks, (verts k).card ≤ sz k) : (vertsL ks).card ≤ sz ks := by
  induction ks with
  | nil => simp [vertsL]
  | cons k ks ih =>
    have h1 := h k (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [sz_cons]
    simp only [vertsL]
    have := Finset.card_union_le (verts k) (vertsL ks)
    omega

theorem card_verts_le (c : CT) : (verts c).card ≤ sz c := by
  induction c using CT.ind with
  | h S y ks ih =>
    have h1 := card_vertsL_le ks ih
    have h2 := Finset.card_union_le S (vertsL ks)
    have h3 := sz_finset_card S
    rw [sz_ct_node']
    have : verts (node S y ks) = S ∪ vertsL ks := rfl
    rw [this]
    have := sz_pos y
    omega

theorem sz_le_of_mem_kids {k : CT} {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : k ∈ ks) :
    sz k < sz (node S y ks) := by
  have := sz_le_of_mem h
  rw [sz_ct_node']
  have := sz_pos S; have := sz_pos y
  omega

theorem sz_S_le (S : Finset ℕ) (y : List ℕ) (ks : List CT) : sz S < sz (node S y ks) := by
  rw [sz_ct_node']; have := sz_pos y; have := sz_pos ks; omega

theorem sz_ks_le (S : Finset ℕ) (y : List ℕ) (ks : List CT) : sz ks < sz (node S y ks) := by
  rw [sz_ct_node']; have := sz_pos S; have := sz_pos y; omega

/-! ## `Ext` plumbing -/

section ext

variable {rid : ℕ} {Δ' : ℕ → Option Tm}

theorem ext1 (hΔ : e2Δ rid ⊑ Δ') : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 (Ext.trans (ext_lib rid) hΔ)

theorem ext3 (hΔ : e2Δ rid ⊑ Δ') : Lib3.Δ ⊑ Δ' := Ext.trans Lib.ext3 (Ext.trans (ext_lib rid) hΔ)

end ext

/-! ## `verts` -/

/-! ## `keyLe`, `sortKids` -/

theorem finset_shape (T : Finset ℕ) :
    (T = ∅ ∧ toVal T = Val.nat 0 ∧ T.min = ⊤) ∨
    (∃ m r, toVal T = Val.cons (Val.nat m) r ∧ T.min = (m : WithTop ℕ)) := by
  by_cases h : T = ∅
  · subst h; left; simp
  · right
    have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 h
    have hcard : 0 < (T.sort (· ≤ ·)).length := by
      rw [Finset.length_sort]; exact Finset.card_pos.2 hne
    have h0 := @Finset.min'_eq_sorted_zero _ _ T hne
    have h1 := Finset.coe_min' hne
    generalize hs : T.sort (· ≤ ·) = l at hcard
    cases l with
    | nil => simp at hcard
    | cons m r =>
      refine ⟨m, toVal r, ?_, ?_⟩
      · rw [toVal_finset, hs]; rfl
      · rw [← h1, h0]
        simp [hs]

section key

variable {rid : ℕ} {Δ' : ℕ → Option Tm} (hΔ : e2Δ rid ⊑ Δ') (B : ℕ)

include hΔ

theorem keyLe_runs (S : Finset ℕ) (a b : CT) (s : ℕ) (hS : sz S ≤ s) (ha : sz a ≤ s) (hb : sz b ≤ s)
    (hB : 1000 * (s + 1) ^ 2 + 100 < B) :
    Runs Δ' B fKeyLe [toVal S, toVal a, toVal b] (toVal (decide (key S a ≤ key S b))) (1000 * (s + 1) ^ 2) := by
  have hsq : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hva := verts_runs_le hΔ B a s ha (by omega)
  have hvb := verts_runs_le hΔ B b s hb (by omega)
  have hda := Lib3.sdiff_runs (ext3 hΔ) B (verts a) S
  have hdb := Lib3.sdiff_runs (ext3 hΔ) B (verts b) S
  have ca := card_verts_le a
  have cb := card_verts_le b
  have cS := sz_finset_card S
  have hda' : Runs Δ' B Lib3.fDiffS [toVal (verts a), toVal S] (toVal (verts a \ S)) (60 * (2 * s) + 20) :=
    hda.mono (by omega)
  have hdb' : Runs Δ' B Lib3.fDiffS [toVal (verts b), toVal S] (toVal (verts b \ S)) (60 * (2 * s) + 20) :=
    hdb.mono (by omega)
  clear hda hdb
  refine Runs.mk (hΔ _ _ (Δ_keyLe rid)) ?_
  rcases finset_shape (verts a \ S) with ⟨he1, hv1, hm1⟩ | ⟨m1, r1, hv1, hm1⟩ <;>
  rcases finset_shape (verts b \ S) with ⟨he2, hv2, hm2⟩ | ⟨m2, r2, hv2, hm2⟩ <;>
  rw [hv1] at hda' <;> rw [hv2] at hdb'
  · have : decide (key S a ≤ key S b) = true := by simp [key, hm1, hm2]
    rw [this]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs21305_1 ?hrun21305_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply Runs.evle ?hargs21305_3 ?hrun21305_3);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => assumption);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.letE; apply Runs.evle ?hargs21305_15 ?hrun21305_15;
       (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply Runs.evle ?hargs21305_17 ?hrun21305_17);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => assumption);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit;
       omega; rfl)
    · nlinarith
  · have : decide (key S a ≤ key S b) = false := by simp [key, hm1, hm2]
    rw [this]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs21439_1 ?hrun21439_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply Runs.evle ?hargs21439_3 ?hrun21439_3);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => assumption);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.letE; apply Runs.evle ?hargs21439_15 ?hrun21439_15;
       (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply Runs.evle ?hargs21439_17 ?hrun21439_17);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => assumption);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · nlinarith
  · have : decide (key S a ≤ key S b) = true := by simp [key, hm1, hm2]
    rw [this]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs21572_1 ?hrun21572_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply Runs.evle ?hargs21572_3 ?hrun21572_3);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => assumption);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.letE; apply Runs.evle ?hargs21572_15 ?hrun21572_15;
       (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply Runs.evle ?hargs21572_17 ?hrun21572_17);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => assumption);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit;
       omega; rfl)
    · nlinarith
  · by_cases hle : m1 ≤ m2
    · have : decide (key S a ≤ key S b) = true := by simp [key, hm1, hm2, hle]
      rw [this]
      have h' : ¬ m2 < m1 := by omega
      apply EvLe.mono
      · (apply EvLe.letE; apply Runs.evle ?hargs21787_1 ?hrun21787_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply Runs.evle ?hargs21787_3 ?hrun21787_3);
         (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => assumption);
         (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
         apply EvLe.letE; apply Runs.evle ?hargs21787_15 ?hrun21787_15;
         (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply Runs.evle ?hargs21787_17 ?hrun21787_17);
         (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => assumption);
         (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
         apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.sub; apply EvLe.lit;
         (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; simp [ * ])
      · nlinarith
    · have : decide (key S a ≤ key S b) = false := by simp [key, hm1, hm2, hle]
      rw [this]
      have h' : m2 < m1 := by omega
      apply EvLe.mono
      · (apply EvLe.letE; apply Runs.evle ?hargs21972_1 ?hrun21972_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply Runs.evle ?hargs21972_3 ?hrun21972_3);
         (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => assumption);
         (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
         apply EvLe.letE; apply Runs.evle ?hargs21972_15 ?hrun21972_15;
         (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply Runs.evle ?hargs21972_17 ?hrun21972_17);
         (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => assumption);
         (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
         apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.sub; apply EvLe.lit;
         (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; simp [ * ])
      · nlinarith

end key

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2Sz` -/

section

/-!
# sizes never grow under `norm`, `relabel (erase ·)`, `filter`, `sort`, `typical`

`sz_norm_le : sz (norm c) ≤ sz c` and the same for `forgetC`.  These make the cost of `norm` and `forgetC` bounds in terms of
the *input* size only.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E2

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lax689794Proofs.Seq

theorem sz_filter_le {α : Type} [ToVal α] (p : α → Bool) : ∀ l : List α, sz (l.filter p) ≤ sz l
  | [] => by simp
  | a :: l => by
    have ih := sz_filter_le p l
    rw [List.filter_cons]
    split_ifs
    · rw [sz_cons, sz_cons]; omega
    · rw [sz_cons]; omega

theorem sz_map_le {α β : Type} [ToVal α] [ToVal β] (f : α → β) : ∀ l : List α,
    (∀ a ∈ l, sz (f a) ≤ sz a) → sz (l.map f) ≤ sz l
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have ih := sz_map_le f l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, sz_cons, sz_cons]; omega

theorem sz_perm {α : Type} [ToVal α] {l l' : List α} (h : l.Perm l') : sz l = sz l' := by
  rw [sz_list, sz_list, h.length_eq, (h.map sz).sum_eq]

theorem sz_take_le {α : Type} [ToVal α] (n : ℕ) : ∀ l : List α, sz (l.take n) ≤ sz l
  | [] => by simp
  | a :: l => by
    cases n with
    | zero => simp; have := sz_pos (a :: l); omega
    | succ n =>
      have ih := sz_take_le n l
      rw [List.take_succ_cons, sz_cons, sz_cons]; omega

theorem typical_length_le_length_aux (t : List ℕ) : ∀ (a : List ℕ),
    (a.foldl push t).length ≤ t.length + a.length
  | [] => by simp
  | y :: a => by
    have h := typical_length_le_length_aux (push t y) a
    have h2 : (push t y).length ≤ t.length + 1 := by
      simp only [push, List.length_append, List.length_singleton]
      have := E1A.length_cut_le t y; omega
    simp only [List.foldl_cons, List.length_cons]; omega

theorem typical_length_le_length (a : List ℕ) : (typical a).length ≤ a.length := by
  have := typical_length_le_length_aux [] a
  simpa [typical] using this

theorem sz_typical_le (a : List ℕ) : sz (typical a) ≤ sz a := by
  rw [sz_list_nat, sz_list_nat]
  have := typical_length_le_length a
  omega

theorem sz_mem_add_two {α : Type} [ToVal α] {a : α} {l : List α} (h : a ∈ l) : sz a + 2 ≤ sz l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [sz_cons]
    rcases List.mem_cons.1 h with rfl | h
    · have := sz_pos l; omega
    · have := ih h; have := sz_pos b; omega

theorem sz_norm_le : ∀ c : CT, sz (norm c) ≤ sz c := by
  intro c
  induction c using CT.ind with
  | h S y ks ih =>
    have hmap : sz (ks.map norm) ≤ sz ks := sz_map_le norm ks ih
    rw [norm_node']
    have hFsz := sz_filter_le (keep S) (ks.map norm)
    have hFmem : ∀ k ∈ (ks.map norm).filter (keep S), sz k + 2 ≤ sz ks := by
      intro k hk
      have hk' := (List.mem_filter.1 hk).1
      obtain ⟨k', hk'', rfl⟩ := List.mem_map.1 hk'
      have := sz_mem_add_two hk''
      have := ih k' hk''
      omega
    generalize (ks.map norm).filter (keep S) = F at hFsz hFmem
    have hy := sz_take_le 1 y
    have hp1 := sz_pos ks
    rw [sz_ct_node' S y ks]
    cases F with
    | nil =>
      rw [normF_nil, sz_ct_node']
      have : sz ([] : List CT) = 1 := rfl
      omega
    | cons k F' =>
      cases F' with
      | nil =>
        have hk := hFmem k (by simp)
        rw [normF_single]
        split_ifs with hS
        · obtain ⟨kS, ky, kks⟩ := k
          simp only [CT.S, CT.y, CT.kids]
          rw [sz_ct_node']
          have h1 := sz_typical_le (y ++ ky)
          have h2 := sz_append y ky
          rw [sz_ct_node'] at hk
          omega
        · rw [sz_ct_node']
          have : sz [k] = sz k + 2 := by rw [sz_cons]; rfl
          omega
      | cons k2 F'' =>
        rw [normF_ge2, sz_ct_node', sz_perm (sortKids_perm S _)]
        omega

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2Norm` -/

/-!
# `keep`, `normNode`, `norm` as F-functions

* `keep_runs`, `normNode_runs` (cost `3000 (m+1) (s+1)^4`, `m` = number of kids);
* `norm_runs_aux` : `Runs fNorm [toVal c] (toVal (norm c)) (3100 · wt c · (sz c + 1)^4)`, `wt c = 2 count c - 1`
  (the per-node local cost is charged through the potential `tree_step` of `E2Base`);
* `norm_runs` : cost `6200 (s + 1)^5` for `sz c ≤ s`, hypothesis `14000 (s+1)^5 < B`.
-/

/-! ### `Lax689794Proofs.Fun.E2Forget` -/

/-!
# `forgetC` as an F-function

`relE x c = relabel (·.erase x) c` (id 168, also the `map` callee of its own recursion) and `forgetC x c = norm (relE x c)`.
Cost `≤ 7000 (s + 1)^5` for `sz c ≤ s`.
-/

/-! ### `Lax689794Proofs.Fun.E2Join1` -/

/-!
# `joinC`, part 1 — Lean-level facts and the helpers (`subMap`, `allLe`, `joinYs`, `mapKK`, `consAll`)

Notation: `xb nb k = cbound nb k 1 = 2^(4(nb+k+2))` (so `cbound nb k m = (xb nb k)^m`);  `4^(2k+1) ≤ xb`, `k+1 ≤ xb`, `256 ≤ xb`.
-/

/-! ## Lean-level facts -/

/-! ## `Runs` helpers -/

/-! ### `Lax689794Proofs.Fun.E2Join2` -/

/-!
# `joinC` and `joinKids` as F-functions

Cost of `joinC kmax a b` for `Good B0 a`, `Good B0 b`, entries `≤ kmax`, `sz ≤ s`:

    Hb X R0 s a = 8000 (s+1) (X^3)^(count a) + count a · R0,     X = cbound |B0| kmax 1 = 2^(4(|B0|+kmax+2)),

where `R0` bounds the cost of one call of `ringTypList` on entries `≤ kmax` and length `≤ 2 kmax + 1`.
-/

/-! ### `Lax689794Proofs.Fun.E2Dom` -/

section

/-!
# `domCB` as an F-function (used by `realIntro` / `realJoin`)

`domCB a b` (`DomC`-decision).  Cost `C · wt a` with `C = 60·3^(2L) + 60 s + 300` when every run sequence of `a`, `b` has length `≤ L`
(`CT.RB s L`) and `sz ≤ s`; the exponential factor is `E1A.domB`'s (`60·3^(|y|+|y'|)`, as the Lean recursion).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E2

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lib1 Lax689794Proofs.Seq

section dom

variable {rid : ℕ} {Δ' : ℕ → Option Tm} (hΔ : e2Δ rid ⊑ Δ') (hE : E1A.Δ ⊑ Δ') (B : ℕ)

include hΔ hE

theorem domCL_runs_aux (Cc : ℕ) (hB1 : 1 < B) (ks : List CT) : ∀ ks' : List CT,
    (∀ k ∈ ks, ∀ k' ∈ ks', Runs Δ' B fDomC [toVal k, toVal k'] (toVal (domCB k k')) (Cc * wt k)) →
    Runs Δ' B fDomCL [toVal ks, toVal ks'] (toVal (domCBL ks ks'))
      ((ks.map (fun k => Cc * wt k)).sum + 20 * (ks.length + 1) + 10) := by
  induction ks with
  | nil =>
    intro ks' _
    refine Runs.mk (hΔ _ _ (Δ_domCL rid)) ?_
    cases ks' with
    | nil =>
      have : domCBL [] [] = true := rfl
      rw [this]
      simp only [toVal_nil, toVal_true]
      apply EvLe.mono
      · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
         apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
      · simp
    | cons k' ks' =>
      have : domCBL [] (k' :: ks') = false := rfl
      rw [this]
      simp only [toVal_nil, toVal_cons, toVal_false]
      apply EvLe.mono
      · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteF;
         apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.lit; omega; rfl)
      · simp
  | cons k ks ih =>
    intro ks' hf
    refine Runs.mk (hΔ _ _ (Δ_domCL rid)) ?_
    cases ks' with
    | nil =>
      have : domCBL (k :: ks) [] = false := rfl
      rw [this]
      simp only [toVal_nil, toVal_cons, toVal_false]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
      · simp
    | cons k' ks' =>
      have h1 := hf k (by simp) k' (by simp)
      have h2 := ih ks' (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      by_cases hd : domCB k k' = true
      · have : domCBL (k :: ks) (k' :: ks') = domCBL ks ks' := by simp [domCBL, hd]
        rw [this]
        simp only [hd] at h1
        simp only [toVal_cons]
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
           apply Runs.evle ?hargs74598_13 ?hrun74598_13; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
           apply Runs.evle ?hargs74598_25 ?hrun74598_25; (on_goal 4 => apply EvLL.cons);
           (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
           (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
           (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
           (on_goal 2 => rfl); (on_goal 2 => assumption))
        · simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith
      · have hd' : domCB k k' = false := by simpa using hd
        have : domCBL (k :: ks) (k' :: ks') = false := by simp [domCBL, hd']
        rw [this]
        simp only [hd'] at h1
        simp only [toVal_cons]
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply Runs.evle ?hargs74930_13 ?hrun74930_13; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
        · simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith [Nat.zero_le (List.map (fun k => Cc * wt k) ks).sum]

theorem domC_runs_aux (Cc D0 L s : ℕ) (hC : 30 * s + D0 + 100 ≤ Cc) (hB1 : 1000 < B)
    (hdom : ∀ y y' : List ℕ, y.length ≤ L → y'.length ≤ L →
      Runs Δ' B E1A.fDomB [toVal y, toVal y'] (toVal (domB y y')) D0) (a : CT) :
    ∀ b : CT, RB s L a → RB s L b → sz a ≤ s → sz b ≤ s →
    Runs Δ' B fDomC [toVal a, toVal b] (toVal (domCB a b)) (Cc * wt a) := by
  induction a using CT.ind with
  | h S y ks ih =>
    intro b hra hrb hsa hsb
    obtain ⟨S', y', ks'⟩ := b
    have hts := tree_step ks (fun _ => 0) Cc 0 0 (fun _ _ => le_refl _)
    simp only [pow_zero, mul_one] at hts
    have hwt := wt_node S y ks
    have hsS := sz_S_le S y ks
    have hm : ks.length ≤ s := by have := sz_ks_le S y ks; have := length_le_sz ks; omega
    have hlt : fDomCL < B := by show 182 < B; omega
    have hlt2 : E1A.fDomB < B := by show 135 < B; omega
    refine Runs.mk (hΔ _ _ (Δ_domC rid)) ?_
    by_cases hS : S = S'
    · subst hS
      have heq := Lib1.eqV_runs_typed (ext1 hΔ) B (by omega) S S true (by simp)
      have hmin := min_le_left (sz S) (sz S)
      have hd := hdom y y' hra.2.1 hrb.2.1
      cases hb : domB y y' with
      | false =>
        have : domCB (node S y ks) (node S y' ks') = false := by simp [domCB, hb]
        rw [this]
        rw [hb] at hd
        simp only [toVal_ct, toVal_false]
        apply EvLe.mono
        · (apply EvLe.iteT; apply Runs.evle ?hargs76450_1 ?hrun76450_1;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
           (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
           (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
           (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => assumption); simp; apply EvLe.iteF;
           apply Runs.evle ?hargs76450_14 ?hrun76450_14; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd);
           (on_goal 3 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
           (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd);
           (on_goal 6 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
        · rw [hwt]; nlinarith
      | true =>
        rw [hb] at hd
        have hL := domCL_runs_aux hΔ hE B Cc (by omega) ks ks' (fun k hk k' hk' =>
          ih k hk k' (RB.kids hra k hk) (RB.kids hrb k' hk')
            (by have := sz_le_of_mem_kids (S := S) (y := y) hk; omega)
            (by have := sz_le_of_mem_kids (S := S) (y := y') hk'; omega))
        have : domCB (node S y ks) (node S y' ks') = domCBL ks ks' := by simp [domCB, hb]
        rw [this]
        simp only [toVal_ct, toVal_true] at *
        apply EvLe.mono
        · (apply EvLe.iteT; apply Runs.evle ?hargs76998_1 ?hrun76998_1;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
           (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
           (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
           (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => assumption); simp; apply EvLe.iteT;
           apply Runs.evle ?hargs76998_14 ?hrun76998_14; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd);
           (on_goal 3 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
           (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd);
           (on_goal 6 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
           apply Runs.evle ?hargs76998_28 ?hrun76998_28; (on_goal 4 => apply EvLL.cons);
           (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.snd);
           (on_goal 2 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
           (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.snd);
           (on_goal 5 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 2 => rfl);
           (on_goal 2 => rfl); (on_goal 2 => assumption))
        · rw [hwt]; nlinarith
    · have : domCB (node S y ks) (node S' y' ks') = false := by simp [domCB, hS]
      rw [this]
      have heq := Lib1.eqV_runs_typed (ext1 hΔ) B (by omega) S S' false (by simp [hS])
      have hmin := min_le_left (sz S) (sz S')
      simp only [toVal_ct, toVal_false]
      apply EvLe.mono
      · (apply EvLe.iteF; apply Runs.evle ?hargs77332_1 ?hrun77332_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
      · rw [hwt]; nlinarith

/-- **`domCB` as an F-function**: cost `(30 s + 60·3^(2L) + 100) · 2 count a`, where `L` bounds the run sequences of both
characteristics (`CT.RB s L`, e.g. `RB.of_good` with `L = 2 kmax + 1`) and `sz ≤ s`. -/
theorem domC_runs (L s : ℕ) (a b : CT) (hla : RB s L a) (hlb : RB s L b) (hsa : sz a ≤ s) (hsb : sz b ≤ s)
    (hB : (30 * s + 60 * 3 ^ (2 * L) + 100) * (2 * count a) + 1000 < B) :
    Runs Δ' B fDomC [toVal a, toVal b] (toVal (domCB a b)) ((30 * s + 60 * 3 ^ (2 * L) + 100) * (2 * count a)) := by
  have hcnt := count_ge_one a
  have hP : 1 ≤ 3 ^ (2 * L) := Nat.one_le_pow _ _ (by omega)
  have hB1 : 1000 < B := by
    have : 100 ≤ (30 * s + 60 * 3 ^ (2 * L) + 100) * (2 * count a) := by nlinarith
    omega
  have h := domC_runs_aux hΔ hE B (30 * s + 60 * 3 ^ (2 * L) + 100) (60 * 3 ^ (2 * L)) L s le_rfl hB1
    (fun y y' hy hy' => (E1A.domB_runs hE B (by omega) (y.length + y'.length) y y' rfl).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))) a b hla hlb hsa hsb
  refine h.mono ?_
  have : wt a ≤ 2 * count a := by unfold wt; omega
  exact Nat.mul_le_mul_left _ this

end dom

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2` -/

section

/-!
# E2: the assembled interface — table `e2Tbl` (ids 160…182), concrete cost bounds with the E1 functions

`e2Tbl rid` (E2Defs) has the E2 functions; `rid` is the id of `ringTypList` in the assembled table.  With E1's table
(`E1.e1Tbl`, ids `128 … 157`, `ringTypList` at `E1C.fRingTypList = 152`) the combined table is `e12Tbl`.

**How the assembler uses this.**  Every theorem below is stated for an arbitrary table `Δ'` with `hΔ : e2Δ 152 ⊑ Δ'` and
`hE1 : E1.e1Δ ⊑ Δ'` (for the assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl (orElseΔ (e2Tbl 152) e3Tbl))`, obtain both by
`Ext.layer_mono (Ext.orElse_left …)` / `Ext.layer_mono (Ext.orElse_right (disj) …)`; `e2Tbl_disj_e1` is the disjointness fact).
The ids are `E2.fNorm = 166`, `E2.fForgetC = 169`, `E2.fJoinC = 177`, `E2.fJoinKids = 178`, `E2.fDomC = 181`, `E2.fKeyLe`, `E2.fSortKids`, `E2.fVerts`.

| Lean function | id | arguments | theorem | cost |
|---|---|---|---|---|
| `CT.norm` | `fNorm` | `[c]` | `norm_runs_e12` | `6200 (s+1)^5`, `sz c ≤ s` |
| `CT.forgetC` | `fForgetC` | `[x, c]` | `forgetC_runs_e12` | `7000 (s+1)^5` |
| `CT.joinC` | `fJoinC` | `[kmax, a, b]` | `joinC_runs_e12` | `14000 (s+1) 2^(48 (|B|+kmax+2)^3)` for `Wf B kmax a, b`, `sz ≤ s` |
| `CT.domCB` | `fDomC` | `[a, b]` | `domC_runs_e12` | `(30 s + 60·3^(2L) + 100)·2 count a`, run sequences `≤ L` |
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E2

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lib1 Lax689794Proofs.Seq

/-! ## the interface with `ringTypList` -/

/-! ## the pure-arithmetic bound on the `ringTypList` contribution -/

theorem sq_le_pow2 (m : ℕ) : (m + 1) ^ 2 ≤ 2 ^ (2 * m) := by
  have h : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  calc (m + 1) ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]

theorem f_lin (m : ℕ) : (2 * m + 2) ^ 2 ≤ 2 ^ (2 * m + 2) := by
  calc (2 * m + 2) ^ 2 = 4 * (m + 1) ^ 2 := by ring
    _ ≤ 4 * 2 ^ (2 * m) := Nat.mul_le_mul_left _ (sq_le_pow2 m)
    _ = 2 ^ (2 * m + 2) := by rw [pow_add]; ring

theorem f_four (k : ℕ) : (4 ^ (2 * k + 1) + 1) ^ 2 ≤ 2 ^ (8 * k + 6) := by
  have e : 4 ^ (2 * k + 1) = 2 ^ (4 * k + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  have h1 : 4 ^ (2 * k + 1) + 1 ≤ 2 ^ (4 * k + 3) := by
    have hA : 1 ≤ 4 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
    calc 4 ^ (2 * k + 1) + 1 ≤ 2 * 4 ^ (2 * k + 1) := by linarith
      _ = 2 ^ (4 * k + 3) := by rw [e, ← pow_succ']
  calc (4 ^ (2 * k + 1) + 1) ^ 2 ≤ (2 ^ (4 * k + 3)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (8 * k + 6) := by rw [← pow_mul]; congr 1; ring

theorem f_lin2 (k : ℕ) : (4 * k + 3) ^ 2 ≤ 2 ^ (2 * k + 4) := by
  have h1 : 4 * k + 3 ≤ 4 * 2 ^ k := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  calc (4 * k + 3) ^ 2 ≤ (4 * 2 ^ k) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (2 * k + 4) := by
      rw [mul_pow, ← pow_mul, show (4 : ℕ) ^ 2 = 2 ^ 4 by norm_num, ← pow_add]; congr 1; ring

theorem arr4 (A X1 X2 X3 : ℕ) : A * (6000 * X1 * X2 * X3) = 6000 * (A * X1 * X2 * X3) := by ring

theorem join_R0_bound (nb k : ℕ) : (2 * nb + 2) ^ 2 * R0k k ≤ 6000 * 2 ^ (48 * (nb + k + 2) ^ 3) := by
  have f1 := f_lin nb
  have f2 := f_lin k
  have f3 := f_four k
  have f4 := f_lin2 k
  unfold R0k
  rw [arr4]
  have h5 : (2 * nb + 2) ^ 2 * (2 * k + 2) ^ 2 * (4 ^ (2 * k + 1) + 1) ^ 2 * (4 * k + 3) ^ 2 ≤
      2 ^ (2 * nb + 2) * 2 ^ (2 * k + 2) * 2 ^ (8 * k + 6) * 2 ^ (2 * k + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1 f2) f3) f4
  have h6 : 2 ^ (2 * nb + 2) * 2 ^ (2 * k + 2) * 2 ^ (8 * k + 6) * 2 ^ (2 * k + 4) = 2 ^ (2 * nb + 12 * k + 14) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  have h7 : 2 * nb + 12 * k + 14 ≤ 48 * (nb + k + 2) ^ 3 := by
    have : nb + k + 2 ≤ (nb + k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have h8 : 2 ^ (2 * nb + 12 * k + 14) ≤ 2 ^ (48 * (nb + k + 2) ^ 3) := Nat.pow_le_pow_right (by norm_num) h7
  have h9 := le_trans (le_trans h5 (le_of_eq h6)) h8
  exact Nat.mul_le_mul_left 6000 h9

/-! ## the concrete statements -/

section concrete

variable {Δ' : ℕ → Option Tm} (hΔ : e2Δ E1C.fRingTypList ⊑ Δ') (hE1 : E1.e1Δ ⊑ Δ') (B : ℕ)

include hΔ hE1

theorem norm_runs_e12 (c : CT) (s : ℕ) (hc : sz c ≤ s) (hB : 14000 * (s + 1) ^ 5 < B) :
    Runs Δ' B fNorm [toVal c] (toVal (norm c)) (6200 * (s + 1) ^ 5) :=
  norm_runs hΔ (Ext.trans E1.extA hE1) B c s hc hB

theorem domC_runs_e12 (L s : ℕ) (a b : CT) (hla : RB s L a) (hlb : RB s L b) (hsa : sz a ≤ s) (hsb : sz b ≤ s)
    (hB : (30 * s + 60 * 3 ^ (2 * L) + 100) * (2 * count a) + 1000 < B) :
    Runs Δ' B fDomC [toVal a, toVal b] (toVal (domCB a b)) ((30 * s + 60 * 3 ^ (2 * L) + 100) * (2 * count a)) :=
  domC_runs hΔ (Ext.trans E1.extA hE1) B L s a b hla hlb hsa hsb hB

/-! ### the `Fits` forms: the hypothesis on `B` is `(cost + 2)^2 < B` (what `Fits B v cost` provides) -/

end concrete

end E2

end Lax689794Proofs.Fun

end

end SourceModule68

-- Lax689794Proofs.Fun.E5Inst
section SourceModule73

/-! ### `Lax689794Proofs.Fun.E5Util` -/

section

/-!
# generic arithmetic and size lemmas used by the E5 layers

* sums of per-element costs (`sum_map_le_mul`, `sum_map_const`);
* `sz` of `take / drop / filter / map / append / perm` of lists;
* powers `t ^ d` of `t = s + 1` as atoms (`pw_le`).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5

open ToVal

/-! ## sums -/

theorem sum_map_const {α : Type} (l : List α) (c : ℕ) : (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-! ## powers of `t = s + 1` -/

theorem le_pw {t : ℕ} (ht : 1 ≤ t) {d : ℕ} (hd : 1 ≤ d) : t ≤ t ^ d := by
  calc t = t ^ 1 := (pow_one t).symm
    _ ≤ t ^ d := Nat.pow_le_pow_right ht hd

theorem one_le_pw {t : ℕ} (ht : 1 ≤ t) (d : ℕ) : 1 ≤ t ^ d := Nat.one_le_pow _ _ ht

/-! ## sizes of list operations -/

theorem sz_filter_le' {α : Type} [ToVal α] (p : α → Bool) : ∀ l : List α, sz (l.filter p) ≤ sz l
  | [] => by simp
  | a :: l => by
    have ih := sz_filter_le' p l
    rw [List.filter_cons]
    split_ifs
    · rw [sz_cons, sz_cons]; omega
    · rw [sz_cons]; omega

theorem sz_map_le' {α β : Type} [ToVal α] [ToVal β] (f : α → β) : ∀ l : List α,
    (∀ a ∈ l, sz (f a) ≤ sz a) → sz (l.map f) ≤ sz l
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have ih := sz_map_le' f l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, sz_cons, sz_cons]; omega

theorem sz_append_le {α : Type} [ToVal α] (l₁ l₂ : List α) : sz (l₁ ++ l₂) ≤ sz l₁ + sz l₂ := by
  have := sz_append l₁ l₂; omega

theorem sz_perm' {α : Type} [ToVal α] {l l' : List α} (h : l.Perm l') : sz l = sz l' := by
  rw [sz_list, sz_list, h.length_eq, (h.map sz).sum_eq]

theorem sz_getD_le {α : Type} [ToVal α] (l : List α) (i : ℕ) (d : α) : sz (l.getD i d) ≤ sz l + sz d := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp [sz_cons]; omega
    | succ i => have := ih i; simp only [List.getD_cons_succ, sz_cons]; omega

theorem sz_finset_le_of_subset {S T : Finset ℕ} (h : S ⊆ T) : sz S ≤ sz T := by
  rw [sz_finset, sz_finset]; have := Finset.card_le_card h; omega

theorem sz_inter_le (S T : Finset ℕ) : sz (S ∩ T) ≤ sz S :=
  sz_finset_le_of_subset Finset.inter_subset_left

theorem sz_union_le (S T : Finset ℕ) : sz (S ∪ T) ≤ sz S + sz T := by
  rw [sz_finset, sz_finset, sz_finset]
  have := Finset.card_union_le S T
  omega

theorem card_le_sz (S : Finset ℕ) : S.card ≤ sz S := by rw [sz_finset]; omega

/-! ## `typical` does not lengthen -/

theorem typical_length_le_aux (t : List ℕ) : ∀ (a : List ℕ),
    (a.foldl Lax689794Proofs.Seq.push t).length ≤ t.length + a.length
  | [] => by simp
  | y :: a => by
    have h := typical_length_le_aux (Lax689794Proofs.Seq.push t y) a
    have h2 : (Lax689794Proofs.Seq.push t y).length ≤ t.length + 1 := by
      simp only [Lax689794Proofs.Seq.push, List.length_append, List.length_singleton]
      have := E1A.length_cut_le t y; omega
    simp only [List.foldl_cons, List.length_cons]; omega

theorem typical_length_le (a : List ℕ) : (Lax689794Proofs.Seq.typical a).length ≤ a.length := by
  have := typical_length_le_aux [] a
  simpa [Lax689794Proofs.Seq.typical] using this

/-! ## reaching the library / E1 from an extension of `e1Δ` -/

section plumbing

variable {Δ : ℕ → Option Tm}

theorem lib_of (hE : E1.e1Δ ⊑ Δ) : Lib.Δ ⊑ Δ := Ext.trans E1.extLib hE

theorem l1 (hE : E1.e1Δ ⊑ Δ) : Lib1.Δ ⊑ Δ := Ext.trans Lib.ext1 (lib_of hE)

theorem l2 (hE : E1.e1Δ ⊑ Δ) : Lib2.Δ ⊑ Δ := Ext.trans Lib.ext2 (lib_of hE)

theorem l3 (hE : E1.e1Δ ⊑ Δ) : Lib3.Δ ⊑ Δ := Ext.trans Lib.ext3 (lib_of hE)

theorem l4 (hE : E1.e1Δ ⊑ Δ) : Lib4.Δ ⊑ Δ := Ext.trans Lib.ext4 (lib_of hE)

theorem eA (hE : E1.e1Δ ⊑ Δ) : E1A.Δ ⊑ Δ := Ext.trans E1.extA hE

theorem eD (hE : E1.e1Δ ⊑ Δ) : E1D.Δ ⊑ Δ := Ext.trans E1.ext hE

end plumbing

/-- every id of `e1Δ` is `< 158` -/
theorem e1Δ_lt {f : ℕ} {b : Tm} (h : E1.e1Δ f = some b) : f < 158 := by
  unfold E1.e1Δ Lib.extend layerΔ at h
  by_cases h1 : 128 ≤ f
  · simp only [h1, if_true] at h; exact E1.e1Tbl_lt h
  · have := h1
    omega

end E5

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5Ext` -/

section

/-!
# the external functions E5 calls, as hypotheses

`E5` embeds `analyze … realJoin`; these call functions owned by other work packages:

| function | owner | id | shape of the hypothesis |
|---|---|---|---|
| `CT.norm` | E2 | `166` (`E5.idNorm`) | `Ext5.norm` : `Runs` for `sz c ≤ s`, cost `cNorm s`, plus `sz (norm c) ≤ sz c` |
| `decide (CT.key S a ≤ CT.key S b)` | E2 | `162` (`E5.idKeyLe`) | `Ext5.keyLe` |
| `CT.domCB` | E2 | `181` (`E5.idDomC`) | `Ext5.domC` (precondition `Ext5.PD`) |
| `CT.joinC` | E2 | `177` (`E5.idJoinC`) | `ExtJ` (precondition `PJ`, cost `cJ`) |
| `CT.introPlans` | E3 | passed at run time (first argument of `realIntro`) | `ExtIP` (precondition `PIP`, cost `cIP`) |

The E2 ids are those of the docstring table of `Fun/E2Defs.lean` (contract: the assembler must use them, or re-point
`E5.idNorm …`).  Every hypothesis has the same shape as the corresponding `E2`/`E3` theorem
(`E2.norm_runs`, `E2.keyLe_runs`, …): *for every `B` above the cost, the function runs within the cost*.  The cost functions
are abstract (`ℕ → ℕ` in the size bound `s`), so nothing here depends on the constants of E2/E3.
-/

namespace Lax689794Proofs.Fun

namespace E5

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The E2 functions used by `sortAR`, `RT.char`, `realIntro`, `realJoin`. -/
structure Ext5 (Δ' : ℕ → Option Tm) where
  cKey : ℕ → ℕ
  keyLe : ∀ (B s : ℕ) (S : Finset ℕ) (a b : CT), sz S ≤ s → sz a ≤ s → sz b ≤ s → cKey s < B →
    Runs Δ' B idKeyLe [toVal S, toVal a, toVal b] (toVal (decide (CT.key S a ≤ CT.key S b))) (cKey s)
  cNorm : ℕ → ℕ
  norm : ∀ (B s : ℕ) (c : CT), sz c ≤ s → cNorm s < B →
    Runs Δ' B idNorm [toVal c] (toVal (CT.norm c)) (cNorm s)
  norm_sz : ∀ c : CT, sz (CT.norm c) ≤ sz c
  /-- precondition of `domCB` (E2: run sequences of both arguments have length `≤ L`, `CT.RB`) -/
  PD : ℕ → CT → CT → Prop
  cDom : ℕ → ℕ
  domC : ∀ (B s : ℕ) (a b : CT), PD s a b → sz a ≤ s → sz b ≤ s → cDom s < B →
    Runs Δ' B idDomC [toVal a, toVal b] (toVal (CT.domCB a b)) (cDom s)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- `CT.joinC` (E2). -/
structure ExtJ (Δ' : ℕ → Option Tm) where
  PJ : ℕ → CT → CT → Prop
  cJ : ℕ → CT → CT → ℕ
  joinC : ∀ (B kmax : ℕ) (a b : CT), PJ kmax a b → cJ kmax a b < B →
    Runs Δ' B idJoinC [toVal kmax, toVal a, toVal b] (toVal (CT.joinC kmax a b)) (cJ kmax a b)

end E5

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5A` -/

section

/-!
# E5 (layer A): small helpers, `AR.char`, `AR.toRT`, `RT.prof`, `RT.char`

Ids `448 …`:

| id | function | arguments |
|---|---|---|
| 448 `fNthD` | `List.getD` | `[xs, i, d]` |
| 449 `fCards` | `ns.map (·.bag.card)` | `[ns]` |
| 450 `fCharAR` | `AR.char` | `[r]` |
| 451 `fCharARL` | `AR.charL` | `[ks]` |
| 452 `fChainToRT` | `AR.chainToRT` | `[ns, ks]` |
| 453 `fToRT` | `AR.toRT` | `[r]` |
| 454 `fToRTL` | `AR.toRTL` | `[ks]` |
| 455 `fProf` | `RT.prof B t` | `[B, t]` |
| 456 `fProfL` | `RT.profL B ks` | `[B, ks]` |
| 457 `fChar` | `RT.char B t` (calls `norm`, id `E5.idNorm`) | `[B, t]` |

Cost shape: every function has cost `κ · (#nodes) · (s+1)^d` where `s` bounds the sizes of the arguments.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5A

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5

/-! ## the terms -/

abbrev size : ℕ := 458

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 458 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h448 : 448 ≤ f := by omega
    simp only [h448, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := e1Δ_lt h; omega)

theorem Δ_cards : Δ fCards = some cardsTm := by simp [Δ, layerΔ_ge tbl (show 448 ≤ fCards by decide)]; rfl

theorem Δ_charAR : Δ fCharAR = some charARTm := by simp [Δ, layerΔ_ge tbl (show 448 ≤ fCharAR by decide)]; rfl

theorem Δ_charARL : Δ fCharARL = some charARLTm := by simp [Δ, layerΔ_ge tbl (show 448 ≤ fCharARL by decide)]; rfl

theorem Δ_chainToRT : Δ fChainToRT = some chainToRTTm := by
  simp [Δ, layerΔ_ge tbl (show 448 ≤ fChainToRT by decide)]; rfl

theorem Δ_toRT : Δ fToRT = some toRTTm := by simp [Δ, layerΔ_ge tbl (show 448 ≤ fToRT by decide)]; rfl

theorem Δ_toRTL : Δ fToRTL = some toRTLTm := by simp [Δ, layerΔ_ge tbl (show 448 ≤ fToRTL by decide)]; rfl

theorem Δ_prof : Δ fProf = some profTm := by simp [Δ, layerΔ_ge tbl (show 448 ≤ fProf by decide)]; rfl

theorem Δ_profL : Δ fProfL = some profLTm := by simp [Δ, layerΔ_ge tbl (show 448 ≤ fProfL by decide)]; rfl

theorem Δ_char : Δ fChar = some charTm := by simp [Δ, layerΔ_ge tbl (show 448 ≤ fChar by decide)]; rfl

/-! ## counting runs of an analysis -/

mutual
/-- number of runs -/
def cnt : AR → ℕ
  | .run _ _ ks => 1 + cntL ks
def cntL : List AR → ℕ
  | [] => 0
  | k :: ks => cnt k + cntL ks
end

theorem cnt_pos : ∀ r : AR, 1 ≤ cnt r
  | .run _ _ ks => by simp only [cnt]; omega

theorem length_le_cntL : ∀ ks : List AR, ks.length ≤ cntL ks
  | [] => by simp [cntL]
  | k :: ks => by
    have := length_le_cntL ks; have := cnt_pos k
    simp only [cntL, List.length_cons]; omega

theorem cnt_le_sz : ∀ r : AR, cnt r ≤ sz r := by
  have hL : ∀ ks : List AR, (∀ k ∈ ks, cnt k ≤ sz k) → cntL ks ≤ sz ks := by
    intro ks
    induction ks with
    | nil => intro _; simp [cntL]
    | cons k ks ih =>
      intro h
      have := h k (by simp)
      have := ih (fun k hk => h k (by simp [hk]))
      rw [sz_cons]; simp only [cntL]; omega
  intro r
  induction r using AR.ind with
  | h S c ks ih =>
    have := hL ks ih
    rw [sz_ar]; simp only [cnt]
    have := sz_pos S; have := sz_pos c
    omega

theorem sz_S_lt (S : Finset ℕ) (c : List CNode) (ks : List AR) : sz S < sz (AR.run S c ks) := by
  rw [sz_ar]; have := sz_pos c; have := sz_pos ks; omega

theorem sz_c_lt (S : Finset ℕ) (c : List CNode) (ks : List AR) : sz c < sz (AR.run S c ks) := by
  rw [sz_ar]; have := sz_pos S; have := sz_pos ks; omega

theorem sz_ks_lt (S : Finset ℕ) (c : List CNode) (ks : List AR) : sz ks < sz (AR.run S c ks) := by
  rw [sz_ar]; have := sz_pos S; have := sz_pos c; omega

/-- the number of nodes of a chain is at most its cell count (`2 |ns| + 1 ≤ sz ns`). -/
theorem sz_chain_ge : ∀ ns : List CNode, 4 * ns.length + 1 ≤ sz ns
  | [] => by simp
  | n :: ns => by
    have := sz_chain_ge ns
    obtain ⟨b, j⟩ := n
    rw [sz_cons, sz_cnode]
    have := sz_pos b; have := sz_pos j
    simp only [List.length_cons]; omega

theorem sz_rt_X_lt (X : Finset ℕ) (ks : List RT) : sz X < sz (RT.node X ks) := by
  rw [sz_rt_node]; have := sz_pos ks; omega

theorem sz_rt_ks_lt (X : Finset ℕ) (ks : List RT) : sz ks < sz (RT.node X ks) := by
  rw [sz_rt_node]; have := sz_pos X; omega

mutual
theorem sz_charAR_le_rec : ∀ r : AR, sz r.char ≤ sz r
  | .run S c ks => by
    have h1 := sz_charARL_le_rec ks
    have h2 := sz_chain_ge c
    have h3 := typical_length_le (c.map (fun n => n.bag.card))
    rw [List.length_map] at h3
    rw [sz_ar]
    simp only [AR.char, sz_ct_node, sz_list_nat, List.length_map]
    omega
theorem sz_charARL_le_rec : ∀ ks : List AR, sz (AR.charL ks) ≤ sz ks
  | [] => by simp [AR.charL]
  | k :: ks => by
    have h1 := sz_charAR_le_rec k
    have h2 := sz_charARL_le_rec ks
    simp only [AR.charL, sz_cons]; omega
end

theorem sz_charAR_le_pair : (type_of% @sz_charAR_le_rec) ∧ (type_of% @sz_charARL_le_rec) :=
  ⟨@sz_charAR_le_rec, @sz_charARL_le_rec⟩

theorem sz_charAR_le : type_of% @sz_charAR_le_rec := sz_charAR_le_pair.1

mutual
theorem sz_prof_le_rec (Bd : Finset ℕ) : ∀ t : RT, sz (t.prof Bd) ≤ sz t + 4 * t.size
  | .node X ks => by
    have h1 := sz_profL_le_rec Bd ks
    have h2 := sz_inter_le X Bd
    simp only [RT.prof, sz_ct_node, sz_rt_node, RT.size]
    have : sz [X.card] = 3 := by simp [sz_cons]
    rw [this]
    omega
theorem sz_profL_le_rec (Bd : Finset ℕ) : ∀ ks : List RT, sz (RT.profL Bd ks) ≤ sz ks + 4 * RT.sizeL ks
  | [] => by simp [RT.profL, RT.sizeL]
  | k :: ks => by
    have h1 := sz_prof_le_rec Bd k
    have h2 := sz_profL_le_rec Bd ks
    simp only [RT.profL, sz_cons, RT.sizeL]; omega
end

theorem sz_prof_le_pair : (type_of% @sz_prof_le_rec) ∧ (type_of% @sz_profL_le_rec) :=
  ⟨@sz_prof_le_rec, @sz_profL_le_rec⟩

theorem sz_prof_le : type_of% @sz_prof_le_rec := sz_prof_le_pair.1

theorem sz_prof_le5 (Bd : Finset ℕ) (t : RT) : sz (t.prof Bd) ≤ 5 * sz t := by
  have := sz_prof_le Bd t; have := size_le_sz t; omega

/-! ## the lemmas -/

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem cards_runs (ns : List CNode) (hB : 8 * sz ns + 20 < B) :
    Runs Δ' B fCards [toVal ns] (toVal (ns.map (fun n => n.bag.card))) (20 * sz ns + 8) := by
  induction ns with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_cards) ?_
    simp only [List.map_nil]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons n ns ih =>
    obtain ⟨b, j⟩ := n
    have hs : sz (CNode.mk b j :: ns) = sz b + sz j + 1 + sz ns + 1 := by rw [sz_cons, sz_cnode]
    have hb := card_le_sz b
    have h1 := Lib4.card_runs (l4 (Ext.trans extE1 hΔ)) B b (by omega)
    have h2 := ih (by omega)
    refine Runs.mk (hΔ _ _ Δ_cards) ?_
    simp only [List.map_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle ?hargs18857_7 ?hrun18857_7; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => assumption); apply Runs.evle ?hargs18857_15 ?hrun18857_15;
       (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.snd);
       (on_goal 2 => apply EvLe.var); (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · have := sz_pos j; rw [hs]; omega

mutual
theorem charAR_runs_rec (s : ℕ) (hB : 100 * (s + 1) < B) : ∀ r : AR, sz r ≤ s →
    Runs Δ' B fCharAR [toVal r] (toVal r.char) (400 * (s + 1) ^ 3 * cnt r)
  | .run S c ks, hs => by
    have hcs : sz c ≤ s := by have := sz_c_lt S c ks; omega
    have hks : sz ks ≤ s := by have := sz_ks_lt S c ks; omega
    have h1 := cards_runs hΔ B c (by omega)
    have h2 := E1A.typical_runs (eA (Ext.trans extE1 hΔ)) B (by omega) (c.map (fun n => n.bag.card))
    have h3 := charARL_runs_rec s hB ks hks
    have hlen : (c.map (fun n => n.bag.card)).length ≤ s := by
      have := sz_chain_ge c; rw [List.length_map]; omega
    have h4 : ((c.map (fun n => n.bag.card)).length + 1) ^ 3 ≤ (s + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h5 : ks.length ≤ s := by have := length_le_sz ks; omega
    have h6 : s + 1 ≤ (s + 1) ^ 3 := le_pw (by omega) (by omega)
    refine Runs.mk (hΔ _ _ Δ_charAR) ?_
    simp only [AR.char, toVal_ct, toVal_ar, cnt]
    apply EvLe.mono
    · (apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply Runs.evle ?hargs19899_4 ?hrun19899_4);
       (on_goal 6 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle ?hargs19899_6 ?hrun19899_6);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst);
       (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
       (on_goal 9 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => assumption);
       (on_goal 4 => exact EvLL.nil); (on_goal 4 => assumption);
       (on_goal 3 => apply Runs.evle ?hargs19899_16 ?hrun19899_16);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · generalize (s + 1) ^ 3 = T at *
      have e : 400 * T * (1 + cntL ks) = 400 * T + 400 * T * cntL ks := by ring
      rw [e]
      nlinarith
theorem charARL_runs_rec (s : ℕ) (hB : 100 * (s + 1) < B) : ∀ ks : List AR, sz ks ≤ s →
    Runs Δ' B fCharARL [toVal ks] (toVal (AR.charL ks)) (400 * (s + 1) ^ 3 * cntL ks + 20 * ks.length + 8)
  | [], hs => by
    refine Runs.mk (hΔ _ _ Δ_charARL) ?_
    simp only [AR.charL, cntL]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | k :: ks, hs => by
    have hk : sz k ≤ s := by have := sz_head_lt k ks; omega
    have hks : sz ks ≤ s := by have := sz_tail_lt k ks; omega
    have h1 := charAR_runs_rec s hB k hk
    have h2 := charARL_runs_rec s hB ks hks
    have h3 := cnt_pos k
    have h6 : s + 1 ≤ (s + 1) ^ 3 := le_pw (by omega) (by omega)
    refine Runs.mk (hΔ _ _ Δ_charARL) ?_
    simp only [AR.charL, cntL, toVal_cons, List.length_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle ?hargs20837_7 ?hrun20837_7; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption);
       apply Runs.evle ?hargs20837_14 ?hrun20837_14; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · generalize (s + 1) ^ 3 = T at *
      have e : 400 * T * (cnt k + cntL ks) = 400 * T * cnt k + 400 * T * cntL ks := by ring
      rw [e]
      nlinarith
end

end proofs

theorem charAR_runs_pair : (type_of% @charAR_runs_rec) ∧ (type_of% @charARL_runs_rec) :=
  ⟨@charAR_runs_rec, @charARL_runs_rec⟩

theorem charAR_runs : type_of% @charAR_runs_rec := charAR_runs_pair.1

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem chainToRT_runs : ∀ (ns : List CNode) (ks : List RT), 1 < B →
    Runs Δ' B fChainToRT [toVal ns, toVal ks] (toVal (AR.chainToRT ns ks)) (40 * sz ns + 20)
  | [], ks, hB => by
    refine Runs.mk (hΔ _ _ Δ_chainToRT) ?_
    simp only [AR.chainToRT, toVal_rt, toVal_empty_finset]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.lit; (on_goal 3 => apply EvLe.var); omega; rfl; rfl)
    · simp
  | [n], ks, hB => by
    obtain ⟨b, j⟩ := n
    have h1 := Lib1.append_runs (l1 (Ext.trans extE1 hΔ)) B j ks
    refine Runs.mk (hΔ _ _ Δ_chainToRT) ?_
    simp only [AR.chainToRT, toVal_rt, toVal_cnode]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.snd; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.fst; apply EvLe.var;
       (on_goal 4 => apply Runs.evle ?hargs21883_17 ?hrun21883_17);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => rfl);
       (on_goal 5 => assumption); rfl)
    · have := sz_pos b; have := length_le_sz j
      simp only [sz_cons, sz_cnode]
      have : sz ([] : List CNode) = 1 := rfl
      omega
  | n :: m :: r, ks, hB => by
    obtain ⟨b, j⟩ := n
    have h1 := Lib1.append_runs (l1 (Ext.trans extE1 hΔ)) B j [AR.chainToRT (m :: r) ks]
    have h2 := chainToRT_runs (m :: r) ks hB
    refine Runs.mk (hΔ _ _ Δ_chainToRT) ?_
    simp only [AR.chainToRT, toVal_rt, toVal_cnode]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.snd; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.fst; apply EvLe.var;
       (on_goal 4 => apply Runs.evle ?hargs22340_17 ?hrun22340_17);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.cons);
       (on_goal 8 => apply Runs.evle ?hargs22340_24 ?hrun22340_24);
       (on_goal 12 => apply EvLL.cons); (on_goal 10 => apply EvLe.snd);
       (on_goal 10 => apply EvLe.var); (on_goal 12 => apply EvLL.cons);
       (on_goal 12 => apply EvLe.var); (on_goal 13 => exact EvLL.nil); (on_goal 10 => rfl);
       (on_goal 10 => rfl); (on_goal 10 => assumption); (on_goal 8 => apply EvLe.lit);
       (on_goal 11 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => omega);
       (on_goal 5 => rfl); (on_goal 5 => assumption); rfl)
    · have := sz_pos b; have := length_le_sz j
      have h3 : sz (CNode.mk b j :: m :: r) = sz b + sz j + 1 + sz (m :: r) + 1 := by
        rw [sz_cons, sz_cnode]
      omega

mutual
theorem toRT_runs_rec (s : ℕ) (hB : 100 * (s + 1) < B) : ∀ r : AR, sz r ≤ s →
    Runs Δ' B fToRT [toVal r] (toVal (AR.toRT r)) (100 * (s + 1) * cnt r)
  | .run S c ks, hs => by
    have hcs : sz c ≤ s := by have := sz_c_lt S c ks; omega
    have hks : sz ks ≤ s := by have := sz_ks_lt S c ks; omega
    have h1 := chainToRT_runs hΔ B c (AR.toRTL ks) (by omega)
    have h2 := toRTL_runs_rec s hB ks hks
    have h5 : ks.length ≤ s := by have := length_le_sz ks; omega
    refine Runs.mk (hΔ _ _ Δ_toRT) ?_
    simp only [AR.toRT, toVal_ar, cnt]
    apply EvLe.mono
    · (apply Runs.evle ?hargs23116_0 ?hrun23116_0; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.snd);
       (on_goal 2 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply Runs.evle ?hargs23116_6 ?hrun23116_6);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
       (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 7 => rfl); (on_goal 7 => assumption);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · generalize hT : s + 1 = T at *
      have e : 100 * T * (1 + cntL ks) = 100 * T + 100 * T * cntL ks := by ring
      rw [e]
      nlinarith
theorem toRTL_runs_rec (s : ℕ) (hB : 100 * (s + 1) < B) : ∀ ks : List AR, sz ks ≤ s →
    Runs Δ' B fToRTL [toVal ks] (toVal (AR.toRTL ks)) (100 * (s + 1) * cntL ks + 20 * ks.length + 8)
  | [], hs => by
    refine Runs.mk (hΔ _ _ Δ_toRTL) ?_
    simp only [AR.toRTL, cntL]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | k :: ks, hs => by
    have hk : sz k ≤ s := by have := sz_head_lt k ks; omega
    have hks : sz ks ≤ s := by have := sz_tail_lt k ks; omega
    have h1 := toRT_runs_rec s hB k hk
    have h2 := toRTL_runs_rec s hB ks hks
    have h3 := cnt_pos k
    refine Runs.mk (hΔ _ _ Δ_toRTL) ?_
    simp only [AR.toRTL, cntL, toVal_cons, List.length_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle ?hargs23970_7 ?hrun23970_7; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption);
       apply Runs.evle ?hargs23970_14 ?hrun23970_14; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · generalize hT : s + 1 = T at *
      have e : 100 * T * (cnt k + cntL ks) = 100 * T * cnt k + 100 * T * cntL ks := by ring
      rw [e]
      nlinarith
end

end proofs

theorem toRT_runs_pair : (type_of% @toRT_runs_rec) ∧ (type_of% @toRTL_runs_rec) :=
  ⟨@toRT_runs_rec, @toRTL_runs_rec⟩

theorem toRT_runs : type_of% @toRT_runs_rec := toRT_runs_pair.1

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

mutual
theorem prof_runs_rec (Bd : Finset ℕ) (s : ℕ) (hB : 100 * (s + 1) < B) (hBd : sz Bd ≤ s) : ∀ t : RT, sz t ≤ s →
    Runs Δ' B fProf [toVal Bd, toVal t] (toVal (t.prof Bd)) (200 * (s + 1) * t.size)
  | .node X ks, hs => by
    have hX : sz X ≤ s := by have := sz_rt_X_lt X ks; omega
    have hks : sz ks ≤ s := by have := sz_rt_ks_lt X ks; omega
    have h1 := Lib3.inter_runs (l3 (Ext.trans extE1 hΔ)) B X Bd
    have hc := card_le_sz X
    have h2 := Lib4.card_runs (l4 (Ext.trans extE1 hΔ)) B X (by omega)
    have h3 := profL_runs_rec Bd s hB hBd ks hks
    have h5 : ks.length ≤ s := by have := length_le_sz ks; omega
    have hc1 := card_le_sz Bd
    refine Runs.mk (hΔ _ _ Δ_prof) ?_
    simp only [RT.prof, toVal_ct, toVal_rt, RT.size]
    apply EvLe.mono
    · (apply EvLe.cons; apply Runs.evle ?hargs25229_1 ?hrun25229_1; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption); apply EvLe.cons; apply EvLe.cons;
       apply Runs.evle ?hargs25229_13 ?hrun25229_13; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption);
       apply EvLe.lit; (on_goal 3 => apply Runs.evle ?hargs25229_21 ?hrun25229_21);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); omega; rfl)
    · rw [sz_finset] at hX hBd
      generalize hT : s + 1 = T at *
      have e : 200 * T * (1 + RT.sizeL ks) = 200 * T + 200 * T * RT.sizeL ks := by ring
      rw [e]
      nlinarith
theorem profL_runs_rec (Bd : Finset ℕ) (s : ℕ) (hB : 100 * (s + 1) < B) (hBd : sz Bd ≤ s) : ∀ ks : List RT, sz ks ≤ s →
    Runs Δ' B fProfL [toVal Bd, toVal ks] (toVal (RT.profL Bd ks))
      (200 * (s + 1) * RT.sizeL ks + 20 * ks.length + 8)
  | [], hs => by
    refine Runs.mk (hΔ _ _ Δ_profL) ?_
    simp only [RT.profL, RT.sizeL]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | k :: ks, hs => by
    have hk : sz k ≤ s := by have := sz_head_lt k ks; omega
    have hks : sz ks ≤ s := by have := sz_tail_lt k ks; omega
    have h1 := prof_runs_rec Bd s hB hBd k hk
    have h2 := profL_runs_rec Bd s hB hBd ks hks
    have h3 : 1 ≤ k.size := by cases k; simp [RT.size]
    refine Runs.mk (hΔ _ _ Δ_profL) ?_
    simp only [RT.profL, RT.sizeL, toVal_cons, List.length_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle ?hargs26237_7 ?hrun26237_7; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption); apply Runs.evle ?hargs26237_17 ?hrun26237_17;
       (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · generalize hT : s + 1 = T at *
      have e : 200 * T * (k.size + RT.sizeL ks) = 200 * T * k.size + 200 * T * RT.sizeL ks := by ring
      rw [e]
      nlinarith
end

end proofs

theorem prof_runs_pair : (type_of% @prof_runs_rec) ∧ (type_of% @profL_runs_rec) :=
  ⟨@prof_runs_rec, @profL_runs_rec⟩

theorem prof_runs : type_of% @prof_runs_rec := prof_runs_pair.1

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem char_runs (E : Ext5 Δ') (Bd : Finset ℕ) (t : RT) (s : ℕ) (hst : sz t ≤ s) (hBd : sz Bd ≤ s)
    (hB : 100 * (s + 1) + E.cNorm (5 * s) < B) :
    Runs Δ' B fChar [toVal Bd, toVal t] (toVal (t.char Bd)) (200 * (s + 1) * t.size + E.cNorm (5 * s) + 8) := by
  have h1 := prof_runs hΔ B Bd s (by omega) hBd t hst
  have h2 := E.norm B (5 * s) (t.prof Bd) (le_trans (sz_prof_le5 Bd t) (by omega)) (by omega)
  refine Runs.mk (hΔ _ _ Δ_char) ?_
  simp only [RT.char]
  apply EvLe.mono
  · (apply Runs.evle ?hargs27210_0 ?hrun27210_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs27210_2 ?hrun27210_2); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
     (on_goal 6 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
     (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
  · omega

end proofs

end E5A

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5B` -/

section

/-!
# E5 (layer B): `sortAR`, `analyzeNode`, `analyze`

Ids `460 …`:

| id | function | arguments |
|---|---|---|
| 460 `fKeyLeAR` | `decide (key S a.char ≤ key S b.char)` (comparison of `sortAR`) | `[S, a, b]` |
| 461 `fSortAR` | `sortAR` | `[S, ks]` |
| 462 `fPruned` | the predicate `p.2.isLeaf && decide (p.2.S ⊆ S)` | `[S, p]` |
| 463 `fNotPruned` | its negation | `[S, p]` |
| 464 `fFstP` / 465 `fSndP` | `p.1` / `p.2` (`map` callees) | `[_, p]` |
| 466 `fAnalyzeNode` | `analyzeNode` | `[Bd, X, kids]` |
| 467 `fAnalyze` | `analyze` | `[Bd, t]` |
| 468 `fAnalyzeL` | `analyzeL` | `[Bd, ks]` |

The recursion of `analyze` is charged per node: `Runs … fAnalyze … (cA E s · t.size)`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5B

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A

/-- the pruning predicate of `analyzeNode` -/
abbrev prunedP (S : Finset ℕ) : RT × AR → Bool := fun p => p.2.isLeaf && decide (p.2.S ⊆ S)

abbrev size : ℕ := 469

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 469 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h460 : 460 ≤ f := by omega
    simp only [h460, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extA : E5A.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E5A.Δ_lt h; simp [E5A.size] at this; omega)

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.trans E5A.extE1 extA

theorem Δ_keyLeAR : Δ fKeyLeAR = some keyLeARTm := by
  simp [Δ, layerΔ_ge tbl (show 460 ≤ fKeyLeAR by decide)]; rfl

theorem Δ_sortAR : Δ fSortAR = some sortARTm := by
  simp [Δ, layerΔ_ge tbl (show 460 ≤ fSortAR by decide)]; rfl

theorem Δ_pruned : Δ fPruned = some prunedTm := by
  simp [Δ, layerΔ_ge tbl (show 460 ≤ fPruned by decide)]; rfl

theorem Δ_notPruned : Δ fNotPruned = some notPrunedTm := by
  simp [Δ, layerΔ_ge tbl (show 460 ≤ fNotPruned by decide)]; rfl

theorem Δ_fstP : Δ fFstP = some fstPTm := by
  simp [Δ, layerΔ_ge tbl (show 460 ≤ fFstP by decide)]; rfl

theorem Δ_sndP : Δ fSndP = some sndPTm := by
  simp [Δ, layerΔ_ge tbl (show 460 ≤ fSndP by decide)]; rfl

theorem Δ_analyzeNode : Δ fAnalyzeNode = some analyzeNodeTm := by
  simp [Δ, layerΔ_ge tbl (show 460 ≤ fAnalyzeNode by decide)]; rfl

theorem Δ_analyze : Δ fAnalyze = some analyzeTm := by
  simp [Δ, layerΔ_ge tbl (show 460 ≤ fAnalyze by decide)]; rfl

theorem Δ_analyzeL : Δ fAnalyzeL = some analyzeLTm := by
  simp [Δ, layerΔ_ge tbl (show 460 ≤ fAnalyzeL by decide)]; rfl

/-! ## sizes -/

theorem sz_mkNode_le (S X : Finset ℕ) (junk : List RT) (core : List AR) :
    sz (mkNode S X junk core) ≤ sz S + sz X + sz junk + sz core + 7 := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · simp only [mkNode, sz_ar, sz_cons, sz_cnode]
    have : sz ([] : List CNode) = 1 := rfl
    have : sz ([] : List AR) = 1 := rfl
    omega
  · obtain ⟨Sk, ck, kk⟩ := k
    simp only [mkNode, AR.S, AR.chain, AR.kids]
    by_cases h : Sk = S
    · subst h
      simp only [if_true, sz_ar, sz_cons, sz_cnode]
      have : sz ([] : List AR) = 1 := rfl
      omega
    · simp only [h, if_false, sz_ar, sz_cons, sz_cnode]
      have : sz ([] : List AR) = 1 := rfl
      have : sz ([] : List CNode) = 1 := rfl
      omega
  · have hp := sz_perm' (List.mergeSort_perm (k :: k2 :: t) (fun a b => decide (CT.key S a.char ≤ CT.key S b.char)))
    simp only [mkNode, sortAR, sz_ar, sz_cons, sz_cnode] at hp ⊢
    have : sz ([] : List CNode) = 1 := rfl
    omega

theorem sz_junk_core (l : List (RT × AR)) (pr : RT × AR → Bool) (h : ∀ p ∈ l, sz p.2 ≤ 5 * sz p.1) :
    sz ((l.filter pr).map Prod.fst) + sz ((l.filter (fun p => !pr p)).map Prod.snd) ≤
      2 + 5 * (l.map (fun p => sz p.1 + 1)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p (List.mem_cons_self ..)
    by_cases hpr : pr p = true
    · simp only [List.filter_cons, hpr, Bool.not_true, Bool.false_eq_true, if_true, if_false, List.map_cons,
        List.sum_cons, sz_cons]
      omega
    · simp only [Bool.not_eq_true] at hpr
      simp only [List.filter_cons, hpr, Bool.not_false, Bool.false_eq_true, if_true, if_false, List.map_cons,
        List.sum_cons, sz_cons]
      omega

theorem sz_analyze_le (Bd : Finset ℕ) (t : RT) : sz (analyze Bd t) ≤ 5 * sz t := by
  induction t using RT.ind with
  | h X ks ih =>
    rw [analyze_node, analyzeNode_eq]
    have hk : ∀ p ∈ ks.map (fun k => (k, analyze Bd k)), sz p.2 ≤ 5 * sz p.1 := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      exact ih k hk
    have h1 := sz_junk_core _ (fun p => p.2.isLeaf && decide (p.2.S ⊆ X ∩ Bd)) hk
    have h2 := sz_mkNode_le (X ∩ Bd) X (((ks.map (fun k => (k, analyze Bd k))).filter
        (fun p => p.2.isLeaf && decide (p.2.S ⊆ X ∩ Bd))).map Prod.fst)
      (((ks.map (fun k => (k, analyze Bd k))).filter
        (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ Bd)))).map Prod.snd)
    have h3 := sz_inter_le X Bd
    have h4 : (ks.map (fun k => (k, analyze Bd k))).map (fun p => sz p.1 + 1) = ks.map (fun k => sz k + 1) := by
      rw [List.map_map]; rfl
    have h5 : sz ks = 1 + (ks.map (fun k => sz k + 1)).sum := by
      rw [sz_list]
      have : ∀ l : List RT, (l.map sz).sum + l.length = (l.map (fun k => sz k + 1)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      have := this ks
      omega
    rw [h4] at h1
    rw [sz_rt_node]
    omega

theorem sz_analyzeL_le (Bd : Finset ℕ) (ks : List RT) : sz (analyzeL Bd ks) ≤ 6 * sz ks := by
  rw [analyzeL_eq]
  have key : ∀ l : List RT, sz (l.map (fun k => (k, analyze Bd k))) ≤ 6 * sz l := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      have := sz_analyze_le Bd a
      simp only [List.map_cons, sz_cons, sz_pair]
      omega
  exact key ks

/-! ## the comparison and the sort -/

/-- cost of `sortAR` on inputs of size `≤ s`, `ck` the cost of one `keyLe`. -/
def cSort (s ck : ℕ) : ℕ := (800 * (s + 1) ^ 4 + ck + 80) * (s + 1) ^ 2 + 8

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem keyLeAR_runs (E : Ext5 Δ') (S : Finset ℕ) (a b : AR) (s : ℕ) (hS : sz S ≤ s) (ha : sz a ≤ s)
    (hb : sz b ≤ s) (hB : 1000 + 100 * (s + 1) + E.cKey s < B) :
    Runs Δ' B fKeyLeAR [toVal S, toVal a, toVal b] (toVal (decide (CT.key S a.char ≤ CT.key S b.char)))
      (800 * (s + 1) ^ 4 + E.cKey s + 10) := by
  have hΔ' : E5A.Δ ⊑ Δ' := Ext.trans extA hΔ
  have h1 := charAR_runs hΔ' B s (by omega) a ha
  have h2 := charAR_runs hΔ' B s (by omega) b hb
  have h3 := E.keyLe B s S a.char b.char hS (le_trans (sz_charAR_le a) ha) (le_trans (sz_charAR_le b) hb) (by omega)
  have ca := le_trans (cnt_le_sz a) ha
  have cb := le_trans (cnt_le_sz b) hb
  have e1 : 400 * (s + 1) ^ 3 * cnt a ≤ 400 * (s + 1) ^ 4 := by
    calc 400 * (s + 1) ^ 3 * cnt a ≤ 400 * (s + 1) ^ 3 * (s + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = 400 * (s + 1) ^ 4 := by ring
  have e2 : 400 * (s + 1) ^ 3 * cnt b ≤ 400 * (s + 1) ^ 4 := by
    calc 400 * (s + 1) ^ 3 * cnt b ≤ 400 * (s + 1) ^ 3 * (s + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = 400 * (s + 1) ^ 4 := by ring
  refine Runs.mk (hΔ _ _ Δ_keyLeAR) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs37112_0 ?hrun37112_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
     (on_goal 3 => apply Runs.evle ?hargs37112_4 ?hrun37112_4); (on_goal 7 => apply EvLL.cons);
     (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl);
     (on_goal 5 => assumption); (on_goal 3 => apply EvLL.cons);
     (on_goal 3 => apply Runs.evle ?hargs37112_11 ?hrun37112_11); (on_goal 7 => apply EvLL.cons);
     (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 5 => rfl);
     (on_goal 5 => assumption); (on_goal 3 => exact EvLL.nil); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

theorem sortAR_runs (E : Ext5 Δ') (S : Finset ℕ) (ks : List AR) (s : ℕ) (hS : sz S ≤ s) (hks : sz ks ≤ s)
    (hB : 1000 + 100 * (s + 1) + E.cKey s < B) :
    Runs Δ' B fSortAR [toVal S, toVal ks] (toVal (sortAR S ks)) (cSort s (E.cKey s)) := by
  have hΔ2 : Lib2.Δ ⊑ Δ' := l2 (Ext.trans extE1 hΔ)
  have h1 := Lib2.mergeSort_runs hΔ2 B fKeyLeAR (toVal S) (fun a b : AR => decide (CT.key S a.char ≤ CT.key S b.char))
    (800 * (s + 1) ^ 4 + E.cKey s + 10)
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) ks
    (fun x hx y hy => keyLeAR_runs hΔ B E S x y s hS (le_trans (sz_le_of_mem hx) hks)
      (le_trans (sz_le_of_mem hy) hks) hB)
  have hlen : ks.length ≤ s := le_trans (length_le_sz ks) hks
  have h2 : (ks.length + 1) ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hk : fKeyLeAR < B := by show 460 < B; omega
  refine Runs.mk (hΔ _ _ Δ_sortAR) ?_
  unfold sortAR
  apply EvLe.mono
  · (apply Runs.evle ?hargs38250_0 ?hrun38250_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · unfold cSort
    have h4 : (800 * (s + 1) ^ 4 + E.cKey s + 10 + 60) * (ks.length + 1) ^ 2 ≤
        (800 * (s + 1) ^ 4 + E.cKey s + 10 + 60) * (s + 1) ^ 2 := Nat.mul_le_mul_left _ h2
    nlinarith

theorem pruned_runs (S : Finset ℕ) (p : RT × AR) (s : ℕ) (hS : sz S ≤ s) (hp : sz p ≤ s)
    (hB : 1000 + 100 * (s + 1) < B) :
    Runs Δ' B fPruned [toVal S, toVal p] (toVal (prunedP S p)) (130 * (s + 1)) := by
  obtain ⟨r, ⟨Sa, c, ka⟩⟩ := p
  have hSa : sz Sa ≤ s := by
    have := sz_S_lt Sa c ka; have := sz_pair_le (a := r) (b := AR.run Sa c ka); omega
  have h1 := card_le_sz S
  have h2 := card_le_sz Sa
  have hsub := Lib3.subset_runs (l3 (Ext.trans extE1 hΔ)) B (by omega) Sa S (decide (Sa ⊆ S)) (by simp)
  have hsub' : Runs Δ' B Lib3.fSubsetS [toVal Sa, toVal S] (toVal (decide (Sa ⊆ S))) (120 * s + 20) :=
    hsub.mono (by omega)
  clear hsub
  refine Runs.mk (hΔ _ _ Δ_pruned) ?_
  simp only [toVal_pair, toVal_ar]
  cases ka with
  | nil =>
    by_cases hs : Sa ⊆ S
    · have : prunedP S (r, AR.run Sa c []) = true := by simp [AR.isLeaf, AR.kids, AR.S, hs]
      rw [this]
      simp only [hs, decide_true] at hsub'
      apply EvLe.mono
      · (apply EvLe.mul; apply EvLe.isNatT; apply EvLe.snd; apply EvLe.snd; apply EvLe.snd;
         apply EvLe.var; rfl; (on_goal 2 => apply Runs.evle ?hargs39449_7 ?hrun39449_7);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
         (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
         (on_goal 4 => assumption); rfl; (on_goal 2 => rfl))
        all_goals (first | omega | (simp; done) | (simp; omega))
      · omega
    · have : prunedP S (r, AR.run Sa c []) = false := by simp [AR.isLeaf, AR.kids, AR.S, hs]
      rw [this]
      simp only [hs, decide_false] at hsub'
      apply EvLe.mono
      · (apply EvLe.mul; apply EvLe.isNatT; apply EvLe.snd; apply EvLe.snd; apply EvLe.snd;
         apply EvLe.var; rfl; (on_goal 2 => apply Runs.evle ?hargs39714_7 ?hrun39714_7);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
         (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
         (on_goal 4 => assumption); rfl; (on_goal 2 => rfl))
        all_goals (first | omega | (simp; done) | (simp; omega))
      · omega
  | cons k ks =>
    have : prunedP S (r, AR.run Sa c (k :: ks)) = false := by simp [AR.isLeaf, AR.kids]
    rw [this]
    apply EvLe.mono
    · (apply EvLe.mul; apply EvLe.isNatF; apply EvLe.snd; apply EvLe.snd; apply EvLe.snd;
       apply EvLe.var; rfl; (on_goal 2 => apply Runs.evle ?hargs39940_7 ?hrun39940_7);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); rfl; omega; simp)
      all_goals (first | omega | (simp; done) | (simp; omega))
    · omega

theorem notPruned_runs (S : Finset ℕ) (p : RT × AR) (s : ℕ) (hS : sz S ≤ s) (hp : sz p ≤ s)
    (hB : 1000 + 100 * (s + 1) < B) :
    Runs Δ' B fNotPruned [toVal S, toVal p] (toVal (!prunedP S p)) (130 * (s + 1) + 6) := by
  have h1 := pruned_runs hΔ B S p s hS hp hB
  have hk : fPruned < B := by show 462 < B; omega
  refine Runs.mk (hΔ _ _ Δ_notPruned) ?_
  cases hq : prunedP S p
  · simp only [hq] at h1
    simp only [Bool.not_false]
    apply EvLe.mono
    · (apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply Runs.evle ?hargs40498_2 ?hrun40498_2);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => rfl);
       (on_goal 5 => assumption); omega; rfl; rfl)
      all_goals (first | omega | (simp; done) | (simp; omega))
    · omega
  · simp only [hq] at h1
    simp only [Bool.not_true]
    apply EvLe.mono
    · (apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply Runs.evle ?hargs40657_2 ?hrun40657_2);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => rfl);
       (on_goal 5 => assumption); omega; rfl; rfl)
      all_goals (first | omega | (simp; done) | (simp; omega))
    · omega

theorem fstP_runs (ctx : Val) (p : RT × AR) : Runs Δ' B fFstP [ctx, toVal p] (toVal p.1) 3 := by
  obtain ⟨r, a⟩ := p
  refine Runs.mk (hΔ _ _ Δ_fstP) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply EvLe.fst; apply EvLe.var; rfl)
  · omega

theorem sndP_runs (ctx : Val) (p : RT × AR) : Runs Δ' B fSndP [ctx, toVal p] (toVal p.2) 3 := by
  obtain ⟨r, a⟩ := p
  refine Runs.mk (hΔ _ _ Δ_sndP) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply EvLe.snd; apply EvLe.var; rfl)
  · omega

/-- local cost of `analyzeNode` -/
def cAN (s ck : ℕ) : ℕ := 1000 * (s + 1) ^ 2 + cSort s ck

theorem analyzeNode_runs (E : Ext5 Δ') (Bd X : Finset ℕ) (kids : List (RT × AR)) (s : ℕ)
    (hBd : sz Bd ≤ s) (hX : sz X ≤ s) (hk : sz kids ≤ s) (hB : 1000 + 100 * (s + 1) + E.cKey s < B) :
    Runs Δ' B fAnalyzeNode [toVal Bd, toVal X, toVal kids] (toVal (analyzeNode Bd X kids)) (cAN s (E.cKey s)) := by
  have hE1 := Ext.trans extE1 hΔ
  have hS := Lib3.inter_runs (l3 hE1) B X Bd
  have hSsz : sz (X ∩ Bd) ≤ s := le_trans (sz_inter_le X Bd) hX
  have hlen : kids.length ≤ s := le_trans (length_le_sz kids) hk
  have hc1 := card_le_sz X
  have hc2 := card_le_sz Bd
  rw [sz_finset] at hX hBd
  have hkp : fPruned < B := by show 462 < B; omega
  have hkn : fNotPruned < B := by show 463 < B; omega
  have hkf : fFstP < B := by show 464 < B; omega
  have hks : fSndP < B := by show 465 < B; omega
  have hf1 := Lib1.filter_runs (l1 hE1) B fPruned (toVal (X ∩ Bd)) (prunedP (X ∩ Bd)) (fun _ => 130 * (s + 1)) kids
    (fun p hp => pruned_runs hΔ B _ p s hSsz (le_trans (sz_le_of_mem hp) hk) (by omega))
  have hf2 := Lib1.filter_runs (l1 hE1) B fNotPruned (toVal (X ∩ Bd)) (fun p => !prunedP (X ∩ Bd) p)
    (fun _ => 130 * (s + 1) + 6) kids
    (fun p hp => notPruned_runs hΔ B _ p s hSsz (le_trans (sz_le_of_mem hp) hk) (by omega))
  simp only [E5.sum_map_const] at hf1 hf2
  have hl1 : (kids.filter (prunedP (X ∩ Bd))).length ≤ kids.length := List.length_filter_le _ _
  have hl2 : (kids.filter (fun p => !prunedP (X ∩ Bd) p)).length ≤ kids.length := List.length_filter_le _ _
  have hm1 := Lib1.map_runs (l1 hE1) B fFstP (Val.nat 0) Prod.fst (fun _ => 3) (kids.filter (prunedP (X ∩ Bd)))
    (fun p _ => fstP_runs hΔ B _ p)
  have hm2 := Lib1.map_runs (l1 hE1) B fSndP (Val.nat 0) Prod.snd (fun _ => 3)
    (kids.filter (fun p => !prunedP (X ∩ Bd) p)) (fun p _ => sndP_runs hΔ B _ p)
  simp only [E5.sum_map_const] at hm1 hm2
  have hjsz : sz ((kids.filter (prunedP (X ∩ Bd))).map Prod.fst) ≤ s :=
    le_trans (sz_map_le' _ _ (fun p _ => (sz_pair_le (a := p.1) (b := p.2)).1))
      (le_trans (sz_filter_le' _ _) hk) |>.trans (le_refl _)
  have hcsz : sz ((kids.filter (fun p => !prunedP (X ∩ Bd) p)).map Prod.snd) ≤ s :=
    le_trans (sz_map_le' _ _ (fun p _ => (sz_pair_le (a := p.1) (b := p.2)).2))
      (le_trans (sz_filter_le' _ _) hk) |>.trans (le_refl _)
  rw [analyzeNode_eq]
  generalize (kids.filter (prunedP (X ∩ Bd))).map Prod.fst = junk at hm1 hjsz ⊢
  generalize (kids.filter (fun p => !prunedP (X ∩ Bd) p)).map Prod.snd = core at hm2 hcsz ⊢
  have hP1 : kids.length * (130 * (s + 1)) ≤ 130 * (s + 1) ^ 2 := by
    calc kids.length * (130 * (s + 1)) ≤ s * (130 * (s + 1)) := Nat.mul_le_mul_right _ hlen
      _ ≤ 130 * (s + 1) ^ 2 := by nlinarith
  have hP2 : kids.length * (130 * (s + 1) + 6) ≤ 136 * (s + 1) ^ 2 := by
    calc kids.length * (130 * (s + 1) + 6) ≤ s * (130 * (s + 1) + 6) := Nat.mul_le_mul_right _ hlen
      _ ≤ 136 * (s + 1) ^ 2 := by nlinarith
  have hs1 : s + 1 ≤ (s + 1) ^ 2 := le_pw (by omega) (by omega)
  have hs2 : 1 ≤ (s + 1) ^ 2 := one_le_pw (by omega) 2
  have hkc : 0 ≤ cSort s (E.cKey s) := Nat.zero_le _
  refine Runs.mk (hΔ _ _ Δ_analyzeNode) ?_
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · simp only [mkNode, toVal_ar, toVal_cons, toVal_nil, toVal_cnode]
    simp only [toVal_nil] at hm2
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs44634_1 ?hrun44634_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
       apply Runs.evle ?hargs44634_11 ?hrun44634_11; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLL.cons);
       (on_goal 7 => apply Runs.evle ?hargs44634_17 ?hrun44634_17);
       (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
       (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
       (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
       (on_goal 13 => exact EvLL.nil); (on_goal 9 => omega); (on_goal 9 => rfl);
       (on_goal 9 => rfl); (on_goal 9 => rfl); (on_goal 9 => assumption);
       (on_goal 7 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
       apply Runs.evle ?hargs44634_37 ?hrun44634_37; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLL.cons);
       (on_goal 7 => apply Runs.evle ?hargs44634_43 ?hrun44634_43);
       (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
       (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
       (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
       (on_goal 13 => exact EvLL.nil); (on_goal 9 => omega); (on_goal 9 => rfl);
       (on_goal 9 => rfl); (on_goal 9 => rfl); (on_goal 9 => assumption);
       (on_goal 7 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons; apply EvLe.var;
       (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.cons);
       (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.lit);
       (on_goal 6 => apply EvLe.lit); rfl; rfl; rfl; omega; rfl; omega; rfl)
    · unfold cAN
      omega
  · obtain ⟨Sk, ck, kk⟩ := k
    simp only [toVal_cons, toVal_nil, toVal_ar] at hm2
    have hSk : sz Sk ≤ s := by
      have := sz_S_lt Sk ck kk
      have : sz (AR.run Sk ck kk) < sz [AR.run Sk ck kk] := by rw [sz_cons]; have := sz_pos ([] : List AR); omega
      omega
    by_cases hSkeq : Sk = X ∩ Bd
    · have heq := Lib1.eqV_runs_typed (l1 hE1) B (by omega) Sk (X ∩ Bd) true (by simp [hSkeq])
      simp only [mkNode, AR.S, AR.chain, AR.kids, hSkeq, if_true, toVal_ar, toVal_cons, toVal_nil, toVal_cnode]
      have hmin : min (sz (X ∩ Bd)) (sz (X ∩ Bd)) ≤ s := le_trans (min_le_left _ _) hSsz
      apply EvLe.mono
      · (apply EvLe.letE; apply Runs.evle ?hargs45314_1 ?hrun45314_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
         apply Runs.evle ?hargs45314_11 ?hrun45314_11; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply Runs.evle ?hargs45314_17 ?hrun45314_17);
         (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
         (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
         (on_goal 13 => exact EvLL.nil); (on_goal 9 => omega); (on_goal 9 => rfl);
         (on_goal 9 => rfl); (on_goal 9 => rfl); (on_goal 9 => assumption);
         (on_goal 7 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
         apply Runs.evle ?hargs45314_37 ?hrun45314_37; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply Runs.evle ?hargs45314_43 ?hrun45314_43);
         (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
         (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
         (on_goal 13 => exact EvLL.nil); (on_goal 9 => omega); (on_goal 9 => rfl);
         (on_goal 9 => rfl); (on_goal 9 => rfl); (on_goal 9 => assumption);
         (on_goal 7 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
         apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.isNatT;
         apply EvLe.snd; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
         apply Runs.evle ?hargs45314_76 ?hrun45314_76; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.cons; apply EvLe.var;
         (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.cons);
         (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.var); (on_goal 8 => apply EvLe.snd);
         (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.fst);
         (on_goal 8 => apply EvLe.var); rfl; rfl; rfl; rfl; rfl)
        all_goals (first | omega | (simp; done))
      · unfold cAN
        have : 30 * min (sz (X ∩ Bd)) (sz (X ∩ Bd)) ≤ 30 * s := by omega
        omega
    · have heq := Lib1.eqV_runs_typed (l1 hE1) B (by omega) Sk (X ∩ Bd) false (by simp [hSkeq])
      simp only [mkNode, AR.S, AR.chain, AR.kids, hSkeq, if_false, toVal_ar, toVal_cons, toVal_nil, toVal_cnode]
      have hmin : min (sz Sk) (sz (X ∩ Bd)) ≤ s := le_trans (min_le_left _ _) hSk
      apply EvLe.mono
      · (apply EvLe.letE; apply Runs.evle ?hargs45805_1 ?hrun45805_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
         apply Runs.evle ?hargs45805_11 ?hrun45805_11; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply Runs.evle ?hargs45805_17 ?hrun45805_17);
         (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
         (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
         (on_goal 13 => exact EvLL.nil); (on_goal 9 => omega); (on_goal 9 => rfl);
         (on_goal 9 => rfl); (on_goal 9 => rfl); (on_goal 9 => assumption);
         (on_goal 7 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
         apply Runs.evle ?hargs45805_37 ?hrun45805_37; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply Runs.evle ?hargs45805_43 ?hrun45805_43);
         (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
         (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
         (on_goal 13 => exact EvLL.nil); (on_goal 9 => omega); (on_goal 9 => rfl);
         (on_goal 9 => rfl); (on_goal 9 => rfl); (on_goal 9 => assumption);
         (on_goal 7 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
         apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.isNatT;
         apply EvLe.snd; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteF;
         apply Runs.evle ?hargs45805_76 ?hrun45805_76; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.cons; apply EvLe.var;
         (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.cons);
         (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.lit);
         (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.fst);
         (on_goal 6 => apply EvLe.var); (on_goal 8 => apply EvLe.lit); rfl; rfl; rfl; omega;
         rfl; rfl; omega; rfl)
        all_goals (first | omega | (simp; done))
      · unfold cAN
        have : 30 * min (sz Sk) (sz (X ∩ Bd)) ≤ 30 * s := by omega
        omega
  · have hsort := sortAR_runs hΔ B E (X ∩ Bd) (k :: k2 :: t) s hSsz hcsz hB
    have hksort : fSortAR < B := by show 461 < B; omega
    simp only [toVal_cons, toVal_nil] at hm2
    simp only [mkNode, toVal_ar, toVal_cons, toVal_nil, toVal_cnode]
    simp only [toVal_cons] at hsort
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs46272_1 ?hrun46272_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
       apply Runs.evle ?hargs46272_11 ?hrun46272_11; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLL.cons);
       (on_goal 7 => apply Runs.evle ?hargs46272_17 ?hrun46272_17);
       (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
       (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
       (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
       (on_goal 13 => exact EvLL.nil); (on_goal 9 => omega); (on_goal 9 => rfl);
       (on_goal 9 => rfl); (on_goal 9 => rfl); (on_goal 9 => assumption);
       (on_goal 7 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
       apply Runs.evle ?hargs46272_37 ?hrun46272_37; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLL.cons);
       (on_goal 7 => apply Runs.evle ?hargs46272_43 ?hrun46272_43);
       (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
       (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
       (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
       (on_goal 13 => exact EvLL.nil); (on_goal 9 => omega); (on_goal 9 => rfl);
       (on_goal 9 => rfl); (on_goal 9 => rfl); (on_goal 9 => assumption);
       (on_goal 7 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.isNatF;
       apply EvLe.snd; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons; apply EvLe.var;
       (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.cons);
       (on_goal 2 => apply EvLe.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.lit);
       (on_goal 6 => apply Runs.evle ?hargs46272_83 ?hrun46272_83);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => exact EvLL.nil); (on_goal 7 => rfl); (on_goal 7 => rfl);
       (on_goal 7 => assumption); rfl; rfl; rfl; omega; rfl)
    · unfold cAN
      omega

/-- constant of the per-node cost of `analyze` (`ck6 = E.cKey (6 s)`) -/
def cA (s ck6 : ℕ) : ℕ := cAN (6 * s) ck6 + 20 * s + 100

mutual
theorem analyze_runs_rec (E : Ext5 Δ') (Bd : Finset ℕ) (s : ℕ) (hBd : sz Bd ≤ s)
    (hB : 1000 + 100 * (6 * s + 1) + E.cKey (6 * s) < B) : ∀ t : RT, sz t ≤ s →
    Runs Δ' B fAnalyze [toVal Bd, toVal t] (toVal (analyze Bd t)) (cA s (E.cKey (6 * s)) * t.size)
  | .node X ks, hs => by
    have hX : sz X ≤ s := by have := sz_rt_X_lt X ks; omega
    have hks : sz ks ≤ s := by have := sz_rt_ks_lt X ks; omega
    have hlen : ks.length ≤ s := le_trans (length_le_sz ks) hks
    have h1 := analyzeNode_runs hΔ B E Bd X (analyzeL Bd ks) (6 * s) (by omega) (by omega)
      (le_trans (sz_analyzeL_le Bd ks) (by omega)) (by omega)
    have h2 := analyzeL_runs_rec E Bd s hBd hB ks hks
    have hka : fAnalyzeL < B := by show 468 < B; omega
    have hkb : fAnalyzeNode < B := by show 466 < B; omega
    refine Runs.mk (hΔ _ _ Δ_analyze) ?_
    simp only [analyze, toVal_rt, RT.size]
    apply EvLe.mono
    · (apply Runs.evle ?hargs47371_0 ?hrun47371_0; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply Runs.evle ?hargs47371_7 ?hrun47371_7);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.var); (on_goal 10 => exact EvLL.nil); (on_goal 7 => rfl);
       (on_goal 7 => rfl); (on_goal 7 => assumption); (on_goal 5 => exact EvLL.nil);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · have e : cA s (E.cKey (6 * s)) * (1 + RT.sizeL ks) =
          cA s (E.cKey (6 * s)) + cA s (E.cKey (6 * s)) * RT.sizeL ks := by ring
      rw [e]
      unfold cA
      omega
theorem analyzeL_runs_rec (E : Ext5 Δ') (Bd : Finset ℕ) (s : ℕ) (hBd : sz Bd ≤ s)
    (hB : 1000 + 100 * (6 * s + 1) + E.cKey (6 * s) < B) : ∀ ks : List RT, sz ks ≤ s →
    Runs Δ' B fAnalyzeL [toVal Bd, toVal ks] (toVal (analyzeL Bd ks))
      (cA s (E.cKey (6 * s)) * RT.sizeL ks + 20 * ks.length + 8)
  | [], hs => by
    refine Runs.mk (hΔ _ _ Δ_analyzeL) ?_
    simp only [analyzeL, RT.sizeL]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | k :: ks, hs => by
    have hk : sz k ≤ s := by have := sz_head_lt k ks; omega
    have hks : sz ks ≤ s := by have := sz_tail_lt k ks; omega
    have h1 := analyze_runs_rec E Bd s hBd hB k hk
    have h2 := analyzeL_runs_rec E Bd s hBd hB ks hks
    have hka : fAnalyze < B := by show 467 < B; omega
    have hkb : fAnalyzeL < B := by show 468 < B; omega
    refine Runs.mk (hΔ _ _ Δ_analyzeL) ?_
    simp only [analyzeL, RT.sizeL, toVal_cons, toVal_pair, List.length_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs48516_10 ?hrun48516_10);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 3 => apply Runs.evle ?hargs48516_20 ?hrun48516_20);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · have e : cA s (E.cKey (6 * s)) * (k.size + RT.sizeL ks) =
          cA s (E.cKey (6 * s)) * k.size + cA s (E.cKey (6 * s)) * RT.sizeL ks := by ring
      rw [e]
      omega
end

end proofs

theorem analyze_runs_pair : (type_of% @analyze_runs_rec) ∧ (type_of% @analyzeL_runs_rec) :=
  ⟨@analyze_runs_rec, @analyzeL_runs_rec⟩

theorem analyze_runs : type_of% @analyze_runs_rec := analyze_runs_pair.1

end E5B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5C1` -/

section

/-!
# E5 (layer C1): chain surgery — `dupAfter`, `cutAt`, `addV`, `addJunk`, `branchRT`

Ids `470 …`:

| id | function | arguments |
|---|---|---|
| 470 `fDupAfter` | `dupAfter` | `[i, ns]` |
| 471 `fCutAt` | `cutAt` | `[y, w, c, ns]` |
| 472 `fInRng` | `decide (s ≤ i) && e.elim true (fun e => decide (i ≤ e))` | `[s, e, i]` |
| 473 `fAddVAux` | `addV` with a running index (`addVL`) | `[v, s, e, i, ns]` |
| 474 `fAddV` | `addV` | `[v, s, e, ns]` |
| 475 `fAddJunkAux` | `addJunk` with a running index (`addJunkL`) | `[x, br, i, ns]` |
| 476 `fAddJunk` | `addJunk` | `[x, br, ns]` |
| 477 `fBranchRT` | `branchRT` | `[v, chain, M]` |
| 478 `fNxt` | `l.getD (f + 1) 0`, computed by `drop` (no arithmetic on `f`) | `[f, l]` |

The Lean `mapIdx` is replaced by the recursion with a running index (`addVL`, `addJunkL`; `addV_eq`, `addJunk_eq`).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E5C1

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A

/-! ## the Lean side: `addV`, `addJunk` with a running index -/

/-! ## the terms -/

abbrev size : ℕ := 479

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 479 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h470 : 470 ≤ f := by omega
    simp only [h470, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extB : E5B.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E5B.Δ_lt h; simp [E5B.size] at this; omega)

theorem extA : E5A.Δ ⊑ Δ := Ext.trans E5B.extA extB

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.trans E5B.extE1 extB

/-! ## sizes -/

/-! ## the lemmas -/

end E5C1

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5C2` -/

section

/-!
# E5 (layer C2): `processRun`, `applyKids`, `applyOpt`

Ids `480 …`:

| id | function | arguments |
|---|---|---|
| 480 `fMapP1` | `Option.map (· + 1)` | `[o]` |
| 481 `fEndStep` | the `endStep` of `processRun` | `[y, wp, w, ns]` |
| 482 `fPreStep` | the `preStep` of `processRun` | `[y, wp, pre, endS]` |
| 483 `fProcessRun` | `processRun` | `[v, pre, w, r]` |
| 484 `fApplyKids` | `applyKids` | `[v, ps, ks]` |
| 485 `fApplyOpt` | `applyOpt` | `[v, p, k]` |

The Lean `let`/`match` of `processRun` is exposed as `endStepL`, `preStepL` (`processRun_eq`).
Cost: `cPR s · wn w` where `wn` counts the nodes of the region plan.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

namespace Lax689794Proofs.Fun

namespace E5C2

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1

/-! ## the Lean side -/

/-! ## the terms -/

abbrev size : ℕ := 486

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 486 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h480 : 480 ≤ f := by omega
    simp only [h480, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext1 : E5C1.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E5C1.Δ_lt h; simp [E5C1.size] at this; omega)

theorem extB : E5B.Δ ⊑ Δ := Ext.trans E5C1.extB ext1

theorem extA : E5A.Δ ⊑ Δ := Ext.trans E5C1.extA ext1

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.trans E5C1.extE1 ext1

/-! ## witnesses are small -/

/-! ## sizes of the steps -/

/-! ## region plans: size measure -/

/-! ## sizes of the results -/

/-! ## the lemmas -/

end E5C2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5C3` -/

section

/-!
# E5 (layer C3): `applyAt`, `applyRun`, `applyPlan`

Ids `490 …`:

| id | function | arguments |
|---|---|---|
| 490 `fAttCut` | the cut of `applyAt` for an attach plan | `[y, wp, c, ns]` |
| 491 `fApplyAt` | `applyAt` | `[v, p, r]` |
| 492 `fModifyRun` | `modifyNth (applyRun v p rest) i` | `[v, p, rest, i, ks]` |
| 493 `fApplyRun` | `applyRun` | `[v, p, path, r]` |
| 494 `fApplyPlan` | `applyPlan` | `[v, N, Bd, path, p, t]` |

`applyPlan v N Bd path p t = (applyRun v p path (analyze Bd t)).toRT`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

namespace Lax689794Proofs.Fun

namespace E5C3

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1 E5C2

/-! ## the Lean side -/

/-! ## the terms -/

abbrev size : ℕ := 495

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 495 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h490 : 490 ≤ f := by omega
    simp only [h490, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext2 : E5C2.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E5C2.Δ_lt h; simp [E5C2.size] at this; omega)

theorem extB : E5B.Δ ⊑ Δ := Ext.trans E5C2.extB ext2

theorem extA : E5A.Δ ⊑ Δ := Ext.trans E5C2.extA ext2

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.trans E5C2.extE1 ext2

/-! ## sizes -/

/-! ## the lemmas -/

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

/-- cost of `applyPlan` (`ck6 = E.cKey (6 s)`) -/
def cApplyPlan (s ck6 : ℕ) : ℕ :=
  E5B.cA s ck6 * s + s * (100 * s + 60) + (cPR (5 * s) * s + 100 * (s + 1) + 40) +
    100 * (58 * s + 11 + 1) * (58 * s + 11) + 100

end proofs

end E5C3

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5R` -/

section

/-!
# E5 (layer R): `realIntro`

Ids `500 …`:

| id | function | arguments |
|---|---|---|
| 500 `fEntLeY` | `decide (y.foldr max 0 ≤ kmax)` | `[kmax, y]` |
| 501 `fEntLeL` | `decide (CT.maxEntryL ks ≤ kmax)` | `[kmax, ks]` |
| 502 `fEntLe` | `decide (c.maxEntry ≤ kmax)` | `[kmax, c]` |
| 503 `fPredIntro` | the predicate of `realIntro`'s `find?` (context `(target, kmax)`) | `[ctx, r]` |
| 504 `fRealIntro` | `realIntro` (the id of `introPlans` is the first argument) | `[ip, kmax, v, N, Bd, t, target]` |
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

namespace Lax689794Proofs.Fun

namespace E5R

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1 E5C2 E5C3

/-! ## the terms -/

abbrev size : ℕ := 505

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 505 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h500 : 500 ≤ f := by omega
    simp only [h500, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext3 : E5C3.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E5C3.Δ_lt h; simp [E5C3.size] at this; omega)

theorem extB : E5B.Δ ⊑ Δ := Ext.trans E5C3.extB ext3

theorem extA : E5A.Δ ⊑ Δ := Ext.trans E5C3.extA ext3

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.trans E5C3.extE1 ext3

/-! ## `maxEntry ≤ kmax` -/

theorem sz_ct_ks_lt (S : Finset ℕ) (y : List ℕ) (ks : List CT) : sz ks < sz (CT.node S y ks) := by
  rw [sz_ct_node]; have := sz_pos S; have := sz_pos y; omega

theorem sz_ct_y_lt (S : Finset ℕ) (y : List ℕ) (ks : List CT) : sz y < sz (CT.node S y ks) := by
  rw [sz_ct_node]; have := sz_pos S; have := sz_pos ks; omega

end E5R

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5D` -/

section

/-!
# E5 (layer D): `mergeChain`, `mergeAR`, `mergeKids`, `mergeReal`, `realJoin`

Ids `520 …`:

| id | function | arguments |
|---|---|---|
| 520 `fMergeChain` | `mergeChain` | `[na, nb, prev, path]` |
| 521 `fMergeAR` | `mergeAR` | `[a, b, target]` |
| 522 `fMergeKids` | `mergeKids` | `[ka, kb, tk]` |
| 523 `fMergeReal` | `mergeReal` | `[Bd, ta, tb, target]` |
| 524 `fPredJoin` | the predicate `fun d => domCB d target` of `realJoin` (context `target`) | `[target, d]` |
| 525 `fRealJoin` | `realJoin` | `[kmax, Bd, ta, tb, target]` |
| 526 `fFlagI` / 527 `fFlagJ` | the "first visit" flags of `mergeChain` | `[prev, i]` / `[prev, j]` |

The lattice path search is E1's `findPath` (id `E1D.fFindPath = 156`).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

namespace Lax689794Proofs.Fun

namespace E5D

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1

/-! ## the Lean side -/

/-- first visit of the `a`-side node -/
abbrev flagI (prev : Option (ℕ × ℕ)) (i : ℕ) : Bool := prev.elim true (fun p => decide (p.1 ≠ i))

/-- first visit of the `b`-side node -/
abbrev flagJ (prev : Option (ℕ × ℕ)) (j : ℕ) : Bool := prev.elim true (fun p => decide (p.2 ≠ j))

/-- the default chain node of `mergeChain` -/
abbrev dflt : CNode := ⟨∅, []⟩

theorem mergeChain_cons (na nb : List CNode) (prev : Option (ℕ × ℕ)) (i j : ℕ) (rest : List (ℕ × ℕ)) :
    mergeChain na nb prev ((i, j) :: rest) =
      ⟨(na.getD i dflt).bag ∪ (nb.getD j dflt).bag,
        (if flagI prev i then (na.getD i dflt).junk else []) ++
          (if flagJ prev j then (nb.getD j dflt).junk else [])⟩ :: mergeChain na nb (some (i, j)) rest := rfl

/-- `path` has at most `|sa| + |sb|` steps -/
theorem findPath_len {sa sb : List ℕ} {c : ℕ} {want : List ℕ} {P : List (ℕ × ℕ)}
    (h : findPath sa sb c want = some P) : P.length ≤ sa.length + sb.length := by
  unfold findPath at h
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hst
  have := E1D.latticeStates_path_length hm
  simpa using this

/-! ## the terms -/

abbrev size : ℕ := 528

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 528 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h520 : 520 ≤ f := by omega
    simp only [h520, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extR : E5R.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E5R.Δ_lt h; simp [E5R.size] at this; omega)

theorem extB : E5B.Δ ⊑ Δ := Ext.trans E5R.extB extR

theorem extA : E5A.Δ ⊑ Δ := Ext.trans E5R.extA extR

theorem extE1 : E1.e1Δ ⊑ Δ := Ext.trans E5R.extE1 extR

theorem Δ_mergeAR : Δ fMergeAR = some mergeARTm := by
  simp [Δ, layerΔ_ge tbl (show 520 ≤ fMergeAR by decide)]; rfl

theorem Δ_mergeKids : Δ fMergeKids = some mergeKidsTm := by
  simp [Δ, layerΔ_ge tbl (show 520 ≤ fMergeKids by decide)]; rfl

theorem Δ_mergeReal : Δ fMergeReal = some mergeRealTm := by
  simp [Δ, layerΔ_ge tbl (show 520 ≤ fMergeReal by decide)]; rfl

theorem Δ_predJoin : Δ fPredJoin = some predJoinTm := by
  simp [Δ, layerΔ_ge tbl (show 520 ≤ fPredJoin by decide)]; rfl

theorem Δ_realJoin : Δ fRealJoin = some realJoinTm := by
  simp [Δ, layerΔ_ge tbl (show 520 ≤ fRealJoin by decide)]; rfl

/-! ## sizes -/

theorem sz_dflt : sz dflt = 3 := by
  simp only [dflt, sz_cnode, sz_finset]; simp [sz_nil]

theorem sz_mergeChain_le (na nb : List CNode) : ∀ (P : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)),
    sz (mergeChain na nb prev P) ≤ P.length * (sz na + sz nb + 8) + 1
  | [], _ => by simp [mergeChain]
  | (i, j) :: rest, prev => by
    have ih := sz_mergeChain_le na nb rest (some (i, j))
    rw [mergeChain_cons]
    have h1 := sz_getD_le na i dflt
    have h2 := sz_getD_le nb j dflt
    have h3 := sz_dflt
    have hA : sz (na.getD i dflt) = sz (na.getD i dflt).bag + sz (na.getD i dflt).junk + 1 :=
      sz_cnode _ _
    have hB : sz (nb.getD j dflt) = sz (nb.getD j dflt).bag + sz (nb.getD j dflt).junk + 1 :=
      sz_cnode _ _
    have h4 := sz_union_le (na.getD i dflt).bag (nb.getD j dflt).bag
    have h5 := sz_append_le (if flagI prev i then (na.getD i dflt).junk else [])
      (if flagJ prev j then (nb.getD j dflt).junk else [])
    have h6 : sz (if flagI prev i then (na.getD i dflt).junk else []) ≤ sz (na.getD i dflt).junk := by
      split_ifs
      · exact le_refl _
      · have : sz ([] : List RT) = 1 := rfl; have := sz_pos (na.getD i dflt).junk; omega
    have h7 : sz (if flagJ prev j then (nb.getD j dflt).junk else []) ≤ sz (nb.getD j dflt).junk := by
      split_ifs
      · exact le_refl _
      · have : sz ([] : List RT) = 1 := rfl; have := sz_pos (nb.getD j dflt).junk; omega
    simp only [sz_cons, sz_cnode, List.length_cons]
    have := sz_pos (na.getD i dflt).junk
    have := sz_pos (nb.getD j dflt).junk
    nlinarith

/-! ## size of the merged analysis -/

theorem arith_merge (Yc Wl sS Y : ℕ) (hY : Yc + Wl + sS + 4 ≤ Y) :
    sS + Yc * (Yc + 8) + 3 + 9 * Wl ^ 2 ≤ 9 * Y ^ 2 := by
  nlinarith [Nat.zero_le (Yc * Wl), Nat.zero_le (Wl * sS), Nat.zero_le (Yc * sS), Nat.zero_le Yc, Nat.zero_le Wl,
    Nat.mul_le_mul hY hY, Nat.zero_le sS]

mutual
theorem sz_mergeAR_le_rec : ∀ (a b : AR) (c : CT) (r : AR), mergeAR a b c = some r →
    sz r ≤ 9 * (sz a + sz b) ^ 2
  | .run S na ka, .run S' nb kb, .node S'' ty tk, r, h => by
    simp only [mergeAR] at h
    split at h
    · simp at h
    · rename_i path hp
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.1 h
      have h1 := sz_mergeKids_le_rec ka kb tk ks hks
      have hpl := findPath_len hp
      simp only [List.length_map] at hpl
      have h2 := sz_mergeChain_le na nb path none
      have h3 := sz_chain_ge na
      have h4 := sz_chain_ge nb
      have hpc : path.length * (sz na + sz nb + 8) ≤ (sz na + sz nb) * (sz na + sz nb + 8) :=
        Nat.mul_le_mul_right _ (by omega)
      have h5 := arith_merge (sz na + sz nb) (sz ka + sz kb) (sz S) (sz (AR.run S na ka) + sz (AR.run S' nb kb))
        (by rw [sz_ar, sz_ar]; have := sz_pos S'; omega)
      rw [sz_ar]
      simp only [sz_ar] at h5 ⊢
      omega
theorem sz_mergeKids_le_rec : ∀ (ka kb : List AR) (tk : List CT) (ks : List AR), mergeKids ka kb tk = some ks →
    sz ks ≤ 9 * (sz ka + sz kb) ^ 2
  | [], [], [], ks, h => by
    simp only [mergeKids, Option.some.injEq] at h; subst h
    simp only [sz_nil]; norm_num
  | a :: as, b :: bs, t :: ts, ks, h => by
    simp only [mergeKids] at h
    obtain ⟨r, hr, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h2
    have h1 := sz_mergeAR_le_rec a b t r hr
    have h3 := sz_mergeKids_le_rec as bs ts l hl
    simp only [sz_cons]
    nlinarith [Nat.zero_le ((sz a + sz b) * (sz as + sz bs)), sz_pos a, sz_pos b, sz_pos as, sz_pos bs]
  | [], [], _ :: _, _, h => by simp [mergeKids] at h
  | [], _ :: _, _, _, h => by simp [mergeKids] at h
  | _ :: _, [], _, _, h => by simp [mergeKids] at h
  | _ :: _, _ :: _, [], _, h => by simp [mergeKids] at h
end

theorem sz_mergeAR_le_pair : (type_of% @sz_mergeAR_le_rec) ∧ (type_of% @sz_mergeKids_le_rec) :=
  ⟨@sz_mergeAR_le_rec, @sz_mergeKids_le_rec⟩

theorem sz_mergeAR_le : type_of% @sz_mergeAR_le_rec := sz_mergeAR_le_pair.1

/-! ## chain cardinalities and the cost constants -/

mutual
/-- every chain node of the analysis has a bag of at most `L` vertices -/
def ARcard (L : ℕ) : AR → Prop
  | .run _ c ks => (∀ n ∈ c, n.bag.card ≤ L) ∧ ARcardL L ks
def ARcardL (L : ℕ) : List AR → Prop
  | [] => True
  | k :: ks => ARcard L k ∧ ARcardL L ks
end

theorem ARcardL_iff {L : ℕ} : ∀ ks : List AR, ARcardL L ks ↔ ∀ k ∈ ks, ARcard L k
  | [] => by simp [ARcardL]
  | k :: ks => by simp [ARcardL, ARcardL_iff ks]

theorem ARcard_mkNode (L : ℕ) (S X : Finset ℕ) (junk : List RT) (core : List AR) (hX : X.card ≤ L)
    (hc : ∀ k ∈ core, ARcard L k) : ARcard L (mkNode S X junk core) := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · simp only [mkNode, ARcard, ARcardL]
    exact ⟨by simpa using hX, trivial⟩
  · obtain ⟨Sk, ck, kk⟩ := k
    have hk := hc _ (List.mem_singleton_self _)
    simp only [mkNode, AR.S, AR.chain, AR.kids]
    by_cases h : Sk = S
    · simp only [h, if_true, ARcard]
      simp only [ARcard] at hk
      refine ⟨?_, hk.2⟩
      intro n hn
      rcases List.mem_cons.1 hn with rfl | hn
      · exact hX
      · exact hk.1 n hn
    · simp only [h, if_false, ARcard, ARcardL]
      exact ⟨by simpa using hX, hk, trivial⟩
  · simp only [mkNode, ARcard]
    refine ⟨by simpa using hX, ?_⟩
    rw [ARcardL_iff]
    intro x hx
    unfold sortAR at hx
    have hx' : x ∈ (k :: k2 :: t) :=
      (List.mergeSort_perm (k :: k2 :: t) (fun a b => decide (CT.key S a.char ≤ CT.key S b.char))).mem_iff.1 hx
    exact hc x hx'

theorem ARcard_analyze (L : ℕ) (Bd : Finset ℕ) (t : RT) :
    (∀ X ∈ t.bags, X.card ≤ L) → ARcard L (analyze Bd t) := by
  induction t using RT.ind with
  | h X ks ih =>
    intro hb
    rw [analyze_node, analyzeNode_eq]
    apply ARcard_mkNode
    · exact hb X (by simp [RT.bags])
    · intro k hk
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
      obtain ⟨hp1, _⟩ := List.mem_filter.1 hp
      obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hp1
      exact ih k0 hk0 (fun Y hY => hb Y (by
        simp only [RT.bags, List.mem_cons]
        exact Or.inr ((RT.mem_bagsL_iff ks Y).2 ⟨k0, hk0, hY⟩)))

/-! ## the lemmas -/

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem predJoin_runs (E : Ext5 Δ') (target d : CT) (s : ℕ) (hd : sz d ≤ s) (htg : sz target ≤ s)
    (hPD : E.PD s d target)
    (hB : 1000 + E.cDom s < B) :
    Runs Δ' B fPredJoin [toVal target, toVal d] (toVal (CT.domCB d target)) (E.cDom s + 10) := by
  have h1 := E.domC B s d target hPD hd htg (by omega)
  refine Runs.mk (hΔ _ _ Δ_predJoin) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs145468_0 ?hrun145468_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
     (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

end proofs

end E5D

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5W` -/

section

/-!
# E5 (layer W): tuple-argument wrappers and the `Embeds` statements

Ids `530 …` (the functions of `Embeds` take *one* argument, the tuple):

| id | wrapper of | argument tuple |
|---|---|---|
| 530 `fAnalyzeP` | `analyze` | `(Bd, t)` |
| 531 `fCutAtP` | `cutAt` | `(y, w, c, ns)` |
| 532 `fApplyPlanP` | `applyPlan` | `(v, N, Bd, path, p, t)` |
| 533 `fMergeRealP` | `mergeReal` | `(Bd, ta, tb, target)` |
| 534 `fRealIntroP` | `realIntro` | `(ip, kmax, v, N, Bd, t, target)` (`ip` = id of `introPlans`) |
| 535 `fRealJoinP` | `realJoin` | `(kmax, Bd, ta, tb, target)` |

Tuples are right-nested pairs, `(a, b, c) = (a, (b, c))`.  Every `embeds_*` theorem is stated for an arbitrary table
`Δ'` extending `E5W.Δ` (equivalently `e5Δ`, see `E5Tbl`) and the hypothesis records `Ext5` (norm, key, domC),
`ExtIP` (introPlans), `ExtJ` (joinC), which the assembler instantiates by the theorems of WPs E2/E3.
The costs are `κ · (S+1)^d`-shaped in the size `S` of the argument (and, for `realIntro`/`realJoin`, of the list of plans/join
options), plus the symbolic costs of the external functions; see the docstrings.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

namespace Lax689794Proofs.Fun

namespace E5W

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A

/-! ## the terms -/

theorem extD : E5D.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E5D.Δ_lt h; simp [E5D.size] at this; omega)

/-! ## costs -/

/-! ## the `Embeds` statements -/

end E5W

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E5Tbl` -/

/-!
# E5: the table `e5Tbl` (ids `448 … 535`) and its assembly

`e5Tbl : ℕ → Option Tm` is the union of the layer tables `E5A … E5W` (disjoint ids), `e5Δ = layerΔ e1Δ 448 e5Tbl`
(the E1 functions are contained in it: E5 calls `typical`, `witnesses`, `findPath`).  `E5W.Δ = e5Δ` (`e5_eq`).

**How the assembler uses it.**  Let `T` be the assembled table (`layerΔ Lib.Δ 128 T` the assembled Δ).  If `e1Tbl ⊑ T` and
`e5Tbl ⊑ T` then `e5Δ ⊑ layerΔ Lib.Δ 128 T` (`ext_asm`; `ext_orElse_left/right` for the two usual shapes of `T`), and every
theorem `embeds_* : … Δ' …` of `E5W`, stated for `Δ' ⊒ E5W.Δ`, applies to `Δ' := layerΔ Lib.Δ 128 T`.  External functions:
`CT.norm` (id `E5.idNorm = 166`), `decide (key S a ≤ key S b)` (`E5.idKeyLe = 162`), `CT.domCB` (`E5.idDomC = 181`),
`CT.joinC` (`E5.idJoinC = 177`) come from E2, `CT.introPlans` from E3 (its id is `ExtIP.ip`); they are hypotheses
(`Ext5`, `ExtJ`, `ExtIP` of `E5Ext`).
-/

/-! ### `Lax689794Proofs.Fun.E5Inst` -/

section

/-!
# E5: discharging the external hypotheses from the theorems of E2 and E3

`E5Ext` states what E5 needs from `norm`, `key`, `domCB`, `joinC` (E2) and `introPlans` (E3) as hypothesis records.  Here they
are *instantiated* by the proved theorems `E2.norm_runs_e12`, `E2.keyLe_runs`, `E2.domC_runs_e12`, `E2.joinC_runs_e12`,
`E3C.introPlans_runs` (with abstract costs equal to the thresholds of those theorems, so that the `Runs` facts are
`Runs.mono`-weakened).  Nothing of E5 depends on this file: it is the glue for the assembler.

* `ext5_e2 L` : `Ext5 Δ'` for every `Δ'` containing `e2Δ 152` and `e1Δ`; `Ext5.PD s a b := RB s L a ∧ RB s L b`
  (run sequences of length `≤ L`).
* `extJ_e2` : `ExtJ Δ'` (`PJ kmax a b := ∃ B0, a.Wf B0 kmax ∧ b.Wf B0 kmax`).
* `extIP_e3 …` : `ExtIP Δ'` (`ip = 325`) from `E3C.introPlans_runs`, for the parameters of that theorem.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

namespace Lax689794Proofs.Fun

namespace E5Inst

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT E5

/-- costs of the E2 functions used by E5, as functions of the size bound `s` -/
def cKeyE2 (s : ℕ) : ℕ := 1000 * (s + 1) ^ 2 + 100

def cNormE2 (s : ℕ) : ℕ := 14000 * (s + 1) ^ 5

def cDomE2 (L s : ℕ) : ℕ := (30 * s + 60 * 3 ^ (2 * L) + 100) * (2 * s) + 1000

/-- `E5.Ext5` from E2: `norm` (id 166), `key` (162), `domCB` (181; run sequences of length `≤ L`). -/
def ext5_e2 (L : ℕ) {Δ' : ℕ → Option Tm} (hΔ : E2.e2Δ E1C.fRingTypList ⊑ Δ') (hE1 : E1.e1Δ ⊑ Δ') : Ext5 Δ' where
  cKey := cKeyE2
  keyLe := fun B s S a b hS ha hb hB =>
    (E2.keyLe_runs hΔ B S a b s hS ha hb (by unfold cKeyE2 at hB; omega)).mono (by unfold cKeyE2; omega)
  cNorm := cNormE2
  norm := fun B s c hc hB =>
    (E2.norm_runs_e12 hΔ hE1 B c s hc hB).mono (by
      have : 1 ≤ (s + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
      unfold cNormE2; omega)
  norm_sz := E2.sz_norm_le
  PD := fun s a b => RB s L a ∧ RB s L b
  cDom := cDomE2 L
  domC := fun B s a b hab hsa hsb hB => by
    have hcnt := count_le_sz a
    have hc : (30 * s + 60 * 3 ^ (2 * L) + 100) * (2 * a.count) ≤ (30 * s + 60 * 3 ^ (2 * L) + 100) * (2 * s) :=
      Nat.mul_le_mul_left _ (by have := le_trans hcnt hsa; omega)
    have h := E2.domC_runs_e12 hΔ hE1 B L s a b hab.1 hab.2 hsa hsb (by unfold cDomE2 at hB; omega)
    exact h.mono (by unfold cDomE2; omega)

/-- `E5.ExtJ` from E2 (`joinC`, id 177): `a, b` well formed over a common boundary with entries `≤ kmax`. -/
def extJ_e2 {Δ' : ℕ → Option Tm} (hΔ : E2.e2Δ E1C.fRingTypList ⊑ Δ') (hE1 : E1.e1Δ ⊑ Δ') : ExtJ Δ' where
  PJ := fun kmax a b => ∃ B0 : Finset ℕ, a.Wf B0 kmax ∧ b.Wf B0 kmax
  cJ := fun kmax a b =>
    28000 * (sz a + sz b + 1) * 2 ^ (48 * (a.verts.card + kmax + 2) ^ 3) + 2000 * (sz a + sz b + 1) + 2000 +
      E2.R0k kmax + 1000
  joinC := fun B kmax a b hab hB => by
    obtain ⟨B0, ha, hb⟩ := hab
    have hv : a.verts = B0 := ha.verts_eq
    subst hv
    have h := E2.joinC_runs_e12 hΔ hE1 B ha hb (sz a + sz b) (by omega) (by omega) (by simpa using hB)
    refine h.mono ?_
    have hj : 14000 * (sz a + sz b + 1) * 2 ^ (48 * (a.verts.card + kmax + 2) ^ 3) ≤
        28000 * (sz a + sz b + 1) * 2 ^ (48 * (a.verts.card + kmax + 2) ^ 3) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-! ## a worked assembly: E1 + E2 + E3 + E5 -/

end E5Inst

end Lax689794Proofs.Fun

end

end SourceModule73

-- Lax689794Proofs.Fun.E6bRun
section SourceModule74

/-! ### `Lax689794Proofs.Fun.E4Steps` -/

/-!
# the three table steps, with abstract size parameters

`forgetTable_runs`, `introTable_runs`, `joinTable_runs`: the cost is stated in terms of bounds on the input list
(`L` = length, `s` = size of every entry) and on the intermediate list; `E4Tables` instantiates them with the P1 bounds.
-/

/-! ### `Lax689794Proofs.Fun.E4Arith` -/

/-!
# the arithmetic of the per-node cost bound

`cnode M k = (M+1)^15 · 2^(4000 (k+2)^3)`.  With `Y = (k+2)^3 ≥ 8` every polynomial factor `128 Y + 1`, every numeral
constant and every quantity `L = 2^(a Y)` is a power of two, so each node bound is a chain of `2^_ ≤ 2^_`.
All lemmas are stated for an abstract `Y ≥ 8` (the exponent shapes are the ones the P1 bounds have).
-/

/-! ### forget node -/

/-! ### intro node -/

/-! ### join node -/

/-! ### the same bounds in terms of the step-cost functions -/

/-! ### `Lax689794Proofs.Fun.E4Asm` -/

/-!
# E4 (3b): the three recursion steps of `fTables`, with the callee facts as hypotheses

Small contexts (no numerics), so that `ev_run` and its `simp` side goals are fast.
-/

/-! ### `Lax689794Proofs.Fun.E4Tables` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

/-!
# `tables` as an F-function (recursion over the nice tree), with the closed-form cost

`tables_runs`: for a good nice tree of width `≤ k + 1` whose size / labels are `≤ M`, on a graph word of length `≤ M`,
the function `fTables` computes `tables (adjOfWord x) k nt` within `nt.size · cnode M k` steps, where
`cnode M k = (M+1)^15 · 2^(4000 (k+2)^3)`.
-/

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees CT

theorem Y_ge (k : ℕ) : 8 ≤ (k + 2) ^ 3 := by
  have : 2 ^ 3 ≤ (k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  simpa using this

theorem X_le_Y (k : ℕ) : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _

/-! ### isolated numerics -/

end E4

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E4` -/

/-! ### `Lax689794Proofs.Fun.E4Assembly` -/

/-!
# E4: the worked assembly with E1 + E2 + E3 + E4 — `tables` in the union table

`asm4Tbl = e1Tbl ∪ e2Tbl 152 ∪ e3Tbl ∪ e4Tbl` (ids `128 … 157`, `160 … 182`, `256 … 332`, `384 … 396`) and
`asm4Δ = layerΔ Lib.Δ 128 asm4Tbl`.  The assembler that also adds E5/E6 takes any table `tbl'` with
`E3.asmTbl ⊑ tbl'` and `e4Tbl ⊑ tbl'` (e.g. `orElseΔ asm4Tbl e5Tbl`) and gets `Ext4 (layerΔ Lib.Δ 128 tbl')` from
`Ext4.of_tbl`; then `E_tables` (and every other E4 theorem) holds in `layerΔ Lib.Δ 128 tbl'`.
-/

/-! ### `Lax689794Proofs.Fun.E6bFind` -/

/-!
# `findSome?` with the cost of the *examined prefix* only

`Lib4.findSome_runs` charges every element of the list.  `extract` searches the tables with `findSome?` and each
successful candidate performs a *recursive extraction*, so charging all successful candidates would multiply the
cost by the table length at every level.  Here: `prefixSome f l` is the list of examined elements (up to and including the
first `some`), and `findSome_first_runs` charges `Cn` per non-hit and `Ch` once, for the hit only.
-/

/-! ### `Lax689794Proofs.Fun.E6bDefs` -/

/-!
# the table `e6bTbl` (ids `704 … 767`) — `extract`

`extract adj k nt target` (`Chars/Alg.lean`) searches with `findSome?`; here it is the recursive F-function `fExtract`.

| id | function | arguments |
|---|---|---|
| 704 `fExtract` | `extract (adjOfWord x) k nt target` (an `Option RT`) | `[x, k, nt, target]` |
| 705 `fFgCand` | forget candidate `cq ↦ if forgetC y cq = target then extract c cq else none` | `[(x,k,y,c,target), cq]` |
| 706 `fInCand` | introduce candidate (`realIntro` after a successful recursive extraction) | `[((k+1,v,N),x,k,c,bag,target), cq]` |
| 707 `fJnOuter` | join outer candidate `ca ↦ Tb.findSome? (inner ca)` | `[((x,k,a,b,bag,target), Tb), ca]` |
| 708 `fJnInner` | join inner candidate | `[(ca,x,k,a,b,bag,target), cb]` |
| 709 `fExtractUn` | packed `fExtract` | `[(x, k, nt, target)]` |
| 710 `fExtractFirst` | `match tables … with [] => none | c :: _ => extract … c` (the extraction step of `improveC`) | `[x, k, nt]` |

The tables are computed once per node (`fTables`, E4); `bag`, `nbrs` once per node; the candidates run over the table.
-/

/-! ### `Lax689794Proofs.Fun.E6bMerge` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

/-!
# `realJoin` with the target-sequence length as a separate parameter

**Why this file exists.**  the original (unprimed, now removed) `mergeAR_runs` of `E5D` bounded the cost of one `findPath` call by `fpBound s L`, which contains
`3^(2(L+L)+1+s)`: the length `lw` of the *target run sequence* is bounded by the global size bound `s` (`findPathCost_le`,
hypothesis `lw ≤ s`).  For `realJoin` on the trees built by `extract`, `s` must dominate the size of the *real trees*, which
grows with `|nt|`, so that bound is exponential in `|nt|`.  The run sequences of a characteristic of a boundary of `b` vertices
have length `≤ 2 kmax + 1` (`RB`), a bound independent of the tree.  Here: `fpBound'` with `3^(2(L+L)+1+Ly)`, and the
three statements `mergeAR_runs'`, `mergeKids_runs'`, `mergeReal_runs'`, `realJoin_runs'` re-proved with the extra
hypothesis `RB · Ly` on the target (proofs identical to `E5D`'s; only the `findPath` cost lemma differs).
-/

namespace Lax689794Proofs.Fun

namespace E5D

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees E5 E5A E5C1

/-- the cost of one `findPath` call: chains of at most `s` nodes, entries `≤ L`, target sequence of length `≤ Ly` -/
def fpBound' (s L Ly : ℕ) : ℕ :=
  6000 * (s + 1) * (s + 1) * (4 ^ (L + L + 1) + 1) ^ 2 * (2 * (L + L) + 1 + 2) ^ 2 +
    4 ^ (L + L + 1) * (100 * 3 ^ (2 * (L + L) + 1 + Ly) + 100 * (2 * (L + L) + 1) + 100) + 12 * (s + s) + 200

theorem findPathCost_le' (la lb lw s L Ly : ℕ) (ha : la ≤ s) (hb : lb ≤ s) (hw : lw ≤ Ly) :
    6000 * (la + 1) * (lb + 1) * (4 ^ (L + L + 1) + 1) ^ 2 * (2 * (L + L) + 1 + 2) ^ 2 +
      4 ^ (L + L + 1) * (100 * 3 ^ (2 * (L + L) + 1 + lw) + 100 * (2 * (L + L) + 1) + 100) +
      12 * (la + lb) + 200 ≤ fpBound' s L Ly := by
  unfold fpBound'
  have h1 : 3 ^ (2 * (L + L) + 1 + lw) ≤ 3 ^ (2 * (L + L) + 1 + Ly) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 6000 * (la + 1) * (lb + 1) ≤ 6000 * (s + 1) * (s + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 6000 (by omega)) (by omega)
  have h3 : 6000 * (la + 1) * (lb + 1) * (4 ^ (L + L + 1) + 1) ^ 2 * (2 * (L + L) + 1 + 2) ^ 2 ≤
      6000 * (s + 1) * (s + 1) * (4 ^ (L + L + 1) + 1) ^ 2 * (2 * (L + L) + 1 + 2) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  have h4 : 4 ^ (L + L + 1) * (100 * 3 ^ (2 * (L + L) + 1 + lw) + 100 * (2 * (L + L) + 1) + 100) ≤
      4 ^ (L + L + 1) * (100 * 3 ^ (2 * (L + L) + 1 + Ly) + 100 * (2 * (L + L) + 1) + 100) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- local cost of `mergeAR` -/
def cMA' (s L Ly : ℕ) : ℕ := fpBound' s L Ly + 600 * (s + 3) ^ 2 + 200 * (s + 1) + 300

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

mutual
theorem mergeAR_runs'_rec (s L Ly : ℕ) (hL : L ≤ s) (hB : 1000 + 100 * (s + 1) < B) :
    ∀ (a b : AR) (c : CT), sz a ≤ s → sz b ≤ s → sz c ≤ s → ARcard L a → ARcard L b → CT.RB s Ly c →
    Runs Δ' B fMergeAR [toVal a, toVal b, toVal c] (toVal (mergeAR a b c)) (cMA' s L Ly * cnt a)
  | .run S na ka, .run S' nb kb, .node S'' ty tk, ha, hb, hc, hca, hcb, hrb => by
    have hE1 := Ext.trans extE1 hΔ
    have hΔA : E5A.Δ ⊑ Δ' := Ext.trans extA hΔ
    have hB1 : 1 < B := by omega
    have hna : sz na ≤ s := by have := sz_c_lt S na ka; omega
    have hnb : sz nb ≤ s := by have := sz_c_lt S' nb kb; omega
    have hka : sz ka ≤ s := by have := sz_ks_lt S na ka; omega
    have hkb : sz kb ≤ s := by have := sz_ks_lt S' nb kb; omega
    have hSs : sz S ≤ s := by have := sz_S_lt S na ka; omega
    have hty : sz ty ≤ s := by have := E5R.sz_ct_y_lt S'' ty tk; omega
    have htk : sz tk ≤ s := by have := E5R.sz_ct_ks_lt S'' ty tk; omega
    have hlna := length_le_sz na
    have hlnb := length_le_sz nb
    have hlty := length_le_sz ty
    have hlka := length_le_sz ka
    have hcS := card_le_sz S
    have hcards1 := cards_runs hΔA B na (by omega)
    have hcards2 := cards_runs hΔA B nb (by omega)
    have hlen := Lib4.card_runs (l4 hE1) B S (by omega)
    have hcna : ∀ x ∈ na.map (fun n => n.bag.card), x ≤ L := by
      intro x hx; obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx; exact hca.1 n hn
    have hcnb : ∀ x ∈ nb.map (fun n => n.bag.card), x ≤ L := by
      intro x hx; obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx; exact hcb.1 n hn
    have hfp := E1D.findPath_runs (eD hE1) B (by omega) (na.map (fun n => n.bag.card))
      (nb.map (fun n => n.bag.card)) S.card ty L L hcna hcnb (by simp; omega)
    have hfpc := findPathCost_le' (na.map (fun n => n.bag.card)).length (nb.map (fun n => n.bag.card)).length
      ty.length s L Ly (by simp; omega) (by simp; omega) hrb.2.1
    have hkids := mergeKids_runs'_rec s L Ly hL hB ka kb tk hka hkb htk hca.2 hcb.2 hrb.2.2
    have hk1 : fMergeKids < B := by have : fMergeKids < 1000 := by decide
                                    omega
    have hk2 : fMergeChain < B := by have : fMergeChain < 1000 := by decide
                                     omega
    have hk3 : fCards < B := by have : fCards < 1000 := by decide
                                omega
    have hk4 : fLength < B := by have : fLength < 1000 := by decide
                                 omega
    have hk5 : E1D.fFindPath < B := by have : E1D.fFindPath < 1000 := by decide
                                       omega
    have hcnt := length_le_cntL ka
    have hcntp := cnt_pos (AR.run S na ka)
    have hcm : cMA' s L Ly = fpBound' s L Ly + 600 * (s + 3) ^ 2 + 200 * (s + 1) + 300 := rfl
    have e : cMA' s L Ly * (1 + cntL ka) = cMA' s L Ly + cMA' s L Ly * cntL ka := by ring
    have hs3 : (s + 3) ≤ (s + 3) ^ 2 := le_pw (by omega) (by omega)
    have hlen' : ka.length ≤ s := by omega
    simp only [cnt]
    rcases hfp' : findPath (na.map (fun n => n.bag.card)) (nb.map (fun n => n.bag.card)) S.card ty with _ | path
    · rw [hfp'] at hfp
      refine Runs.mk (hΔ _ _ Δ_mergeAR) ?_
      simp only [mergeAR, hfp', toVal_ar, toVal_ct, toVal_none]
      apply EvLe.mono
      · (apply EvLe.letE; apply Runs.evle ?hargs62251_1 ?hrun62251_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.letE;
         apply Runs.evle ?hargs62251_10 ?hrun62251_10; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.letE;
         apply Runs.evle ?hargs62251_19 ?hrun62251_19; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply Runs.evle ?hargs62251_25 ?hrun62251_25);
         (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst);
         (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 7 => rfl);
         (on_goal 7 => assumption); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.snd);
         (on_goal 5 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT;
         apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
      · rw [e]
        simp only [List.length_map] at *
        omega
    · rw [hfp'] at hfp
      have hpl := findPath_len hfp'
      simp only [List.length_map] at hpl
      have hmc0 := mergeChain_runs hΔ B s hB na nb hna hnb path none
      have hmc : 250 * (s + 3) * path.length ≤ 500 * (s + 3) ^ 2 := by
        calc 250 * (s + 3) * path.length ≤ 250 * (s + 3) * (2 * (s + 3)) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 500 * (s + 3) ^ 2 := by ring
      rcases hks : mergeKids ka kb tk with _ | ks
      · rw [hks] at hkids
        refine Runs.mk (hΔ _ _ Δ_mergeAR) ?_
        simp only [mergeAR, hfp', hks, toVal_ar, toVal_ct, Option.map_none, toVal_none]
        apply EvLe.mono
        · (apply EvLe.letE; apply Runs.evle ?hargs62993_1 ?hrun62993_1;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
           apply EvLe.letE; apply Runs.evle ?hargs62993_10 ?hrun62993_10;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
           apply EvLe.letE; apply Runs.evle ?hargs62993_19 ?hrun62993_19;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
           (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons);
           (on_goal 5 => apply Runs.evle ?hargs62993_25 ?hrun62993_25);
           (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst);
           (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 7 => rfl);
           (on_goal 7 => assumption); (on_goal 5 => apply EvLL.cons);
           (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.snd);
           (on_goal 5 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
           apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
           apply EvLe.letE; apply Runs.evle ?hargs62993_48 ?hrun62993_48;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
           (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
           (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.snd);
           (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
           (on_goal 12 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
        · rw [e]
          simp only [List.length_map] at *
          omega
      · rw [hks] at hkids
        refine Runs.mk (hΔ _ _ Δ_mergeAR) ?_
        simp only [mergeAR, hfp', hks, toVal_ar, toVal_ct, Option.map_some, toVal_some, toVal_none]
        apply EvLe.mono
        · (apply EvLe.letE; apply Runs.evle ?hargs63285_1 ?hrun63285_1;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
           apply EvLe.letE; apply Runs.evle ?hargs63285_10 ?hrun63285_10;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
           apply EvLe.letE; apply Runs.evle ?hargs63285_19 ?hrun63285_19;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
           (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons);
           (on_goal 5 => apply Runs.evle ?hargs63285_25 ?hrun63285_25);
           (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst);
           (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 7 => rfl);
           (on_goal 7 => assumption); (on_goal 5 => apply EvLL.cons);
           (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.snd);
           (on_goal 5 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
           apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
           apply EvLe.letE; apply Runs.evle ?hargs63285_48 ?hrun63285_48;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
           (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
           (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.snd);
           (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
           (on_goal 12 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
           apply EvLe.lit; (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.fst);
           (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.cons);
           (on_goal 5 => apply Runs.evle ?hargs63285_78 ?hrun63285_78);
           (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst);
           (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
           (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.fst);
           (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
           (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.lit);
           (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.snd);
           (on_goal 14 => apply EvLe.var); (on_goal 16 => exact EvLL.nil);
           (on_goal 6 => rfl); (on_goal 6 => rfl); (on_goal 6 => omega); (on_goal 6 => rfl);
           (on_goal 6 => rfl); (on_goal 6 => assumption); (on_goal 5 => apply EvLe.snd);
           (on_goal 5 => apply EvLe.var); omega; rfl; rfl; rfl)
        · rw [e]
          simp only [List.length_map] at *
          omega
theorem mergeKids_runs'_rec (s L Ly : ℕ) (hL : L ≤ s) (hB : 1000 + 100 * (s + 1) < B) :
    ∀ (ka kb : List AR) (tk : List CT), sz ka ≤ s → sz kb ≤ s → sz tk ≤ s → ARcardL L ka → ARcardL L kb → CT.RBL s Ly tk →
    Runs Δ' B fMergeKids [toVal ka, toVal kb, toVal tk] (toVal (mergeKids ka kb tk))
      (cMA' s L Ly * cntL ka + 40 * ka.length + 20)
  | [], [], [], _, _, _, _, _, _ => by
    refine Runs.mk (hΔ _ _ Δ_mergeKids) ?_
    simp only [mergeKids, cntL, toVal_some, toVal_nil]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT; apply EvLe.isNatT;
       apply EvLe.var; rfl; rfl; simp; apply EvLe.cons; apply EvLe.lit;
       (on_goal 3 => apply EvLe.lit); omega; rfl; omega; rfl)
    · omega
  | [], [], _ :: _, _, _, _, _, _, _ => by
    refine Runs.mk (hΔ _ _ Δ_mergeKids) ?_
    simp only [mergeKids, cntL, toVal_none]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteF; apply EvLe.isNatF;
       apply EvLe.var; rfl; rfl; rfl; apply EvLe.lit; omega; rfl)
    · omega
  | [], _ :: _, _, _, _, _, _, _, _ => by
    refine Runs.mk (hΔ _ _ Δ_mergeKids) ?_
    simp only [mergeKids, cntL, toVal_none]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.lit; omega; rfl)
    · omega
  | _ :: _, [], _, _, _, _, _, _, _ => by
    refine Runs.mk (hΔ _ _ Δ_mergeKids) ?_
    simp only [mergeKids, toVal_none]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · omega
  | _ :: _, _ :: _, [], _, _, _, _, _, _ => by
    refine Runs.mk (hΔ _ _ Δ_mergeKids) ?_
    simp only [mergeKids, toVal_none]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.isNatT;
       apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · omega
  | a :: as, b :: bs, t :: ts, hka, hkb, htk, hca, hcb, hrb => by
    have ha : sz a ≤ s := by have := sz_head_lt a as; omega
    have has : sz as ≤ s := by have := sz_tail_lt a as; omega
    have hb : sz b ≤ s := by have := sz_head_lt b bs; omega
    have hbs : sz bs ≤ s := by have := sz_tail_lt b bs; omega
    have ht : sz t ≤ s := by have := sz_head_lt t ts; omega
    have hts : sz ts ≤ s := by have := sz_tail_lt t ts; omega
    have h1 := mergeAR_runs'_rec s L Ly hL hB a b t ha hb ht hca.1 hcb.1 hrb.1
    have h2 := mergeKids_runs'_rec s L Ly hL hB as bs ts has hbs hts hca.2 hcb.2 hrb.2
    have hk1 : fMergeAR < B := by have : fMergeAR < 1000 := by decide
                                  omega
    have hk2 : fMergeKids < B := by have : fMergeKids < 1000 := by decide
                                    omega
    have hcm : cMA' s L Ly = fpBound' s L Ly + 600 * (s + 3) ^ 2 + 200 * (s + 1) + 300 := rfl
    have e : cMA' s L Ly * (cnt a + cntL as) = cMA' s L Ly * cnt a + cMA' s L Ly * cntL as := by ring
    have hcp := cnt_pos a
    refine Runs.mk (hΔ _ _ Δ_mergeKids) ?_
    rcases hr : mergeAR a b t with _ | r
    · rw [hr] at h1
      simp only [mergeKids, hr, toVal_cons, toVal_none, cntL, List.length_cons]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.isNatF;
         apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle ?hargs65952_19 ?hrun65952_19; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.fst); (on_goal 7 => apply EvLe.var);
         (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT; apply EvLe.isNatT;
         apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
      · rw [e]; omega
    · rw [hr] at h1
      rcases hrs : mergeKids as bs ts with _ | rs
      · rw [hrs] at h2
        simp only [mergeKids, hr, hrs, Option.map_none, toVal_cons, toVal_none, cntL,
          List.length_cons]
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
           apply Runs.evle ?hargs66225_19 ?hrun66225_19; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
           (on_goal 7 => apply EvLe.fst); (on_goal 7 => apply EvLe.var);
           (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
           apply Runs.evle ?hargs66225_41 ?hrun66225_41; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
           (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
           (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
        · rw [e]; omega
      · rw [hrs] at h2
        simp only [mergeKids, hr, hrs, Option.map_some, toVal_cons, toVal_some, toVal_none, cntL,
          List.length_cons]
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
           apply Runs.evle ?hargs66441_19 ?hrun66441_19; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
           (on_goal 7 => apply EvLe.fst); (on_goal 7 => apply EvLe.var);
           (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
           apply Runs.evle ?hargs66441_41 ?hrun66441_41; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
           (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
           (on_goal 9 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
           apply EvLe.lit; (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.snd);
           (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.snd);
           (on_goal 5 => apply EvLe.var); omega; rfl; rfl; rfl)
        · rw [e]; omega
end

end proofs

theorem mergeAR_runs'_pair : (type_of% @mergeAR_runs'_rec) ∧ (type_of% @mergeKids_runs'_rec) :=
  ⟨@mergeAR_runs'_rec, @mergeKids_runs'_rec⟩

theorem mergeAR_runs' : type_of% @mergeAR_runs'_rec := mergeAR_runs'_pair.1

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

/-- cost of `mergeReal` -/
def cMergeReal' (s L Ly ck6 : ℕ) : ℕ :=
  2 * (E5B.cA s ck6 * s) + cMA' (5 * s) L Ly * (5 * s) + 100 * (900 * (s * s) + 1) * (900 * (s * s)) + 100

theorem mergeReal_runs' (E : Ext5 Δ') (Bd : Finset ℕ) (ta tb : RT) (target : CT) (s L Ly : ℕ)
    (hBd : sz Bd ≤ s) (hta : sz ta ≤ s) (htb : sz tb ≤ s) (htg : sz target ≤ s) (hL : L ≤ 5 * s)
    (hca : ∀ X ∈ ta.bags, X.card ≤ L) (hcb : ∀ X ∈ tb.bags, X.card ≤ L) (hRB : CT.RB (5 * s) Ly target)
    (hB : 200000 + 100000 * (s + 1) ^ 2 + E.cKey (6 * s) < B) :
    Runs Δ' B fMergeReal [toVal Bd, toVal ta, toVal tb, toVal target] (toVal (mergeReal Bd ta tb target))
      (cMergeReal' s L Ly (E.cKey (6 * s))) := by
  have hq : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
  have hq2 : 0 ≤ (s + 1) ^ 2 := Nat.zero_le _
  have hB1 : 1000 + 100 * (6 * s + 1) + E.cKey (6 * s) < B := by nlinarith
  have hB2 : 1000 + 100 * (5 * s + 1) < B := by nlinarith
  have hΔB : E5B.Δ ⊑ Δ' := Ext.trans extB hΔ
  have h1 := E5B.analyze_runs hΔB B E Bd s hBd hB1 ta hta
  have h2 := E5B.analyze_runs hΔB B E Bd s hBd hB1 tb htb
  have sa := le_trans (E5B.sz_analyze_le Bd ta) (by omega : 5 * sz ta ≤ 5 * s)
  have sb := le_trans (E5B.sz_analyze_le Bd tb) (by omega : 5 * sz tb ≤ 5 * s)
  have hm := mergeAR_runs' hΔ B (5 * s) L Ly hL hB2 (analyze Bd ta) (analyze Bd tb) target sa sb (by omega)
    (ARcard_analyze L Bd ta hca) (ARcard_analyze L Bd tb hcb) hRB
  have ca := le_trans (cnt_le_sz (analyze Bd ta)) sa
  have t1 : E5B.cA s (E.cKey (6 * s)) * ta.size ≤ E5B.cA s (E.cKey (6 * s)) * s :=
    Nat.mul_le_mul_left _ (le_trans (size_le_sz ta) hta)
  have t2 : E5B.cA s (E.cKey (6 * s)) * tb.size ≤ E5B.cA s (E.cKey (6 * s)) * s :=
    Nat.mul_le_mul_left _ (le_trans (size_le_sz tb) htb)
  have t3 : cMA' (5 * s) L Ly * cnt (analyze Bd ta) ≤ cMA' (5 * s) L Ly * (5 * s) := Nat.mul_le_mul_left _ ca
  have hk1 : fMergeAR < B := by have : fMergeAR < 1000 := by decide
                                omega
  have hk2 : E5B.fAnalyze < B := by have : E5B.fAnalyze < 1000 := by decide
                                    omega
  have hk3 : E5A.fToRT < B := by have : E5A.fToRT < 1000 := by decide
                                 omega
  have hgoal : mergeReal Bd ta tb target = (mergeAR (analyze Bd ta) (analyze Bd tb) target).map AR.toRT := rfl
  rw [hgoal]
  rcases hr : mergeAR (analyze Bd ta) (analyze Bd tb) target with _ | r
  · rw [hr] at hm
    refine Runs.mk (hΔ _ _ Δ_mergeReal) ?_
    simp only [Option.map_none]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs69408_1 ?hrun69408_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply Runs.evle ?hargs69408_3 ?hrun69408_3);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => rfl);
       (on_goal 5 => assumption); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply Runs.evle ?hargs69408_13 ?hrun69408_13);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => rfl);
       (on_goal 5 => assumption); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit;
       omega; rfl)
    · unfold cMergeReal'; omega
  · rw [hr] at hm
    have hsr := sz_mergeAR_le _ _ target r hr
    have hsr' : sz r ≤ 900 * (s * s) := by
      have : (sz (analyze Bd ta) + sz (analyze Bd tb)) ^ 2 ≤ (10 * s) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have e : (10 * s) ^ 2 = 100 * (s * s) := by ring
      omega
    have hcr := le_trans (cnt_le_sz r) hsr'
    have hrt := E5A.toRT_runs (Ext.trans extA hΔ) B (900 * (s * s)) (by nlinarith) r hsr'
    have t4 : 100 * (900 * (s * s) + 1) * cnt r ≤ 100 * (900 * (s * s) + 1) * (900 * (s * s)) :=
      Nat.mul_le_mul_left _ hcr
    refine Runs.mk (hΔ _ _ Δ_mergeReal) ?_
    simp only [Option.map_some, toVal_some]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs70130_1 ?hrun70130_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply Runs.evle ?hargs70130_3 ?hrun70130_3);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => rfl);
       (on_goal 5 => assumption); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply Runs.evle ?hargs70130_13 ?hrun70130_13);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => rfl);
       (on_goal 5 => assumption); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.lit; (on_goal 3 => apply Runs.evle ?hargs70130_35 ?hrun70130_35);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => assumption); omega; rfl)
    · unfold cMergeReal'; omega

/-- cost of `realJoin` -/
def cRealJoin' (s L Ly Lj cnorm5 cdom ck6 cj : ℕ) : ℕ :=
  2 * (200 * (s + 1) * s + cnorm5 + 8) + cj + (24 * Lj + 6 + Lj * (cdom + 10)) + cMergeReal' s L Ly ck6 + 100

theorem realJoin_runs' (E : Ext5 Δ') (X : ExtJ Δ') (kmax : ℕ) (Bd : Finset ℕ) (ta tb : RT) (target : CT)
    (s L Ly Lj : ℕ) (hBd : sz Bd ≤ s) (hta : sz ta ≤ s) (htb : sz tb ≤ s) (htg : sz target ≤ s) (hL : L ≤ 5 * s)
    (hca : ∀ X ∈ ta.bags, X.card ≤ L) (hcb : ∀ X ∈ tb.bags, X.card ≤ L)
    (hPJ : X.PJ kmax (ta.char Bd) (tb.char Bd)) (hLen : (CT.joinC kmax (ta.char Bd) (tb.char Bd)).length ≤ Lj)
    (hjs : ∀ d ∈ CT.joinC kmax (ta.char Bd) (tb.char Bd), sz d ≤ s)
    (hPD : ∀ d ∈ CT.joinC kmax (ta.char Bd) (tb.char Bd), E.PD s d target)
    (hRB : ∀ d ∈ CT.joinC kmax (ta.char Bd) (tb.char Bd), CT.RB (5 * s) Ly d)
    (hB : 200000 + 100000 * (s + 1) ^ 2 + E.cKey (6 * s) + E.cNorm (5 * s) + E.cDom s +
      X.cJ kmax (ta.char Bd) (tb.char Bd) < B) :
    Runs Δ' B fRealJoin [toVal kmax, toVal Bd, toVal ta, toVal tb, toVal target]
      (toVal (realJoin kmax Bd ta tb target))
      (cRealJoin' s L Ly Lj (E.cNorm (5 * s)) (E.cDom s) (E.cKey (6 * s)) (X.cJ kmax (ta.char Bd) (tb.char Bd))) := by
  have hE1 := Ext.trans extE1 hΔ
  have hq2 : s + 1 ≤ (s + 1) ^ 2 := le_pw (by omega) (by omega)
  have hch1 := E5A.char_runs (Ext.trans extA hΔ) B E Bd ta s hta hBd (by nlinarith)
  have hch2 := E5A.char_runs (Ext.trans extA hΔ) B E Bd tb s htb hBd (by nlinarith)
  have hjc := X.joinC B kmax (ta.char Bd) (tb.char Bd) hPJ (by omega)
  have hfind := Lib4.find_runs (l4 hE1) B fPredJoin (toVal target) (fun d => CT.domCB d target)
    (fun _ => E.cDom s + 10) (CT.joinC kmax (ta.char Bd) (tb.char Bd))
    (fun d hd => predJoin_runs hΔ B E target d s (hjs d hd) htg (hPD d hd) (by nlinarith)) (by omega)
  simp only [E5.sum_map_const] at hfind
  have hmul : (CT.joinC kmax (ta.char Bd) (tb.char Bd)).length * (E.cDom s + 10) ≤ Lj * (E.cDom s + 10) :=
    Nat.mul_le_mul_right _ hLen
  have hts1 : 200 * (s + 1) * ta.size ≤ 200 * (s + 1) * s := Nat.mul_le_mul_left _ (le_trans (size_le_sz ta) hta)
  have hts2 : 200 * (s + 1) * tb.size ≤ 200 * (s + 1) * s := Nat.mul_le_mul_left _ (le_trans (size_le_sz tb) htb)
  have hk1 : fChar < B := by have : fChar < 1000 := by decide
                             nlinarith
  have hk2 : fPredJoin < B := by have : fPredJoin < 1000 := by decide
                                 nlinarith
  have hk3 : fMergeReal < B := by have : fMergeReal < 1000 := by decide
                                  nlinarith
  have hk4 : Lib4.fFind < B := by have : Lib4.fFind < 1000 := by decide
                                  nlinarith
  have hgoal : realJoin kmax Bd ta tb target =
      ((CT.joinC kmax (ta.char Bd) (tb.char Bd)).find? (fun d => CT.domCB d target)).bind
        (mergeReal Bd ta tb) := rfl
  rw [hgoal]
  rcases hf : (CT.joinC kmax (ta.char Bd) (tb.char Bd)).find? (fun d => CT.domCB d target) with _ | d
  · rw [hf] at hfind
    refine Runs.mk (hΔ _ _ Δ_realJoin) ?_
    simp only [Option.bind_none]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs73327_1 ?hrun73327_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle ?hargs73327_5 ?hrun73327_5);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => rfl);
       (on_goal 6 => assumption); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle ?hargs73327_15 ?hrun73327_15);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => rfl);
       (on_goal 6 => assumption); (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?hargs73327_28 ?hrun73327_28;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.lit);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · unfold cRealJoin'; omega
  · rw [hf] at hfind
    have hdm : d ∈ CT.joinC kmax (ta.char Bd) (tb.char Bd) := List.mem_of_find?_eq_some hf
    have hmr := mergeReal_runs' hΔ B E Bd ta tb d s L Ly hBd hta htb (hjs d hdm) hL hca hcb (hRB d hdm) (by nlinarith)
    refine Runs.mk (hΔ _ _ Δ_realJoin) ?_
    simp only [Option.bind_some, toVal_some]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs73716_1 ?hrun73716_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle ?hargs73716_5 ?hrun73716_5);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => rfl);
       (on_goal 6 => assumption); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle ?hargs73716_15 ?hrun73716_15);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => rfl);
       (on_goal 6 => assumption); (on_goal 4 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => assumption); apply EvLe.letE; apply Runs.evle ?hargs73716_28 ?hrun73716_28;
       (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.lit);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 3 => omega); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs73716_47 ?hrun73716_47; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · unfold cRealJoin'; omega

end proofs

end E5D

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bMath1` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

/-!
# mathematics of the extraction cost analysis, part 1

* `char_wf` : the characteristic of a connected real tree covering the boundary is a well-formed characteristic
  (`Wf B (w+1)`) when the tree has width `w`.  (`extract` calls `realIntro`/`realJoin` on `t.char B` for the *real* trees
  it built, not on table entries, so the size bounds of the tables do not apply to them directly.)
-/

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT

mutual
theorem loc_prof_rec (B : Finset ℕ) : ∀ t : RT, Loc B (RT.prof B t)
  | .node X ks => by
    rw [RT.prof_node]
    refine ⟨Finset.inter_subset_right, typical_singleton _, by simp, ?_, ?_⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact Finset.card_le_card Finset.inter_subset_left
    · rw [← RT.profL_eq_map B ks]
      exact locL_profL_rec B ks
theorem locL_profL_rec (B : Finset ℕ) : ∀ ks : List RT, LocL B (RT.profL B ks)
  | [] => trivial
  | k :: ks => ⟨loc_prof_rec B k, locL_profL_rec B ks⟩
end

theorem loc_prof_pair : (type_of% @loc_prof_rec) ∧ (type_of% @locL_profL_rec) :=
  ⟨@loc_prof_rec, @locL_profL_rec⟩

theorem loc_prof : type_of% @loc_prof_rec := loc_prof_pair.1

/-- the characteristic of a connected real tree of width `w` covering `B` is well formed -/
theorem char_wf {B : Finset ℕ} {t : RT} {w : ℕ} (hc : t.Conn) (hB : B ⊆ t.verts) (hw : t.Width w) :
    (t.char B).Wf B (w + 1) := by
  unfold RT.char
  refine ⟨?_, good_norm _ (loc_prof B t) (RT.conn_prof B t hc), conn_norm _ (RT.conn_prof B t hc), ?_⟩
  · rw [verts_norm]
    ext u
    rw [RT.mem_verts_prof]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨hB h, h⟩
  · exact le_trans (maxEntry_norm_le _) (maxEntry_prof_le B t hw)

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bMath2` -/

/-!
# mathematics of the extraction cost analysis, part 2

Run sequences of the *un-normalised* results of `introPlans` (the inputs of `norm` and `domCB` in `realIntro`) have entries
`≤ maxEntry t + 1` (a region gets the new vertex) or `≤ b + 1` (a new branch: `M ∪ {v}`), so their run sequences have length
`≤ 2 K + 1`, and the plans themselves have size polynomial in `count t` and `b`.
-/

/-! ### sizes of the plans -/

/-! ### `Lax689794Proofs.Fun.E6bZ` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

/-!
# the `Z`-calculus

`x ≤ Z^p` bounds: monotone in `p`, closed under `*` (exponents add), `+` (exponent `+1`), `+1`, powers, and multiplication by a
numeral `c ≤ Z`.  Used to bound the polynomial cost functions of E2/E3/E5 (whose arguments are all `≤ Z^p` for the common
ceiling `Z = Zc M k`).
-/

namespace Lax689794Proofs.Fun

namespace E6b

section zcalc

variable {Z : ℕ}

theorem zb_mono {x p q : ℕ} (h : x ≤ Z ^ p) (hpq : p ≤ q) (hZ : 1 ≤ Z) : x ≤ Z ^ q :=
  le_trans h (Nat.pow_le_pow_right hZ hpq)

theorem zb_mul {x y p q : ℕ} (h1 : x ≤ Z ^ p) (h2 : y ≤ Z ^ q) : x * y ≤ Z ^ (p + q) := by
  rw [pow_add]; exact Nat.mul_le_mul h1 h2

theorem zb_add {x y p r : ℕ} (h1 : x ≤ Z ^ p) (h2 : y ≤ Z ^ p) (hZ : 2 ≤ Z) (hpr : p + 1 ≤ r) : x + y ≤ Z ^ r := by
  have h3 : Z ^ p + Z ^ p ≤ Z ^ (p + 1) := by
    rw [pow_succ]
    have : 1 ≤ Z ^ p := Nat.one_le_pow _ _ (by omega)
    nlinarith
  exact le_trans (by omega) (le_trans h3 (Nat.pow_le_pow_right (by omega) hpr))

theorem zb_add' {x y p q r : ℕ} (h1 : x ≤ Z ^ p) (h2 : y ≤ Z ^ q) (hZ : 2 ≤ Z) (hp : p ≤ r) (hq : q ≤ r) :
    x + y ≤ Z ^ (r + 1) :=
  zb_add (zb_mono h1 hp (by omega)) (zb_mono h2 hq (by omega)) hZ le_rfl

theorem zb_succ {x p : ℕ} (h : x ≤ Z ^ p) (hZ : 2 ≤ Z) : x + 1 ≤ Z ^ (p + 1) :=
  zb_add (zb_mono h le_rfl (by omega)) (by
    have : 1 ≤ Z ^ p := Nat.one_le_pow _ _ (by omega)
    omega) hZ le_rfl

theorem zb_pow {x p : ℕ} (h : x ≤ Z ^ p) (n : ℕ) : x ^ n ≤ Z ^ (p * n) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left h n

theorem zb_num {c : ℕ} (hc : c ≤ Z) : c ≤ Z ^ 1 := by simpa using hc

theorem zb_cmul {c x p : ℕ} (hc : c ≤ Z) (h : x ≤ Z ^ p) : c * x ≤ Z ^ (1 + p) := by
  have := zb_mul (zb_num hc) h
  simpa [add_comm] using this

theorem cnum {c : ℕ} (hc : c ≤ 2 ^ 200) (hZ : 2 ^ 200 ≤ Z) : c ≤ Z := le_trans hc hZ

/-! ### the cost functions of E2, E5 -/

variable (hZ : 2 ^ 200 ≤ Z)

include hZ

theorem hZ2 : 2 ≤ Z := le_trans (by norm_num) hZ

theorem hZ1 : 1 ≤ Z := le_trans (by norm_num) hZ

theorem cKeyE2_z {s p : ℕ} (hs : s ≤ Z ^ p) : E5Inst.cKeyE2 s ≤ Z ^ (2 * p + 4) := by
  have h1 := zb_succ hs (hZ2 hZ)
  have h2 := zb_pow h1 2
  have h3 := zb_cmul (cnum (by norm_num : 1000 ≤ 2 ^ 200) hZ) h2
  have h4 := zb_num (cnum (by norm_num : 100 ≤ 2 ^ 200) hZ)
  have := zb_add' h3 h4 (hZ2 hZ) (r := 2 * p + 3) (by omega) (by omega)
  unfold E5Inst.cKeyE2
  exact zb_mono this (by omega) (hZ1 hZ)

theorem cNormE2_z {s p : ℕ} (hs : s ≤ Z ^ p) : E5Inst.cNormE2 s ≤ Z ^ (5 * p + 6) := by
  have h1 := zb_succ hs (hZ2 hZ)
  have h2 := zb_pow h1 5
  have h3 := zb_cmul (cnum (by norm_num : 14000 ≤ 2 ^ 200) hZ) h2
  unfold E5Inst.cNormE2
  exact zb_mono h3 (by omega) (hZ1 hZ)

theorem cDomE2_z {L s p t : ℕ} (h3 : 3 ^ (2 * L) ≤ Z ^ t) (ht : t ≤ p) (hs : s ≤ Z ^ p) :
    E5Inst.cDomE2 L s ≤ Z ^ (2 * p + 5) := by
  have a1 := zb_cmul (cnum (by norm_num : 30 ≤ 2 ^ 200) hZ) hs
  have a2 := zb_cmul (cnum (by norm_num : 60 ≤ 2 ^ 200) hZ) h3
  have a3 := zb_add' a1 a2 (hZ2 hZ) (r := p + 1) (by omega) (by omega)
  have a4 := zb_num (cnum (by norm_num : 100 ≤ 2 ^ 200) hZ)
  have a5 := zb_add' a3 a4 (hZ2 hZ) (r := p + 2) (by omega) (by omega)
  have a6 := zb_cmul (cnum (by norm_num : 2 ≤ 2 ^ 200) hZ) hs
  have a7 := zb_mul a5 a6
  have a8 := zb_num (cnum (by norm_num : 1000 ≤ 2 ^ 200) hZ)
  have a9 := zb_add' a7 a8 (hZ2 hZ) (r := 2 * p + 4) (by omega) (by omega)
  unfold E5Inst.cDomE2
  exact zb_mono a9 (by omega) (hZ1 hZ)

theorem cSort_z {s ck p q : ℕ} (hs : s ≤ Z ^ p) (hck : ck ≤ Z ^ q) (hq : q ≤ 4 * p + 5) :
    E5B.cSort s ck ≤ Z ^ (6 * p + 10) := by
  have b1 := zb_succ hs (hZ2 hZ)
  have b2 := zb_pow b1 4
  have b3 := zb_cmul (cnum (by norm_num : 800 ≤ 2 ^ 200) hZ) b2
  have b4 := zb_add' b3 hck (hZ2 hZ) (r := 4 * p + 5) (by omega) hq
  have b5 := zb_add' b4 (zb_num (cnum (by norm_num : 80 ≤ 2 ^ 200) hZ)) (hZ2 hZ) (r := 4 * p + 6) (by omega) (by omega)
  have b6 := zb_pow b1 2
  have b7 := zb_mul b5 b6
  have b8 := zb_add' b7 (zb_num (cnum (by norm_num : 8 ≤ 2 ^ 200) hZ)) (hZ2 hZ) (r := 6 * p + 9) (by omega) (by omega)
  unfold E5B.cSort
  exact zb_mono b8 (by omega) (hZ1 hZ)

theorem cAN_z {s ck p q : ℕ} (hs : s ≤ Z ^ p) (hck : ck ≤ Z ^ q) (hq : q ≤ 4 * p + 5) :
    E5B.cAN s ck ≤ Z ^ (6 * p + 11) := by
  have h1 := zb_succ hs (hZ2 hZ)
  have h2 := zb_pow h1 2
  have h3 := zb_cmul (cnum (by norm_num : 1000 ≤ 2 ^ 200) hZ) h2
  have h4 := cSort_z hZ hs hck hq
  have := zb_add' h3 h4 (hZ2 hZ) (r := 6 * p + 10) (by omega) le_rfl
  unfold E5B.cAN
  exact zb_mono this (by omega) (hZ1 hZ)

theorem cA_z {s ck p q : ℕ} (hs : s ≤ Z ^ p) (hck : ck ≤ Z ^ q) (hq : q ≤ 4 * p + 9) :
    E5B.cA s ck ≤ Z ^ (6 * p + 19) := by
  have h6 := zb_cmul (cnum (by norm_num : 6 ≤ 2 ^ 200) hZ) hs
  have h1 := cAN_z hZ h6 hck (p := 1 + p) (by omega)
  have h2 := zb_cmul (cnum (by norm_num : 20 ≤ 2 ^ 200) hZ) hs
  have h3 := zb_add' h1 h2 (hZ2 hZ) (r := 6 * (1 + p) + 11) (by omega) (by omega)
  have h4 := zb_add' h3 (zb_num (cnum (by norm_num : 100 ≤ 2 ^ 200) hZ)) (hZ2 hZ) (r := 6 * (1 + p) + 12) (by omega) (by omega)
  unfold E5B.cA
  exact zb_mono h4 (by omega) (hZ1 hZ)

theorem fpBound'_z {s L Ly p t : ℕ} (hs : s ≤ Z ^ p) (h4 : 4 ^ (L + L + 1) ≤ Z ^ t)
    (h3 : 3 ^ (2 * (L + L) + 1 + Ly) ≤ Z ^ t) (hL : 2 * (L + L) + 1 + 2 ≤ Z ^ t) :
    E5D.fpBound' s L Ly ≤ Z ^ (2 * p + 4 * t + 8) := by
  have hs1 := zb_succ hs (hZ2 hZ)
  have A1 := zb_cmul (cnum (by norm_num : 6000 ≤ 2 ^ 200) hZ) hs1
  have A2 := zb_mul A1 hs1
  have A3 := zb_pow (zb_succ h4 (hZ2 hZ)) 2
  have A4 := zb_mul A2 A3
  have A5 := zb_pow hL 2
  have A6 := zb_mul A4 A5
  have B1 := zb_cmul (cnum (by norm_num : 100 ≤ 2 ^ 200) hZ) h3
  have hL1 : 2 * (L + L) + 1 ≤ Z ^ t := le_trans (by omega) hL
  have B2 := zb_cmul (cnum (by norm_num : 100 ≤ 2 ^ 200) hZ) hL1
  have B3 := zb_add' B1 B2 (hZ2 hZ) (r := t + 1) (by omega) (by omega)
  have B4 := zb_add' B3 (zb_num (cnum (by norm_num : 100 ≤ 2 ^ 200) hZ)) (hZ2 hZ) (r := t + 2) (by omega) (by omega)
  have B5 := zb_mul h4 B4
  have C1 := zb_add' hs hs (hZ2 hZ) (r := p) le_rfl le_rfl
  have C2 := zb_cmul (cnum (by norm_num : 12 ≤ 2 ^ 200) hZ) C1
  have D1 := zb_add' A6 B5 (hZ2 hZ) (r := 2 * p + 4 * t + 5) (by omega) (by omega)
  have D2 := zb_add' D1 C2 (hZ2 hZ) (r := 2 * p + 4 * t + 6) (by omega) (by omega)
  have D3 := zb_add' D2 (zb_num (cnum (by norm_num : 200 ≤ 2 ^ 200) hZ)) (hZ2 hZ) (r := 2 * p + 4 * t + 7) (by omega) (by omega)
  unfold E5D.fpBound'
  exact zb_mono D3 (by omega) (hZ1 hZ)

theorem cMA'_z {s L Ly p t : ℕ} (hs : s ≤ Z ^ p) (h4 : 4 ^ (L + L + 1) ≤ Z ^ t)
    (h3 : 3 ^ (2 * (L + L) + 1 + Ly) ≤ Z ^ t) (hL : 2 * (L + L) + 1 + 2 ≤ Z ^ t) :
    E5D.cMA' s L Ly ≤ Z ^ (2 * p + 4 * t + 11) := by
  have F := fpBound'_z hZ hs h4 h3 hL
  have hs3 := zb_add' hs (zb_num (cnum (by norm_num : 3 ≤ 2 ^ 200) hZ)) (hZ2 hZ) (r := p + 1) (by omega) (by omega)
  have G1 := zb_cmul (cnum (by norm_num : 600 ≤ 2 ^ 200) hZ) (zb_pow hs3 2)
  have G2 := zb_cmul (cnum (by norm_num : 200 ≤ 2 ^ 200) hZ) (zb_succ hs (hZ2 hZ))
  have H1 := zb_add' F G1 (hZ2 hZ) (r := 2 * p + 4 * t + 8) (by omega) (by omega)
  have H2 := zb_add' H1 G2 (hZ2 hZ) (r := 2 * p + 4 * t + 9) (by omega) (by omega)
  have H3 := zb_add' H2 (zb_num (cnum (by norm_num : 300 ≤ 2 ^ 200) hZ)) (hZ2 hZ) (r := 2 * p + 4 * t + 10) (by omega) (by omega)
  unfold E5D.cMA'
  exact zb_mono H3 (by omega) (hZ1 hZ)

theorem cMergeReal'_z {s L Ly ck p q t : ℕ} (hs : s ≤ Z ^ p) (hck : ck ≤ Z ^ q) (hq : q ≤ 4 * p + 9)
    (h4 : 4 ^ (L + L + 1) ≤ Z ^ t) (h3 : 3 ^ (2 * (L + L) + 1 + Ly) ≤ Z ^ t) (hL : 2 * (L + L) + 1 + 2 ≤ Z ^ t) :
    E5D.cMergeReal' s L Ly ck ≤ Z ^ (7 * p + 4 * t + 24) := by
  have hcA := cA_z hZ hs hck hq
  have T1 := zb_cmul (cnum (by norm_num : 2 ≤ 2 ^ 200) hZ) (zb_mul hcA hs)
  have s5 := zb_cmul (cnum (by norm_num : 5 ≤ 2 ^ 200) hZ) hs
  have hma := cMA'_z hZ s5 h4 h3 hL
  have T2 := zb_mul hma s5
  have ss := zb_mul hs hs
  have w1 := zb_cmul (cnum (by norm_num : 900 ≤ 2 ^ 200) hZ) ss
  have w2 := zb_succ w1 (hZ2 hZ)
  have w3 := zb_cmul (cnum (by norm_num : 100 ≤ 2 ^ 200) hZ) w2
  have T3 := zb_mul w3 w1
  have v1 := zb_add' T1 T2 (hZ2 hZ) (r := 7 * p + 4 * t + 21) (by omega) (by omega)
  have v2 := zb_add' v1 T3 (hZ2 hZ) (r := 7 * p + 4 * t + 22) (by omega) (by omega)
  have v3 := zb_add' v2 (zb_num (cnum (by norm_num : 100 ≤ 2 ^ 200) hZ)) (hZ2 hZ) (r := 7 * p + 4 * t + 23) (by omega) (by omega)
  unfold E5D.cMergeReal'
  exact zb_mono v3 (by omega) (hZ1 hZ)

end zcalc

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bNum` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

/-!
# the arithmetic of the cost bounds

`Yk k = (k+2)^3`, `Zc M k = (M+1) · 2^(1728 Yk k)`: a *common ceiling*.  Every quantity of the cost analysis is at most
a power of `Zc M k`: `M+1 ≤ Zc`, `2^(1728 Y) ≤ Zc`, `k+2 ≤ Y ≤ 2^Y`, constants `≤ 2^Y` (as `Y ≥ 8`).  The cost functions of
E2/E3/E5 are polynomials in the sizes, so bounding all their arguments by `Zc^a` bounds them by `C · Zc^d`.
-/

namespace Lax689794Proofs.Fun

namespace E6b

open E5R E5D

theorem Yk_ge (k : ℕ) : 8 ≤ Yk k := E4.Y_ge k

theorem lin_Yk (k : ℕ) : k + 2 ≤ Yk k := E4.X_le_Y k

theorem Zc_ge_pow (M k : ℕ) : 2 ^ (1728 * Yk k) ≤ Zc M k := by
  unfold Zc
  exact Nat.le_mul_of_pos_left _ (by omega)

/-! ## the parameters of the `realIntro` call -/

/-- bound on the sizes of everything `realIntro` is applied to (trees, plans, characteristics) -/
def sI (M k : ℕ) : ℕ := 16000 * Yk k * (M + 1)

/-- bound on the run-sequence length of the results of `introPlans`: `2 (k+3) + 1` -/
def LrI (k : ℕ) : ℕ := 2 * k + 7

/-- bound on the number of plans -/
def LenI (k : ℕ) : ℕ := 2 ^ (1728 * Yk k)

/-- bound on every natural number of the input of `introPlans` -/
def UI (M k : ℕ) : ℕ := M + 128 * Yk k + k + 2

/-! ### the basic bounds by powers of `Zc` -/

theorem Zc_big (M k : ℕ) : 2 ^ 200 ≤ Zc M k :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (by have := Yk_ge k; omega)) (Zc_ge_pow M k)

theorem b_pow (M k e j : ℕ) (he : e ≤ 1728 * Yk k * j) : 2 ^ e ≤ Zc M k ^ j := by
  calc 2 ^ e ≤ 2 ^ (1728 * Yk k * j) := Nat.pow_le_pow_right (by norm_num) he
    _ = (2 ^ (1728 * Yk k)) ^ j := by rw [pow_mul]
    _ ≤ Zc M k ^ j := Nat.pow_le_pow_left (Zc_ge_pow M k) j

theorem b_Y (M k : ℕ) : Yk k ≤ Zc M k ^ 1 := by
  have h1 : Yk k < 2 ^ Yk k := Nat.lt_two_pow_self
  have h2 := b_pow M k (Yk k) 1 (by have := Yk_ge k; omega)
  omega

theorem b_k (M k : ℕ) : k + 2 ≤ Zc M k ^ 1 := le_trans (lin_Yk k) (b_Y M k)

theorem b_sI (M k : ℕ) : sI M k ≤ Zc M k ^ 1 := by
  unfold sI
  have h1 : Yk k < 2 ^ Yk k := Nat.lt_two_pow_self
  have h2 : 16000 * Yk k ≤ 2 ^ (1728 * Yk k) := by
    have h3 : 16000 * Yk k ≤ 2 ^ 14 * 2 ^ Yk k := Nat.mul_le_mul (by norm_num) (le_of_lt h1)
    have h4 : 2 ^ 14 * 2 ^ Yk k = 2 ^ (14 + Yk k) := by rw [pow_add]
    have h5 : 2 ^ (14 + Yk k) ≤ 2 ^ (1728 * Yk k) := Nat.pow_le_pow_right (by norm_num) (by have := Yk_ge k; omega)
    omega
  have := Nat.mul_le_mul_right (M + 1) h2
  unfold Zc
  simpa [mul_comm] using this

theorem b_3pow (M k n : ℕ) (hn : 2 * n ≤ 1728 * Yk k) : 3 ^ n ≤ Zc M k ^ 1 := by
  have h1 : 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have h2 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have := b_pow M k (2 * n) 1 (by omega)
  omega

theorem b_4pow (M k n : ℕ) (hn : 2 * n ≤ 1728 * Yk k) : 4 ^ n ≤ Zc M k ^ 1 := by
  have h2 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have := b_pow M k (2 * n) 1 (by omega)
  omega

/-! ## the parameters of the `realJoin` call -/

/-- bound on the run-sequence length of the join options: `2 (k+1) + 1` -/
def LrJ (k : ℕ) : ℕ := 2 * k + 3

/-- bound on the number of join options -/
def LenJ (k : ℕ) : ℕ := 2 ^ (432 * Yk k)

/-- bound on the cost `cJ` of the join call inside `realJoin` -/
def cJb (M k : ℕ) : ℕ :=
  28000 * (256 * Yk k + 1) * 2 ^ (1296 * Yk k) + 2000 * (256 * Yk k + 1) + 2000 + 6000 * 2 ^ (1296 * Yk k) + 1000

theorem cJb_z (M k : ℕ) : cJb M k ≤ Zc M k ^ 9 := by
  unfold cJb
  have hZ := Zc_big M k
  have hZ2' := hZ2 hZ
  have hY := b_Y M k
  have h256 := zb_succ (zb_cmul (cnum (by norm_num : 256 ≤ 2 ^ 200) hZ) hY) hZ2'
  have hP : 2 ^ (1296 * Yk k) ≤ Zc M k ^ 1 := b_pow M k _ 1 (by omega)
  have A1 := zb_cmul (cnum (by norm_num : 28000 ≤ 2 ^ 200) hZ) h256
  have A2 := zb_mul A1 hP
  have B1 := zb_cmul (cnum (by norm_num : 2000 ≤ 2 ^ 200) hZ) h256
  have C1 := zb_cmul (cnum (by norm_num : 6000 ≤ 2 ^ 200) hZ) hP
  have v1 := zb_add' A2 B1 hZ2' (r := 5) (by omega) (by omega)
  have v2 := zb_add' v1 (zb_num (cnum (by norm_num : 2000 ≤ 2 ^ 200) hZ)) hZ2' (r := 6) (by omega) (by omega)
  have v3 := zb_add' v2 C1 hZ2' (r := 7) (by omega) (by omega)
  have v4 := zb_add' v3 (zb_num (cnum (by norm_num : 1000 ≤ 2 ^ 200) hZ)) hZ2' (r := 8) (by omega) (by omega)
  exact zb_mono v4 (by omega) (hZ1 hZ)

theorem numRJ_cost (M k cj : ℕ) (hcj : cj ≤ cJb M k) :
    cRealJoin' (sI M k) (k + 1) (LrJ k) (LenJ k) (E5Inst.cNormE2 (5 * sI M k))
      (E5Inst.cDomE2 (LrJ k) (sI M k)) (E5Inst.cKeyE2 (6 * sI M k)) cj ≤ Zc M k ^ pRJ := by
  have hZ := Zc_big M k
  have hZ2' := hZ2 hZ
  have hs := b_sI M k
  have hs5 := zb_cmul (cnum (by norm_num : 5 ≤ 2 ^ 200) hZ) hs
  have hs6 := zb_cmul (cnum (by norm_num : 6 ≤ 2 ^ 200) hZ) hs
  have hn5 := cNormE2_z hZ hs5
  have h3 : 3 ^ (2 * LrJ k) ≤ Zc M k ^ 1 := b_3pow M k _ (by unfold LrJ; have := Yk_ge k; have := lin_Yk k; omega)
  have hd := cDomE2_z hZ h3 (le_refl 1) hs
  have hk := cKeyE2_z hZ hs6
  have hcjZ : cj ≤ Zc M k ^ 9 := le_trans hcj (cJb_z M k)
  have hL : LenJ k ≤ Zc M k ^ 1 := by unfold LenJ; simpa using b_pow M k (432 * Yk k) 1 (by omega)
  have L4 : 4 ^ ((k + 1) + (k + 1) + 1) ≤ Zc M k ^ 2 :=
    zb_mono (b_4pow M k _ (by have := Yk_ge k; have := lin_Yk k; omega)) (by omega) (hZ1 hZ)
  have L3 : 3 ^ (2 * ((k + 1) + (k + 1)) + 1 + LrJ k) ≤ Zc M k ^ 2 :=
    zb_mono (b_3pow M k _ (by unfold LrJ; have := Yk_ge k; have := lin_Yk k; omega)) (by omega) (hZ1 hZ)
  have LL : 2 * ((k + 1) + (k + 1)) + 1 + 2 ≤ Zc M k ^ 2 := by
    have := zb_cmul (cnum (by norm_num : 4 ≤ 2 ^ 200) hZ) (b_k M k)
    exact le_trans (by omega) (zb_mono this (by omega) (hZ1 hZ))
  have hMR := cMergeReal'_z hZ hs hk (q := 2 * 2 + 4) (by omega) L4 L3 LL
  have a := zb_cmul (cnum (by norm_num : 200 ≤ 2 ^ 200) hZ) (zb_succ hs hZ2')
  have b := zb_mul a hs
  have c := zb_add' b hn5 hZ2' (r := 5 * (1 + 1) + 6) (by omega) le_rfl
  have d := zb_add' c (zb_num (cnum (by norm_num : 8 ≤ 2 ^ 200) hZ)) hZ2' (r := 5 * (1 + 1) + 6 + 1) (by omega) (by omega)
  have d2 := zb_cmul (cnum (by norm_num : 2 ≤ 2 ^ 200) hZ) d
  have e := zb_add' d2 hcjZ hZ2' (r := 20) (by omega) (by omega)
  have f1 := zb_add' hd (zb_num (cnum (by norm_num : 10 ≤ 2 ^ 200) hZ)) hZ2' (r := 7) (by omega) (by omega)
  have f2 := zb_mul hL f1
  have g2 := zb_add' (zb_cmul (cnum (by norm_num : 24 ≤ 2 ^ 200) hZ) hL) (zb_num (cnum (by norm_num : 6 ≤ 2 ^ 200) hZ)) hZ2'
    (r := 2) (by omega) (by omega)
  have g3 := zb_add' g2 f2 hZ2' (r := 9) (by omega) (by omega)
  have h1 := zb_add' e g3 hZ2' (r := 21) (by omega) (by omega)
  have h2 := zb_add' h1 hMR hZ2' (r := 7 * 1 + 4 * 2 + 24) (by omega) (by omega)
  have h3' := zb_add' h2 (zb_num (cnum (by norm_num : 100 ≤ 2 ^ 200) hZ)) hZ2' (r := 7 * 1 + 4 * 2 + 25) (by omega) (by omega)
  unfold cRealJoin'
  exact zb_mono h3' (by unfold pRJ; omega) (hZ1 hZ)

theorem numRJ_B (M k cj : ℕ) (hcj : cj ≤ cJb M k) :
    200000 + 100000 * (sI M k + 1) ^ 2 + E5Inst.cKeyE2 (6 * sI M k) + E5Inst.cNormE2 (5 * sI M k) +
      E5Inst.cDomE2 (LrJ k) (sI M k) + cj ≤ Zc M k ^ pRJ := by
  have hZ := Zc_big M k
  have hZ2' := hZ2 hZ
  have hs := b_sI M k
  have hs5 := zb_cmul (cnum (by norm_num : 5 ≤ 2 ^ 200) hZ) hs
  have hs6 := zb_cmul (cnum (by norm_num : 6 ≤ 2 ^ 200) hZ) hs
  have hn5 := cNormE2_z hZ hs5
  have h3 : 3 ^ (2 * LrJ k) ≤ Zc M k ^ 1 := b_3pow M k _ (by unfold LrJ; have := Yk_ge k; have := lin_Yk k; omega)
  have hd := cDomE2_z hZ h3 (le_refl 1) hs
  have hk := cKeyE2_z hZ hs6
  have hcjZ : cj ≤ Zc M k ^ 9 := le_trans hcj (cJb_z M k)
  have a := zb_cmul (cnum (by norm_num : 100000 ≤ 2 ^ 200) hZ) (zb_pow (zb_succ hs hZ2') 2)
  have b := zb_add' (zb_num (cnum (by norm_num : 200000 ≤ 2 ^ 200) hZ)) a hZ2' (r := 5) (by omega) (by omega)
  have c := zb_add' b hk hZ2' (r := 2 * 2 + 4) (by omega) (by omega)
  have d := zb_add' c hn5 hZ2' (r := 5 * (1 + 1) + 6) (by omega) (by omega)
  have e := zb_add' d hd hZ2' (r := 5 * (1 + 1) + 7) (by omega) (by omega)
  have f := zb_add' e hcjZ hZ2' (r := 5 * (1 + 1) + 8) (by omega) (by omega)
  exact zb_mono f (by unfold pRJ; omega) (hZ1 hZ)

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bRealI` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

/-!
# `realIntro` on the trees built by `extract`

`realIntro_at`: the F-function `E5R.fRealIntro` computes `realIntro (k+1) v N Bs t0 target` within `Zc^pRI` steps, where
`t0` is a real decomposition returned by the extraction of the child (`PTD adj c k t0`), `Bs = c.bag`.

What is used from the math layer: `PTD adj c k t0` (so `t0.char Bs` is a well-formed characteristic, `char_wf`),
`tables_wf` (the target is well formed), the P1 bounds (`Wf.vsz_le`, `introPlans_length_le`, `introPlans_vsz_le`), the
plan-size and entry bounds of `E6bMath2`, and `ir_aux` (goodness of the un-normalised results, hence of their `norm`).
-/

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT E5R

/-! ### numerical facts about `k` -/

theorem wf_sz_le {Bs : Finset ℕ} {k : ℕ} {t : CT} (hb : Bs.card ≤ k + 2) (h : t.Wf Bs (k + 1)) :
    sz t ≤ 128 * (k + 2) ^ 3 := by
  have h1 := Lax689794Proofs.Fun.CT.Wf.sz_le h
  refine le_trans h1 (le_trans ?_ (runBound_mul_le k))
  have h2 : runBound Bs.card ≤ runBound (k + 2) := by
    unfold runBound; exact Nat.mul_le_mul (by omega) (by omega)
  exact Nat.mul_le_mul h2 (by omega)

theorem t0_sz_num (M k cs : ℕ) (hc : cs ≤ M) : (2 * k + 8) * (2 * k + 6) * cs ≤ sI M k := by
  unfold sI Yk
  have h1 : (2 * k + 8) * (2 * k + 6) * cs ≤ (2 * k + 8) * (2 * k + 6) * (M + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (2 * k + 8) * (2 * k + 6) ≤ 16000 * (k + 2) ^ 3 := by
    nlinarith [Nat.zero_le k, sq_nonneg k, pow_pos (show 0 < k + 2 by omega) 3]
  exact le_trans h1 (Nat.mul_le_mul_right _ h2)

theorem tg_sz_num (M k : ℕ) : 128 * (k + 2) ^ 3 ≤ sI M k := by
  unfold sI Yk
  have : 1 ≤ M + 1 := by omega
  nlinarith [pow_pos (show 0 < k + 2 by omega) 3]

theorem bag_sz_num (M k : ℕ) : 2 * (k + 2) + 1 ≤ sI M k := by
  unfold sI Yk
  have : 1 ≤ M + 1 := by omega
  nlinarith [pow_pos (show 0 < k + 2 by omega) 3, sq_nonneg k]

/-! ### the `ExtIP` instance -/

/-! ### the main statement -/

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bRealJ` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

/-!
# `realJoin` on the trees built by `extract`

`realJoin_at`: `E5D.fRealJoin` computes `realJoin (k+1) a.bag ta tb target` within `Zc^pRJ` steps, where `ta`, `tb` are
real decompositions returned by the extractions of the two children (`PTD`), by `E5D.realJoin_runs'` (the version of
`E5D.realJoin_runs` with the target-sequence length `Ly` as a separate parameter, `E6bMerge`).
-/

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT E5D

theorem cJ_le (Bs : Finset ℕ) (k : ℕ) (ca cb : CT) (hb : Bs.card ≤ k + 2) (M : ℕ) (ha : ca.Wf Bs (k + 1))
    (hbb : cb.Wf Bs (k + 1)) :
    28000 * (sz ca + sz cb + 1) * 2 ^ (48 * (ca.verts.card + (k + 1) + 2) ^ 3) + 2000 * (sz ca + sz cb + 1) + 2000 +
      E2.R0k (k + 1) + 1000 ≤ cJb M k := by
  have hsa := wf_sz_le hb ha
  have hsb := wf_sz_le hb hbb
  have hv : ca.verts = Bs := ha.verts_eq
  have hR := E2.join_R0_bound Bs.card (k + 1)
  have hpos : 0 < (2 * Bs.card + 2) ^ 2 := pow_pos (by omega) 2
  have hR1 : E2.R0k (k + 1) ≤ 6000 * 2 ^ (48 * (Bs.card + (k + 1) + 2) ^ 3) :=
    le_trans (Nat.le_mul_of_pos_left (E2.R0k (k + 1)) hpos) hR
  have hE : 48 * (Bs.card + (k + 1) + 2) ^ 3 ≤ 1296 * Yk k := by
    unfold Yk
    have h1 : Bs.card + (k + 1) + 2 ≤ 3 * (k + 2) := by omega
    have h2 : (Bs.card + (k + 1) + 2) ^ 3 ≤ (3 * (k + 2)) ^ 3 := Nat.pow_le_pow_left h1 3
    calc 48 * (Bs.card + (k + 1) + 2) ^ 3 ≤ 48 * (3 * (k + 2)) ^ 3 := Nat.mul_le_mul_left _ h2
      _ = 1296 * (k + 2) ^ 3 := by ring
  have hP : 2 ^ (48 * (Bs.card + (k + 1) + 2) ^ 3) ≤ 2 ^ (1296 * Yk k) := Nat.pow_le_pow_right (by norm_num) hE
  rw [hv]
  unfold cJb
  have h3 : sz ca + sz cb + 1 ≤ 256 * Yk k + 1 := by unfold Yk; omega
  have h4 : 28000 * (sz ca + sz cb + 1) * 2 ^ (48 * (Bs.card + (k + 1) + 2) ^ 3) ≤
      28000 * (256 * Yk k + 1) * 2 ^ (1296 * Yk k) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) hP
  have h5 : 2000 * (sz ca + sz cb + 1) ≤ 2000 * (256 * Yk k + 1) := Nat.mul_le_mul_left _ h3
  have h6 : 6000 * 2 ^ (48 * (Bs.card + (k + 1) + 2) ^ 3) ≤ 6000 * 2 ^ (1296 * Yk k) := Nat.mul_le_mul_left _ hP
  omega

theorem verified_realJoin_at {Δ' : ℕ → Option Tm} (hΔ : Ext6 Δ') (B : ℕ) {adj : Adj} {k M : ℕ} {a b : NT}
    (hg : (NT.join a b).Good adj) (hw : (NT.join a b).toRT.Width (k + 1))
    {ta tb : RT} (hta : PTD adj a k ta) (htb : PTD adj b k tb) {target : CT}
    (htg : target ∈ tables adj k (NT.join a b))
    (hsza : sz ta ≤ (2 * k + 8) * (2 * k + 6) * a.size) (hszb : sz tb ≤ (2 * k + 8) * (2 * k + 6) * b.size)
    (haM : a.size ≤ M) (hbM : b.size ≤ M) (hB : (Zc M k ^ pRJ + 2) ^ 2 < B) :
    Runs Δ' B E5D.fRealJoin [toVal (k + 1), toVal a.bag, toVal ta, toVal tb, toVal target]
      (toVal (realJoin (k + 1) a.bag ta tb target)) (Zc M k ^ pRJ) := by
  have hg0 := hg
  have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
  obtain ⟨hab, -, hga, hgb, -⟩ := hg'
  have hwa : a.toRT.Width (k + 1) := NT.width_join_left hw
  have hb : a.bag.card ≤ k + 2 := bag_card_le_of_width hwa
  have hcova : a.bag ⊆ ta.verts := by
    rw [hta.1.verts_eq]; intro x hx; exact NT.bag_subset_under a hx
  have hcovb : a.bag ⊆ tb.verts := by
    rw [htb.1.verts_eq, hab]; intro x hx; exact NT.bag_subset_under b hx
  have wfa : (ta.char a.bag).Wf a.bag (k + 1) := char_wf hta.1.conn hcova hta.2
  have wfb : (tb.char a.bag).Wf a.bag (k + 1) := char_wf htb.1.conn hcovb htb.2
  have wft : target.Wf a.bag (k + 1) := tables_wf hg0 target htg
  have hsI := bag_sz_num M k
  have hRBd : ∀ d ∈ CT.joinC (k + 1) (ta.char a.bag) (tb.char a.bag), d.Wf a.bag (k + 1) :=
    fun d hd => CT.joinC_wf wfa wfb hd
  have hcj : (E5Inst.extJ_e2 hΔ.e4.e2 hΔ.e4.e1).cJ (k + 1) (ta.char a.bag) (tb.char a.bag) ≤ cJb M k :=
    cJ_le a.bag k _ _ hb M wfa wfb
  have hBsum := numRJ_B M k _ hcj
  have hB2 : 200000 + 100000 * (sI M k + 1) ^ 2 +
      (E5Inst.ext5_e2 (LrJ k) hΔ.e4.e2 hΔ.e4.e1).cKey (6 * sI M k) +
      (E5Inst.ext5_e2 (LrJ k) hΔ.e4.e2 hΔ.e4.e1).cNorm (5 * sI M k) +
      (E5Inst.ext5_e2 (LrJ k) hΔ.e4.e2 hΔ.e4.e1).cDom (sI M k) +
      (E5Inst.extJ_e2 hΔ.e4.e2 hΔ.e4.e1).cJ (k + 1) (ta.char a.bag) (tb.char a.bag) < B := by
    have : Zc M k ^ pRJ < B := by nlinarith [Nat.zero_le (Zc M k ^ pRJ)]
    exact lt_of_le_of_lt hBsum this
  have hPD : ∀ d ∈ CT.joinC (k + 1) (ta.char a.bag) (tb.char a.bag),
      (E5Inst.ext5_e2 (LrJ k) hΔ.e4.e2 hΔ.e4.e1).PD (sI M k) d target := by
    intro d hd
    have hwd := hRBd d hd
    refine ⟨?_, ?_⟩
    · exact (RB.of_good hwd.good hwd.bounded).mono (by omega) (by unfold LrJ; omega)
    · exact (RB.of_good wft.good wft.bounded).mono (by omega) (by unfold LrJ; omega)
  have hRB : ∀ d ∈ CT.joinC (k + 1) (ta.char a.bag) (tb.char a.bag), CT.RB (5 * sI M k) (LrJ k) d := by
    intro d hd
    have hwd := hRBd d hd
    exact (RB.of_good hwd.good hwd.bounded).mono (by omega) (by unfold LrJ; omega)
  have h := E5D.realJoin_runs' (Ext.trans E5W.extD hΔ.e5) B (E5Inst.ext5_e2 (LrJ k) hΔ.e4.e2 hΔ.e4.e1)
    (E5Inst.extJ_e2 hΔ.e4.e2 hΔ.e4.e1) (k + 1) a.bag ta tb target (sI M k) (k + 1) (LrJ k) (LenJ k)
    (by rw [sz_finset]; omega) (le_trans hsza (t0_sz_num M k _ haM))
    (le_trans hszb (t0_sz_num M k _ hbM))
    (le_trans (tables_sz_le hg0 hw target htg) (tg_sz_num M k)) (by omega)
    hta.2 htb.2 ⟨a.bag, wfa, wfb⟩
    (joinC_length_le_k hb wfa wfb)
    (fun d hd => le_trans (wf_sz_le hb (hRBd d hd)) (tg_sz_num M k)) hPD hRB hB2
  exact h.mono (numRJ_cost M k _ hcj)

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bCand` -/

/-!
# the candidate functions of the searches

Each candidate function (`fFgCand`, `fInCand`, `fJnInner`) is run on one table entry.  *Miss*: the branch condition fails
(cost independent of the recursion, value `none`).  *Hit*: the condition holds; the recursive extraction(s) run (their cost is
a hypothesis) and, for introduce/join, the `realIntro`/`realJoin` call (`E6bRealI`, `E6bRealJ`).
-/

/-! ## introduce candidates -/

/-! ## join candidates (inner) -/

/-! ### `Lax689794Proofs.Fun.E6bAsm` -/

/-!
# the assembly lemmas of `fExtract` (callee facts as hypotheses, small contexts)
-/

/-! ### `Lax689794Proofs.Fun.E6bNum2` -/

/-!
# the node costs of `extract`

`Wx M k = Zc M k ^ pX` is the cost bound *per unit of `size²`*: `extract` on a nice tree with `s` nodes costs `≤ s² · Wx M k`.
The non-recursive work of a node is `≤ (its tables) + G`, with `G` from the table lengths (`Nt k = 2^(96 (k+2)^3)`),
the candidate costs (`cFgC`, `cInC`, `cJnC`) and the costs of `realIntro`/`realJoin` (`Zc^pRI`, `Zc^pRJ`).
The three numerical facts `cnode + G ≤ Wx` are the only arithmetic the induction needs.
-/

/-! ### the numerical facts -/

/-! ## the algebra of the recursion `s ↦ s²` -/

/-! ### `Lax689794Proofs.Fun.E6bMath3` -/

/-!
# the first-hit facts of the extraction (from `extract_all`, `realIntro_spec`, `realJoin_spec`)

The Lean `findSome?` stops at the first candidate for which the branch condition holds *and* the recursive extraction succeeds.
These lemmas say that the second requirement is automatic: whenever the condition holds, the candidate returns `some`.  Hence
in the cost analysis the recursive calls happen for one candidate only (per side).
-/

/-! ### `Lax689794Proofs.Fun.E6bRun` -/

/-!
# `fExtract` computes `extract` — the induction over the nice tree

`extract_runs`: for a good nice tree of width `≤ k+1` (labels and size `≤ M`, `adjOfWord x` symmetric on a set `W` containing
the vertices below `nt`), and every table entry `target`, `fExtract` computes `extract (adjOfWord x) k nt target` within
`nt.size² · Wx M k` steps.

The recursion of the Lean function: one recursive extraction per node (forget/introduce) or per side (join), *for the
first candidate whose branch condition holds*: this candidate always succeeds (`E6bMath3`), so the `findSome?` stops there.
Every other candidate costs `Cn` (condition test only).  Recurrence: `ε(s) ≤ s·cnode + G + ε(s-1)` gives `ε(s) ≤ s²·Wx`.
-/

end SourceModule74


theorem solution : type_of% @Lax689794Proofs.Fun.E6b.verified_realJoin_at := @Lax689794Proofs.Fun.E6b.verified_realJoin_at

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
