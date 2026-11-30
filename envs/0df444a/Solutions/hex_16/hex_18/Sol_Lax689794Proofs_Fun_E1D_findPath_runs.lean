-- Prove2me | solution 1 for Lax689794Proofs.Fun.E1D.findPath_runs
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:12:03.838361+00:00
-- url     : https://prove2.me/submissions/b9458983-c9e0-4d57-9e18-765f163466ea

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
import Theorems.hex_0a.hex_98.Thm_Lax689794Proofs_Seq_nf_length_le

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

theorem InR.left (x y : ℕ) : InR x x y := by unfold InR; omega

theorem InR.right (x y : ℕ) : InR y x y := by unfold InR; omega

theorem InR.symm {z x y : ℕ} (h : InR z x y) : InR z y x := by unfold InR at *; omega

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

/-- `a` is a typical sequence: `a = τ a`. -/
def IsTypical (a : List ℕ) : Prop := typical a = a

theorem isTypical_iff_nf {a : List ℕ} : IsTypical a ↔ NF a :=
  ⟨fun h => h ▸ nf_typical a, typical_of_nf⟩

end Lax689794Proofs.Seq

end SourceModule4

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

/-- **Lemma 3.3 (i)**, in the form of bounds. -/
theorem typical_upper_iff (a : List ℕ) (L : ℕ) :
    (∀ x ∈ typical a, x ≤ L) ↔ ∀ x ∈ a, x ≤ L := (reach_typical a).upper_iff L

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

theorem spiral_unique_aux : ∀ n : ℕ, ∀ (u u' : List ℕ) (w : ℕ), u.length ≤ n →
    NF (u ++ [w]) → NF (u' ++ [w]) →
    (((∀ x ∈ u, x < w) ∧ (∀ x ∈ u', x < w)) ∨ ((∀ x ∈ u, w < x) ∧ (∀ x ∈ u', w < x))) →
    (∀ x, x ∈ u ↔ x ∈ u') → u = u' := by
  intro n
  induction n with
  | zero =>
    intro u u' w hl _ _ _ hs
    have : u = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    rcases eq_nil_or_snoc u' with rfl | ⟨v', e', rfl⟩
    · rfl
    · exact absurd ((hs e').2 (by simp)) (by simp)
  | succ n ih =>
    intro u u' w hl h h' hw hs
    rcases eq_nil_or_snoc u with rfl | ⟨v, e, rfl⟩
    · rcases eq_nil_or_snoc u' with rfl | ⟨v', e', rfl⟩
      · rfl
      · exact absurd ((hs e').2 (by simp)) (by simp)
    · rcases eq_nil_or_snoc u' with rfl | ⟨v', e', rfl⟩
      · exact absurd ((hs e).1 (by simp)) (by simp)
      · have hv : v.length ≤ n := by simp at hl; omega
        have hnf : NF (v ++ [e]) := h.append_left
        have hnf' : NF (v' ++ [e']) := h'.append_left
        rcases hw with ⟨hw, hw'⟩ | ⟨hw, hw'⟩
        · have s1 := spiral_last_min h hw
          have s2 := spiral_last_min h' hw'
          have e1 : e' ≤ e := by
            have : e ∈ v' ++ [e'] := (hs e).1 (by simp)
            rcases List.mem_append.1 this with h1 | h1
            · exact Nat.le_of_lt (s2 e h1)
            · simp at h1; omega
          have e2 : e ≤ e' := by
            have : e' ∈ v ++ [e] := (hs e').2 (by simp)
            rcases List.mem_append.1 this with h1 | h1
            · exact Nat.le_of_lt (s1 e' h1)
            · simp at h1; omega
          have hee : e = e' := le_antisymm e2 e1
          subst hee
          have := ih v v' e hv hnf hnf' (Or.inr ⟨s1, s2⟩) (by
            intro x
            constructor
            · intro hx
              have := (hs x).1 (by simp [hx])
              rcases List.mem_append.1 this with h1 | h1
              · exact h1
              · simp at h1; have := s1 x hx; omega
            · intro hx
              have := (hs x).2 (by simp [hx])
              rcases List.mem_append.1 this with h1 | h1
              · exact h1
              · simp at h1; have := s2 x hx; omega)
          rw [this]
        · have s1 := spiral_last_max h hw
          have s2 := spiral_last_max h' hw'
          have e1 : e ≤ e' := by
            have : e ∈ v' ++ [e'] := (hs e).1 (by simp)
            rcases List.mem_append.1 this with h1 | h1
            · exact Nat.le_of_lt (s2 e h1)
            · simp at h1; omega
          have e2 : e' ≤ e := by
            have : e' ∈ v ++ [e] := (hs e').2 (by simp)
            rcases List.mem_append.1 this with h1 | h1
            · exact Nat.le_of_lt (s1 e' h1)
            · simp at h1; omega
          have hee : e = e' := le_antisymm e1 e2
          subst hee
          have := ih v v' e hv hnf hnf' (Or.inl ⟨s1, s2⟩) (by
            intro x
            constructor
            · intro hx
              have := (hs x).1 (by simp [hx])
              rcases List.mem_append.1 this with h1 | h1
              · exact h1
              · simp at h1; have := s1 x hx; omega
            · intro hx
              have := (hs x).2 (by simp [hx])
              rcases List.mem_append.1 this with h1 | h1
              · exact h1
              · simp at h1; have := s2 x hx; omega)
          rw [this]

/-- **Uniqueness of spirals** (entries below `w`). -/
theorem spiral_unique_lt {u u' : List ℕ} {w : ℕ} (h : NF (u ++ [w])) (h' : NF (u' ++ [w]))
    (hu : ∀ x ∈ u, x < w) (hu' : ∀ x ∈ u', x < w) (hs : ∀ x, x ∈ u ↔ x ∈ u') : u = u' :=
  spiral_unique_aux u.length u u' w le_rfl h h' (Or.inl ⟨hu, hu'⟩) hs

/-- **Uniqueness of spirals** (entries above `w`). -/
theorem spiral_unique_gt {u u' : List ℕ} {w : ℕ} (h : NF (u ++ [w])) (h' : NF (u' ++ [w]))
    (hu : ∀ x ∈ u, w < x) (hu' : ∀ x ∈ u', w < x) (hs : ∀ x, x ∈ u ↔ x ∈ u') : u = u' :=
  spiral_unique_aux u.length u u' w le_rfl h h' (Or.inr ⟨hu, hu'⟩) hs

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

/-- The bounded form of Lemma 3.3 (ii). -/
theorem typical_length_le' {a : List ℕ} {L : ℕ} (h : ∀ x ∈ a, x ≤ L) :
    (typical a).length ≤ 2 * L + 1 :=
  nf_length_le (nf_typical a) ((typical_upper_iff a L).2 h)

end Lax689794Proofs.Seq

end SourceModule11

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

/-! ## `findPath` -/

/-! ## lattice paths versus `pathSums` -/

end Lax689794Proofs.Chars

end SourceModule16

-- Lax689794Proofs.Chars.CountTables
section SourceModule24

/-! ### `Lax689794Proofs.Seq.Count` -/

section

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

namespace Lax689794Proofs.Seq

/-! ### The enumeration -/

/-- All lists of length exactly `n` over `{0, …, L}`. -/
def listsLen (L : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => ((Finset.range (L + 1)) ×ˢ listsLen L n).image (fun p => p.1 :: p.2)

theorem mem_listsLen {L n : ℕ} {l : List ℕ} :
    l ∈ listsLen L n ↔ l.length = n ∧ ∀ x ∈ l, x ≤ L := by
  induction n generalizing l with
  | zero =>
    simp only [listsLen, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.1 h
  | succ n ih =>
    simp only [listsLen, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨a, t, ⟨ha, ht⟩, rfl⟩
      obtain ⟨h1, h2⟩ := ih.1 ht
      refine ⟨by simp [h1], ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact h2 x hx
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons a t =>
        refine ⟨a, t, ⟨?_, ih.2 ⟨by simpa using h1, fun x hx => h2 x (by simp [hx])⟩⟩, rfl⟩
        have := h2 a (by simp); omega

/-- The non-empty typical sequences with entries in `{0, …, L}`. -/
def typicalSeqs (L : ℕ) : Finset (List ℕ) :=
  ((Finset.range (2 * L + 2)).biUnion (listsLen L)).filter (fun l => l ≠ [] ∧ typical l = l)

/-- Membership in `typicalSeqs`. -/
theorem mem_typicalSeqs {L : ℕ} {l : List ℕ} :
    l ∈ typicalSeqs L ↔ l ≠ [] ∧ (∀ x ∈ l, x ≤ L) ∧ typical l = l := by
  unfold typicalSeqs
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_listsLen]
  constructor
  · rintro ⟨⟨n, -, -, hb⟩, h1, h2⟩; exact ⟨h1, hb, h2⟩
  · rintro ⟨h1, hb, h2⟩
    refine ⟨⟨l.length, ?_, rfl, hb⟩, h1, h2⟩
    have := typical_length_le' hb
    rw [h2] at this; omega

/-- The typical sequences over `{0, …, L}` are exactly the `τ a`, `a ≠ []` over `{0, …, L}`. -/
theorem mem_typicalSeqs_iff_exists {L : ℕ} {l : List ℕ} :
    l ∈ typicalSeqs L ↔ ∃ a : List ℕ, a ≠ [] ∧ (∀ x ∈ a, x ≤ L) ∧ typical a = l := by
  rw [mem_typicalSeqs]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨l, h1, h2, h3⟩
  · rintro ⟨a, h1, h2, rfl⟩
    exact ⟨typical_ne_nil h1, (typical_upper_iff a L).2 h2, typical_typical a⟩

theorem nf_of_mem_typicalSeqs {L : ℕ} {l : List ℕ} (h : l ∈ typicalSeqs L) : NF l :=
  isTypical_iff_nf.1 (mem_typicalSeqs.1 h).2.2

/-! ### The injection -/

/-- The code of a normal form whose minimum is unique: `(m, set of P, set of Q)`. -/
def RelMin (n : List ℕ) (c : Σ _ : ℕ, Finset ℕ × Finset ℕ) : Prop :=
  ∃ P m Q, n = P ++ m :: Q ∧ (∀ x ∈ P, m < x) ∧ (∀ x ∈ Q, m < x) ∧
    c = ⟨m, (P.toFinset, Q.toFinset)⟩

/-- The code of a normal form whose maximum is unique. -/
def RelMax (n : List ℕ) (c : Σ _ : ℕ, Finset ℕ × Finset ℕ) : Prop :=
  ∃ P M Q, n = P ++ M :: Q ∧ (∀ x ∈ P, x < M) ∧ (∀ x ∈ Q, x < M) ∧
    c = ⟨M, (P.toFinset, Q.toFinset)⟩

theorem nf_split_left {P Q : List ℕ} {m : ℕ} (h : NF (P ++ m :: Q)) : NF (P ++ [m]) := by
  have : P ++ m :: Q = (P ++ [m]) ++ Q := by simp
  rw [this] at h; exact h.append_left

theorem nf_split_right {P Q : List ℕ} {m : ℕ} (h : NF (P ++ m :: Q)) : NF (Q.reverse ++ [m]) := by
  have := nf_reverse h.append_right
  simpa using this

theorem code_eq {m m' : ℕ} {a b a' b' : Finset ℕ}
    (h : (⟨m, (a, b)⟩ : Σ _ : ℕ, Finset ℕ × Finset ℕ) = ⟨m', (a', b')⟩) :
    m = m' ∧ a = a' ∧ b = b' := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  have h3 := eq_of_heq h2
  simp only [Prod.mk.injEq] at h3
  exact ⟨h1, h3.1, h3.2⟩

theorem mem_iff_of_toFinset_eq {u u' : List ℕ} (h : u.toFinset = u'.toFinset) (x : ℕ) :
    x ∈ u ↔ x ∈ u' := by
  rw [← List.mem_toFinset, ← List.mem_toFinset, h]

theorem relMin_subsingleton {n n' : List ℕ} {c : Σ _ : ℕ, Finset ℕ × Finset ℕ}
    (h : NF n) (h' : NF n') (r : RelMin n c) (r' : RelMin n' c) : n = n' := by
  obtain ⟨P, m, Q, rfl, hP, hQ, rfl⟩ := r
  obtain ⟨P', m', Q', rfl, hP', hQ', hc⟩ := r'
  obtain ⟨rfl, hc1, hc2⟩ := code_eq hc
  have e1 : P = P' :=
    spiral_unique_gt (nf_split_left h) (nf_split_left h') hP hP'
      (mem_iff_of_toFinset_eq hc1)
  have e2 : Q.reverse = Q'.reverse :=
    spiral_unique_gt (nf_split_right h) (nf_split_right h')
      (fun x hx => hQ x (List.mem_reverse.1 hx)) (fun x hx => hQ' x (List.mem_reverse.1 hx))
      (fun x => by
        rw [List.mem_reverse, List.mem_reverse]; exact mem_iff_of_toFinset_eq hc2 x)
  rw [e1, List.reverse_inj.1 e2]

theorem relMax_subsingleton {n n' : List ℕ} {c : Σ _ : ℕ, Finset ℕ × Finset ℕ}
    (h : NF n) (h' : NF n') (r : RelMax n c) (r' : RelMax n' c) : n = n' := by
  obtain ⟨P, m, Q, rfl, hP, hQ, rfl⟩ := r
  obtain ⟨P', m', Q', rfl, hP', hQ', hc⟩ := r'
  obtain ⟨rfl, hc1, hc2⟩ := code_eq hc
  have e1 : P = P' :=
    spiral_unique_lt (nf_split_left h) (nf_split_left h') hP hP'
      (mem_iff_of_toFinset_eq hc1)
  have e2 : Q.reverse = Q'.reverse :=
    spiral_unique_lt (nf_split_right h) (nf_split_right h')
      (fun x hx => hQ x (List.mem_reverse.1 hx)) (fun x hx => hQ' x (List.mem_reverse.1 hx))
      (fun x => by
        rw [List.mem_reverse, List.mem_reverse]; exact mem_iff_of_toFinset_eq hc2 x)
  rw [e1, List.reverse_inj.1 e2]

/-- Codes with unique minimum `m`: `m ≤ L`, both sets inside `(m, L]`. -/
def codesMin (L : ℕ) : Finset (Σ _ : ℕ, Finset ℕ × Finset ℕ) :=
  (Finset.range (L + 1)).sigma
    (fun m => (Finset.Ioc m L).powerset ×ˢ (Finset.Ioc m L).powerset)

/-- Codes with unique maximum `M ≤ L`: both sets inside `[0, M)`. -/
def codesMax (L : ℕ) : Finset (Σ _ : ℕ, Finset ℕ × Finset ℕ) :=
  (Finset.range (L + 1)).sigma
    (fun M => (Finset.range M).powerset ×ˢ (Finset.range M).powerset)

theorem geom4 (L : ℕ) : 3 * ∑ i ∈ Finset.range (L + 1), 4 ^ i + 1 = 4 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ 4 (L + 1)]
    generalize 4 ^ (L + 1) = t at *
    omega

theorem card_codesMax (L : ℕ) : 3 * (codesMax L).card + 1 = 4 ^ (L + 1) := by
  unfold codesMax
  rw [Finset.card_sigma]
  have : ∀ M ∈ Finset.range (L + 1),
      ((Finset.range M).powerset ×ˢ (Finset.range M).powerset).card = 4 ^ M := by
    intro M _
    rw [Finset.card_product, Finset.card_powerset, Finset.card_range, ← mul_pow]
    rfl
  rw [Finset.sum_congr rfl this]
  exact geom4 L

theorem card_codesMin (L : ℕ) : 3 * (codesMin L).card + 1 = 4 ^ (L + 1) := by
  unfold codesMin
  rw [Finset.card_sigma]
  have : ∀ m ∈ Finset.range (L + 1),
      ((Finset.Ioc m L).powerset ×ˢ (Finset.Ioc m L).powerset).card = 4 ^ (L + 1 - 1 - m) := by
    intro m _
    rw [Finset.card_product, Finset.card_powerset, Nat.card_Ioc, ← mul_pow]
    congr 1
  rw [Finset.sum_congr rfl this, Finset.sum_range_reflect (fun i => 4 ^ i) (L + 1)]
  exact geom4 L

/-- The relation between a typical sequence and its code. -/
def CodeRel (n : List ℕ) : (Σ _ : ℕ, Finset ℕ × Finset ℕ) ⊕ (Σ _ : ℕ, Finset ℕ × Finset ℕ) → Prop :=
  Sum.elim (RelMin n) (RelMax n)

/-- **Lemma 3.5** (counting typical sequences): at most `8/3 · 4^L` (the paper: `8/3 · 2^{2L}`). -/
theorem card_typicalSeqs_le (L : ℕ) : 3 * (typicalSeqs L).card ≤ 8 * 4 ^ L := by
  have hcard : (typicalSeqs L).card ≤ ((codesMin L).disjSum (codesMax L)).card := by
    apply Finset.card_le_card_of_forall_subsingleton CodeRel
    · intro n hn
      have hmem := mem_typicalSeqs.1 hn
      have hnf := nf_of_mem_typicalSeqs hn
      rcases nf_extreme_decomp hnf hmem.1 with ⟨P, m, Q, rfl, hP, hQ⟩ | ⟨P, M, Q, rfl, hP, hQ⟩
      · refine ⟨Sum.inl ⟨m, (P.toFinset, Q.toFinset)⟩, ?_, P, m, Q, rfl, hP, hQ, rfl⟩
        rw [Finset.inl_mem_disjSum]
        unfold codesMin
        have hmL := hmem.2.1 m (by simp)
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_powerset,
          Finset.mem_powerset]
        refine ⟨by show m < L + 1; omega, ?_, ?_⟩
        · intro x hx
          rw [List.mem_toFinset] at hx
          rw [Finset.mem_Ioc]; exact ⟨hP x hx, hmem.2.1 x (by simp [hx])⟩
        · intro x hx
          rw [List.mem_toFinset] at hx
          rw [Finset.mem_Ioc]; exact ⟨hQ x hx, hmem.2.1 x (by simp [hx])⟩
      · refine ⟨Sum.inr ⟨M, (P.toFinset, Q.toFinset)⟩, ?_, P, M, Q, rfl, hP, hQ, rfl⟩
        rw [Finset.inr_mem_disjSum]
        unfold codesMax
        have hML := hmem.2.1 M (by simp)
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_powerset,
          Finset.mem_powerset]
        refine ⟨by show M < L + 1; omega, ?_, ?_⟩
        · intro x hx
          rw [List.mem_toFinset] at hx
          rw [Finset.mem_range]; exact hP x hx
        · intro x hx
          rw [List.mem_toFinset] at hx
          rw [Finset.mem_range]; exact hQ x hx
    · intro c _ a ha a' ha'
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨ha1', ha2'⟩ := ha'
      rcases c with c | c
      · exact relMin_subsingleton (nf_of_mem_typicalSeqs ha1) (nf_of_mem_typicalSeqs ha1') ha2 ha2'
      · exact relMax_subsingleton (nf_of_mem_typicalSeqs ha1) (nf_of_mem_typicalSeqs ha1') ha2 ha2'
  rw [Finset.card_disjSum] at hcard
  have h1 := card_codesMin L
  have h2 := card_codesMax L
  have h3 := pow_succ 4 L
  generalize 4 ^ L = t at *
  generalize 4 ^ (L + 1) = s at *
  omega

/-! ### Remark 3.4: the bound of Lemma 3.3 (ii) is sharp

The sequence `… (L-2) 2 (L-1) 1 L 0 L 1 (L-1) 2 (L-2) …` is a normal form of length `2 L + 1`
with maximum `L`.  Position `i ≤ 2 L` has distance `d = |i - L|` from the centre and value
`d / 2` if `d` is even, `L - (d - 1) / 2` if `d` is odd. -/

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Chars.CountCard` -/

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

/-! ## lists of bounded length over a finite alphabet -/

/-! ## bracket words of characteristics -/

/-! ## the alphabet -/

/-! ## the numeric bound -/

/-! ## the theorems -/

/-! ### `Lax689794Proofs.Chars.CountTables` -/

/-!
# Counting characteristics (3): table sizes and the closed form of `charBound`

* `charBound_le : charBound (l+1) (k+1) ≤ 2^(720 l³)` for `k < l`, `1 ≤ l` (the exponent is
  `16 (l+2)² (l+k+4) ≤ 16 · 9 l² · 5 l`);
* `tables_length_le`, `tables_length_le_of_width`: every table has at most `charBound (l+1) (k+1)` entries, because it is
  duplicate-free and consists of well-formed characteristics.  The latter fact (`tables_wf`, preservation of `CT.Wf` by
  `forgetC`/`joinC`/`introC`) is proved elsewhere; here it is the explicit hypothesis `TablesWf`.
-/

/-! ## `charBound` -/

/-! ## tables -/

end SourceModule24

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

end simps

/-! ### sizes and maximal naturals -/

section sizes

variable {α β : Type} [ToVal α] [ToVal β]

@[simp] theorem sz_nat (n : ℕ) : sz n = 1 := by rfl

@[simp] theorem sz_nil : sz ([] : List α) = 1 := by rfl

theorem sz_cons (a : α) (l : List α) : sz (a :: l) = sz a + sz l + 1 := rfl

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

theorem Δ_map : Δ fMap = some mapTm := rfl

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

theorem Δ_revAux : Δ fRevAux = some revAuxTm := by simp [Δ, layerΔ_ge tbl (show 32 ≤ fRevAux by decide)]; rfl

theorem Δ_reverse : Δ fReverse = some reverseTm := by simp [Δ, layerΔ_ge tbl (show 32 ≤ fReverse by decide)]; rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem revAux_runs (xs acc : List α) :
    Runs Δ' B fRevAux [toVal xs, toVal acc] (toVal (xs.reverse ++ acc)) (12 * xs.length + 4) := by
  induction xs generalizing acc with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_revAux) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a xs ih =>
    have ih := ih (a :: acc)
    refine Runs.mk (hΔ _ _ Δ_revAux) ?_
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs6782_6 ?hrun6782_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.cons);
       (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp; omega

theorem reverse_runs (xs : List α) (hB : 0 < B) :
    Runs Δ' B fReverse [toVal xs] (toVal xs.reverse) (12 * xs.length + 10) := by
  have h := revAux_runs hΔ B xs ([] : List α)
  simp only [List.append_nil] at h
  refine Runs.mk (hΔ _ _ Δ_reverse) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs7082_0 ?hrun7082_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.lit);
     (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · simp; omega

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

/-! ### the list-level functions (same recursion as the F bodies) -/

/-! ### the `Finset` operations -/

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

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.trans Lib4.ext2 ext4

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib4.ext1 ext4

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

theorem extLib : Lib.Δ ⊑ Δ := Ext.layer tbl (fun f b h => Lib.Δ_lt h)

theorem Δ_inR : Δ fInR = some inRTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fInR by decide)]; rfl

theorem Δ_allInR : Δ fAllInR = some allInRTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fAllInR by decide)]; rfl

theorem Δ_cut : Δ fCut = some cutTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fCut by decide)]; rfl

theorem Δ_push : Δ fPush = some pushTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fPush by decide)]; rfl

theorem Δ_domB : Δ fDomB = some domBTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fDomB by decide)]; rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem inR_runs (hB : 1 < B) (z x y : ℕ) :
    Runs Δ' B fInR [toVal z, toVal x, toVal y] (toVal (decide (InR z x y))) 40 := by
  refine Runs.mk (hΔ _ _ Δ_inR) ?_
  by_cases hxy : x < y <;> by_cases h1 : z < x <;> by_cases h2 : y < z <;>
    by_cases h3 : z < y <;> by_cases h4 : x < z <;>
    rcases (by tauto : InR z x y ∨ ¬ InR z x y) with hI | hI <;>
    first
    | (exfalso; omega)
    | (exfalso; unfold InR at hI; omega)
    | (simp only [hI, decide_true, decide_false]
       apply EvLe.mono
       · (first
          | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.lit; omega; rfl) <;> assumption)
          | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
               (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl;
               rfl; simp [ * ]) <;> assumption)
          | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
               (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl;
               rfl; simp [ * ]) <;> assumption)
          | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.lit; omega; rfl) <;> assumption))
       · omega)

theorem allInR_runs (hB : 1 < B) (x y : ℕ) (l : List ℕ) :
    Runs Δ' B fAllInR [toVal l, toVal x, toVal y] (toVal (l.all (fun z => decide (InR z x y))))
      (60 * l.length + 6) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_allInR) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons z l ih =>
    have h1 := inR_runs hΔ B hB z x y
    refine Runs.mk (hΔ _ _ Δ_allInR) ?_
    by_cases hz : InR z x y
    · simp only [hz, decide_true] at h1
      simp only [List.all_cons, hz, decide_true, Bool.true_and]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle ?hargs5489_7 ?hrun5489_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
         apply Runs.evle ?hargs5489_21 ?hrun5489_21; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [List.length_cons]; omega
    · simp only [hz, decide_false] at h1
      simp only [List.all_cons, hz, decide_false, Bool.false_and]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle ?hargs5673_7 ?hrun5673_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
      · simp only [List.length_cons]; omega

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

theorem cut_runs (hB : 1 < B) (y : ℕ) (t : List ℕ) :
    Runs Δ' B fCut [toVal t, toVal y] (toVal (cut t y)) (60 * (t.length + 1) ^ 2) := by
  induction t with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_cut) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp [cut]
  | cons x t ih =>
    have h1 := allInR_runs hΔ B hB x y t
    refine Runs.mk (hΔ _ _ Δ_cut) ?_
    by_cases hall : ∀ z ∈ t, InR z x y
    · have hall' : t.all (fun z => decide (InR z x y)) = true := by simpa using hall
      simp only [hall'] at h1
      by_cases hc : t = [] ∧ x = y
      · obtain ⟨rfl, rfl⟩ := hc
        have hcut : cut [x] x = [] := by simp [cut]
        rw [hcut]
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
           apply Runs.evle ?hargs6700_7 ?hrun6700_7; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
           (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
           apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.snd; apply EvLe.var; rfl; rfl;
           simp; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
           (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
        · simp
      · have hc' : ¬ (t = [] ∧ x = y) := hc
        have hcut : cut (x :: t) y = [x] := by
          simp only [cut]; rw [if_pos hall, if_neg hc']
        rw [hcut]
        by_cases ht : t = []
        · subst ht
          have hxy : ¬ x = y := fun h => hc ⟨rfl, h⟩
          apply EvLe.mono
          · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
             apply Runs.evle ?hargs7031_7 ?hrun7031_7; (on_goal 5 => apply EvLL.cons);
             (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
             (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
             (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
             (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil);
             (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
             (on_goal 3 => assumption); simp; apply EvLe.iteT; apply EvLe.isNatT;
             apply EvLe.snd; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteF;
             apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.var);
             rfl; rfl; rfl; simp [ * ]; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl)
          · simp
        · obtain ⟨w, t', rfl⟩ := List.exists_cons_of_ne_nil ht
          apply EvLe.mono
          · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
             apply Runs.evle ?hargs7156_7 ?hrun7156_7; (on_goal 5 => apply EvLL.cons);
             (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
             (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
             (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
             (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil);
             (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
             (on_goal 3 => assumption); simp; apply EvLe.iteF; apply EvLe.isNatF;
             apply EvLe.snd; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
             apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
             rfl)
          · simp only [List.length_cons]; nlinarith [Nat.zero_le t'.length]
    · have hall' : t.all (fun z => decide (InR z x y)) = false := by
        simpa using hall
      simp only [hall'] at h1
      have hcut : cut (x :: t) y = x :: cut t y := by
        simp only [cut]; rw [if_neg hall]
      rw [hcut]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle ?hargs7501_7 ?hrun7501_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); rfl;
         apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply Runs.evle ?hargs7501_25 ?hrun7501_25);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le t.length]

theorem ext1' : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 (Ext.trans extLib hΔ)

theorem push_runs (hB : 1 < B) (y : ℕ) (t : List ℕ) :
    Runs Δ' B fPush [toVal t, toVal y] (toVal (push t y)) (80 * (t.length + 1) ^ 2) := by
  have h1 := cut_runs hΔ B hB y t
  have h2 := append_runs (ext1' hΔ) B (cut t y) [y]
  have hl := length_cut_le t y
  refine Runs.mk (hΔ _ _ Δ_push) ?_
  show EvLe Δ' B _ pushTm (toVal (cut t y ++ [y])) _
  apply EvLe.mono
  · (apply Runs.evle ?hargs8042_0 ?hrun8042_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs8042_2 ?hrun8042_2); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
     (on_goal 6 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
     (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons); (on_goal 2 => apply EvLe.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLe.lit); (on_goal 7 => exact EvLL.nil);
     (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · nlinarith [Nat.zero_le t.length]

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

-- Lax689794Proofs.Size.Lattice
section SourceModule54

/-!
# Size bounds (P1), part 5: the lattice dynamic programme of `joinC`

Every cell of the lattice DP (`Cell a b i j C`) holds at most `4^(L+1)` states, where `L` bounds the entries of the ring
sums (`L = L₁ + L₂` for entries `≤ L₁`, `≤ L₂`): the states of a cell have pairwise distinct `τ`-components, and these are
non-empty typical sequences over `{0..L}` (`card_typicalSeqs_le`).  Consequently `latticeStates`, `ringTypList` and the
list `ys` of `joinC` are at most `4^(L+1)` long (`L = 2 kmax` for `Good` inputs with `maxEntry ≤ kmax`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem getD_le_of_all {a : List ℕ} {L : ℕ} (h : ∀ x ∈ a, x ≤ L) (i : ℕ) : a.getD i 0 ≤ L := by
  by_cases hi : i < a.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

theorem pathSum_le {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂)
    (P : List (ℕ × ℕ)) : ∀ x ∈ pathSum a b P, x ≤ L₁ + L₂ := by
  intro x hx
  unfold pathSum at hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact Nat.add_le_add (getD_le_of_all ha _) (getD_le_of_all hb _)

theorem card_typicalSeqs_le' (L : ℕ) : (typicalSeqs L).card ≤ 4 ^ (L + 1) := by
  have := card_typicalSeqs_le L
  rw [pow_succ]
  omega

/-- A duplicate-free (by first component) list of states, all typical over `{0..L}`, is short. -/
theorem states_length_le {C : List LState} {L : ℕ} (hnd : (C.map Prod.fst).Nodup)
    (h : ∀ s ∈ C, s.1 ∈ typicalSeqs L) : C.length ≤ 4 ^ (L + 1) := by
  have h1 : C.length = (C.map Prod.fst).length := (List.length_map _).symm
  have h2 : (C.map Prod.fst).length = (C.map Prod.fst).toFinset.card :=
    (List.toFinset_card_of_nodup hnd).symm
  have h3 : (C.map Prod.fst).toFinset ⊆ typicalSeqs L := by
    intro l hl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hl)
    exact h s hs
  rw [h1, h2]
  exact le_trans (Finset.card_le_card h3) (card_typicalSeqs_le' L)

theorem cell_length_le {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) {i j : ℕ}
    {C : List LState} (hC : Cell a b i j C) : C.length ≤ 4 ^ (L₁ + L₂ + 1) := by
  refine states_length_le hC.2.2 ?_
  intro s hs
  obtain ⟨hp, he⟩ := hC.1 s hs
  rw [mem_typicalSeqs_iff_exists]
  refine ⟨pathSum a b s.2.reverse, ?_, pathSum_le ha hb _, he.symm⟩
  obtain ⟨h1, -, -⟩ := hp
  intro hnil
  have : s.2.reverse = [] := by
    unfold pathSum at hnil
    exact List.map_eq_nil_iff.1 hnil
  rw [this] at h1
  simp at h1

theorem latticeStates_length_le {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) :
    (latticeStates a b).length ≤ 4 ^ (L₁ + L₂ + 1) := by
  by_cases ha' : a = []
  · subst ha'; simp
  by_cases hb' : b = []
  · subst hb'; simp
  exact cell_length_le ha hb (latticeStates_cell ha' hb')

end Lax689794Proofs.Chars

end SourceModule54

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

theorem extLib : Lib.Δ ⊑ Δ := Ext.trans E1A.extLib extA

theorem Δ_hasKey : Δ fHasKey = some hasKeyTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fHasKey by decide)]; rfl

theorem Δ_dedupAux : Δ fDedupAux = some dedupAuxTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fDedupAux by decide)]; rfl

theorem Δ_dedupKey : Δ fDedupKey = some dedupKeyTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fDedupKey by decide)]; rfl

theorem Δ_mkState : Δ fMkState = some mkStateTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fMkState by decide)]; rfl

theorem Δ_cellOf : Δ fCellOf = some cellOfTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fCellOf by decide)]; rfl

theorem Δ_rowCells : Δ fRowCells = some rowCellsTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fRowCells by decide)]; rfl

theorem Δ_latRows : Δ fLatRows = some latRowsTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fLatRows by decide)]; rfl

theorem Δ_lastD : Δ fLastD = some lastDTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fLastD by decide)]; rfl

theorem Δ_latticeStates : Δ fLatticeStates = some latticeStatesTm := by
  simp [Δ, layerΔ_ge tbl (show 142 ≤ fLatticeStates by decide)]; rfl

/-- the size bounds carried by a state list of the lattice DP -/
def Good (N Lt : ℕ) (C : List LState) : Prop := C.length ≤ N ∧ ∀ s ∈ C, s.1.length ≤ Lt

theorem good_nil (N Lt : ℕ) : Good N Lt [] := ⟨by simp, by simp⟩

/-! ### the size bounds of the cells of the DP (from `Size/Lattice.lean`) -/

/-- number of states of a cell and length of the typical sequences, as bounds in `L₁ + L₂` -/
abbrev NB (L₁ L₂ : ℕ) : ℕ := 4 ^ (L₁ + L₂ + 1)

abbrev LB (L₁ L₂ : ℕ) : ℕ := 2 * (L₁ + L₂) + 1

theorem good_of_cell {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) {i j : ℕ}
    {C : List LState} (hC : Cell a b i j C) : Good (NB L₁ L₂) (LB L₁ L₂) C := by
  refine ⟨cell_length_le ha hb hC, fun s hs => ?_⟩
  obtain ⟨-, he⟩ := hC.1 s hs
  rw [he]
  exact typical_length_le' (pathSum_le ha hb _)

theorem good_of_upOk {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) {i j : ℕ}
    {C : List LState} (hC : UpOk a b i j C) : Good (NB L₁ L₂) (LB L₁ L₂) C := by
  cases i with
  | zero => rw [hC.1 rfl]; exact good_nil _ _
  | succ i' => exact good_of_cell ha hb (hC.2 i' rfl)

theorem good_of_leftOk {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) {i j : ℕ}
    {C : List LState} (hC : LeftOk a b i j C) : Good (NB L₁ L₂) (LB L₁ L₂) C := by
  cases j with
  | zero => rw [hC.1 rfl]; exact good_nil _ _
  | succ j' => exact good_of_cell ha hb (hC.2 j' rfl)

theorem good_of_diagOk {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) {i j : ℕ}
    {C : List LState} (hC : DiagOk a b i j C) : Good (NB L₁ L₂) (LB L₁ L₂) C := by
  by_cases h0 : i = 0 ∧ j = 0
  · rw [hC.1 h0]
    refine ⟨?_, ?_⟩
    · simp only [List.length_singleton]; exact Nat.one_le_pow _ _ (by omega)
    · intro s hs; simp at hs; subst hs; simp
  · by_cases h1 : i = 0 ∨ j = 0
    · rw [hC.2.1 h1 h0]; exact good_nil _ _
    · push Not at h1
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact good_of_cell ha hb (hC.2.2 i' j' rfl rfl)

theorem ringArith (na nb N Lb : ℕ) :
    na * (nb * (500 * (3 * N + 1) ^ 2 * (Lb + 2) ^ 2 + 100) + 8 + 100) + 8 + 12 * nb + 8 + 30
      + (23 * N + 6) + 30 ≤ 6000 * (na + 1) * (nb + 1) * (N + 1) ^ 2 * (Lb + 2) ^ 2 := by
  set X := (N + 1) ^ 2 * (Lb + 2) ^ 2 with hX
  have hX4 : 4 ≤ X := by
    have h1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : 4 ≤ (Lb + 2) ^ 2 := by
      have := Nat.pow_le_pow_left (show 2 ≤ Lb + 2 by omega) 2
      simpa using this
    rw [hX]; nlinarith
  have hNX : N ≤ X := by
    have h1 : N ≤ (N + 1) ^ 2 := by nlinarith
    have h2 : 1 ≤ (Lb + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [hX]; nlinarith
  have hc : 500 * (3 * N + 1) ^ 2 * (Lb + 2) ^ 2 ≤ 4500 * X := by
    have : (3 * N + 1) ^ 2 ≤ 9 * (N + 1) ^ 2 := by nlinarith
    have h2 : (3 * N + 1) ^ 2 * (Lb + 2) ^ 2 ≤ 9 * (N + 1) ^ 2 * (Lb + 2) ^ 2 := Nat.mul_le_mul_right _ this
    rw [hX]; nlinarith
  have e : 6000 * (na + 1) * (nb + 1) * (N + 1) ^ 2 * (Lb + 2) ^ 2 = 6000 * ((na + 1) * (nb + 1)) * X := by
    rw [hX]; ring
  rw [e]
  have h3a : nb * (500 * (3 * N + 1) ^ 2 * (Lb + 2) ^ 2 + 100) ≤ nb * (4500 * X + 100) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : na * (nb * (500 * (3 * N + 1) ^ 2 * (Lb + 2) ^ 2 + 100) + 8 + 100) ≤ na * (nb * (4500 * X + 100) + 108) :=
    Nat.mul_le_mul_left na (by omega)
  nlinarith [Nat.zero_le (na * nb), Nat.zero_le (na * nb * X), Nat.zero_le (na * X), Nat.zero_le (nb * X),
    Nat.zero_le na, Nat.zero_le nb, Nat.zero_le X, Nat.mul_le_mul_left na hX4, Nat.mul_le_mul_left nb hX4]

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem ext1' : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 (Ext.trans extLib hΔ)

theorem hasKey_runs (hB : 1 < B) (s : LState) (acc : List LState) :
    Runs Δ' B fHasKey [toVal acc, toVal s] (toVal (acc.any (fun t => decide (t.1 = s.1))))
      ((30 * sz s.1 + 30) * acc.length + 6) := by
  induction acc with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_hasKey) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons t acc ih =>
    refine Runs.mk (hΔ _ _ Δ_hasKey) ?_
    by_cases hts : t.1 = s.1
    · have h1 := Lib1.eqV_runs_typed (ext1' hΔ) B hB t.1 s.1 true (by simp [hts])
      simp only [List.any_cons, hts, decide_true, Bool.true_or]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle ?hargs19961_7 ?hrun19961_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
         (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); simp; apply EvLe.lit; omega; rfl)
      · have : min (sz t.1) (sz s.1) ≤ sz s.1 := min_le_right _ _
        simp only [List.length_cons]; nlinarith [Nat.zero_le acc.length]
    · have h1 := Lib1.eqV_runs_typed (ext1' hΔ) B hB t.1 s.1 false (by simp [hts])
      simp only [List.any_cons, hts, decide_false, Bool.false_or]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle ?hargs20285_7 ?hrun20285_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
         (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); rfl; apply Runs.evle ?hargs20285_20 ?hrun20285_20;
         (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.snd);
         (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · have : min (sz t.1) (sz s.1) ≤ sz s.1 := min_le_right _ _
        simp only [List.length_cons]; nlinarith [Nat.zero_le acc.length]

theorem dedupAux_runs (hB : 1 < B) (S : ℕ) : ∀ (l acc : List LState) (k : ℕ), acc.length ≤ k →
    (∀ s ∈ l, sz s.1 ≤ S) →
    Runs Δ' B fDedupAux [toVal acc, toVal l]
      (toVal (l.foldl (fun acc s => if acc.any (fun t => decide (t.1 = s.1)) then acc else acc ++ [s]) acc))
      (l.length * ((30 * S + 40) * (k + l.length) + 40) + 8) := by
  intro l
  induction l with
  | nil =>
    intro acc k _ _
    refine Runs.mk (hΔ _ _ Δ_dedupAux) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons s l ih =>
    intro acc k hk hS
    have hsS := hS s (List.mem_cons_self ..)
    have h1 := hasKey_runs hΔ B hB s acc
    have h1' : (30 * sz s.1 + 30) * acc.length ≤ (30 * S + 30) * k := Nat.mul_le_mul (by omega) hk
    refine Runs.mk (hΔ _ _ Δ_dedupAux) ?_
    simp only [List.foldl_cons]
    by_cases hany : acc.any (fun t => decide (t.1 = s.1)) = true
    · simp only [hany] at h1
      have h2 := ih acc (k + 1) (by omega) (fun x hx => hS x (List.mem_cons_of_mem _ hx))
      simp only [hany, if_true]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
         apply Runs.evle ?hargs21487_6 ?hrun21487_6; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.iteT);
         (on_goal 2 => apply Runs.evle ?hargs21487_9 ?hrun21487_9);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => simp);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le l.length, Nat.zero_le k, Nat.zero_le S, Nat.zero_le (S * k),
          Nat.zero_le (S * l.length), Nat.zero_le (l.length * k), Nat.zero_le (l.length * l.length),
          Nat.zero_le (S * l.length * l.length), Nat.zero_le (S * l.length * k)]
    · have hany' : acc.any (fun t => decide (t.1 = s.1)) = false := Bool.eq_false_iff.2 hany
      simp only [hany'] at h1
      have h2 := ih (acc ++ [s]) (k + 1) (by simp; omega) (fun x hx => hS x (List.mem_cons_of_mem _ hx))
      have h3 := append_runs (ext1' hΔ) B acc [s]
      simp only [hany', Bool.false_eq_true, if_false]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
         apply Runs.evle ?hargs22164_6 ?hrun22164_6; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.iteF);
         (on_goal 2 => apply Runs.evle ?hargs22164_9 ?hrun22164_9);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => rfl);
         (on_goal 2 => apply Runs.evle ?hargs22164_20 ?hrun22164_20);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.cons);
         (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
         (on_goal 7 => apply EvLe.lit); (on_goal 11 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl);
         (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le l.length, Nat.zero_le k, Nat.zero_le S, Nat.zero_le (S * k),
          Nat.zero_le (S * l.length), Nat.zero_le (l.length * k), Nat.zero_le (l.length * l.length),
          Nat.zero_le (S * l.length * l.length), Nat.zero_le (S * l.length * k)]

theorem dedupKey_runs (hB : 1 < B) (S : ℕ) (l : List LState) (hS : ∀ s ∈ l, sz s.1 ≤ S) :
    Runs Δ' B fDedupKey [toVal l] (toVal (dedupKey l))
      (l.length * ((30 * S + 40) * l.length + 40) + 16) := by
  have h := dedupAux_runs hΔ B hB S l [] 0 (by simp) hS
  simp only [zero_add] at h
  refine Runs.mk (hΔ _ _ Δ_dedupKey) ?_
  show EvLe Δ' B _ dedupKeyTm (toVal (l.foldl _ [])) _
  apply EvLe.mono
  · (apply Runs.evle ?hargs22899_0 ?hrun22899_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

theorem mkState_runs (hB : 1 < B) (z i j : ℕ) (s : LState) :
    Runs Δ' B fMkState [toVal (z, (i, j)), toVal s] (toVal (push s.1 z, (i, j) :: s.2))
      (80 * (s.1.length + 1) ^ 2 + 40) := by
  have h := E1A.push_runs (Ext.trans extA hΔ) B hB z s.1
  refine Runs.mk (hΔ _ _ Δ_mkState) ?_
  obtain ⟨u, v⟩ := s
  apply EvLe.mono
  · (apply EvLe.cons; apply Runs.evle ?hargs23255_1 ?hrun23255_1; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption); apply EvLe.cons;
     apply EvLe.cons; apply EvLe.fst; apply EvLe.snd; apply EvLe.var;
     (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
     (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var); rfl; rfl; rfl)
  · simp only []; omega

omit hΔ in
theorem length_push_le (t : List ℕ) (y : ℕ) : (push t y).length ≤ t.length + 1 := by
  simp only [push, List.length_append, List.length_singleton]
  have := length_cut_le t y; omega

theorem cellOf_runs (hB : 200 < B) (M Lt : ℕ) (i j z : ℕ) (up left diag : List LState)
    (hM : up.length + left.length + diag.length ≤ M)
    (hLt : ∀ s ∈ up ++ left ++ diag, s.1.length ≤ Lt) :
    Runs Δ' B fCellOf [toVal i, toVal j, toVal z, toVal up, toVal left, toVal diag]
      (toVal (cellOf i j z up left diag)) (500 * (M + 1) ^ 2 * (Lt + 2) ^ 2) := by
  have hB1 : 1 < B := by omega
  have hmk : ∀ s ∈ up ++ left ++ diag, Runs Δ' B fMkState [toVal (z, (i, j)), toVal s]
      (toVal (push s.1 z, (i, j) :: s.2)) (80 * (Lt + 1) ^ 2 + 40) := by
    intro s hs
    refine (mkState_runs hΔ B hB1 z i j s).mono ?_
    have := hLt s hs
    have : (s.1.length + 1) ^ 2 ≤ (Lt + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hmap := Lib1.map_runs (ext1' hΔ) B fMkState (toVal (z, (i, j)))
    (fun s : LState => ((push s.1 z, (i, j) :: s.2) : LState)) (fun _ => 80 * (Lt + 1) ^ 2 + 40)
    (up ++ left ++ diag) hmk
  have hsum : ((up ++ left ++ diag).map (fun _ => 80 * (Lt + 1) ^ 2 + 40)).sum =
      (up ++ left ++ diag).length * (80 * (Lt + 1) ^ 2 + 40) := by
    generalize up ++ left ++ diag = m
    induction m with
    | nil => simp
    | cons x m ih => simp [ih]; ring
  rw [hsum] at hmap
  have hlen : (up ++ left ++ diag).length = up.length + left.length + diag.length := by simp; omega
  have hS : ∀ s ∈ (up ++ left ++ diag).map (fun s : LState => ((push s.1 z, (i, j) :: s.2) : LState)),
      sz s.1 ≤ 2 * Lt + 3 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    have h1 := length_push_le t.1 z
    have h2 := hLt t ht
    show sz (push t.1 z) ≤ _
    rw [sz_list_nat]; omega
  have hdk := dedupKey_runs hΔ B hB1 (2 * Lt + 3) _ hS
  rw [List.length_map, hlen] at hdk
  have h4 := append_runs (ext1' hΔ) B up left
  have h5 := append_runs (ext1' hΔ) B (up ++ left) diag
  simp only [List.length_append] at h5
  rw [hlen] at hmap
  have hfm : fMkState < B := by show 145 < B; omega
  refine Runs.mk (hΔ _ _ Δ_cellOf) ?_
  show EvLe Δ' B _ cellOfTm (toVal (dedupKey ((up ++ left ++ diag).map _))) _
  apply EvLe.mono
  · (apply Runs.evle ?hargs25590_0 ?hrun25590_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs25590_2 ?hrun25590_2); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLL.cons);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.var);
     (on_goal 7 => apply EvLe.cons); (on_goal 7 => apply EvLe.var); (on_goal 8 => apply EvLe.var);
     (on_goal 12 => apply EvLL.cons);
     (on_goal 12 => apply Runs.evle ?hargs25590_12 ?hrun25590_12);
     (on_goal 16 => apply EvLL.cons);
     (on_goal 14 => apply Runs.evle ?hargs25590_14 ?hrun25590_14);
     (on_goal 18 => apply EvLL.cons); (on_goal 16 => apply EvLe.var);
     (on_goal 17 => apply EvLL.cons); (on_goal 17 => apply EvLe.var);
     (on_goal 18 => exact EvLL.nil); (on_goal 16 => rfl); (on_goal 16 => rfl);
     (on_goal 16 => assumption); (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
     (on_goal 15 => exact EvLL.nil); (on_goal 14 => rfl); (on_goal 14 => assumption);
     (on_goal 12 => exact EvLL.nil); (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl);
     (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
     (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
  · have hu : up.length ≤ up.length + left.length + diag.length := by omega
    have hul : up.length + left.length ≤ up.length + left.length + diag.length := by omega
    generalize up.length + left.length + diag.length = n at *
    have f2 : n * n ≤ M * M := Nat.mul_le_mul hM hM
    have f3 : n * Lt ≤ M * Lt := Nat.mul_le_mul_right Lt hM
    have f4 : n * n * Lt ≤ M * M * Lt := Nat.mul_le_mul_right Lt f2
    have f5 : n * Lt * Lt ≤ M * Lt * Lt := Nat.mul_le_mul_right Lt f3
    nlinarith [Nat.zero_le M, Nat.zero_le Lt, Nat.zero_le (M * Lt), Nat.zero_le (M * M),
      Nat.zero_le (M * M * Lt), Nat.zero_le (M * Lt * Lt), Nat.zero_le (M * M * Lt * Lt),
      Nat.zero_le (Lt * Lt), Nat.zero_le n, Nat.zero_le (n * Lt)]

theorem rowCells_runs_abs (hB : 200 < B) (N Lt i x : ℕ) :
    ∀ (bl : List ℕ) (j : ℕ) (ups : List (List LState)) (diag left : List LState),
    (∀ y ∈ bl, x + y < B) → j + bl.length + 2 < B →
    (∀ m < bl.length, Good N Lt (ups.getD m [])) → Good N Lt diag → Good N Lt left →
    (∀ m < bl.length, Good N Lt ((rowCells i x bl j ups diag left).getD m [])) →
    Runs Δ' B fRowCells [toVal i, toVal x, toVal bl, toVal j, toVal ups, toVal diag, toVal left]
      (toVal (rowCells i x bl j ups diag left))
      (bl.length * (500 * (3 * N + 1) ^ 2 * (Lt + 2) ^ 2 + 100) + 8) := by
  intro bl
  induction bl with
  | nil =>
    intro j ups diag left _ _ _ _ _ _
    refine Runs.mk (hΔ _ _ Δ_rowCells) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp [rowCells]
  | cons y b ih =>
    intro j ups diag left hxy hj hups hdiag hleft hout
    have hB1 : 1 < B := by omega
    have hc0 : Good N Lt (ups.headD []) := by rw [headD_eq]; exact hups 0 (by simp)
    have hcell := cellOf_runs hΔ B hB (3 * N) Lt i j (x + y) (ups.headD []) left diag
      (by have := hc0.1; have := hleft.1; have := hdiag.1; omega)
      (by
        intro s hs
        simp only [List.mem_append] at hs
        rcases hs with (hs | hs) | hs
        · exact hc0.2 s hs
        · exact hleft.2 s hs
        · exact hdiag.2 s hs)
    have hgc : Good N Lt (cellOf i j (x + y) (ups.headD []) left diag) := by
      have := hout 0 (by simp)
      simpa [rowCells] using this
    have hrec := ih (j + 1) ups.tail (ups.headD []) (cellOf i j (x + y) (ups.headD []) left diag)
      (fun y' hy' => hxy y' (List.mem_cons_of_mem _ hy'))
      (by simp only [List.length_cons] at hj; omega)
      (by
        intro m hm
        rw [tail_getD]
        exact hups (m + 1) (by simp only [List.length_cons]; omega))
      hc0 hgc
      (by
        intro m hm
        have := hout (m + 1) (by simp only [List.length_cons]; omega)
        simpa [rowCells] using this)
    have hxy0 := hxy y (List.mem_cons_self ..)
    have hj1 : j + 1 < B := by simp only [List.length_cons] at hj; omega
    clear ih hout hups hdiag hleft hxy hc0 hgc
    refine Runs.mk (hΔ _ _ Δ_rowCells) ?_
    simp only [rowCells]
    rcases ups with _ | ⟨u, us⟩
    · simp only [List.headD_nil, List.tail_nil] at hcell hrec
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle ?hargs28639_7 ?hrun28639_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.add); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.iteT);
         (on_goal 12 => apply EvLe.isNatT); (on_goal 12 => apply EvLe.var);
         (on_goal 12 => rfl); (on_goal 12 => rfl); (on_goal 12 => simp);
         (on_goal 12 => apply EvLe.lit); (on_goal 14 => apply EvLL.cons);
         (on_goal 14 => apply EvLe.var); (on_goal 15 => apply EvLL.cons);
         (on_goal 15 => apply EvLe.var); (on_goal 16 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => omega);
         (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.cons; apply EvLe.var;
         (on_goal 2 => apply Runs.evle ?hargs28639_43 ?hrun28639_43);
         (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.add); (on_goal 7 => apply EvLe.var);
         (on_goal 8 => apply EvLe.lit); (on_goal 14 => apply EvLL.cons);
         (on_goal 14 => apply EvLe.iteT); (on_goal 14 => apply EvLe.isNatT);
         (on_goal 14 => apply EvLe.var); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => simp); (on_goal 14 => apply EvLe.lit);
         (on_goal 16 => apply EvLL.cons); (on_goal 16 => apply EvLe.iteT);
         (on_goal 16 => apply EvLe.isNatT); (on_goal 16 => apply EvLe.var);
         (on_goal 16 => rfl); (on_goal 16 => rfl); (on_goal 16 => simp);
         (on_goal 16 => apply EvLe.lit); (on_goal 18 => apply EvLL.cons);
         (on_goal 18 => apply EvLe.var); (on_goal 19 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => omega);
         (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => omega);
         (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); rfl)
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le b.length]
    · simp only [List.headD_cons, List.tail_cons] at hcell hrec
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle ?hargs28814_7 ?hrun28814_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.add); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.iteF);
         (on_goal 12 => apply EvLe.isNatF); (on_goal 12 => apply EvLe.var);
         (on_goal 12 => rfl); (on_goal 12 => rfl); (on_goal 12 => rfl);
         (on_goal 12 => apply EvLe.fst); (on_goal 12 => apply EvLe.var);
         (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
         (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.var);
         (on_goal 16 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.cons; apply EvLe.var;
         (on_goal 2 => apply Runs.evle ?hargs28814_43 ?hrun28814_43);
         (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.add); (on_goal 7 => apply EvLe.var);
         (on_goal 8 => apply EvLe.lit); (on_goal 14 => apply EvLL.cons);
         (on_goal 14 => apply EvLe.iteF); (on_goal 14 => apply EvLe.isNatF);
         (on_goal 14 => apply EvLe.var); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => rfl); (on_goal 14 => apply EvLe.snd); (on_goal 14 => apply EvLe.var);
         (on_goal 16 => apply EvLL.cons); (on_goal 16 => apply EvLe.iteF);
         (on_goal 16 => apply EvLe.isNatF); (on_goal 16 => apply EvLe.var);
         (on_goal 16 => rfl); (on_goal 16 => rfl); (on_goal 16 => rfl);
         (on_goal 16 => apply EvLe.fst); (on_goal 16 => apply EvLe.var);
         (on_goal 18 => apply EvLL.cons); (on_goal 18 => apply EvLe.var);
         (on_goal 19 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl)
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le b.length]

theorem rowCells_runs (hB : 200 < B) (a b : List ℕ) (L₁ L₂ : ℕ) (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂)
    (i : ℕ) (bl : List ℕ) (j : ℕ) (ups : List (List LState)) (diag left : List LState) (hbl : bl = b.drop j)
    (hup : ∀ m, m < bl.length → UpOk a b i (j + m) (ups.getD m []))
    (hdiag : DiagOk a b i j diag) (hleft : LeftOk a b i j left)
    (hxB : L₁ + L₂ < B) (hjB : j + bl.length + 2 < B) :
    Runs Δ' B fRowCells [toVal i, toVal (a.getD i 0), toVal bl, toVal j, toVal ups, toVal diag, toVal left]
      (toVal (rowCells i (a.getD i 0) bl j ups diag left))
      (bl.length * (500 * (3 * NB L₁ L₂ + 1) ^ 2 * (LB L₁ L₂ + 2) ^ 2 + 100) + 8) := by
  have hok := rowCells_ok a b i bl j ups diag left hbl hup hdiag hleft
  refine rowCells_runs_abs hΔ B hB (NB L₁ L₂) (LB L₁ L₂) i (a.getD i 0) bl j ups diag left ?_ hjB
    (fun m hm => good_of_upOk ha hb (hup m hm)) (good_of_diagOk ha hb hdiag) (good_of_leftOk ha hb hleft)
    (fun m hm => good_of_cell ha hb (hok.2 m hm))
  intro y hy
  have hy' : y ∈ b := by rw [hbl] at hy; exact List.mem_of_mem_drop hy
  have := getD_le_of_all ha i
  have := hb y hy'
  omega

/-- cost of one cell / one row of the DP -/
abbrev cellB (L₁ L₂ : ℕ) : ℕ := 500 * (3 * NB L₁ L₂ + 1) ^ 2 * (LB L₁ L₂ + 2) ^ 2

abbrev rowB (L₁ L₂ nb : ℕ) : ℕ := nb * (cellB L₁ L₂ + 100) + 8

theorem latRows_runs (hB : 200 < B) (a b : List ℕ) (L₁ L₂ : ℕ) (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂)
    (hBB : L₁ + L₂ + a.length + b.length + 8 < B) :
    ∀ (al : List ℕ) (i : ℕ) (prev : List (List LState)), al = a.drop i →
    (al ≠ [] → ∀ m, m < b.length → UpOk a b i m (prev.getD m [])) →
    Runs Δ' B fLatRows [toVal b, toVal i, toVal al, toVal prev] (toVal (latticeRows b i al prev))
      (al.length * (rowB L₁ L₂ b.length + 100) + 8) := by
  intro al
  induction al with
  | nil =>
    intro i prev _ _
    refine Runs.mk (hΔ _ _ Δ_latRows) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp [latticeRows]
  | cons x al' ih =>
    intro i prev hal hup'
    have hup := hup' (by simp)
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
    have hrun := rowCells_runs hΔ B hB a b L₁ L₂ ha hb i b 0 prev (if i = 0 then [([], [])] else []) []
      rfl (by simpa using hup)
      ⟨fun h => by simp [h.1], fun h1 h2 => by
          rcases h1 with h1 | h1
          · exact absurd ⟨h1, rfl⟩ h2
          · have hne : i ≠ 0 := fun h => h2 ⟨h, rfl⟩
            simp [hne], fun i' j' _ h => by omega⟩
      ⟨fun _ => rfl, fun j' h => by omega⟩ (by omega) (by omega)
    rw [hx] at hrun hrow
    have hih := ih (i + 1)
      (rowCells i x b 0 prev (if i = 0 then [([], [])] else []) []) hal' (by
        intro _ m hm
        refine ⟨fun h => by omega, fun i' hi' => ?_⟩
        have : i' = i := by omega
        subst this
        simpa using hrow.2 m hm)
    have hi1 : i + 1 < B := by omega
    have hxB : x ≤ L₁ := by rw [← hx]; exact getD_le_of_all ha i
    refine Runs.mk (hΔ _ _ Δ_latRows) ?_
    simp only [latticeRows]
    clear ih hup' hup hrow
    by_cases hi0 : i = 0
    · subst hi0
      simp only [if_true] at hrun hih ⊢
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
         apply Runs.evle ?hargs33014_6 ?hrun33014_6; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.add); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLe.lit); (on_goal 10 => apply EvLL.cons);
         (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons);
         (on_goal 12 => apply Runs.evle ?hargs33014_17 ?hrun33014_17);
         (on_goal 16 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
         (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.fst);
         (on_goal 15 => apply EvLe.var); (on_goal 17 => apply EvLL.cons);
         (on_goal 17 => apply EvLe.var); (on_goal 18 => apply EvLL.cons);
         (on_goal 18 => apply EvLe.lit); (on_goal 20 => apply EvLL.cons);
         (on_goal 20 => apply EvLe.var); (on_goal 21 => apply EvLL.cons);
         (on_goal 21 => apply EvLe.iteT); (on_goal 21 => apply EvLe.eq);
         (on_goal 21 => apply EvLe.var); (on_goal 22 => apply EvLe.lit); (on_goal 21 => rfl);
         (on_goal 21 => omega); (on_goal 21 => rfl); (on_goal 21 => rfl);
         (on_goal 21 => simp); (on_goal 21 => apply EvLe.cons);
         (on_goal 21 => apply EvLe.cons); (on_goal 21 => apply EvLe.lit);
         (on_goal 23 => apply EvLe.lit); (on_goal 27 => apply EvLe.lit);
         (on_goal 30 => apply EvLL.cons); (on_goal 30 => apply EvLe.lit);
         (on_goal 32 => exact EvLL.nil); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => rfl); (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => omega);
         (on_goal 14 => rfl); (on_goal 14 => omega); (on_goal 14 => rfl);
         (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => assumption);
         (on_goal 12 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [List.length_cons]; nlinarith
    · simp only [hi0, if_false] at hrun hih ⊢
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
         apply Runs.evle ?hargs33143_6 ?hrun33143_6; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.add); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLe.lit); (on_goal 10 => apply EvLL.cons);
         (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons);
         (on_goal 12 => apply Runs.evle ?hargs33143_17 ?hrun33143_17);
         (on_goal 16 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
         (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.fst);
         (on_goal 15 => apply EvLe.var); (on_goal 17 => apply EvLL.cons);
         (on_goal 17 => apply EvLe.var); (on_goal 18 => apply EvLL.cons);
         (on_goal 18 => apply EvLe.lit); (on_goal 20 => apply EvLL.cons);
         (on_goal 20 => apply EvLe.var); (on_goal 21 => apply EvLL.cons);
         (on_goal 21 => apply EvLe.iteF); (on_goal 21 => apply EvLe.eq);
         (on_goal 21 => apply EvLe.var); (on_goal 22 => apply EvLe.lit); (on_goal 21 => rfl);
         (on_goal 21 => omega); (on_goal 21 => rfl); (on_goal 21 => rfl);
         (on_goal 21 => simp [ * ]); (on_goal 21 => apply EvLe.lit);
         (on_goal 23 => apply EvLL.cons); (on_goal 23 => apply EvLe.lit);
         (on_goal 25 => exact EvLL.nil); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => rfl); (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => omega);
         (on_goal 14 => rfl); (on_goal 14 => assumption); (on_goal 12 => exact EvLL.nil);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp only [List.length_cons]; nlinarith

theorem lastD_runs (hB : 1 < B) (l : List (List LState)) :
    Runs Δ' B fLastD [toVal l] (toVal (l.getLast?.getD [])) (12 * l.length + 8) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_lastD) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons x l ih =>
    refine Runs.mk (hΔ _ _ Δ_lastD) ?_
    cases l with
    | nil =>
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.isNatT; apply EvLe.snd; apply EvLe.var; rfl; rfl; simp; apply EvLe.fst;
         apply EvLe.var; rfl)
      · simp
    | cons y l =>
      have hg : (x :: y :: l).getLast?.getD [] = (y :: l).getLast?.getD [] := by
        simp [List.getLast?_cons_cons]
      rw [hg]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.isNatF; apply EvLe.snd; apply EvLe.var; rfl; rfl; rfl;
         apply Runs.evle ?hargs33767_13 ?hrun33767_13; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [List.length_cons] at *; omega

theorem latticeStates_runs (hB : 200 < B) (a b : List ℕ) (L₁ L₂ : ℕ) (ha : ∀ x ∈ a, x ≤ L₁)
    (hb : ∀ x ∈ b, x ≤ L₂) (hBB : L₁ + L₂ + a.length + b.length + 8 < B) :
    Runs Δ' B fLatticeStates [toVal a, toVal b] (toVal (latticeStates a b))
      (a.length * (rowB L₁ L₂ b.length + 100) + 8 + 12 * b.length + 8 + 30) := by
  have hB1 : 1 < B := by omega
  by_cases ha' : a = []
  · subst ha'
    refine Runs.mk (hΔ _ _ Δ_latticeStates) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  by_cases hb' : b = []
  · subst hb'
    obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha'
    refine Runs.mk (hΔ _ _ Δ_latticeStates) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha'
  obtain ⟨y, b', rfl⟩ := List.exists_cons_of_ne_nil hb'
  have hrows := latticeRows_ok (x :: a') (y :: b') (x :: a') 0 [] (by simp) (by simp)
    (by intro m hm; exact ⟨fun _ => by simp, fun i' h => by omega⟩)
  have h1 := latRows_runs hΔ B hB (x :: a') (y :: b') L₁ L₂ ha hb hBB (x :: a') 0 [] (by simp)
    (fun _ m hm => ⟨fun _ => by simp, fun i' h => by omega⟩)
  have h2 := lastD_runs hΔ B hB1 (latticeRows (y :: b') 0 (x :: a') [])
  rw [hrows.1] at h2
  have hls : latticeStates (x :: a') (y :: b') = (latticeRows (y :: b') 0 (x :: a') []).getLast?.getD [] := rfl
  rw [hls]
  refine Runs.mk (hΔ _ _ Δ_latticeStates) ?_
  apply EvLe.mono
  · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
     apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
     apply Runs.evle ?hargs35253_12 ?hrun35253_12; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs35253_14 ?hrun35253_14); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.lit);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
     (on_goal 10 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl);
     (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => assumption);
     (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
  · omega

end proofs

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

theorem extC : E1C.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E1C.Δ_lt h; simp [E1C.size] at this; omega)

theorem extA : E1A.Δ ⊑ Δ := Ext.trans E1C.extA extC

theorem extLib : Lib.Δ ⊑ Δ := Ext.trans E1C.extLib extC

theorem Δ_subC : Δ fSubC = some subCTm := by simp [Δ, layerΔ_ge tbl (show 154 ≤ fSubC by decide)]; rfl

theorem Δ_predDom : Δ fPredDom = some predDomTm := by simp [Δ, layerΔ_ge tbl (show 154 ≤ fPredDom by decide)]; rfl

theorem Δ_findPath : Δ fFindPath = some findPathTm := by simp [Δ, layerΔ_ge tbl (show 154 ≤ fFindPath by decide)]; rfl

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

theorem latB_le (na nb L₁ L₂ : ℕ) :
    na * (rowB L₁ L₂ nb + 100) + 8 + 12 * nb + 8 + 30 ≤
      6000 * (na + 1) * (nb + 1) * (4 ^ (L₁ + L₂ + 1) + 1) ^ 2 * (2 * (L₁ + L₂) + 1 + 2) ^ 2 := by
  have h := ringArith na nb (4 ^ (L₁ + L₂ + 1)) (2 * (L₁ + L₂) + 1)
  exact le_trans (le_trans (Nat.le_add_right _ (23 * 4 ^ (L₁ + L₂ + 1) + 6)) (Nat.le_add_right _ 30)) h

theorem key_le (N T Lb : ℕ) (hN : 1 ≤ N) :
    N * (60 * T + 24 * Lb + 40) + 24 * N ≤ N * (100 * T + 100 * Lb + 100) := by
  nlinarith [Nat.zero_le (N * T), Nat.zero_le (N * Lb)]

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem subC_runs (ctx : ℕ) (x : ℕ) : Runs Δ' B fSubC [toVal ctx, toVal x] (toVal (x - ctx)) 4 := by
  refine Runs.mk (hΔ _ _ Δ_subC) ?_
  apply EvLe.mono
  · (apply EvLe.sub; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl)
  · omega

theorem predDom_runs (hB : 200 < B) (c : ℕ) (want : List ℕ) (s : LState) :
    Runs Δ' B fPredDom [toVal (c, want), toVal s] (toVal (domB (s.1.map (· - c)) want))
      (60 * 3 ^ (s.1.length + want.length) + 24 * s.1.length + 40) := by
  have hB1 : 1 < B := by omega
  have hmap := Lib1.map_runs (Ext.trans Lib.ext1 (Ext.trans extLib hΔ)) B fSubC (Val.nat c) (fun x : ℕ => x - c)
    (fun _ => 4) s.1 (fun x _ => subC_runs hΔ B c x)
  have hs : (s.1.map (fun _ => 4)).sum = 4 * s.1.length := by
    generalize s.1 = m
    induction m with
    | nil => simp
    | cons x m ih => simp; omega
  rw [hs] at hmap
  have hdom := E1A.domB_runs (Ext.trans extA hΔ) B hB1 (s.1.length + want.length) (s.1.map (· - c)) want
    (by simp)
  have hsB : fSubC < B := by show 154 < B; omega
  refine Runs.mk (hΔ _ _ Δ_predDom) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs42608_0 ?hrun42608_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs42608_2 ?hrun42608_2); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst);
     (on_goal 6 => apply EvLe.var); (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.fst);
     (on_goal 8 => apply EvLe.var); (on_goal 10 => exact EvLL.nil); (on_goal 4 => omega);
     (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
     (on_goal 2 => apply EvLL.cons); (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
     (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

/-- `findPath`: the lattice DP, then a `find?` with one `domB` per state. -/
theorem verified_findPath_runs (hB : 200 < B) (a b : List ℕ) (c : ℕ) (want : List ℕ) (L₁ L₂ : ℕ)
    (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) (hBB : L₁ + L₂ + a.length + b.length + 8 < B) :
    Runs Δ' B fFindPath [toVal a, toVal b, toVal c, toVal want] (toVal (findPath a b c want))
      (6000 * (a.length + 1) * (b.length + 1) * (4 ^ (L₁ + L₂ + 1) + 1) ^ 2 * (2 * (L₁ + L₂) + 1 + 2) ^ 2 +
        4 ^ (L₁ + L₂ + 1) * (100 * 3 ^ (2 * (L₁ + L₂) + 1 + want.length) + 100 * (2 * (L₁ + L₂) + 1) + 100) +
        12 * (a.length + b.length) + 200) := by
  have hB1 : 1 < B := by omega
  have hlat := latticeStates_runs (Ext.trans extC hΔ) B hB a b L₁ L₂ ha hb hBB
  have hlen := latticeStates_length_le ha hb
  -- every state is small
  have hgood : ∀ s ∈ latticeStates a b, s.1.length ≤ 2 * (L₁ + L₂) + 1 ∧ s.2.length ≤ a.length + b.length := by
    intro s hs
    have ha' : a ≠ [] := by rintro rfl; simp at hs
    have hb' : b ≠ [] := by rintro rfl; simp at hs
    exact ⟨(good_of_cell ha hb (latticeStates_cell ha' hb')).2 s hs, latticeStates_path_length hs⟩
  have hpd : ∀ s ∈ latticeStates a b, Runs Δ' B fPredDom [toVal (c, want), toVal s]
      (toVal (domB (s.1.map (· - c)) want))
      (60 * 3 ^ (2 * (L₁ + L₂) + 1 + want.length) + 24 * (2 * (L₁ + L₂) + 1) + 40) := by
    intro s hs
    refine (predDom_runs hΔ B hB c want s).mono ?_
    have h1 := (hgood s hs).1
    have h2 : 3 ^ (s.1.length + want.length) ≤ 3 ^ (2 * (L₁ + L₂) + 1 + want.length) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hfind := Lib4.find_runs (Ext.trans Lib.ext4 (Ext.trans extLib hΔ)) B fPredDom (toVal (c, want))
    (fun s : LState => domB (s.1.map (· - c)) want)
    (fun _ => 60 * 3 ^ (2 * (L₁ + L₂) + 1 + want.length) + 24 * (2 * (L₁ + L₂) + 1) + 40)
    (latticeStates a b) hpd hB1
  have hsum : ((latticeStates a b).map
      (fun _ => 60 * 3 ^ (2 * (L₁ + L₂) + 1 + want.length) + 24 * (2 * (L₁ + L₂) + 1) + 40)).sum =
      (latticeStates a b).length * (60 * 3 ^ (2 * (L₁ + L₂) + 1 + want.length) + 24 * (2 * (L₁ + L₂) + 1) + 40) := by
    generalize latticeStates a b = m
    induction m with
    | nil => simp
    | cons x m ih => simp [ih]; ring
  rw [hsum] at hfind
  have hfP : fPredDom < B := by show 155 < B; omega
  have hA := ringArith a.length b.length (4 ^ (L₁ + L₂ + 1)) (2 * (L₁ + L₂) + 1)
  have hp3 : 1 ≤ 3 ^ (2 * (L₁ + L₂) + 1 + want.length) := Nat.one_le_pow _ _ (by omega)
  have hN1 : 1 ≤ 4 ^ (L₁ + L₂ + 1) := Nat.one_le_pow _ _ (by omega)
  have hprod : (latticeStates a b).length *
      (60 * 3 ^ (2 * (L₁ + L₂) + 1 + want.length) + 24 * (2 * (L₁ + L₂) + 1) + 40) ≤
      4 ^ (L₁ + L₂ + 1) * (60 * 3 ^ (2 * (L₁ + L₂) + 1 + want.length) + 24 * (2 * (L₁ + L₂) + 1) + 40) :=
    Nat.mul_le_mul_right _ hlen
  have hf2 : 24 * (latticeStates a b).length ≤ 24 * 4 ^ (L₁ + L₂ + 1) := by omega
  have hlat' := latB_le a.length b.length L₁ L₂
  have hkey := key_le (4 ^ (L₁ + L₂ + 1)) (3 ^ (2 * (L₁ + L₂) + 1 + want.length)) (2 * (L₁ + L₂) + 1) hN1
  refine Runs.mk (hΔ _ _ Δ_findPath) ?_
  show EvLe Δ' B _ findPathTm (toVal ((latticeStates a b).find? (fun s => domB (s.1.map (· - c)) want) |>.map
    (fun s => s.2.reverse))) _
  have hfl : fPredDom < B := hfP
  rcases hfd : (latticeStates a b).find? (fun s => domB (s.1.map (· - c)) want) with _ | s
  · rw [hfd] at hfind
    rw [hfd, Option.map_none]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs46252_1 ?hrun46252_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLe.var); (on_goal 9 => apply EvLL.cons);
       (on_goal 9 => apply Runs.evle ?hargs46252_9 ?hrun46252_9);
       (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
       (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
       (on_goal 13 => exact EvLL.nil); (on_goal 11 => rfl); (on_goal 11 => rfl);
       (on_goal 11 => assumption); (on_goal 9 => exact EvLL.nil); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · omega
  · rw [hfd] at hfind
    have hmem := List.mem_of_find?_eq_some hfd
    have hs2 := (hgood s hmem).2
    have hr := Lib2.reverse_runs (Ext.trans Lib.ext2 (Ext.trans extLib hΔ)) B s.2 (by omega)
    rw [hfd, Option.map_some]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs46519_1 ?hrun46519_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.lit); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLe.var); (on_goal 9 => apply EvLL.cons);
       (on_goal 9 => apply Runs.evle ?hargs46519_9 ?hrun46519_9);
       (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
       (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
       (on_goal 13 => exact EvLL.nil); (on_goal 11 => rfl); (on_goal 11 => rfl);
       (on_goal 11 => assumption); (on_goal 9 => exact EvLL.nil); (on_goal 3 => omega);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.lit; (on_goal 3 => apply Runs.evle ?hargs46519_32 ?hrun46519_32);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption); omega; rfl)
    · omega

end proofs

end E1D

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1` -/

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

/-! ### the statements for the assembled table `e1Δ` (use `Embeds.ext` to pass to a larger table) -/

end SourceModule55


theorem solution : type_of% @Lax689794Proofs.Fun.E1D.verified_findPath_runs := @Lax689794Proofs.Fun.E1D.verified_findPath_runs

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
