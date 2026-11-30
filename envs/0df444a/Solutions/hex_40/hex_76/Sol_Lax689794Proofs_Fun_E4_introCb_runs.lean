-- Prove2me | solution 1 for Lax689794Proofs.Fun.E4.introCb_runs
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:12:15.068109+00:00
-- url     : https://prove2.me/submissions/fb6b7db0-f7a0-4059-a22f-8a84abced6bc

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
import Theorems.hex_a7.hex_f3.Thm_Lax689794Proofs_Fun_E2_norm_runs
import Theorems.hex_42.hex_22.Thm_Lax689794Proofs_Fun_E3B_attachPlans_runs
import Theorems.hex_e7.hex_8c.Thm_Lax689794Proofs_Fun_E3B_wtopPlans_runs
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

theorem norm_node' (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    norm (node S y ks) = normF S y ((ks.map norm).filter (keep S)) := by
  rw [norm_node, normL_eq_map]; rfl

theorem verts_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    verts (node S y ks) = S ∪ vertsL ks := rfl

theorem mem_vertsL {v : ℕ} {ks : List CT} : v ∈ vertsL ks ↔ ∃ k ∈ ks, v ∈ verts k := by
  induction ks with
  | nil => simp [vertsL]
  | cons k ks ih => simp [vertsL, ih]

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

theorem sortKids_ne_nil {S : Finset ℕ} {l : List CT} (h : l ≠ []) : sortKids S l ≠ [] := by
  intro e; apply h
  have := length_sortKids S l; rw [e] at this
  exact List.length_eq_zero_iff.1 this.symm

/-! ## normal forms and idempotence -/

/-! ## `norm` keeps the vertices and the root label -/

end CT

end Lax689794Proofs.Chars

end SourceModule12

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

theorem Good.typical_eq {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    typical y = y := by
  unfold Good at h; exact h.2.1

/-! ## the numeric bound -/

end CT

/-! ## the theorems -/

end Lax689794Proofs.Chars

end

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

/-! ## forgetting a vertex -/

/-! ## collapse -/

/-! ## survivors have distinct keys -/

/-- Sorting a list with pairwise distinct keys gives strictly increasing keys. -/
theorem sortKids_strict {S : Finset ℕ} {F : List CT} (h : F.Pairwise (fun a b => key S a ≠ key S b)) :
    (sortKids S F).Pairwise (fun a b => key S a < key S b) := by
  have h1 : (sortKids S F).Pairwise (fun a b => key S a ≠ key S b) :=
    ((sortKids_perm S F).pairwise_iff (fun {x y} hxy => Ne.symm hxy)).2 h
  have h2 := sortKids_pairwise S F
  have := h1.and h2
  exact this.imp (fun ⟨a, b⟩ => lt_of_le_of_ne b a)

/-! ## `norm` preserves `Conn` -/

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

end CT

end Lax689794Proofs.Chars

end SourceModule28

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

@[simp] theorem toVal_true : toVal true = Val.nat 1 := by rfl

@[simp] theorem toVal_false : toVal false = Val.nat 0 := by rfl

@[simp] theorem toVal_nil : toVal ([] : List α) = Val.nat 0 := by rfl

@[simp] theorem toVal_cons (a : α) (l : List α) : toVal (a :: l) = Val.cons (toVal a) (toVal l) := by rfl

@[simp] theorem toVal_pair (a : α) (b : β) : toVal (a, b) = Val.cons (toVal a) (toVal b) := by rfl

end simps

/-! ### sizes and maximal naturals -/

theorem Val.size_pos (v : Val) : 0 < v.size := by cases v <;> simp [Val.size]

section sizes

variable {α β : Type} [ToVal α] [ToVal β]

theorem sz_pos (a : α) : 0 < sz a := Val.size_pos _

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

theorem length_le_sz (l : List α) : l.length ≤ sz l := by rw [sz_list]; omega

theorem sz_le_of_mem {a : α} {l : List α} (h : a ∈ l) : sz a ≤ sz l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [sz_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem sz_append (l₁ l₂ : List α) : sz (l₁ ++ l₂) + 1 = sz l₁ + sz l₂ := by
  induction l₁ with
  | nil => simp; omega
  | cons a l ih => simp only [List.cons_append, sz_cons]; omega

theorem sz_finset (S : Finset ℕ) : sz S = 2 * S.card + 1 := by
  have : sz S = sz (S.sort (· ≤ ·)) := rfl
  rw [this, sz_list_nat, Finset.length_sort]

theorem mx_cons (a : α) (l : List α) : mx (a :: l) = max (mx a) (mx l) := rfl

theorem mx_le_of_mem {a : α} {l : List α} (h : a ∈ l) : mx a ≤ mx l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [mx_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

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

theorem lt {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m < n then 1 else 0)) :
    EvLe Δ B ρ (.lt a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .lt e₁ e₂⟩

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

theorem Δ_max : Δ fMax = some maxTm := rfl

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

theorem max_runs (a b : ℕ) : Runs Δ' B fMax [toVal a, toVal b] (toVal (max a b)) 8 := by
  refine Runs.mk (hΔ _ _ Δ_max) ?_
  by_cases h : a < b
  · have : max a b = b := max_eq_right h.le
    rw [this]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
       simp [ * ]; apply EvLe.var; rfl)
    · simp
  · have : max a b = a := max_eq_left (by omega)
    rw [this]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
       simp [ * ]; apply EvLe.var; rfl)
    · simp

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

theorem Δ_subsetS : Δ fSubsetS = some subsetSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fSubsetS by decide)]; rfl

/-! ### the list-level functions (same recursion as the F bodies) -/

def unionL : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if x < y then x :: unionL xs (y :: ys) else if y < x then y :: unionL (x :: xs) ys else x :: unionL xs ys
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

theorem toVal_sort_mem (S : Finset ℕ) (a : ℕ) : a ∈ S.sort (· ≤ ·) ↔ a ∈ S := Finset.mem_sort _

section proofs2

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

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

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib3.ext1 ext3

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

/-! ## list-length helpers -/

theorem length_flatMap_le {α β : Type} {l : List α} {f : α → List β} {n : ℕ} (h : ∀ x ∈ l, (f x).length ≤ n) :
    (l.flatMap f).length ≤ l.length * n := by
  rw [List.length_flatMap]
  have := List.sum_le_card_nsmul (l.map fun a => (f a).length) n (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  simpa using this

theorem length_flatMap_eq {α β : Type} {l : List α} {f : α → List β} {n : ℕ} (h : ∀ x ∈ l, (f x).length = n) :
    (l.flatMap f).length = l.length * n := by
  rw [List.length_flatMap]
  have : l.map (fun a => (f a).length) = l.map (fun _ => n) := List.map_congr_left h
  rw [this]
  simp

end Lax689794Proofs.Chars

end SourceModule52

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

theorem extC : E1C.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E1C.Δ_lt h; simp [E1C.size] at this; omega)

theorem extA : E1A.Δ ⊑ Δ := Ext.trans E1C.extA extC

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

/-! ## `NT` -/

/-! ## `CNode`, `AR` -/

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

theorem count_pos (t : CT) : 1 ≤ count t := by
  cases t with
  | node S y ks => simp [count]

theorem count_le_countL_of_mem : ∀ {ks : List CT} {k : CT}, k ∈ ks → count k ≤ countL ks
  | [], k, h => by simp at h
  | k' :: ks, k, h => by
    simp only [countL]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := count_le_countL_of_mem h
      omega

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

theorem pow_step {K c : ℕ} (hK : 2 ≤ K) (hc : 1 ≤ c) : 1 + K ^ (2 * c - 1) ≤ K ^ (2 * c) := by
  have h1 : 1 ≤ K ^ (2 * c - 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : K ^ (2 * c) = K * K ^ (2 * c - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h2]
  nlinarith

theorem pow_step2 {K n Y : ℕ} (hK : K = 2 * Y + 2) : 2 * Y + K ^ (2 * n) ≤ K ^ (2 * n + 1) := by
  have h1 : 1 ≤ K ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  generalize K ^ (2 * n) = P at h1 ⊢
  rw [hK]
  nlinarith

mutual
theorem winPlans_length_le_rec (v kmax : ℕ) (B : Finset ℕ) : ∀ (lo : ℕ) (t : CT), Good B t → maxEntry t ≤ kmax →
    (winPlans v lo t).length ≤ (4 * kmax + 4) ^ (2 * count t - 1)
  | lo, node S y ks, hg, hm => by
    obtain ⟨hgk, hmk⟩ := kids_good hg hm
    have hy := y_length_le hg hm
    have hkc := kidChoices_length_le_rec v kmax B ks hgk hmk
    have hcount : 2 * count (node S y ks) - 1 = 2 * countL ks + 1 := by simp only [count]; omega
    rw [hcount]
    have h := pow_step2 (K := 4 * kmax + 4) (n := countL ks) (Y := 2 * kmax + 1) (by ring)
    simp only [winPlans, List.length_append, List.length_map, List.length_range']
    omega
theorem kidChoices_length_le_rec (v kmax : ℕ) (B : Finset ℕ) : ∀ (ks : List CT), (∀ k ∈ ks, Good B k) →
    (∀ k ∈ ks, maxEntry k ≤ kmax) → (kidChoices v ks).length ≤ (4 * kmax + 4) ^ (2 * countL ks)
  | [], _, _ => by simp [kidChoices, countL]
  | k :: ks, hg, hm => by
    have h1 := winPlans_length_le_rec v kmax B 0 k (hg k (by simp)) (hm k (by simp))
    have h2 := kidChoices_length_le_rec v kmax B ks (fun k' hk' => hg k' (List.mem_cons_of_mem _ hk'))
      (fun k' hk' => hm k' (List.mem_cons_of_mem _ hk'))
    have h3 : 1 + (4 * kmax + 4) ^ (2 * count k - 1) ≤ (4 * kmax + 4) ^ (2 * count k) :=
      pow_step (by omega) (count_pos k)
    have h4 : (kidChoices v (k :: ks)).length =
        (1 + (winPlans v 0 k).length) * (kidChoices v ks).length := by
      simp only [kidChoices]
      rw [length_flatMap_eq (n := (kidChoices v ks).length)]
      · simp only [List.length_cons, List.length_map]; rw [Nat.add_comm]
      · intro o _; simp
    rw [h4, countL, mul_add, pow_add]
    exact Nat.mul_le_mul (le_trans (by omega) h3) h2
end

theorem winPlans_length_le_pair : (type_of% @winPlans_length_le_rec) ∧ (type_of% @kidChoices_length_le_rec) :=
  ⟨@winPlans_length_le_rec, @kidChoices_length_le_rec⟩

theorem winPlans_length_le : type_of% @winPlans_length_le_rec := winPlans_length_le_pair.1

theorem wtopPlans_length_le (v kmax : ℕ) (B : Finset ℕ) {t : CT} (hg : Good B t) (hm : maxEntry t ≤ kmax) :
    (wtopPlans v t).length ≤ (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * count t - 1) := by
  cases t with
  | node S y ks =>
    have hy := y_length_le hg hm
    have hW : ∀ lo, (winPlans v lo (node S y ks)).length ≤ (4 * kmax + 4) ^ (2 * count (node S y ks) - 1) :=
      fun lo => winPlans_length_le v kmax B lo _ hg hm
    set W := (4 * kmax + 4) ^ (2 * count (node S y ks) - 1) with hWdef
    have h1 : ((List.range y.length).flatMap fun f =>
        (winPlans v f (node S y ks)).map fun p =>
          (Plan.top (some (Cut.t1 f)) p.1, node S (y.take (f + 1)) [p.2.1], p.2.2)).length ≤ y.length * W := by
      refine le_trans (length_flatMap_le (n := W) ?_) (by simp)
      intro f _
      simpa using hW f
    have h2 : ((List.range (y.length - 1)).flatMap fun f =>
        (winPlans v (f + 1) (node S y ks)).map fun p =>
          (Plan.top (some (Cut.t2 f)) p.1, node S (y.take (f + 1)) [p.2.1], p.2.2)).length ≤ (y.length - 1) * W := by
      refine le_trans (length_flatMap_le (n := W) ?_) (by simp)
      intro f _
      simpa using hW (f + 1)
    have h0 := hW 0
    simp only [wtopPlans, List.length_append, List.length_map]
    have h3 : y.length * W ≤ (2 * kmax + 1) * W := Nat.mul_le_mul_right _ hy
    have h4 : (y.length - 1) * W ≤ (2 * kmax + 1) * W := Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-! ## `allChains` -/

theorem chainsGo_length_le (cands : List (Finset ℕ)) : ∀ (fuel : ℕ) (bound : Finset ℕ) (chain : List (Finset ℕ)),
    (chainsGo cands fuel bound chain).length ≤ (cands.length + 1) ^ (fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain
    simp only [chainsGo, List.length_map]
    have := List.length_filter_le (fun x => decide (x ⊆ bound)) cands
    simpa using le_trans this (by omega)
  | succ f ih =>
    intro bound chain
    simp only [chainsGo, List.length_append, List.length_map]
    have h1 := List.length_filter_le (fun x => decide (x ⊆ bound)) cands
    have h2 : ((cands.filter (fun X => decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound)))).flatMap
        (fun X => chainsGo cands f X (chain ++ [X]))).length ≤ cands.length * (cands.length + 1) ^ (f + 1) := by
      refine le_trans (length_flatMap_le (n := (cands.length + 1) ^ (f + 1)) (fun X _ => ih X _)) ?_
      exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)
    have h3 : cands.length ≤ (cands.length + 1) ^ (f + 1) :=
      le_trans (Nat.le_succ _) (Nat.le_self_pow (by omega) _)
    have h4 : (cands.length + 1) ^ (f + 1 + 1) = cands.length * (cands.length + 1) ^ (f + 1) +
        (cands.length + 1) ^ (f + 1) := by ring
    omega

theorem chainCands_length (S N : Finset ℕ) : (chainCands S N).length = 2 ^ (S \ N).card := by
  simp [chainCands, List.length_sublists]

theorem allChains_length_le {S : Finset ℕ} (N : Finset ℕ) {b : ℕ} (hS : S.card ≤ b) :
    (allChains S N).length ≤ (2 ^ b + 1) ^ (b + 2) := by
  unfold allChains
  refine le_trans (chainsGo_length_le _ _ _ _) ?_
  rw [chainCands_length]
  have h1 : 2 ^ (S \ N).card ≤ 2 ^ b :=
    Nat.pow_le_pow_right (by norm_num) (le_trans (Finset.card_le_card Finset.sdiff_subset) hS)
  calc (2 ^ (S \ N).card + 1) ^ (S.card + 1 + 1) ≤ (2 ^ b + 1) ^ (S.card + 1 + 1) :=
        Nat.pow_le_pow_left (by omega) _
    _ ≤ (2 ^ b + 1) ^ (b + 2) := Nat.pow_le_pow_right (by positivity) (by omega)

theorem attachPlans_length_le (v kmax : ℕ) (B : Finset ℕ) (N : Finset ℕ) {b : ℕ} {t : CT} (hg : Good B t)
    (hm : maxEntry t ≤ kmax) (hb : t.S.card ≤ b) :
    (attachPlans v N t).length ≤ (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3) := by
  cases t with
  | node S y ks =>
    have hy := y_length_le hg hm
    have hc := allChains_length_le (S := S) N (b := b) hb
    simp only [attachPlans]
    refine le_trans (length_flatMap_le (n := 4 * kmax + 3) ?_) (Nat.mul_le_mul_right _ hc)
    intro cm _
    simp only [List.length_cons, List.length_append, List.length_map, List.length_range]
    omega

/-! ## `introPlans` -/

theorem introKids_length_le (v : ℕ) (N S : Finset ℕ) (y : List ℕ) (f : CT → ℕ) :
    ∀ (ks pre : List CT), (∀ k ∈ ks, (introPlans v N k).length ≤ f k) →
      (introKids v N S y pre ks).length ≤ (ks.map f).sum
  | [], _, _ => by simp [introKids]
  | k :: post, pre, h => by
    simp only [introKids, List.length_append, List.length_map, List.map_cons, List.sum_cons]
    have h1 := h k (by simp)
    have h2 := introKids_length_le v N S y f post (pre ++ [k]) (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    omega

theorem sum_map_count_le (A : ℕ) : ∀ (ks : List CT), (ks.map (fun k => count k * A)).sum = countL ks * A
  | [] => by simp [countL]
  | k :: ks => by
    simp only [List.map_cons, List.sum_cons, countL, sum_map_count_le A ks]
    ring

/-- **The number of introduce plans**, with the run bound `M` and the label bound `b` as parameters. -/
theorem introPlans_length_le_aux (v kmax : ℕ) (B : Finset ℕ) (N : Finset ℕ) (M b : ℕ)
    (hb : ∀ S : Finset ℕ, S ⊆ B → S.card ≤ b) :
    ∀ (t : CT), Good B t → maxEntry t ≤ kmax → count t ≤ M →
      (introPlans v N t).length ≤ count t * ((4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) +
        (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3)) := by
  intro t
  induction t using CT.ind with
  | h S y ks ih =>
    intro hg hm hc
    obtain ⟨hgk, hmk⟩ := kids_good hg hm
    set A := (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) + (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3) with hA
    have hw := wtopPlans_length_le v kmax B hg hm
    have ha := attachPlans_length_le v kmax B N (b := b) hg hm (hb S hg.label_sub)
    have hpow : (4 * kmax + 4) ^ (2 * count (node S y ks) - 1) ≤ (4 * kmax + 4) ^ (2 * M) :=
      Nat.pow_le_pow_right (by omega) (by have := count_pos (node S y ks); omega)
    have hw' : (wtopPlans v (node S y ks)).length ≤ (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) :=
      le_trans hw (Nat.mul_le_mul_left _ hpow)
    have hkids : (introKids v N S y [] ks).length ≤ countL ks * A := by
      have := introKids_length_le v N S y (fun k => count k * A) ks [] (by
        intro k hk
        exact ih k hk (hgk k hk) (hmk k hk)
          (le_trans (count_le_countL_of_mem hk) (by simp only [count] at hc; omega)))
      rwa [sum_map_count_le] at this
    have hcount : count (node S y ks) * A = A + countL ks * A := by
      simp only [count]; ring
    rw [hcount]
    have h1 := List.length_filter_le (fun p : Plan × CT × Finset ℕ => decide (N ⊆ p.2.2))
      (wtopPlans v (node S y ks))
    simp only [introPlans, List.length_append, List.length_map]
    by_cases hNS : N ⊆ S
    · simp only [hNS, if_true, List.length_map]
      omega
    · simp only [hNS, if_false, List.length_nil]
      omega

theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem four_mul_le (kmax : ℕ) : 4 * kmax + 4 ≤ 2 ^ (kmax + 2) := by
  have := succ_le_two_pow kmax
  rw [pow_add]; omega

theorem intro_exponent_le (b kmax : ℕ) :
    (2 * b + 2) + (kmax + 2) + ((kmax + 2) * (2 * runBound b) + (b + 1) * (b + 2)) + 1 ≤
      64 * (b + kmax + 2) ^ 3 := by
  unfold runBound
  set s := b + kmax + 2 with hs
  have h2 : 2 ≤ s := by omega
  have hb1 : b + 1 ≤ s := by omega
  have hk2 : kmax + 2 ≤ s := by omega
  have hb2 : b + 2 ≤ s := by omega
  have e1 : (kmax + 2) * (2 * ((2 * b + 2) * (2 * b + 2))) ≤ 8 * s ^ 3 := by
    have : (kmax + 2) * (2 * ((2 * b + 2) * (2 * b + 2))) = 8 * ((kmax + 2) * ((b + 1) * (b + 1))) := by ring
    rw [this]
    have h := Nat.mul_le_mul hk2 (Nat.mul_le_mul hb1 hb1)
    have h' : s * (s * s) = s ^ 3 := by ring
    omega
  have e2 : (b + 1) * (b + 2) ≤ s ^ 3 := by
    have := Nat.mul_le_mul hb1 hb2
    have h3 : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have e3 : 2 * b + 2 + (kmax + 2) + 1 ≤ 3 * s := by omega
  have e4 : 3 * s ≤ s ^ 3 := by
    have h5 : s * 3 ≤ s * (s * s) := Nat.mul_le_mul_left s (by nlinarith)
    have h' : s * (s * s) = s ^ 3 := by ring
    omega
  omega

end CT

end Lax689794Proofs.Chars

end SourceModule61

-- Lax689794Proofs.Size.RealC
section SourceModule62

/-! ### `Lax689794Proofs.Size.RealA` -/

/-!
# Size bounds (P1), part 7: sizes of real trees (1): the measure `AR.nsz`

`AR.nsz` counts the nodes of `AR.toRT`: `chsz` of the chains (a chain node plus the size of its junk subtrees; an empty chain
still yields one node) plus the `w` of the kids.

* `toRT_size`      : `(AR.toRT r).size = r.nsz`;
* `analyze_w_le`   : `(analyze B t).w ≤ t.size` (so `(analyze B t).toRT.size ≤ t.size`).
-/

/-! ### `Lax689794Proofs.Size.RealB` -/

/-!
# Size bounds (P1), part 8: sizes of real trees (2): `applyPlan`

`planCost` bounds the growth of `AR.nsz` (= size of the reassembled tree) under `applyRun`:
a first-type cut duplicates one chain node (`dupAfter`), a region plan adds one node per `endAt`, a new branch adds its
`branchRT` (`chain.length + 1` nodes).  For a plan of `introPlans v N T` the number of `endAt`'s is at most the number of
leaf runs of `T` (`wcost_le_leaves`: the `endAt`'s of a plan form an antichain of runs).
-/

/-! ## chains -/

/-! ## region plans -/

/-! ## plans -/

/-! ### `Lax689794Proofs.Size.RealC` -/

section

/-!
# Size bounds (P1), part 9: the cost of the plans of `introPlans`

For a run tree `T` all of whose labels have at most `b` vertices, every plan `pl` of `introPlans v N T` satisfies
`planCost pl ≤ leaves T + b + 3` (`planCost_le_of_mem_introPlans`): a region plan has at most `leaves T` `endAt`'s
(`wcost_le_leaves`) and a new branch has a chain of at most `|S| + 1` sets (`allChains_chain_length_le`).
`leaves` and the labels are invariant under `DomC` (`DomC.leaves_eq`, `DomC.LB`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

/-! ## labels -/

/-! ## `DomC` preserves shape -/

/-! ## leaves -/

/-! ## `wcost ≤ leaves` -/

theorem chainsGo_chain_length_le (cands : List (Finset ℕ)) : ∀ (fuel : ℕ) (bound : Finset ℕ)
    (chain : List (Finset ℕ)), ∀ x ∈ chainsGo cands fuel bound chain, x.1.length ≤ chain.length + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_map] at hx
    obtain ⟨M, _, rfl⟩ := hx
    simp
  | succ f ih =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_append, List.mem_map, List.mem_flatMap] at hx
    rcases hx with ⟨M, _, rfl⟩ | ⟨X, _, hx⟩
    · simp
    · have := ih X (chain ++ [X]) x hx
      simp only [List.length_append, List.length_singleton] at this
      omega

theorem allChains_chain_length_le (S N : Finset ℕ) : ∀ x ∈ allChains S N, x.1.length ≤ S.card + 1 := by
  intro x hx
  unfold allChains at hx
  have := chainsGo_chain_length_le _ _ _ _ x hx
  simpa using this

end CT

end Lax689794Proofs.Chars

end

end SourceModule62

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

theorem countL_append (a b : List CT) : countL (a ++ b) = countL a + countL b := by
  induction a with
  | nil => simp [countL]
  | cons k a ih => simp [countL, ih]; omega

theorem RBL_append {b Y : ℕ} {a c : List CT} : RBL b Y (a ++ c) ↔ RBL b Y a ∧ RBL b Y c := by
  simp only [RBL_iff, List.mem_append]
  constructor
  · intro h; exact ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩
  · rintro ⟨h1, h2⟩ k (hk | hk)
    · exact h1 k hk
    · exact h2 k hk

/-! ## chains -/

theorem chainsGo_sub (cands : List (Finset ℕ)) : ∀ (fuel : ℕ) (bound : Finset ℕ) (chain : List (Finset ℕ)),
    ∀ x ∈ chainsGo cands fuel bound chain, x.2 ⊆ bound ∧ ∀ X ∈ x.1, X ∈ chain ∨ X ⊆ bound := by
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨M, ⟨-, hM⟩, rfl⟩ := hx
    exact ⟨hM, fun X hX => Or.inl hX⟩
  | succ f ih =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
      Bool.and_eq_true, Bool.or_eq_true] at hx
    rcases hx with ⟨M, ⟨-, hM⟩, rfl⟩ | ⟨X, ⟨-, hXb, -⟩, hx⟩
    · exact ⟨hM, fun X hX => Or.inl hX⟩
    · obtain ⟨h1, h2⟩ := ih X (chain ++ [X]) x hx
      refine ⟨h1.trans hXb, fun Y hY => ?_⟩
      rcases h2 Y hY with hY | hY
      · rcases List.mem_append.1 hY with hY | hY
        · exact Or.inl hY
        · right; rw [List.mem_singleton.1 hY]; exact hXb
      · right; exact hY.trans hXb

theorem allChains_sub (S N : Finset ℕ) : ∀ x ∈ allChains S N, x.2 ⊆ S ∧ ∀ X ∈ x.1, X ⊆ S := by
  intro x hx
  unfold allChains at hx
  obtain ⟨h1, h2⟩ := chainsGo_sub _ _ _ _ x hx
  exact ⟨h1, fun X hX => by rcases h2 X hX with h | h <;> simp_all⟩

theorem pathSubtree_RB {v : ℕ} {S : Finset ℕ} {b Y : ℕ} (hY : 1 ≤ Y) (hS : S.card ≤ b) :
    ∀ (chain : List (Finset ℕ)) (M : Finset ℕ), (∀ X ∈ chain, X ⊆ S) → M ⊆ S →
      RB (b + 1) Y (pathSubtree v chain M) ∧ count (pathSubtree v chain M) = chain.length + 1
  | [], M, _, hM => by
    have h1 : (insert v M).card ≤ b + 1 :=
      le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_card hM; omega)
    have : pathSubtree v [] M = node (insert v M) [M.card + 1] [] := by simp [pathSubtree]
    rw [this]
    exact ⟨⟨h1, by simpa using hY, trivial⟩, by simp [count, countL]⟩
  | X :: chain, M, hX, hM => by
    have ih := pathSubtree_RB (v := v) hY hS chain M (fun Z hZ => hX Z (List.mem_cons_of_mem _ hZ)) hM
    have hXS := hX X (by simp)
    have : pathSubtree v (X :: chain) M = node X [X.card] [pathSubtree v chain M] := by simp [pathSubtree]
    rw [this]
    refine ⟨⟨by have := Finset.card_le_card hXS; omega, by simpa using hY, ?_⟩, ?_⟩
    · exact ⟨ih.1, trivial⟩
    · simp only [count, countL, ih.2]; simp; omega

theorem RBL.mono {b b' Y Y' : ℕ} (hb : b ≤ b') (hY : Y ≤ Y') {ks : List CT} (h : RBL b Y ks) : RBL b' Y' ks :=
  RBL_iff.2 fun k hk => ((RBL_iff.1 h) k hk).mono hb hY

/-! ## region plans -/

mutual
theorem winPlans_res_rec (v : ℕ) {b Y : ℕ} : ∀ (lo : ℕ) (t : CT), RB b Y t →
    ∀ x ∈ winPlans v lo t, RB (b + 1) Y x.2.1 ∧ count x.2.1 ≤ 2 * count t
  | lo, node S y ks, ht, x, hx => by
    obtain ⟨hS, hy, hks⟩ := ht
    have hk : ∀ k ∈ ks, RB b Y k := RBL_iff.1 hks
    have hcnt := count_pos (node S y ks)
    have hks1 : RBL (b + 1) Y ks := hks.mono (by omega) le_rfl
    have hins : (insert v S).card ≤ b + 1 := le_trans (Finset.card_insert_le _ _) (by omega)
    have hcs : count (node S y ks) = 1 + countL ks := rfl
    simp only [winPlans, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨f, _, rfl⟩ | ⟨f, _, rfl⟩) | ⟨combo, hcombo, rfl⟩
    · refine ⟨⟨hins, ?_, ⟨by omega, ?_, hks1⟩, trivial⟩, ?_⟩
      · simp only [plus1, List.length_map, List.length_drop, List.length_take]; omega
      · simp only [List.length_drop]; omega
      · simp only [count, countL]; omega
    · refine ⟨⟨hins, ?_, ⟨by omega, ?_, hks1⟩, trivial⟩, ?_⟩
      · simp only [plus1, List.length_map, List.length_drop, List.length_take]; omega
      · simp only [List.length_drop]; omega
      · simp only [count, countL]; omega
    · obtain ⟨h1, h2⟩ := kidChoices_res_rec v ks hk combo hcombo
      refine ⟨⟨hins, ?_, RBL_iff.2 ?_⟩, ?_⟩
      · simp only [plus1, List.length_map, List.length_drop]; omega
      · intro k' hk'
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hk'
        exact h1 o ho
      · simp only [count]
        omega
theorem kidChoices_res_rec (v : ℕ) {b Y : ℕ} : ∀ (ks : List CT), (∀ k ∈ ks, RB b Y k) →
    ∀ combo ∈ kidChoices v ks, (∀ o ∈ combo, RB (b + 1) Y o.2.1) ∧ countL (combo.map (·.2.1)) ≤ 2 * countL ks
  | [], _, combo, h => by
    simp only [kidChoices, List.mem_singleton] at h; subst h; simp [countL]
  | k :: ks, hk, combo, h => by
    simp only [kidChoices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨o, ho, combo', hcombo', rfl⟩ := h
    obtain ⟨h1, h2⟩ := kidChoices_res_rec v ks (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) combo' hcombo'
    have hk0 := hk k (by simp)
    have ho' : RB (b + 1) Y o.2.1 ∧ count o.2.1 ≤ 2 * count k := by
      rcases List.mem_cons.1 ho with rfl | ho
      · exact ⟨hk0.mono (by omega) le_rfl, by simp only []; omega⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
        exact winPlans_res_rec v 0 k hk0 p hp
    refine ⟨?_, ?_⟩
    · intro o' hmem
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact ho'.1
      · exact h1 o' hmem
    · simp only [List.map_cons, countL]
      have := ho'.2
      omega
end

theorem winPlans_res_pair : (type_of% @winPlans_res_rec) ∧ (type_of% @kidChoices_res_rec) :=
  ⟨@winPlans_res_rec, @kidChoices_res_rec⟩

theorem winPlans_res : type_of% @winPlans_res_rec := winPlans_res_pair.1

theorem wtopPlans_res (v : ℕ) {b Y : ℕ} {t : CT} (ht : RB b Y t) :
    ∀ x ∈ wtopPlans v t, RB (b + 1) Y x.2.1 ∧ count x.2.1 ≤ 2 * count t + 1 := by
  intro x hx
  cases t with
  | node S y ks =>
    have ht' := ht
    obtain ⟨hS, hy, hks⟩ := ht
    have hcnt := count_pos (node S y ks)
    simp only [wtopPlans, List.mem_append, List.mem_map, List.mem_flatMap] at hx
    rcases hx with (⟨p, hp, rfl⟩ | ⟨f, _, p, hp, rfl⟩) | ⟨f, _, p, hp, rfl⟩
    · have := winPlans_res v 0 _ ht' p hp
      exact ⟨this.1, le_trans this.2 (by omega)⟩
    · have := winPlans_res v f _ ht' p hp
      refine ⟨⟨by omega, ?_, this.1, trivial⟩, ?_⟩
      · simp only [List.length_take]; omega
      · have := this.2
        simp only [count, countL] at this ⊢
        omega
    · have := winPlans_res v (f + 1) _ ht' p hp
      refine ⟨⟨by omega, ?_, this.1, trivial⟩, ?_⟩
      · simp only [List.length_take]; omega
      · have := this.2
        simp only [count, countL] at this ⊢
        omega

theorem attachPlans_res (v : ℕ) (N : Finset ℕ) {b Y : ℕ} (hY : 1 ≤ Y) {S : Finset ℕ} {y : List ℕ} {ks : List CT}
    (hN : N ⊆ S) (ht : RB b Y (node S y ks)) :
    ∀ x ∈ attachPlans v N (node S y ks), RB (b + 1) Y x.2 ∧ count x.2 ≤ count (node S y ks) + b + 4 := by
  intro x hx
  obtain ⟨hS, hy, hks⟩ := ht
  have hks1 : RBL (b + 1) Y ks := hks.mono (by omega) le_rfl
  simp only [attachPlans, List.mem_flatMap, List.mem_cons, List.mem_append, List.mem_map] at hx
  obtain ⟨⟨chain, M⟩, hcm, hx⟩ := hx
  obtain ⟨hM, hch⟩ := allChains_sub S N _ hcm
  have hlen := allChains_chain_length_le S N _ hcm
  simp only at hM hch hlen
  obtain ⟨hbr, hbc⟩ := pathSubtree_RB (v := v) hY hS chain M hch hM
  have hcs : count (node S y ks) = 1 + countL ks := rfl
  rcases hx with (rfl | ⟨f, _, rfl⟩) | ⟨f, _, rfl⟩
  · refine ⟨⟨by omega, hy, RBL_append.2 ⟨hks1, ⟨hbr, trivial⟩⟩⟩, ?_⟩
    simp only [count, countL_append, countL]
    omega
  · refine ⟨⟨by omega, ?_, hbr, ⟨by omega, ?_, hks1⟩, trivial⟩, ?_⟩
    · simp only [List.length_take]; omega
    · simp only [List.length_drop]; omega
    · simp only [count, countL]; omega
  · refine ⟨⟨by omega, ?_, hbr, ⟨by omega, ?_, hks1⟩, trivial⟩, ?_⟩
    · simp only [List.length_take]; omega
    · simp only [List.length_drop]; omega
    · simp only [count, countL]; omega

theorem introKids_res (v : ℕ) (N S : Finset ℕ) (y : List ℕ) {b Y : ℕ} (hS : S.card ≤ b) (hy : y.length ≤ Y) :
    ∀ (ks pre : List CT), RBL b Y pre → (∀ k ∈ ks, RB b Y k) →
      (∀ k ∈ ks, ∀ x ∈ introPlans v N k, RB (b + 1) Y x.2.2 ∧ count x.2.2 ≤ 2 * count k + b + 4) →
      ∀ x ∈ introKids v N S y pre ks, RB (b + 1) Y x.2.2 ∧
        count x.2.2 ≤ 2 * (1 + countL pre + countL ks) + b + 4
  | [], _, _, _, _, x, hx => by simp [introKids] at hx
  | k :: post, pre, hpre, hk, ih, x, hx => by
    simp only [introKids, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨r, hr, rfl⟩ | hx
    · obtain ⟨h1, h2⟩ := ih k (by simp) r hr
      have hpost : RBL b Y post := RBL_iff.2 fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')
      refine ⟨⟨by omega, hy, RBL_append.2 ⟨hpre.mono (by omega) le_rfl, h1, hpost.mono (by omega) le_rfl⟩⟩, ?_⟩
      simp only [count, countL_append, countL]
      omega
    · have hk' : RB b Y k := hk k (by simp)
      have := introKids_res v N S y hS hy post (pre ++ [k]) (RBL_append.2 ⟨hpre, hk', trivial⟩)
        (fun k' hk'' => hk k' (List.mem_cons_of_mem _ hk''))
        (fun k' hk'' => ih k' (List.mem_cons_of_mem _ hk''))
        x hx
      refine ⟨this.1, ?_⟩
      have h3 := this.2
      simp only [countL_append, countL] at h3 ⊢
      omega

/-- **The size of the plans' results.** -/
theorem introPlans_res (v : ℕ) (N : Finset ℕ) {b Y : ℕ} (hY : 1 ≤ Y) :
    ∀ (t : CT), RB b Y t → ∀ x ∈ introPlans v N t, RB (b + 1) Y x.2.2 ∧ count x.2.2 ≤ 2 * count t + b + 4 := by
  intro t
  induction t using CT.ind with
  | h S y ks ih =>
    intro ht x hx
    have hcnt := count_pos (node S y ks)
    have hcs : count (node S y ks) = 1 + countL ks := rfl
    have ht' := ht
    obtain ⟨hS, hy, hks⟩ := ht
    have hk : ∀ k ∈ ks, RB b Y k := RBL_iff.1 hks
    simp only [introPlans, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    rcases hx with (⟨p, ⟨hp, -⟩, rfl⟩ | hx) | hx
    · have := wtopPlans_res v (b := b) (Y := Y) ht' p hp
      exact ⟨this.1, by simp only []; omega⟩
    · split_ifs at hx with hN
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        have := attachPlans_res v N (b := b) (Y := Y) hY hN ht' p hp
        exact ⟨this.1, by simp only []; omega⟩
      · simp at hx
    · have := introKids_res v N S y hS hy ks [] trivial hk (fun k hk' => ih k hk' (hk k hk')) x hx
      refine ⟨this.1, ?_⟩
      have h3 := this.2
      simp only [countL] at h3
      omega

/-- The size of the input of the `norm` call of `introC`. -/
theorem introPlans_vsz_le (v : ℕ) (N : Finset ℕ) {B : Finset ℕ} {kmax : ℕ} {t : CT} (ht : Wf B kmax t) :
    ∀ x ∈ introPlans v N t, x.2.2.vsz ≤ (2 * runBound B.card + B.card + 4) * (2 * B.card + 4 * kmax + 10) := by
  intro x hx
  have hb := RB.of_good ht.good ht.bounded
  obtain ⟨h1, h2⟩ := introPlans_res v N (b := B.card) (Y := 2 * kmax + 1) (by omega) t hb x hx
  have h3 := count_mul_le h1
  have h4 : count x.2.2 ≤ 2 * runBound B.card + B.card + 4 := by
    have := ht.count_le; omega
  calc x.2.2.vsz ≤ count x.2.2 * (2 * (B.card + 1) + 2 * (2 * kmax + 1) + 6) := h3
    _ ≤ _ := Nat.mul_le_mul h4 (by omega)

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

/-! ## `RT` -/

/-! ## `NT` -/

/-! ## region plans (`CT.wsz` of P1) -/

/-! ## `mx` -/

theorem mx_ct_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    mx (CT.node S y ks) = max (mx S) (max (mx y) (mx ks)) := by
  simp only [mx, toVal_ct, Val.maxNat]

end Lax689794Proofs.Fun

end SourceModule67

-- Lax689794Proofs.Fun.E2
section SourceModule68

/-! ### `Lax689794Proofs.Fun.E2Defs` -/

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

/-! ## sizes -/

theorem sz_ct_node' (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    sz (node S y ks) = sz S + sz y + sz ks + 2 := by rw [sz_ct_node]; omega

/-! ## `Ext` plumbing -/

/-! ## `verts` -/

/-! ## `keyLe`, `sortKids` -/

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

/-!
# `domCB` as an F-function (used by `realIntro` / `realJoin`)

`domCB a b` (`DomC`-decision).  Cost `C · wt a` with `C = 60·3^(2L) + 60 s + 300` when every run sequence of `a`, `b` has length `≤ L`
(`CT.RB s L`) and `sz ≤ s`; the exponential factor is `E1A.domB`'s (`60·3^(|y|+|y'|)`, as the Lean recursion).
-/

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

/-! ## the concrete statements -/

section concrete

variable {Δ' : ℕ → Option Tm} (hΔ : e2Δ E1C.fRingTypList ⊑ Δ') (hE1 : E1.e1Δ ⊑ Δ') (B : ℕ)

include hΔ hE1

theorem norm_runs_e12 (c : CT) (s : ℕ) (hc : sz c ≤ s) (hB : 14000 * (s + 1) ^ 5 < B) :
    Runs Δ' B fNorm [toVal c] (toVal (norm c)) (6200 * (s + 1) ^ 5) :=
  norm_runs hΔ (Ext.trans E1.extA hE1) B c s hc hB

/-! ### the `Fits` forms: the hypothesis on `B` is `(cost + 2)^2 < B` (what `Fits B v cost` provides) -/

end concrete

end E2

end Lax689794Proofs.Fun

end

end SourceModule68

-- Lax689794Proofs.Fun.E3
section SourceModule69

/-! ### `Lax689794Proofs.Fun.E3DefsA` -/

section

/-!
# E3 (layer A): helpers, `winPlans`, `kidChoices` — the terms (ids `256 …`)

| id | function | arguments |
|---|---|---|
| 256 `fPlus1` | `plus1 y` | `[y]` |
| 257 `fRangeP` | `List.range' lo n` | `[lo, n]` |
| 258 `fEnds1` | the first-type end plans of `winPlans` (`map` callee) | `[(v,lo,t), f]` |
| 259 `fEnds2` | the second-type end plans | `[(v,lo,t), f]` |
| 260 `fFstF` | `x.1` (`map` callee) | `[_, x]` |
| 261 `fSndFstF` | `x.2.1` | `[_, x]` |
| 262 `fUnionStep` | `acc ∪ x.2.2` (`foldl` callee) | `[_, acc, x]` |
| 263 `fWhole` | the whole-plans of `winPlans` (`map` callee) | `[(v,lo,t), combo]` |
| 264 `fWinPlans` | `CT.winPlans` | `[v, lo, t]` |
| 265 `fSomeF` | `(some p.1, p.2.1, p.2.2)` | `[_, p]` |
| 266 `fConsF` | `o :: x` (`map` callee, context `o`) | `[o, x]` |
| 267 `fKcLam` | `(kidChoices v ks).map (o :: ·)` (`flatMap` callee, context = that list) | `[kc, o]` |
| 268 `fKidChoices` | `CT.kidChoices` | `[v, ks]` |
-/

namespace Lax689794Proofs.Fun

namespace E3A

open Lib1

theorem tbl_lt {f : ℕ} {b : Tm} (h : tbl f = some b) : 256 ≤ f ∧ f < 269 := by
  unfold tbl at h
  split at h <;> first | (simp at h; done) | omega

theorem extLib : Lib.Δ ⊑ Δ := Ext.layer tbl (fun f b h => Lib.Δ_lt h)

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < 269 := by
  unfold Δ layerΔ at h
  by_cases hf : 128 ≤ f
  · rw [if_pos hf] at h; exact (tbl_lt h).2
  · omega

theorem ids_lt {B : ℕ} (h : 300 < B) :
    fPlus1 < B ∧ fRangeP < B ∧ fEnds1 < B ∧ fEnds2 < B ∧ fFstF < B ∧ fSndFstF < B ∧ fUnionStep < B ∧
      fWhole < B ∧ fWinPlans < B ∧ fSomeF < B ∧ fConsF < B ∧ fKcLam < B ∧ fKidChoices < B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.lt_of_le_of_lt (by decide) h

end E3A

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3DefsB` -/

section

/-!
# E3 (layer B): `wtopPlans`, `allChains`, `attachPlans` — the terms (ids `288 …`)

| id | function | arguments |
|---|---|---|
| 288 `fTopDirect` | `(top none p.1, p.2.1, p.2.2)` (`map` callee) | `[_, p]` |
| 289 `fPre1In` | first-type pre-cut result (`map` callee, context `(f, v, t)`) | `[(f,v,t), p]` |
| 290 `fPre1` | `f ↦ (winPlans v f t).map …` (`flatMap` callee, context `(v, t)`) | `[(v,t), f]` |
| 291 `fPre2In` | second-type pre-cut result | `[(f,v,t), p]` |
| 292 `fPre2` | `f ↦ (winPlans v (f+1) t).map …` | `[(v,t), f]` |
| 293 `fWtopPlans` | `CT.wtopPlans` | `[v, t]` |
| 294 `fCandFn` | `c ↦ N ∪ c.toFinset` (context `N`) | `[N, c]` |
| 295 `fChainCands` | `CT.chainCands` | `[S, N]` |
| 296 `fPairCh` | `M ↦ (chain, M)` (context `chain`) | `[chain, M]` |
| 297 `fSubOf` | `X ↦ decide (X ⊆ bound)` (context `bound`) | `[bound, X]` |
| 298 `fSel` | `X ↦ X ⊆ bound && (chain.isEmpty || X ⊂ bound)` (context `(bound, chain)`) | `[(bound,chain), X]` |
| 299 `fGoStep` | `X ↦ chainsGo cands fuel X (chain ++ [X])` (context `(cands, fuel, chain)`) | `[ctx, X]` |
| 300 `fChainsGo` | `CT.chainsGo` | `[cands, fuel, bound, chain]` |
| 301 `fAllChains` | `CT.allChains` | `[S, N]` |
| 302 `fPathStep` | `node X [X.card] [acc]` (`foldr` callee) | `[_, X, acc]` |
| 303 `fPathSubtree` | `CT.pathSubtree` | `[v, chain, M]` |
| 304 `fAttIn1` | first-type cut result of `attachPlans` (context `(br, cm, t)`) | `[ctx, f]` |
| 305 `fAttIn2` | second-type cut result | `[ctx, f]` |
| 306 `fAtt` | `cm ↦ …` (`flatMap` callee, context `(v, t)`) | `[(v,t), cm]` |
| 307 `fAttachPlans` | `CT.attachPlans` | `[v, N, t]` |
-/

namespace Lax689794Proofs.Fun

namespace E3B

open Lib1

theorem tbl_lt {f : ℕ} {b : Tm} (h : tbl f = some b) : 288 ≤ f ∧ f < 308 := by
  unfold tbl at h
  split at h <;> first | (simp at h; done) | omega

theorem extA : E3A.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E3A.Δ_lt h; omega)

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < 308 := by
  unfold Δ layerΔ at h
  by_cases hf : 288 ≤ f
  · rw [if_pos hf] at h; exact (tbl_lt h).2
  · rw [if_neg hf] at h; have := E3A.Δ_lt h; omega

theorem ids_lt {B : ℕ} (h : 400 < B) :
    fTopDirect < B ∧ fPre1In < B ∧ fPre1 < B ∧ fPre2In < B ∧ fPre2 < B ∧ fWtopPlans < B ∧ fCandFn < B ∧
      fChainCands < B ∧ fPairCh < B ∧ fSubOf < B ∧ fSel < B ∧ fGoStep < B ∧ fChainsGo < B ∧ fAllChains < B ∧
      fPathStep < B ∧ fPathSubtree < B ∧ fAttIn1 < B ∧ fAttIn2 < B ∧ fAtt < B ∧ fAttachPlans < B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Nat.lt_of_le_of_lt (by decide) h

end E3B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3DefsC` -/

section

/-!
# E3 (layer C): `introKids`, `introPlans`, `maxEntry`, `introC` — the terms (ids `320 …`)

| id | function | arguments |
|---|---|---|
| 320 `fSubN` | `p ↦ decide (N ⊆ p.2.2)` (`filter` callee, context `N`) | `[N, p]` |
| 321 `fMk1` | `p ↦ ([], p.1, p.2.1)` (`map` callee) | `[_, p]` |
| 322 `fMk2` | `p ↦ ([], p.1, p.2)` (`map` callee) | `[_, p]` |
| 323 `fKid` | `r ↦ (pre.length :: r.1, r.2.1, node S y (pre ++ r.2.2 :: post))` (context `(pre.length, S, y, pre, post)`) | `[ctx, r]` |
| 324 `fIntroKids` | `CT.introKids` | `[v, N, S, y, pre, ks]` |
| 325 `fIntroPlans` | `CT.introPlans` | `[v, N, t]` |
| 326 `fMaxL` | `l.foldr max 0` | `[l]` |
| 327 `fMaxEntryL` | `CT.maxEntryL` | `[ks]` |
| 328 `fMaxEntry` | `CT.maxEntry` | `[c]` |
| 329 `fNormOf` | `r ↦ norm r.2.2` (`map` callee; calls the id `fNormId = 166` of `E2`) | `[_, r]` |
| 330 `fLeKC` | `c ↦ decide (c.maxEntry ≤ kmax)` (`filter` callee, context `kmax`) | `[kmax, c]` |
| 331 `fIntroC` | `CT.introC` | `[kmax, v, N, t]` |
| 332 `fIntroCUn` | `CT.introC` on the packed argument `(kmax, v, N, t)` | `[p]` |

The id of `CT.norm` in the table of E2 is `fNormId = 166` (`E2.fNorm`).
-/

namespace Lax689794Proofs.Fun

namespace E3C

open Lib1

theorem extB : E3B.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E3B.Δ_lt h; omega)

theorem Δ_subN : Δ fSubN = some subNTm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fSubN by decide)]; rfl

theorem Δ_mk1 : Δ fMk1 = some mk1Tm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fMk1 by decide)]; rfl

theorem Δ_mk2 : Δ fMk2 = some mk2Tm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fMk2 by decide)]; rfl

theorem Δ_kid : Δ fKid = some kidTm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fKid by decide)]; rfl

theorem Δ_introKids : Δ fIntroKids = some introKidsTm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fIntroKids by decide)]; rfl

theorem Δ_introPlans : Δ fIntroPlans = some introPlansTm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fIntroPlans by decide)]; rfl

theorem Δ_maxL : Δ fMaxL = some maxLTm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fMaxL by decide)]; rfl

theorem Δ_maxEntryL : Δ fMaxEntryL = some maxEntryLTm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fMaxEntryL by decide)]; rfl

theorem Δ_maxEntry : Δ fMaxEntry = some maxEntryTm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fMaxEntry by decide)]; rfl

theorem Δ_normOf : Δ fNormOf = some normOfTm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fNormOf by decide)]; rfl

theorem Δ_leKC : Δ fLeKC = some leKCTm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fLeKC by decide)]; rfl

theorem Δ_introC : Δ fIntroC = some introCTm := by simp [Δ, layerΔ_ge tbl (show 320 ≤ fIntroC by decide)]; rfl

theorem ids_lt {B : ℕ} (h : 500 < B) :
    fSubN < B ∧ fMk1 < B ∧ fMk2 < B ∧ fKid < B ∧ fIntroKids < B ∧ fIntroPlans < B ∧ fMaxL < B ∧
      fMaxEntryL < B ∧ fMaxEntry < B ∧ fNormOf < B ∧ fLeKC < B ∧ fIntroC < B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.lt_of_le_of_lt (by decide) h

end E3C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3Util` -/

section

/-!
# E3: small utilities (size / `mx` facts about the data the enumerations manipulate)
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars

/-- the pieces of a well-bounded characteristic node -/
theorem ct_node_facts {U : ℕ} {S : Finset ℕ} {y : List ℕ} {ks : List CT}
    (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) :
    S.card ≤ U ∧ y.length ≤ U ∧ sz ks + 1 ≤ U ∧ mx S ≤ U ∧ mx y ≤ U ∧ mx ks ≤ U ∧ sz S ≤ U ∧ sz y ≤ U := by
  rw [sz_ct_node] at hU
  rw [mx_ct_node] at hM
  have h1 := sz_finset S
  have h2 := sz_list_nat y
  have h3 := sz_pos ks
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem sum_map_le {α : Type} (f : α → ℕ) (c : ℕ) (l : List α) (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3MathA` -/

section

/-!
# E3: facts about `winPlans` / `kidChoices` used by the cost analysis

* every vertex set in the output is contained in `verts` of the input (so its cardinality is `≤ sz`);
* `card_verts_le_sz`;
* every combination has one entry per kid, and `kidChoices` is never empty;
* the `whole` part of `winPlans` is at least as long as `kidChoices`.
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars CT

theorem card_vertsL_le_sz : ∀ (ks : List CT), (∀ k ∈ ks, (verts k).card ≤ sz k) → (vertsL ks).card ≤ sz ks
  | [], _ => by simp [vertsL, sz_nil]
  | k :: ks, h => by
    have h1 := h k (by simp)
    have h2 := card_vertsL_le_sz ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    have := Finset.card_union_le (verts k) (vertsL ks)
    rw [sz_cons]; simp only [vertsL]; omega

theorem card_verts_le_sz (t : CT) : (verts t).card ≤ sz t := by
  induction t using CT.ind with
  | h S y ks ih =>
    have h1 := card_vertsL_le_sz ks ih
    have h2 := Finset.card_union_le S (vertsL ks)
    rw [sz_ct_node, sz_finset, verts_node]
    have := sz_pos y
    omega

theorem foldl_union_sub (V : Finset ℕ) :
    ∀ (combo : List (Option WPlan × CT × Finset ℕ)) (S : Finset ℕ), S ⊆ V → (∀ c ∈ combo, c.2.2 ⊆ V) →
      combo.foldl (fun a c => a ∪ c.2.2) S ⊆ V
  | [], S, hS, _ => by simpa using hS
  | c :: combo, S, hS, h => by
    simp only [List.foldl_cons]
    exact foldl_union_sub V combo _ (Finset.union_subset hS (h c (by simp)))
      (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

mutual
theorem winPlans_sub (v : ℕ) : ∀ (lo : ℕ) (t : CT), ∀ x ∈ winPlans v lo t, x.2.2 ⊆ t.verts
  | lo, node S y ks, x, hx => by
    simp only [winPlans, List.mem_append, List.mem_map] at hx
    have hS : S ⊆ (node S y ks).verts := subset_verts (node S y ks)
    rcases hx with (⟨f, _, rfl⟩ | ⟨f, _, rfl⟩) | ⟨combo, hcombo, rfl⟩
    · exact hS
    · exact hS
    · have := kidChoices_sub v ks combo hcombo
      refine foldl_union_sub _ combo S hS (fun c hc => ?_)
      exact fun w hw => mem_verts_node.2 (Or.inr (by
        have := (mem_vertsL.1 (this c hc hw)); exact this))
theorem kidChoices_sub (v : ℕ) : ∀ (ks : List CT), ∀ combo ∈ kidChoices v ks, ∀ c ∈ combo, c.2.2 ⊆ vertsL ks
  | [], combo, h, c, hc => by
    simp only [kidChoices, List.mem_singleton] at h; subst h; simp at hc
  | k :: ks, combo, h, c, hc => by
    simp only [kidChoices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨o, ho, combo', hcombo', rfl⟩ := h
    have ih := kidChoices_sub v ks combo' hcombo'
    rcases List.mem_cons.1 hc with rfl | hc
    · rcases List.mem_cons.1 ho with rfl | ho
      · intro w hw; simp at hw
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
        have := winPlans_sub v 0 k p hp
        intro w hw
        simp only [vertsL, Finset.mem_union]
        exact Or.inl (this hw)
    · intro w hw
      simp only [vertsL, Finset.mem_union]
      exact Or.inr (ih c hc hw)
end

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3A1` -/

/-! ### `Lax689794Proofs.Fun.E3A2` -/

/-! ### `Lax689794Proofs.Fun.E3B1` -/

/-! ### `Lax689794Proofs.Fun.E3B2` -/

/-! ### `Lax689794Proofs.Fun.E3MathC` -/

section

/-!
# E3: facts about `wtopPlans` used by the cost analysis of `introPlans`
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars CT

/-- every vertex set in the output of `wtopPlans` lies in `verts` -/
theorem wtopPlans_sub (v : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    ∀ x ∈ wtopPlans v (node S y ks), x.2.2 ⊆ (node S y ks).verts := by
  intro x hx
  simp only [wtopPlans, List.mem_append, List.mem_map, List.mem_flatMap] at hx
  rcases hx with (⟨p, hp, rfl⟩ | ⟨f, _, p, hp, rfl⟩) | ⟨f, _, p, hp, rfl⟩
  · exact winPlans_sub v 0 _ p hp
  · exact winPlans_sub v f _ p hp
  · exact winPlans_sub v (f + 1) _ p hp

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3C1` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E3C

open ToVal Lib1 Lax689794Proofs.Chars CT

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem xB : E3B.Δ ⊑ Δ' := Ext.trans extB hΔ

theorem xA : E3A.Δ ⊑ Δ' := Ext.trans E3B.extA (xB hΔ)

theorem y1 : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 (Ext.trans E3A.extLib (xA hΔ))

theorem y3 : Lib3.Δ ⊑ Δ' := Ext.trans Lib.ext3 (Ext.trans E3A.extLib (xA hΔ))

theorem subN_runs (N : Finset ℕ) (pl : CT.Plan) (c : CT) (s : Finset ℕ) (hB : 1 < B) :
    Runs Δ' B fSubN [toVal N, toVal (pl, c, s)] (toVal (decide (N ⊆ s)))
      (60 * (N.card + s.card) + 30) := by
  have h1 := Lib3.subset_runs (y3 hΔ) B hB N s (decide (N ⊆ s)) (by simp)
  refine Runs.mk (hΔ _ _ Δ_subN) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply Runs.evle ?hargs99797_0 ?hrun99797_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

theorem mk1_runs (pl : CT.Plan) (c : CT) (s : Finset ℕ) (hB : 0 < B) :
    Runs Δ' B fMk1 [Val.nat 0, toVal (pl, c, s)] (toVal ((([] : List ℕ), pl, c) : List ℕ × CT.Plan × CT)) 8 := by
  refine Runs.mk (hΔ _ _ Δ_mk1) ?_
  simp only [toVal_pair, toVal_nil]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.fst);
     (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.snd);
     (on_goal 5 => apply EvLe.var); omega; rfl; rfl; rfl)
  · omega

theorem mk2_runs (pl : CT.Plan) (c : CT) (hB : 0 < B) :
    Runs Δ' B fMk2 [Val.nat 0, toVal (pl, c)] (toVal ((([] : List ℕ), pl, c) : List ℕ × CT.Plan × CT)) 7 := by
  refine Runs.mk (hΔ _ _ Δ_mk2) ?_
  simp only [toVal_pair, toVal_nil]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.fst);
     (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var);
     omega; rfl; rfl; rfl)
  · omega

theorem kid_runs (S : Finset ℕ) (y : List ℕ) (pre post : List CT) (path : List ℕ) (pl : CT.Plan) (c : CT) :
    Runs Δ' B fKid [toVal (pre.length, S, y, pre, post), toVal (path, pl, c)]
      (toVal (((pre.length :: path, pl, CT.node S y (pre ++ c :: post)) : List ℕ × CT.Plan × CT)))
      (10 * pre.length + 40) := by
  have h1 := append_runs (y1 hΔ) B pre (c :: post)
  simp only [toVal_cons] at h1
  refine Runs.mk (hΔ _ _ Δ_kid) ?_
  simp only [toVal_pair, toVal_cons, toVal_ct]
  apply EvLe.mono
  · (apply EvLe.cons; apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.fst);
     (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.fst);
     (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.var); (on_goal 8 => apply EvLe.cons);
     (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
     (on_goal 11 => apply EvLe.cons); (on_goal 11 => apply EvLe.fst);
     (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.snd);
     (on_goal 11 => apply EvLe.var);
     (on_goal 15 => apply Runs.evle ?hargs100914_19 ?hrun100914_19);
     (on_goal 18 => apply EvLL.cons); (on_goal 16 => apply EvLe.fst);
     (on_goal 16 => apply EvLe.snd); (on_goal 16 => apply EvLe.snd);
     (on_goal 16 => apply EvLe.snd); (on_goal 16 => apply EvLe.var);
     (on_goal 21 => apply EvLL.cons); (on_goal 21 => apply EvLe.cons);
     (on_goal 21 => apply EvLe.snd); (on_goal 21 => apply EvLe.snd);
     (on_goal 21 => apply EvLe.var); (on_goal 24 => apply EvLe.snd);
     (on_goal 24 => apply EvLe.snd); (on_goal 24 => apply EvLe.snd);
     (on_goal 24 => apply EvLe.snd); (on_goal 24 => apply EvLe.var);
     (on_goal 31 => exact EvLL.nil); (on_goal 16 => rfl); (on_goal 16 => rfl);
     (on_goal 16 => rfl); (on_goal 16 => assumption); rfl; rfl; rfl; rfl; rfl)
  · omega

/-! ### `maxEntry` -/

theorem maxL_runs (l : List ℕ) (hB : 0 < B) :
    Runs Δ' B fMaxL [toVal l] (toVal (l.foldr max 0)) (20 * l.length + 6) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_maxL) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a l ih =>
    have h1 := max_runs (y1 hΔ) B a (l.foldr max 0)
    refine Runs.mk (hΔ _ _ Δ_maxL) ?_
    simp only [List.foldr_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs101358_6 ?hrun101358_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
       (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply Runs.evle ?hargs101358_11 ?hrun101358_11);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 6 => rfl);
       (on_goal 6 => assumption); (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · simp only [List.length_cons]; omega

theorem maxEntryL_runs (hB : 0 < B) : ∀ (ks : List CT),
    (∀ k ∈ ks, Runs Δ' B fMaxEntry [toVal k] (toVal k.maxEntry) (40 * sz k)) →
    Runs Δ' B fMaxEntryL [toVal ks] (toVal (maxEntryL ks)) (40 * sz ks)
  | [], _ => by
    refine Runs.mk (hΔ _ _ Δ_maxEntryL) ?_
    simp only [maxEntryL]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | k :: ks, h => by
    have h1 := h k (List.mem_cons_self ..)
    have h2 := maxEntryL_runs hB ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    have h3 := max_runs (y1 hΔ) B k.maxEntry (maxEntryL ks)
    refine Runs.mk (hΔ _ _ Δ_maxEntryL) ?_
    simp only [maxEntryL, toVal_cons]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs102066_6 ?hrun102066_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs102066_8 ?hrun102066_8);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs102066_16 ?hrun102066_16);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · rw [sz_cons]; omega

theorem maxEntry_runs (hB : 0 < B) : ∀ (c : CT), Runs Δ' B fMaxEntry [toVal c] (toVal c.maxEntry) (40 * sz c) := by
  intro c
  induction c using CT.ind with
  | h S y ks ih =>
    have h1 := maxL_runs hΔ B y hB
    have h2 := maxEntryL_runs hΔ B hB ks ih
    have h3 := max_runs (y1 hΔ) B (y.foldr max 0) (maxEntryL ks)
    refine Runs.mk (hΔ _ _ Δ_maxEntry) ?_
    simp only [maxEntry, toVal_ct]
    apply EvLe.mono
    · (apply Runs.evle ?hargs102527_0 ?hrun102527_0; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs102527_2 ?hrun102527_2);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs102527_11 ?hrun102527_11);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · rw [sz_ct_node, sz_list_nat y]; omega

end proofs

end E3C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3C2` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E3C

open ToVal Lib1 Lax689794Proofs.Chars CT

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

mutual
theorem introPlans_runs_rec (U Q P G Ω Qc Q₀ : ℕ) (Bs : Finset ℕ) (kmax M v : ℕ) (N : Finset ℕ)
    (hQ : 1000 * (U + 1) * (U + 1) ≤ Q) (hP : Q * (3 * M) ≤ P)
    (hQc : 1000 * ((U + 1) * Ω) ≤ Qc)
    (hQ₀ : 100 * (P * G) + 4 * (Qc * (U + 1) * G) + 500 * ((U + 1) * G) + 1000 * (U + 1) ≤ Q₀)
    (hv : v ≤ U) (hN : N.card ≤ U)
    (hG : ∀ ν : CT, Good Bs ν → maxEntry ν ≤ kmax → count ν ≤ M →
      (wtopPlans v ν).length + 1 ≤ G ∧ (allChains ν.S N).length + 1 ≤ G ∧
      (attachPlans v N ν).length ≤ G ∧ (introPlans v N ν).length ≤ G)
    (hΩ : ∀ ν : CT, Good Bs ν → (chainCands ν.S N).length + 1 ≤ Ω) (hB : 10 * U + 600 < B) :
    ∀ (t : CT), sz t ≤ U → mx t ≤ U → Good Bs t → maxEntry t ≤ kmax → count t ≤ M →
      Runs Δ' B fIntroPlans [toVal v, toVal N, toVal t] (toVal (introPlans v N t)) (Q₀ * (3 * count t - 1))
  | CT.node S y ks, hU, hM, hg, hm, hc => by
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := ct_node_facts hU hM
    have hu1 : 1000 ≤ 1000 * (U + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos U)
    have hQ₀1 : 1000 ≤ Q₀ := le_trans hu1 (le_trans (Nat.le_add_left _ _) hQ₀)
    have hid := ids_lt (B := B) (by omega)
    have hid' := E3B.ids_lt (B := B) (by omega)
    have hid'' := E3A.ids_lt (B := B) (by omega)
    obtain ⟨hgk, hmk⟩ := kids_good hg hm
    have hcnt : count (CT.node S y ks) = 1 + countL ks := rfl
    have hG' := hG (CT.node S y ks) hg hm hc
    have hΩ' : (chainCands S N).length + 1 ≤ Ω := hΩ _ hg
    have hkids : ∀ k ∈ ks, sz k ≤ U ∧ mx k ≤ U ∧ Good Bs k ∧ maxEntry k ≤ kmax ∧ count k ≤ M :=
      fun k hk => ⟨le_trans (sz_le_of_mem hk) (by omega), le_trans (mx_le_of_mem hk) (by omega), hgk k hk, hmk k hk,
        le_trans (count_le_countL_of_mem hk) (by omega)⟩
    have hrec := introKids_runs_rec U Q P G Ω Qc Q₀ Bs kmax M v N hQ hP hQc hQ₀ hv hN hG hΩ hB ks [] S y hkids
      (by simp only [List.length_nil, Nat.zero_add]; exact le_trans (length_le_sz ks) (by omega))
    have hPt : Q * (3 * count (CT.node S y ks) - 1) ≤ P :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) hP
    have hwt := E3B.wtopPlans_runs (xB hΔ) B U Q hQ P v S y ks hU hM hv (by omega) hPt
    have hfil := filter_runs (y1 hΔ) B fSubN (toVal N)
      (fun p : CT.Plan × CT × Finset ℕ => decide (N ⊆ p.2.2))
      (fun p => 60 * (N.card + p.2.2.card) + 30) (wtopPlans v (CT.node S y ks))
      (fun p _ => by obtain ⟨pl, c, s⟩ := p; exact subN_runs hΔ B N pl c s (by omega))
    have hsum := sum_map_le (fun p : CT.Plan × CT × Finset ℕ => 60 * (N.card + p.2.2.card) + 30) (120 * U + 30)
      (wtopPlans v (CT.node S y ks))
      (fun p hp => by
        have h1 := Finset.card_le_card (wtopPlans_sub v S y ks p hp)
        have h2 := card_verts_le_sz (CT.node S y ks)
        show 60 * (N.card + p.2.2.card) + 30 ≤ 120 * U + 30
        omega)
    have hmap1 := map_runs (y1 hΔ) B fMk1 (Val.nat 0)
      (fun p : CT.Plan × CT × Finset ℕ => ((([] : List ℕ), p.1, p.2.1) : List ℕ × CT.Plan × CT)) (fun _ => 8)
      ((wtopPlans v (CT.node S y ks)).filter (fun p : CT.Plan × CT × Finset ℕ => decide (N ⊆ p.2.2)))
      (fun p _ => by obtain ⟨pl, c, s⟩ := p; exact mk1_runs hΔ B pl c s (by omega))
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hmap1
    have hlenF : ((wtopPlans v (CT.node S y ks)).filter (fun p : CT.Plan × CT × Finset ℕ => decide (N ⊆ p.2.2))).length ≤
        (wtopPlans v (CT.node S y ks)).length := List.length_filter_le _ _
    have hsubS := Lib3.subset_runs (y3 hΔ) B (by omega) N S (decide (N ⊆ S)) (by simp)
    have hshow : introPlans v N (CT.node S y ks) =
        ((wtopPlans v (CT.node S y ks)).filter (fun p : CT.Plan × CT × Finset ℕ => decide (N ⊆ p.2.2))).map
          (fun p : CT.Plan × CT × Finset ℕ => ((([] : List ℕ), p.1, p.2.1) : List ℕ × CT.Plan × CT)) ++
        (if N ⊆ S then (attachPlans v N (CT.node S y ks)).map
          (fun p : CT.Plan × CT => ((([] : List ℕ), p.1, p.2) : List ℕ × CT.Plan × CT)) else []) ++
        introKids v N S y [] ks := rfl
    by_cases hNS : N ⊆ S
    · have hQc' : 1000 * ((U + 1) * ((chainCands S N).length + 1)) ≤ Qc :=
        le_trans (Nat.mul_le_mul_left 1000 (Nat.mul_le_mul_left _ hΩ')) hQc
      have hatt := E3B.attachPlans_runs (xB hΔ) B U Qc v N S y ks hNS hU hM hv hQc' (by omega)
      have hmap2 := map_runs (y1 hΔ) B fMk2 (Val.nat 0)
        (fun p : CT.Plan × CT => ((([] : List ℕ), p.1, p.2) : List ℕ × CT.Plan × CT)) (fun _ => 7)
        (attachPlans v N (CT.node S y ks))
        (fun p _ => by obtain ⟨pl, c⟩ := p; exact mk2_runs hΔ B pl c (by omega))
      simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hmap2
      have ha1 := append_runs (y1 hΔ) B
        (((wtopPlans v (CT.node S y ks)).filter (fun p : CT.Plan × CT × Finset ℕ => decide (N ⊆ p.2.2))).map
          (fun p : CT.Plan × CT × Finset ℕ => ((([] : List ℕ), p.1, p.2.1) : List ℕ × CT.Plan × CT)))
        ((attachPlans v N (CT.node S y ks)).map
          (fun p : CT.Plan × CT => ((([] : List ℕ), p.1, p.2) : List ℕ × CT.Plan × CT)))
      have ha2 := append_runs (y1 hΔ) B
        (((wtopPlans v (CT.node S y ks)).filter (fun p : CT.Plan × CT × Finset ℕ => decide (N ⊆ p.2.2))).map
          (fun p : CT.Plan × CT × Finset ℕ => ((([] : List ℕ), p.1, p.2.1) : List ℕ × CT.Plan × CT)) ++
        (attachPlans v N (CT.node S y ks)).map
          (fun p : CT.Plan × CT => ((([] : List ℕ), p.1, p.2) : List ℕ × CT.Plan × CT)))
        (introKids v N S y [] ks)
      rw [hshow, if_pos hNS]
      refine Runs.mk (hΔ _ _ Δ_introPlans) ?_
      simp only [hNS, decide_true] at hsubS
      simp only [toVal_ct, toVal_nil] at hrec hwt hatt ⊢
      apply EvLe.mono
      · (apply Runs.evle ?hargs108873_0 ?hrun108873_0; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply Runs.evle ?hargs108873_2 ?hrun108873_2);
         (on_goal 6 => apply EvLL.cons);
         (on_goal 4 => apply Runs.evle ?hargs108873_4 ?hrun108873_4);
         (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
         (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
         (on_goal 10 => apply EvLL.cons);
         (on_goal 10 => apply Runs.evle ?hargs108873_10 ?hrun108873_10);
         (on_goal 14 => apply EvLL.cons); (on_goal 12 => apply EvLe.lit);
         (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
         (on_goal 15 => apply EvLL.cons);
         (on_goal 15 => apply Runs.evle ?hargs108873_16 ?hrun108873_16);
         (on_goal 19 => apply EvLL.cons); (on_goal 17 => apply EvLe.var);
         (on_goal 18 => apply EvLL.cons); (on_goal 18 => apply EvLe.var);
         (on_goal 19 => exact EvLL.nil); (on_goal 17 => rfl); (on_goal 17 => rfl);
         (on_goal 17 => assumption); (on_goal 15 => exact EvLL.nil); (on_goal 12 => omega);
         (on_goal 12 => rfl); (on_goal 12 => rfl); (on_goal 12 => assumption);
         (on_goal 10 => exact EvLL.nil); (on_goal 6 => omega); (on_goal 6 => rfl);
         (on_goal 6 => omega); (on_goal 6 => rfl); (on_goal 6 => assumption);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.iteT);
         (on_goal 4 => apply Runs.evle ?hargs108873_38 ?hrun108873_38);
         (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst);
         (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 6 => rfl);
         (on_goal 6 => rfl); (on_goal 6 => assumption); (on_goal 4 => simp);
         (on_goal 4 => apply Runs.evle ?hargs108873_49 ?hrun108873_49);
         (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
         (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
         (on_goal 10 => apply EvLL.cons);
         (on_goal 10 => apply Runs.evle ?hargs108873_55 ?hrun108873_55);
         (on_goal 14 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
         (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.var);
         (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
         (on_goal 15 => exact EvLL.nil); (on_goal 12 => rfl); (on_goal 12 => rfl);
         (on_goal 12 => rfl); (on_goal 12 => assumption); (on_goal 10 => exact EvLL.nil);
         (on_goal 6 => omega); (on_goal 6 => rfl); (on_goal 6 => omega); (on_goal 6 => rfl);
         (on_goal 6 => assumption); (on_goal 4 => exact EvLL.nil); (on_goal 4 => assumption);
         (on_goal 2 => apply EvLL.cons);
         (on_goal 2 => apply Runs.evle ?hargs108873_76 ?hrun108873_76);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst);
         (on_goal 6 => apply EvLe.var); (on_goal 8 => apply EvLL.cons);
         (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.snd);
         (on_goal 8 => apply EvLe.var); (on_goal 11 => apply EvLL.cons);
         (on_goal 11 => apply EvLe.lit); (on_goal 13 => apply EvLL.cons);
         (on_goal 13 => apply EvLe.snd); (on_goal 13 => apply EvLe.snd);
         (on_goal 13 => apply EvLe.var); (on_goal 16 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => omega);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
         (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
      · simp only [List.length_append, List.length_map]
        obtain ⟨hG1, hG2, hG3, hG4⟩ := hG'
        have hLw : (wtopPlans v (CT.node S y ks)).length ≤ G := by omega
        have e1 : P * ((wtopPlans v (CT.node S y ks)).length + 1) ≤ P * G := Nat.mul_le_mul_left _ hG1
        have e2 : (wtopPlans v (CT.node S y ks)).length * (120 * U + 30) ≤ G * (120 * U + 30) :=
          Nat.mul_le_mul_right _ hLw
        have e2' : G * (120 * U + 30) = 120 * (U * G) + 30 * G := by ring
        have e3 : Qc * (U + 1) * (2 * (allChains S N).length + 2) ≤ Qc * (U + 1) * (2 * G) :=
          Nat.mul_le_mul_left _ (by simp only [CT.S] at hG2; omega)
        have e3' : Qc * (U + 1) * (2 * G) = 2 * (Qc * (U + 1) * G) := by ring
        have e4 : (U + 1) * G = U * G + G := by ring
        have e5 : Q₀ * (3 * count (CT.node S y ks) - 1) = Q₀ * (3 * countL ks + 1) + Q₀ := by
          rw [hcnt]; have : 3 * (1 + countL ks) - 1 = (3 * countL ks + 1) + 1 := by omega
          rw [this]; ring
        have e6 := le_trans hlenF hLw
        rw [e5]
        clear hG hΩ hkids hgk hmk hwt hfil hmap1 hatt hmap2 ha1 ha2 hrec hsubS hshow hid hid' hid''
        omega
    · have ha1 := append_runs (y1 hΔ) B
        (((wtopPlans v (CT.node S y ks)).filter (fun p : CT.Plan × CT × Finset ℕ => decide (N ⊆ p.2.2))).map
          (fun p : CT.Plan × CT × Finset ℕ => ((([] : List ℕ), p.1, p.2.1) : List ℕ × CT.Plan × CT)))
        ([] : List (List ℕ × CT.Plan × CT))
      have ha2 := append_runs (y1 hΔ) B
        (((wtopPlans v (CT.node S y ks)).filter (fun p : CT.Plan × CT × Finset ℕ => decide (N ⊆ p.2.2))).map
          (fun p : CT.Plan × CT × Finset ℕ => ((([] : List ℕ), p.1, p.2.1) : List ℕ × CT.Plan × CT)) ++ [])
        (introKids v N S y [] ks)
      rw [hshow, if_neg hNS]
      refine Runs.mk (hΔ _ _ Δ_introPlans) ?_
      simp only [hNS, decide_false] at hsubS
      simp only [toVal_ct, toVal_nil] at hrec hwt ha1 ha2 ⊢
      apply EvLe.mono
      · (apply Runs.evle ?hargs110887_0 ?hrun110887_0; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply Runs.evle ?hargs110887_2 ?hrun110887_2);
         (on_goal 6 => apply EvLL.cons);
         (on_goal 4 => apply Runs.evle ?hargs110887_4 ?hrun110887_4);
         (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.lit);
         (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
         (on_goal 10 => apply EvLL.cons);
         (on_goal 10 => apply Runs.evle ?hargs110887_10 ?hrun110887_10);
         (on_goal 14 => apply EvLL.cons); (on_goal 12 => apply EvLe.lit);
         (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
         (on_goal 15 => apply EvLL.cons);
         (on_goal 15 => apply Runs.evle ?hargs110887_16 ?hrun110887_16);
         (on_goal 19 => apply EvLL.cons); (on_goal 17 => apply EvLe.var);
         (on_goal 18 => apply EvLL.cons); (on_goal 18 => apply EvLe.var);
         (on_goal 19 => exact EvLL.nil); (on_goal 17 => rfl); (on_goal 17 => rfl);
         (on_goal 17 => assumption); (on_goal 15 => exact EvLL.nil); (on_goal 12 => omega);
         (on_goal 12 => rfl); (on_goal 12 => rfl); (on_goal 12 => assumption);
         (on_goal 10 => exact EvLL.nil); (on_goal 6 => omega); (on_goal 6 => rfl);
         (on_goal 6 => omega); (on_goal 6 => rfl); (on_goal 6 => assumption);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.iteF);
         (on_goal 4 => apply Runs.evle ?hargs110887_38 ?hrun110887_38);
         (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst);
         (on_goal 7 => apply EvLe.var); (on_goal 9 => exact EvLL.nil); (on_goal 6 => rfl);
         (on_goal 6 => rfl); (on_goal 6 => assumption); (on_goal 4 => rfl);
         (on_goal 4 => apply EvLe.lit); (on_goal 6 => exact EvLL.nil); (on_goal 4 => omega);
         (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
         (on_goal 2 => apply Runs.evle ?hargs110887_55 ?hrun110887_55);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst);
         (on_goal 6 => apply EvLe.var); (on_goal 8 => apply EvLL.cons);
         (on_goal 8 => apply EvLe.fst); (on_goal 8 => apply EvLe.snd);
         (on_goal 8 => apply EvLe.var); (on_goal 11 => apply EvLL.cons);
         (on_goal 11 => apply EvLe.lit); (on_goal 13 => apply EvLL.cons);
         (on_goal 13 => apply EvLe.snd); (on_goal 13 => apply EvLe.snd);
         (on_goal 13 => apply EvLe.var); (on_goal 16 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => omega);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
         (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
      · simp only [List.length_append, List.length_map, List.length_nil]
        obtain ⟨hG1, hG2, hG3, hG4⟩ := hG'
        have hLw : (wtopPlans v (CT.node S y ks)).length ≤ G := by omega
        have e1 : P * ((wtopPlans v (CT.node S y ks)).length + 1) ≤ P * G := Nat.mul_le_mul_left _ hG1
        have e2 : (wtopPlans v (CT.node S y ks)).length * (120 * U + 30) ≤ G * (120 * U + 30) :=
          Nat.mul_le_mul_right _ hLw
        have e2' : G * (120 * U + 30) = 120 * (U * G) + 30 * G := by ring
        have e4 : (U + 1) * G = U * G + G := by ring
        have e5 : Q₀ * (3 * count (CT.node S y ks) - 1) = Q₀ * (3 * countL ks + 1) + Q₀ := by
          rw [hcnt]; have : 3 * (1 + countL ks) - 1 = (3 * countL ks + 1) + 1 := by omega
          rw [this]; ring
        have e6 := le_trans hlenF hLw
        rw [e5]
        clear hG hΩ hkids hgk hmk hwt hfil hmap1 ha1 ha2 hrec hsubS hshow hid hid' hid''
        omega
theorem introKids_runs_rec (U Q P G Ω Qc Q₀ : ℕ) (Bs : Finset ℕ) (kmax M v : ℕ) (N : Finset ℕ)
    (hQ : 1000 * (U + 1) * (U + 1) ≤ Q) (hP : Q * (3 * M) ≤ P)
    (hQc : 1000 * ((U + 1) * Ω) ≤ Qc)
    (hQ₀ : 100 * (P * G) + 4 * (Qc * (U + 1) * G) + 500 * ((U + 1) * G) + 1000 * (U + 1) ≤ Q₀)
    (hv : v ≤ U) (hN : N.card ≤ U)
    (hG : ∀ ν : CT, Good Bs ν → maxEntry ν ≤ kmax → count ν ≤ M →
      (wtopPlans v ν).length + 1 ≤ G ∧ (allChains ν.S N).length + 1 ≤ G ∧
      (attachPlans v N ν).length ≤ G ∧ (introPlans v N ν).length ≤ G)
    (hΩ : ∀ ν : CT, Good Bs ν → (chainCands ν.S N).length + 1 ≤ Ω) (hB : 10 * U + 600 < B) :
    ∀ (ks pre : List CT) (S : Finset ℕ) (y : List ℕ),
      (∀ k ∈ ks, sz k ≤ U ∧ mx k ≤ U ∧ Good Bs k ∧ maxEntry k ≤ kmax ∧ count k ≤ M) → pre.length + ks.length ≤ U →
      Runs Δ' B fIntroKids [toVal v, toVal N, toVal S, toVal y, toVal pre, toVal ks]
        (toVal (introKids v N S y pre ks)) (Q₀ * (3 * countL ks + 1))
  | [], pre, S, y, hks, hpre => by
    have hu1 : 1000 ≤ 1000 * (U + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos U)
    have hQ₀1 : 1000 ≤ Q₀ := le_trans hu1 (le_trans (Nat.le_add_left _ _) hQ₀)
    have hid := ids_lt (B := B) (by omega)
    refine Runs.mk (hΔ _ _ Δ_introKids) ?_
    simp only [introKids]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp [countL]; omega
  | k :: post, pre, S, y, hks, hpre => by
    have hu1 : 1000 ≤ 1000 * (U + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos U)
    have hQ₀1 : 1000 ≤ Q₀ := le_trans hu1 (le_trans (Nat.le_add_left _ _) hQ₀)
    have hid := ids_lt (B := B) (by omega)
    obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := hks k (List.mem_cons_self ..)
    have hks' : ∀ k' ∈ post, sz k' ≤ U ∧ mx k' ≤ U ∧ Good Bs k' ∧ maxEntry k' ≤ kmax ∧ count k' ≤ M :=
      fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')
    have hip := introPlans_runs_rec U Q P G Ω Qc Q₀ Bs kmax M v N hQ hP hQc hQ₀ hv hN hG hΩ hB k hk1 hk2 hk3 hk4 hk5
    have hrec := introKids_runs_rec U Q P G Ω Qc Q₀ Bs kmax M v N hQ hP hQc hQ₀ hv hN hG hΩ hB post (pre ++ [k]) S y hks'
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hpre ⊢; omega)
    have hlen := length_runs (y1 hΔ) B pre (by simp only [List.length_cons, List.length_nil] at hpre; omega)
    have hOG := (hG k hk3 hk4 hk5).2.2.2
    have hmap := map_runs (y1 hΔ) B fKid (toVal (pre.length, S, y, pre, post))
      (fun r : List ℕ × CT.Plan × CT => ((pre.length :: r.1, r.2.1, CT.node S y (pre ++ r.2.2 :: post)) : List ℕ × CT.Plan × CT))
      (fun _ => 10 * pre.length + 40) (introPlans v N k)
      (fun r _ => by obtain ⟨path, pl, c⟩ := r; exact kid_runs hΔ B S y pre post path pl c)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hmap
    have hap1 := append_runs (y1 hΔ) B pre [k]
    simp only [toVal_cons, toVal_nil] at hap1
    have hap2 := append_runs (y1 hΔ) B
      ((introPlans v N k).map (fun r : List ℕ × CT.Plan × CT => ((pre.length :: r.1, r.2.1, CT.node S y (pre ++ r.2.2 :: post)) : List ℕ × CT.Plan × CT)))
      (introKids v N S y (pre ++ [k]) post)
    have hshow : introKids v N S y pre (k :: post) =
        (introPlans v N k).map (fun r : List ℕ × CT.Plan × CT => ((pre.length :: r.1, r.2.1, CT.node S y (pre ++ r.2.2 :: post)) : List ℕ × CT.Plan × CT)) ++
        introKids v N S y (pre ++ [k]) post := rfl
    rw [hshow]
    refine Runs.mk (hΔ _ _ Δ_introKids) ?_
    simp only [toVal_cons, toVal_pair] at hmap ⊢
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
       apply Runs.evle ?hargs115464_7 ?hrun115464_7; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply Runs.evle ?hargs115464_20 ?hrun115464_20; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs115464_22 ?hrun115464_22);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.cons);
       (on_goal 6 => apply Runs.evle ?hargs115464_27 ?hrun115464_27);
       (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => assumption);
       (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => apply EvLe.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLe.cons); (on_goal 8 => apply EvLe.var);
       (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
       (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.var);
       (on_goal 16 => exact EvLL.nil); (on_goal 4 => omega); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs115464_53 ?hrun115464_53);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons);
       (on_goal 8 => apply Runs.evle ?hargs115464_63 ?hrun115464_63);
       (on_goal 12 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
       (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.cons);
       (on_goal 11 => apply EvLe.fst); (on_goal 11 => apply EvLe.var);
       (on_goal 13 => apply EvLe.lit); (on_goal 17 => exact EvLL.nil); (on_goal 10 => rfl);
       (on_goal 10 => rfl); (on_goal 10 => omega); (on_goal 10 => rfl);
       (on_goal 10 => assumption); (on_goal 8 => apply EvLL.cons);
       (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · simp only [List.length_map]
      have hcnt := count_pos k
      have hpl : pre.length ≤ U := by simp only [List.length_cons] at hpre; omega
      have e1 : (introPlans v N k).length * (10 * pre.length + 40) ≤ G * (10 * U + 40) :=
        Nat.mul_le_mul hOG (by omega)
      have e2 : G * (10 * U + 40) = 10 * (U * G) + 40 * G := by ring
      have e3 : (U + 1) * G = U * G + G := by ring
      have e4 : Q₀ * (3 * countL (k :: post) + 1) =
          Q₀ * (3 * count k - 1) + Q₀ * (3 * countL post + 1) + Q₀ := by
        have : 3 * countL (k :: post) + 1 = (3 * count k - 1) + (3 * countL post + 1) + 1 := by
          simp only [countL]; omega
        rw [this]; ring
      have e5 : 100 * (P * G) + 4 * (Qc * (U + 1) * G) ≥ 0 := Nat.zero_le _
      rw [e4]
      clear hG hΩ hks hks'
      omega
end

end proofs

theorem introPlans_runs_pair : (type_of% @introPlans_runs_rec) ∧ (type_of% @introKids_runs_rec) :=
  ⟨@introPlans_runs_rec, @introKids_runs_rec⟩

theorem introPlans_runs : type_of% @introPlans_runs_rec := introPlans_runs_pair.1

end E3C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3C3` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E3C

open ToVal Lib1 Lax689794Proofs.Chars CT

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem leKC_runs (kmax : ℕ) (c : CT) (hB : 1 < B) (s : ℕ) (hs : sz c ≤ s) :
    Runs Δ' B fLeKC [toVal kmax, toVal c] (toVal (decide (c.maxEntry ≤ kmax))) (40 * s + 10) := by
  have h1 := maxEntry_runs hΔ B (by omega) c
  refine Runs.mk (hΔ _ _ Δ_leKC) ?_
  by_cases hk : c.maxEntry ≤ kmax
  · have : ¬ kmax < c.maxEntry := by omega
    simp only [hk, decide_true, toVal_true]
    apply EvLe.mono
    · (apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply Runs.evle ?hargs117344_4 ?hrun117344_4);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => assumption); omega; rfl;
       rfl; rfl; simp [ * ])
    · omega
  · have : kmax < c.maxEntry := by omega
    simp only [hk, decide_false, toVal_false]
    apply EvLe.mono
    · (apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply Runs.evle ?hargs117472_4 ?hrun117472_4);
       (on_goal 8 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 6 => rfl); (on_goal 6 => assumption); omega; rfl;
       rfl; rfl; simp [ * ])
    · omega

theorem normOf_runs (path : List ℕ) (pl : CT.Plan) (c : CT) (Cn : ℕ)
    (hnorm : Runs Δ' B fNormId [toVal c] (toVal (norm c)) Cn) :
    Runs Δ' B fNormOf [Val.nat 0, toVal (path, pl, c)] (toVal (norm c)) (Cn + 6) := by
  refine Runs.mk (hΔ _ _ Δ_normOf) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply Runs.evle ?hargs117800_0 ?hrun117800_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
     (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

theorem introC_runs (U Q P G Ω Qc Q₀ Cn Sn : ℕ) (Bs : Finset ℕ) (kmax M v : ℕ) (N : Finset ℕ)
    (hQ : 1000 * (U + 1) * (U + 1) ≤ Q) (hP : Q * (3 * M) ≤ P)
    (hQc : 1000 * ((U + 1) * Ω) ≤ Qc)
    (hQ₀ : 100 * (P * G) + 4 * (Qc * (U + 1) * G) + 500 * ((U + 1) * G) + 1000 * (U + 1) ≤ Q₀)
    (hv : v ≤ U) (hN : N.card ≤ U)
    (hG : ∀ ν : CT, Good Bs ν → maxEntry ν ≤ kmax → count ν ≤ M →
      (wtopPlans v ν).length + 1 ≤ G ∧ (allChains ν.S N).length + 1 ≤ G ∧
      (attachPlans v N ν).length ≤ G ∧ (introPlans v N ν).length ≤ G)
    (hΩ : ∀ ν : CT, Good Bs ν → (chainCands ν.S N).length + 1 ≤ Ω) (hB : 10 * U + 600 < B)
    (t : CT) (hU : sz t ≤ U) (hM : mx t ≤ U) (hg : Good Bs t) (hm : maxEntry t ≤ kmax) (hc : count t ≤ M)
    (hnorm : ∀ x ∈ introPlans v N t, Runs Δ' B fNormId [toVal x.2.2] (toVal (norm x.2.2)) Cn)
    (hsz : ∀ x ∈ introPlans v N t, sz (norm x.2.2) ≤ Sn) :
    Runs Δ' B fIntroC [toVal kmax, toVal v, toVal N, toVal t] (toVal (introC kmax v N t))
      (Q₀ * (3 * count t - 1) + (G * (Cn + 40 * Sn + 80) + 100)) := by
  have hid := ids_lt (B := B) (by omega)
  have hip := introPlans_runs hΔ B U Q P G Ω Qc Q₀ Bs kmax M v N hQ hP hQc hQ₀ hv hN hG hΩ hB t hU hM hg hm hc
  have hOG := (hG t hg hm hc).2.2.2
  have hmap := map_runs (y1 hΔ) B fNormOf (Val.nat 0) (fun r : List ℕ × CT.Plan × CT => norm r.2.2)
    (fun _ => Cn + 6) (introPlans v N t)
    (fun r hr => by obtain ⟨path, pl, c⟩ := r; exact normOf_runs hΔ B path pl c Cn (hnorm _ hr))
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hmap
  have hfil := filter_runs (y1 hΔ) B fLeKC (toVal kmax) (fun c : CT => decide (c.maxEntry ≤ kmax))
    (fun _ => 40 * Sn + 10) ((introPlans v N t).map (fun r : List ℕ × CT.Plan × CT => norm r.2.2))
    (fun c hc' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc'
      exact leKC_runs hΔ B kmax _ (by omega) Sn (hsz r hr))
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_map] at hfil
  have hshow : introC kmax v N t =
      ((introPlans v N t).map (fun r : List ℕ × CT.Plan × CT => norm r.2.2)).filter
        (fun c : CT => decide (c.maxEntry ≤ kmax)) := rfl
  rw [hshow]
  refine Runs.mk (hΔ _ _ Δ_introC) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs120153_0 ?hrun120153_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply Runs.evle ?hargs120153_6 ?hrun120153_6);
     (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.lit);
     (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
     (on_goal 11 => apply EvLL.cons);
     (on_goal 11 => apply Runs.evle ?hargs120153_12 ?hrun120153_12);
     (on_goal 15 => apply EvLL.cons); (on_goal 13 => apply EvLe.var);
     (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
     (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.var);
     (on_goal 16 => exact EvLL.nil); (on_goal 13 => rfl); (on_goal 13 => rfl);
     (on_goal 13 => rfl); (on_goal 13 => assumption); (on_goal 11 => exact EvLL.nil);
     (on_goal 7 => omega); (on_goal 7 => rfl); (on_goal 7 => omega); (on_goal 7 => rfl);
     (on_goal 7 => assumption); (on_goal 5 => exact EvLL.nil); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · have e1 : (introPlans v N t).length * (Cn + 6) ≤ G * (Cn + 6) := Nat.mul_le_mul_right _ hOG
    have e2 : (introPlans v N t).length * (40 * Sn + 10) ≤ G * (40 * Sn + 10) := Nat.mul_le_mul_right _ hOG
    have e3 : G * (Cn + 40 * Sn + 80) = G * (Cn + 6) + G * (40 * Sn + 10) + 64 * G := by ring
    clear hG hΩ hnorm hsz hmap hfil hip hshow
    omega

end proofs

end E3C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3D` -/

section

/-!
# E3 (assembly, part 1): discharging the length hypotheses of `introPlans_runs` with the bounds of P1

For a well-formed characteristic `t` (`Wf Bs kmax t`), with `b = |Bs|` and `M = runBound b`:

* `AM = (4·kmax+3)·(4·kmax+4)^(2M) + (2^b+1)^(b+2)·(4·kmax+3)`,
* `G = M·AM + 1`, `Ω = 2^b + 1`,

and every sub-run-tree `ν` (`Good Bs ν`, `maxEntry ν ≤ kmax`, `count ν ≤ M`) satisfies the hypotheses `hG`, `hΩ` of
`introPlans_runs` (`wtopPlans`, `allChains`, `attachPlans`, `introPlans` have fewer than `G` elements,
`chainCands` fewer than `Ω`).
-/

namespace Lax689794Proofs.Fun

namespace E3C

open ToVal Lax689794Proofs.Chars CT

/-- `A_M` of `introPlans_length_le_aux` -/
def AM (b kmax : ℕ) : ℕ :=
  (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * runBound b) + (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3)

/-- the uniform length bound -/
def Gp (b kmax : ℕ) : ℕ := runBound b * AM b kmax + 1

theorem runBound_pos (b : ℕ) : 1 ≤ runBound b := by unfold runBound; nlinarith

theorem hG_of_good (Bs : Finset ℕ) (kmax v : ℕ) (N : Finset ℕ) (ν : CT) (M : ℕ) (hM : M = runBound Bs.card)
    (hg : Good Bs ν) (hm : maxEntry ν ≤ kmax) (hc : count ν ≤ M) :
    (wtopPlans v ν).length + 1 ≤ Gp Bs.card kmax ∧ (allChains ν.S N).length + 1 ≤ Gp Bs.card kmax ∧
      (attachPlans v N ν).length ≤ Gp Bs.card kmax ∧ (introPlans v N ν).length ≤ Gp Bs.card kmax := by
  subst hM
  set b := Bs.card with hb
  have hM1 := runBound_pos b
  have hAM : (2 ^ b + 1) ^ (b + 2) ≤ AM b kmax := by
    unfold AM
    have : (2 ^ b + 1) ^ (b + 2) ≤ (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hAM2 : (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3) ≤ AM b kmax := by unfold AM; omega
  have hMA : AM b kmax ≤ runBound b * AM b kmax := Nat.le_mul_of_pos_left _ hM1
  have hbS : ∀ S : Finset ℕ, S ⊆ Bs → S.card ≤ b := fun S h => Finset.card_le_card h
  cases ν with
  | node S y ks =>
    have hS : S.card ≤ b := hbS S hg.label_sub
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := wtopPlans_length_le v kmax Bs hg hm
      have h2 : (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * count (node S y ks) - 1) ≤
          (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * runBound b) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      have h3 : (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * runBound b) ≤ AM b kmax := by unfold AM; omega
      unfold Gp; omega
    · have h1 := allChains_length_le (S := S) N hS
      show (allChains S N).length + 1 ≤ Gp b kmax
      unfold Gp; omega
    · have h1 := attachPlans_length_le v kmax Bs N hg hm (b := b) (t := node S y ks) hS
      unfold Gp; omega
    · have h1 := introPlans_length_le_aux v kmax Bs N (runBound b) b hbS (node S y ks) hg hm hc
      have h2 : count (node S y ks) * ((4 * kmax + 3) * (4 * kmax + 4) ^ (2 * runBound b) +
          (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3)) ≤ runBound b * AM b kmax :=
        Nat.mul_le_mul_right _ hc
      unfold Gp; unfold AM at h2 ⊢; omega

/-- `M · A_M ≤ 2^(64 (b+kmax+2)^3)` (the computation inside `introPlans_length_le`) -/
theorem M_AM_le (b kmax : ℕ) : runBound b * AM b kmax ≤ 2 ^ (64 * (b + kmax + 2) ^ 3) := by
  unfold AM
  set M := runBound b with hM
  have hM1 : M ≤ 2 ^ (2 * b + 2) := by
    rw [hM]; unfold runBound
    have h1 : (b + 1) ≤ 2 ^ b := succ_le_two_pow b
    have h2 : (2 * b + 2) * (2 * b + 2) = 4 * ((b + 1) * (b + 1)) := by ring
    have h3 : (b + 1) * (b + 1) ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul h1 h1
    have h4 : 2 ^ (2 * b + 2) = 4 * (2 ^ b * 2 ^ b) := by
      rw [show 2 * b + 2 = b + b + 2 by ring, pow_add, pow_add]; ring
    rw [h2, h4]
    omega
  have hK : (4 * kmax + 4) ^ (2 * M) ≤ 2 ^ ((kmax + 2) * (2 * M)) := by
    rw [pow_mul 2 (kmax + 2) (2 * M)]
    exact Nat.pow_le_pow_left (four_mul_le kmax) _
  have hC : (2 ^ b + 1) ^ (b + 2) ≤ 2 ^ ((b + 1) * (b + 2)) := by
    have : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := b); omega
    calc (2 ^ b + 1) ^ (b + 2) ≤ (2 ^ (b + 1)) ^ (b + 2) := Nat.pow_le_pow_left this _
      _ = _ := by rw [← pow_mul]
  have h34 : 4 * kmax + 3 ≤ 2 ^ (kmax + 2) := le_trans (by omega) (four_mul_le kmax)
  set E1 := (kmax + 2) * (2 * M)
  set E2 := (b + 1) * (b + 2)
  have hA : (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) + (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3) ≤
      2 ^ (kmax + 2) * 2 ^ (E1 + E2 + 1) := by
    have a1 : (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) ≤ 2 ^ (kmax + 2) * 2 ^ E1 := Nat.mul_le_mul h34 hK
    have a2 : (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3) ≤ 2 ^ E2 * 2 ^ (kmax + 2) := Nat.mul_le_mul hC h34
    have b1 : 2 ^ E1 ≤ 2 ^ (E1 + E2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have b2 : 2 ^ E2 ≤ 2 ^ (E1 + E2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (E1 + E2 + 1) = 2 * 2 ^ (E1 + E2) := by rw [pow_succ]; ring
    rw [this]
    nlinarith [Nat.mul_le_mul_left (2 ^ (kmax + 2)) b1, Nat.mul_le_mul_left (2 ^ (kmax + 2)) b2]
  calc M * ((4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) + (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3))
      ≤ 2 ^ (2 * b + 2) * (2 ^ (kmax + 2) * 2 ^ (E1 + E2 + 1)) := Nat.mul_le_mul hM1 hA
    _ = 2 ^ ((2 * b + 2) + (kmax + 2) + (E1 + E2 + 1)) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (64 * (b + kmax + 2) ^ 3) := by
      apply Nat.pow_le_pow_right (by norm_num)
      have := intro_exponent_le b kmax
      omega

theorem Gp_le (b kmax : ℕ) : Gp b kmax ≤ 2 * 2 ^ (64 * (b + kmax + 2) ^ 3) := by
  have h1 := M_AM_le b kmax
  have h2 : 1 ≤ 2 ^ (64 * (b + kmax + 2) ^ 3) := Nat.one_le_two_pow
  unfold Gp; omega

theorem Sn_le (b kmax W : ℕ) (hb : b + 1 ≤ W) (hk : kmax + 1 ≤ W) :
    runBound b ≤ 4 * W ^ 2 ∧
      (2 * runBound b + b + 4) * (2 * b + 4 * kmax + 10) ≤ 208 * W ^ 3 := by
  have hW1 : 1 ≤ W := by omega
  have hM : runBound b ≤ 4 * W ^ 2 := by
    unfold runBound
    have : 2 * b + 2 ≤ 2 * W := by omega
    have h2 := Nat.mul_le_mul this this
    nlinarith
  refine ⟨hM, ?_⟩
  have h1 : 2 * runBound b + b + 4 ≤ 13 * W ^ 2 := by
    have : W ≤ W ^ 2 := by nlinarith
    have : 1 ≤ W ^ 2 := Nat.one_le_pow _ _ hW1
    omega
  have h2 : 2 * b + 4 * kmax + 10 ≤ 16 * W := by omega
  calc (2 * runBound b + b + 4) * (2 * b + 4 * kmax + 10) ≤ (13 * W ^ 2) * (16 * W) := Nat.mul_le_mul h1 h2
    _ = 208 * W ^ 3 := by ring

theorem hΩ_of_good (Bs : Finset ℕ) (N : Finset ℕ) (ν : CT) (hg : Good Bs ν) :
    (chainCands ν.S N).length + 1 ≤ 2 ^ Bs.card + 1 := by
  cases ν with
  | node S y ks =>
    have hS : S.card ≤ Bs.card := Finset.card_le_card hg.label_sub
    show (chainCands S N).length + 1 ≤ 2 ^ Bs.card + 1
    have : (chainCands S N).length = 2 ^ (S \ N).card := by simp [chainCands, List.length_sublists]
    rw [this]
    have h2 : (S \ N).card ≤ Bs.card := le_trans (Finset.card_le_card Finset.sdiff_subset) hS
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h2
    omega

end E3C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3Arith` -/

section

/-!
# E3 (assembly, part 2): the pure arithmetic of the final cost bound
-/

namespace Lax689794Proofs.Fun

namespace E3C

theorem final_arith (W X M G Ω Sn c : ℕ) (hW : 1 ≤ W) (hX : 1 ≤ X)
    (hG : G ≤ 2 * X) (hΩ : Ω ≤ 2 * X) (hM : M ≤ 4 * W ^ 2) (hSn : Sn ≤ 208 * W ^ 3) (hc : 3 * c - 1 ≤ 3 * W) :
    (100 * (1000 * W * W * (3 * M) * G) + 4 * (1000 * (W * Ω) * W * G) + 500 * (W * G) + 1000 * W) * (3 * c - 1) +
      (G * (6200 * (Sn + 1) ^ 5 + 40 * Sn + 80) + 100) ≤ 10 ^ 16 * W ^ 15 * X ^ 2 := by
  have hW2 : W ≤ W ^ 4 := by
    calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ 4 := Nat.pow_le_pow_right hW (by norm_num)
  have hW4 : W * W = W ^ 2 := by ring
  have hW2' : W ^ 2 ≤ W ^ 4 := Nat.pow_le_pow_right hW (by norm_num)
  have hX2 : X ≤ X ^ 2 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 2 := Nat.pow_le_pow_right hX (by norm_num)
  -- the pieces of Q₀
  have a1 : 100 * (1000 * W * W * (3 * M) * G) ≤ 2400000 * (W ^ 4 * X) := by
    have : W * W * M * G ≤ W * W * (4 * W ^ 2) * (2 * X) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) hG
    nlinarith
  have a2 : 4 * (1000 * (W * Ω) * W * G) ≤ 16000 * (W ^ 2 * X ^ 2) := by
    have : W * Ω * W * G ≤ W * (2 * X) * W * (2 * X) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hΩ) le_rfl) hG
    nlinarith
  have a3 : 500 * (W * G) ≤ 1000 * (W * X) := by nlinarith
  have hWX : W * X ≤ W ^ 4 * X ^ 2 := Nat.mul_le_mul hW2 hX2
  have hW4X : W ^ 4 * X ≤ W ^ 4 * X ^ 2 := Nat.mul_le_mul_left _ hX2
  have hW2X : W ^ 2 * X ^ 2 ≤ W ^ 4 * X ^ 2 := Nat.mul_le_mul_right _ hW2'
  have hQ₀ : 100 * (1000 * W * W * (3 * M) * G) + 4 * (1000 * (W * Ω) * W * G) + 500 * (W * G) + 1000 * W ≤
      3000000 * (W ^ 4 * X ^ 2) := by
    have : W ≤ W ^ 4 * X ^ 2 := le_trans hW2 (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  have hQc3 : (100 * (1000 * W * W * (3 * M) * G) + 4 * (1000 * (W * Ω) * W * G) + 500 * (W * G) + 1000 * W) * (3 * c - 1) ≤
      3000000 * (W ^ 4 * X ^ 2) * (3 * W) := Nat.mul_le_mul hQ₀ hc
  have hW5 : W ^ 4 * W = W ^ 5 := by ring
  have hW5' : W ^ 5 ≤ W ^ 15 := Nat.pow_le_pow_right hW (by norm_num)
  have b1 : (Sn + 1) ^ 5 ≤ (209 * W ^ 3) ^ 5 := Nat.pow_le_pow_left (by nlinarith [Nat.one_le_pow 3 W hW]) 5
  have b2 : (209 * W ^ 3) ^ 5 = 209 ^ 5 * W ^ 15 := by ring
  have hW3 : W ^ 3 ≤ W ^ 15 := Nat.pow_le_pow_right hW (by norm_num)
  have hW0 : 1 ≤ W ^ 15 := Nat.one_le_pow _ _ hW
  have c1 : 6200 * (Sn + 1) ^ 5 + 40 * Sn + 80 ≤ 3000000000000000 * W ^ 15 := by
    have : 6200 * (Sn + 1) ^ 5 ≤ 6200 * (209 ^ 5 * W ^ 15) := by rw [← b2]; exact Nat.mul_le_mul_left _ b1
    nlinarith
  have c2 : G * (6200 * (Sn + 1) ^ 5 + 40 * Sn + 80) ≤ 2 * X * (3000000000000000 * W ^ 15) := Nat.mul_le_mul hG c1
  have hXX : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have e1 : 3000000 * (W ^ 4 * X ^ 2) * (3 * W) = 9000000 * (W ^ 5 * X ^ 2) := by ring
  have e2 : 2 * X * (3000000000000000 * W ^ 15) = 6000000000000000 * (W ^ 15 * X) := by ring
  have f1 : W ^ 5 * X ^ 2 ≤ W ^ 15 * X ^ 2 := Nat.mul_le_mul_right _ hW5'
  have f2 : W ^ 15 * X ≤ W ^ 15 * X ^ 2 := Nat.mul_le_mul_left _ hX2
  have f3 : 1 ≤ W ^ 15 * X ^ 2 := le_trans hW0 (Nat.le_mul_of_pos_right _ (by positivity))
  have e3 : 10 ^ 16 * W ^ 15 * X ^ 2 = 10 ^ 16 * (W ^ 15 * X ^ 2) := by ring
  rw [e3]
  omega

end E3C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3Final` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

/-!
# E3 (assembly, part 3): the `Runs` theorem for `CT.introC` with the closed-form cost

`introCCost W s = 10^16 · W^15 · 2^(128 s³)` with `W = U + 1` (`U ≥` all sizes and naturals of the input) and
`s = |B| + kmax + 2`: polynomial in the size times `2^{O((|B|+kmax+2)^3)}`.
-/

namespace Lax689794Proofs.Fun

namespace E3C

open ToVal Lax689794Proofs.Chars CT

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem introC_runs_wf (kmax v : ℕ) (N : Finset ℕ) (t : CT) (Bs : Finset ℕ) (hw : t.Wf Bs kmax)
    (U : ℕ) (hU : sz t ≤ U) (hM : mx t ≤ U) (hv : v ≤ U) (hN : N.card ≤ U) (hk : kmax ≤ U)
    (hnorm : ∀ (c : CT) (s : ℕ), sz c ≤ s → 14000 * (s + 1) ^ 5 < B →
      Runs Δ' B fNormId [toVal c] (toVal (norm c)) (6200 * (s + 1) ^ 5))
    (hnsz : ∀ c : CT, sz (norm c) ≤ sz c)
    (hB : introCCost (U + 1) (Bs.card + kmax + 2) < B) :
    Runs Δ' B fIntroC [toVal kmax, toVal v, toVal N, toVal t] (toVal (introC kmax v N t))
      (introCCost (U + 1) (Bs.card + kmax + 2)) := by
  have hbU : Bs.card ≤ U := by
    have h1 := card_verts_le_sz t
    rw [hw.verts_eq] at h1
    omega
  have hX1 : 1 ≤ 2 ^ (64 * (Bs.card + kmax + 2) ^ 3) := Nat.one_le_two_pow
  have hW1 : 1 ≤ U + 1 := by omega
  have hcount : count t ≤ runBound Bs.card := hw.count_le
  have hcU : count t ≤ U := le_trans (count_le_sz t) hU
  obtain ⟨hMW, hSnW⟩ := Sn_le Bs.card kmax (U + 1) (by omega) (by omega)
  have hGX := Gp_le Bs.card kmax
  have hΩX : 2 ^ Bs.card + 1 ≤ 2 * 2 ^ (64 * (Bs.card + kmax + 2) ^ 3) := by
    have h1 : 2 ^ Bs.card ≤ 2 ^ (64 * (Bs.card + kmax + 2) ^ 3) := Nat.pow_le_pow_right (by norm_num) (by
      have : Bs.card ≤ (Bs.card + kmax + 2) ^ 3 := by
        have : Bs.card ≤ Bs.card + kmax + 2 := by omega
        calc Bs.card ≤ Bs.card + kmax + 2 := this
          _ = (Bs.card + kmax + 2) ^ 1 := (pow_one _).symm
          _ ≤ (Bs.card + kmax + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega)
    omega
  have hcost := final_arith (U + 1) (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) (runBound Bs.card) (Gp Bs.card kmax)
    (2 ^ Bs.card + 1) ((2 * runBound Bs.card + Bs.card + 4) * (2 * Bs.card + 4 * kmax + 10)) (count t)
    hW1 hX1 hGX hΩX hMW hSnW (by omega)
  have e : introCCost (U + 1) (Bs.card + kmax + 2) = 10 ^ 16 * (U + 1) ^ 15 * (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) ^ 2 := by
    unfold introCCost
    rw [← pow_mul, show 64 * (Bs.card + kmax + 2) ^ 3 * 2 = 128 * (Bs.card + kmax + 2) ^ 3 by ring]
  rw [e] at hB ⊢
  have hBfit : 10 * U + 600 < B := by
    have : 10 * U + 600 ≤ 10 ^ 16 * (U + 1) ^ 15 * (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) ^ 2 := by
      have h1 : 1 ≤ (U + 1) ^ 15 := Nat.one_le_pow _ _ hW1
      have h2 : U + 1 ≤ (U + 1) ^ 15 := by
        calc U + 1 = (U + 1) ^ 1 := (pow_one _).symm
          _ ≤ (U + 1) ^ 15 := Nat.pow_le_pow_right hW1 (by norm_num)
      have h3 : 1 ≤ (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) ^ 2 := Nat.one_le_pow _ _ hX1
      have h4 : (U + 1) ^ 15 ≤ (U + 1) ^ 15 * (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) ^ 2 :=
        Nat.le_mul_of_pos_right _ (by omega)
      have h5 : 10 ^ 16 * (U + 1) ^ 15 * (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) ^ 2 =
          10 ^ 16 * ((U + 1) ^ 15 * (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) ^ 2) := by rw [mul_assoc]
      rw [h5]; omega
    omega
  have hBn : 14000 * (((2 * runBound Bs.card + Bs.card + 4) * (2 * Bs.card + 4 * kmax + 10)) + 1) ^ 5 < B := by
    have h1 : (((2 * runBound Bs.card + Bs.card + 4) * (2 * Bs.card + 4 * kmax + 10)) + 1) ^ 5 ≤ (209 * (U + 1) ^ 3) ^ 5 := by
      apply Nat.pow_le_pow_left
      generalize (2 * runBound Bs.card + Bs.card + 4) * (2 * Bs.card + 4 * kmax + 10) = Sn at hSnW ⊢
      have := Nat.one_le_pow 3 (U + 1) hW1
      omega
    have h2 : (209 * (U + 1) ^ 3) ^ 5 = 209 ^ 5 * (U + 1) ^ 15 := by
      rw [mul_pow, ← pow_mul]
    have h3 : 14000 * (209 ^ 5 * (U + 1) ^ 15) ≤ 10 ^ 16 * (U + 1) ^ 15 * (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) ^ 2 := by
      have : 1 ≤ (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) ^ 2 := Nat.one_le_pow _ _ hX1
      have h4 : (U + 1) ^ 15 ≤ (U + 1) ^ 15 * (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) ^ 2 :=
        Nat.le_mul_of_pos_right _ (by omega)
      have h5 : 10 ^ 16 * (U + 1) ^ 15 * (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) ^ 2 =
          10 ^ 16 * ((U + 1) ^ 15 * (2 ^ (64 * (Bs.card + kmax + 2) ^ 3)) ^ 2) := by rw [mul_assoc]
      rw [h5]; norm_num; omega
    calc 14000 * (((2 * runBound Bs.card + Bs.card + 4) * (2 * Bs.card + 4 * kmax + 10)) + 1) ^ 5
        ≤ 14000 * (209 * (U + 1) ^ 3) ^ 5 := Nat.mul_le_mul_left _ h1
      _ = 14000 * (209 ^ 5 * (U + 1) ^ 15) := by rw [h2]
      _ < B := lt_of_le_of_lt h3 hB
  have hszx : ∀ x ∈ introPlans v N t, sz x.2.2 ≤ (2 * runBound Bs.card + Bs.card + 4) * (2 * Bs.card + 4 * kmax + 10) := by
    intro x hx
    rw [sz_ct_eq]
    exact introPlans_vsz_le v N hw x hx
  have hmain := introC_runs hΔ B U (1000 * (U + 1) * (U + 1)) (1000 * (U + 1) * (U + 1) * (3 * runBound Bs.card))
    (Gp Bs.card kmax) (2 ^ Bs.card + 1) (1000 * ((U + 1) * (2 ^ Bs.card + 1)))
    (100 * (1000 * (U + 1) * (U + 1) * (3 * runBound Bs.card) * Gp Bs.card kmax) +
      4 * (1000 * ((U + 1) * (2 ^ Bs.card + 1)) * (U + 1) * Gp Bs.card kmax) +
      500 * ((U + 1) * Gp Bs.card kmax) + 1000 * (U + 1))
    (6200 * (((2 * runBound Bs.card + Bs.card + 4) * (2 * Bs.card + 4 * kmax + 10)) + 1) ^ 5)
    ((2 * runBound Bs.card + Bs.card + 4) * (2 * Bs.card + 4 * kmax + 10)) Bs kmax (runBound Bs.card) v N
    le_rfl le_rfl le_rfl le_rfl hv hN
    (fun ν hg hm hc => hG_of_good Bs kmax v N ν (runBound Bs.card) rfl hg hm hc)
    (fun ν hg => hΩ_of_good Bs N ν hg) (by omega) t hU hM hw.good hw.bounded hcount
    (fun x hx => hnorm x.2.2 _ (hszx x hx) hBn)
    (fun x hx => le_trans (hnsz _) (hszx x hx))
  refine hmain.mono ?_
  exact hcost

end proofs

end E3C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E3` -/

/-!
# E3: the assembled interface — table `e3Tbl` (ids `256 … 332`), `Runs` / `Embeds` for `CT.introC`

The table is `e3Tbl = orElseΔ E3A.tbl (orElseΔ E3B.tbl E3C.tbl)`; `E3C.Δ` is the layered table used in the proofs and
`ext_e3 : E3C.Δ ⊑ layerΔ Lib.Δ 128 e3Tbl`.  **How the assembler uses this.**  Let `Δ'` be a table with
`hΔ : layerΔ Lib.Δ 128 e3Tbl ⊑ Δ'` (for the assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl (orElseΔ e2Tbl e3Tbl))` obtain `hΔ` by
`Ext.layer_mono (Ext.orElse_right …)` from the disjointness fact `e3Tbl_lt : e3Tbl f = some _ → 256 ≤ f ∧ f < 333`);
then `Ext.trans ext_e3 hΔ : E3C.Δ ⊑ Δ'` is the hypothesis of every theorem of the `E3A/E3B/E3C` layers.
The function `norm` is *not* part of this table: its id is `E3C.fNormId = 166` (= `E2.fNorm`); the theorems take its
behaviour as a hypothesis (`hnorm`), discharged by `E2.norm_runs_e12` (cost `6200 (s+1)^5`), and `hnsz` by `E2.sz_norm_le`.

| Lean function | id | arguments | theorem | cost |
|---|---|---|---|---|
| `plus1`, `List.range'` | 256, 257 | `[y]`, `[lo, n]` | `E3A.plus1_runs`, `rangeP_runs` | `12|y|+6`, `14 n+6` |
| `CT.winPlans` | 264 | `[v, lo, t]` | `E3A.winPlans_runs` | `Q (3 count t - 1) (|out|+1)`, `Q ≥ 1000 (U+1)^2` (output-sensitive) |
| `CT.kidChoices` | 268 | `[v, ks]` | `E3A.kidChoices_runs` | `Q (3 countL ks + 1) (|out|+1)` |
| `CT.wtopPlans` | 293 | `[v, t]` | `E3B.wtopPlans_runs` | `100 P (|out|+1)`, `P ≥ Q (3 count t - 1)` |
| `CT.chainCands` | 295 | `[S, N]` | `E3B.chainCands_runs` | `500 (U+1)^2 · 2^{|S \ N|}` |
| `CT.chainsGo` | 300 | `[cands, fuel, bound, chain]` | `E3B.chainsGo_runs` | `Qc (fuel+1)(2|out|+1)`, `Qc ≥ 1000 (U+1)(|cands|+1)` |
| `CT.allChains` | 301 | `[S, N]` | `E3B.allChains_runs` | `Qc (U+1)(2|out|+2)` |
| `CT.pathSubtree` | 303 | `[v, chain, M]` | `E3B.pathSubtree_runs` | `300 (U+1)^2` |
| `CT.attachPlans` | 307 | `[v, N, t]` | `E3B.attachPlans_runs` | `2 Qc (U+1) (2|allChains|+2)` |
| `CT.introKids` | 324 | `[v, N, S, y, pre, ks]` | `E3C.introKids_runs` | `Q₀ (3 countL ks + 1)` |
| `CT.introPlans` | 325 | `[v, N, t]` | `E3C.introPlans_runs` | `Q₀ (3 count t - 1)` |
| `CT.maxEntry` | 328 | `[c]` | `E3C.maxEntry_runs` | `40 sz c` |
| `CT.introC` | 331 | `[kmax, v, N, t]` | `E3C.introC_runs`, **`E3C.introC_runs_wf`** | `introCCost (U+1) (|B|+kmax+2) = 10^16 (U+1)^15 2^{128 (|B|+kmax+2)^3}` |
| `CT.introC` (packed) | 332 | `[(kmax, v, N, t)]` | `introCUn_runs`, **`introC_embeds`** | `introCCost (sz p + mx p + 1) (|verts t|+kmax+2) + 20` |
-/

end SourceModule69

-- Lax689794Proofs.Fun.E4Defs
section SourceModule71

/-!
# the table `e4Tbl` (ids `384 … 447`) — `nbrs`, `forgetTable`, `introTable`, `joinTable`, `tables`

`Adj` (a function) is not a value, so every function that reads adjacency takes the graph word `x : List ℕ` and reads
`adjOfWord x u v` (`= decide (u < n ∧ v < n ∧ x[1 + u n + v] = 1)`, `n = x[0]`, out of range `= 0`) with the library's `nth`.

| id | function | arguments |
|---|---|---|
| 384 `fAdjW` | `adjOfWord x u v` (a Boolean) | `[x, u, v]` |
| 385 `fNbrPred` | `w ↦ adjOfWord x v w` (`filter` callee, context `(x, v)`) | `[(x, v), w]` |
| 386 `fNbrs` | `nbrs (adjOfWord x) v B` | `[x, v, B]` |
| 387 `fNtBag` | `NT.bag nt` | `[nt]` |
| 388 `fForgetTable` | `forgetTable x T` | `[x, T]` |
| 389 `fIntroCb` | `t ↦ introC kmax v N t` (`flatMap` callee, context `(kmax, v, N)`) | `[(kmax, v, N), t]` |
| 390 `fIntroTable` | `introTable kmax v N T` | `[kmax, v, N, T]` |
| 391 `fJoinInner` | `cb ↦ joinC kmax ca cb` (context `(kmax, ca)`) | `[(kmax, ca), cb]` |
| 392 `fJoinOuter` | `ca ↦ Tb.flatMap (joinC kmax ca ·)` (context `(kmax, Tb)`) | `[(kmax, Tb), ca]` |
| 393 `fJoinTable` | `joinTable kmax Ta Tb` | `[kmax, Ta, Tb]` |
| 394 `fTables` | `tables (adjOfWord x) k nt` | `[x, k, nt]` |
| 395 `fTablesUn` | the same on the packed argument `(x, k, nt)` | `[p]` |
| 396 `fTablesFirst` | `(tables (adjOfWord x) k nt).head?` | `[x, k, nt]` |

`forgetTable`, `introTable`, `joinTable` are exactly the Lean definitions (`dedup` of a `map` / `flatMap`), so the
value of a run is *literally* the Lean function; only the cost needs the size bounds of P1.
-/

namespace Lax689794Proofs.Fun

namespace E4

open Lib1

theorem Δ_introCb : e4Δ fIntroCb = some introCbTm := by
  simp [e4Δ, layerΔ_ge e4Tbl (show 128 ≤ fIntroCb by decide)]; rfl

end E4

end Lax689794Proofs.Fun

end SourceModule71

-- Lax689794Proofs.Fun.E6bRun
section SourceModule74

/-! ### `Lax689794Proofs.Fun.E4Steps` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

/-!
# the three table steps, with abstract size parameters

`forgetTable_runs`, `introTable_runs`, `joinTable_runs`: the cost is stated in terms of bounds on the input list
(`L` = length, `s` = size of every entry) and on the intermediate list; `E4Tables` instantiates them with the P1 bounds.
-/

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees CT

section steps

variable {Δ' : ℕ → Option Tm} (hΔ : Ext4 Δ') (B : ℕ)

include hΔ

/-- one call of the `flatMap` callee of the introduce step -/
theorem verified_introCb_runs (kmax v : ℕ) (N Bs : Finset ℕ) (t : CT) (hw : t.Wf Bs kmax) (U : ℕ)
    (hU : sz t ≤ U) (hM : mx t ≤ U) (hv : v ≤ U) (hN : N.card ≤ U) (hk : kmax ≤ U)
    (hB : E3C.introCCost (U + 1) (Bs.card + kmax + 2) + 40 < B) :
    Runs Δ' B fIntroCb [toVal (kmax, v, N), toVal t] (toVal (introC kmax v N t))
      (E3C.introCCost (U + 1) (Bs.card + kmax + 2) + 30) := by
  have h := E3C.introC_runs_wf hΔ.e3 B kmax v N t Bs hw U hU hM hv hN hk
    (fun c s hc hb => E2.norm_runs_e12 hΔ.e2 hΔ.e1 B c s hc hb) E2.sz_norm_le (by omega)
  refine Runs.mk (hΔ.e4 _ _ Δ_introCb) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply Runs.evle ?hargs5562_0 ?hrun5562_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.snd);
     (on_goal 7 => apply EvLe.var); (on_goal 10 => apply EvLL.cons);
     (on_goal 10 => apply EvLe.var); (on_goal 11 => exact EvLL.nil); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

end steps

end E4

end Lax689794Proofs.Fun

end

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

/-!
# `tables` as an F-function (recursion over the nice tree), with the closed-form cost

`tables_runs`: for a good nice tree of width `≤ k + 1` whose size / labels are `≤ M`, on a graph word of length `≤ M`,
the function `fTables` computes `tables (adjOfWord x) k nt` within `nt.size · cnode M k` steps, where
`cnode M k = (M+1)^15 · 2^(4000 (k+2)^3)`.
-/

/-! ### isolated numerics -/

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

/-! ### `Lax689794Proofs.Fun.E6bMath1` -/

/-!
# mathematics of the extraction cost analysis, part 1

* `char_wf` : the characteristic of a connected real tree covering the boundary is a well-formed characteristic
  (`Wf B (w+1)`) when the tree has width `w`.  (`extract` calls `realIntro`/`realJoin` on `t.char B` for the *real* trees
  it built, not on table entries, so the size bounds of the tables do not apply to them directly.)
-/

/-! ### `Lax689794Proofs.Fun.E6bMath2` -/

/-!
# mathematics of the extraction cost analysis, part 2

Run sequences of the *un-normalised* results of `introPlans` (the inputs of `norm` and `domCB` in `realIntro`) have entries
`≤ maxEntry t + 1` (a region gets the new vertex) or `≤ b + 1` (a new branch: `M ∪ {v}`), so their run sequences have length
`≤ 2 K + 1`, and the plans themselves have size polynomial in `count t` and `b`.
-/

/-! ### sizes of the plans -/

/-! ### `Lax689794Proofs.Fun.E6bZ` -/

/-!
# the `Z`-calculus

`x ≤ Z^p` bounds: monotone in `p`, closed under `*` (exponents add), `+` (exponent `+1`), `+1`, powers, and multiplication by a
numeral `c ≤ Z`.  Used to bound the polynomial cost functions of E2/E3/E5 (whose arguments are all `≤ Z^p` for the common
ceiling `Z = Zc M k`).
-/

/-! ### the cost functions of E2, E5 -/

/-! ### `Lax689794Proofs.Fun.E6bNum` -/

/-!
# the arithmetic of the cost bounds

`Yk k = (k+2)^3`, `Zc M k = (M+1) · 2^(1728 Yk k)`: a *common ceiling*.  Every quantity of the cost analysis is at most
a power of `Zc M k`: `M+1 ≤ Zc`, `2^(1728 Y) ≤ Zc`, `k+2 ≤ Y ≤ 2^Y`, constants `≤ 2^Y` (as `Y ≥ 8`).  The cost functions of
E2/E3/E5 are polynomials in the sizes, so bounding all their arguments by `Zc^a` bounds them by `C · Zc^d`.
-/

/-! ## the parameters of the `realIntro` call -/

/-! ### the basic bounds by powers of `Zc` -/

/-! ## the parameters of the `realJoin` call -/

/-! ### `Lax689794Proofs.Fun.E6bRealI` -/

/-!
# `realIntro` on the trees built by `extract`

`realIntro_at`: the F-function `E5R.fRealIntro` computes `realIntro (k+1) v N Bs t0 target` within `Zc^pRI` steps, where
`t0` is a real decomposition returned by the extraction of the child (`PTD adj c k t0`), `Bs = c.bag`.

What is used from the math layer: `PTD adj c k t0` (so `t0.char Bs` is a well-formed characteristic, `char_wf`),
`tables_wf` (the target is well formed), the P1 bounds (`Wf.vsz_le`, `introPlans_length_le`, `introPlans_vsz_le`), the
plan-size and entry bounds of `E6bMath2`, and `ir_aux` (goodness of the un-normalised results, hence of their `norm`).
-/

/-! ### numerical facts about `k` -/

/-! ### the `ExtIP` instance -/

/-! ### the main statement -/

/-! ### `Lax689794Proofs.Fun.E6bRealJ` -/

/-!
# `realJoin` on the trees built by `extract`

`realJoin_at`: `E5D.fRealJoin` computes `realJoin (k+1) a.bag ta tb target` within `Zc^pRJ` steps, where `ta`, `tb` are
real decompositions returned by the extractions of the two children (`PTD`), by `E5D.realJoin_runs'` (the version of
`E5D.realJoin_runs` with the target-sequence length `Ly` as a separate parameter, `E6bMerge`).
-/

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


theorem solution : type_of% @Lax689794Proofs.Fun.E4.verified_introCb_runs := @Lax689794Proofs.Fun.E4.verified_introCb_runs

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
