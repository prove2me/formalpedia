-- Prove2me | solution 1 for PrecDTree.Main.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:24:15.791899+00:00
-- url     : https://prove2.me/submissions/c13e4562-1e36-454f-b570-8596e4bbaff2

import Mathlib
import Definitions.hex_06.hex_2b.Def_PrecDTree_Main_DecisionTree

set_option autoImplicit false

namespace PrecDTree.Main

namespace L31

variable {m : ℕ} {H : Type}

/-- Number of predecessors of a test (including itself). -/
noncomputable def cnt (le : Fin m → Fin m → Prop) (x : Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter fun y => le y x).card

theorem cnt_lt (le : Fin m → Fin m → Prop) (hle : IsPartialOrderRel le) (x y : Fin m)
    (hyx : le y x) (hne : y ≠ x) : cnt le y < cnt le x := by
  classical
  unfold cnt
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    convert hle.2.1 z y x (by convert hz) hyx
  · intro hsub
    have hx : x ∈ Finset.univ.filter fun z => le z x := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      convert hle.1 x
    have := hsub hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hne (hle.2.2 y x hyx (by convert this))

/-- A linear extension of the precedence order: all tests sorted by predecessor count. -/
noncomputable def ext (le : Fin m → Fin m → Prop) : List (Fin m) :=
  (List.finRange m).mergeSort fun a b => decide (cnt le a ≤ cnt le b)

theorem ext_sorted (le : Fin m → Fin m → Prop) :
    (ext le).Pairwise fun a b => decide (cnt le a ≤ cnt le b) = true := by
  unfold ext
  apply List.pairwise_mergeSort
  · intro a b c h1 h2
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    omega
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

theorem mem_ext (le : Fin m → Fin m → Prop) (t : Fin m) : t ∈ ext le := by
  unfold ext
  rw [List.mem_mergeSort]
  exact List.mem_finRange t

theorem take_closed (le : Fin m → Fin m → Prop) (hle : IsPartialOrderRel le) (n : ℕ) :
    PrecClosedSeq le ((ext le).take n) := by
  intro i y hy hne
  have hs := List.pairwise_iff_getElem.1 (ext_sorted le)
  have hi1 : i.val < (ext le).length := by
    have := i.isLt; simp only [List.length_take] at this; omega
  have hin : i.val < n := by
    have := i.isLt; simp only [List.length_take] at this; omega
  have hxi : ((ext le).take n)[i] = (ext le)[i.val] := List.getElem_take
  obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.1 (mem_ext le y)
  rw [hxi] at hy hne
  have hlt := cnt_lt le hle _ _ hy hne
  have hji : j < i.val := by
    by_contra hc
    push Not at hc
    rcases Nat.lt_or_eq_of_le hc with h | h
    · have := hs i.val j hi1 hj h
      simp only [decide_eq_true_eq] at this
      rw [hjy] at this
      omega
    · subst h
      exact hne hjy.symm
  refine ⟨⟨j, by simp only [List.length_take]; omega⟩, hji, ?_⟩
  show ((ext le).take n)[j] = y
  rw [List.getElem_take]
  exact hjy

/-- The tree that performs the tests of `r` in order and then stops. -/
noncomputable def build [DecidableEq H] (T : Fin m → H → ℕ) (h0 : H) :
    List (Fin m) → Finset H → DTree m H
  | [], Hs => if hne : Hs.Nonempty then .leaf hne.choose else .leaf h0
  | t :: r, Hs => .node t fun v => build T h0 r (block T Hs t v)

theorem build_valid [DecidableEq H] (T : Fin m → H → ℕ) (h0 : H) :
    ∀ (r : List (Fin m)) (Hs : Finset H), Hs.Nonempty →
      (∀ h₁ ∈ Hs, ∀ h₂ ∈ Hs, (∀ t ∈ r, T t h₁ = T t h₂) → h₁ = h₂) →
      Valid T Hs (build T h0 r Hs)
  | [], Hs, hne, hsep => by
    simp only [build, dif_pos hne, Valid]
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨hne.choose_spec, fun x hx => hsep x hx _ hne.choose_spec (by simp)⟩
  | t :: r, Hs, _, hsep => by
    simp only [build, Valid]
    intro v hv
    refine build_valid T h0 r _ hv ?_
    intro h₁ h₁m h₂ h₂m hr
    simp only [block, Finset.mem_filter] at h₁m h₂m
    refine hsep h₁ h₁m.1 h₂ h₂m.1 ?_
    intro t' ht'
    rcases List.mem_cons.1 ht' with rfl | ht'
    · rw [h₁m.2, h₂m.2]
    · exact hr t' ht'

theorem build_pc [DecidableEq H] (le : Fin m → Fin m → Prop) (hle : IsPartialOrderRel le)
    (T : Fin m → H → ℕ) (h0 : H) :
    ∀ (r pre : List (Fin m)), pre ++ r = ext le → ∀ Hs : Finset H,
      PrecClosedFrom le T pre Hs (build T h0 r Hs)
  | [], pre, _, Hs => by
    unfold build
    split_ifs <;> exact trivial
  | t :: r, pre, he, Hs => by
    simp only [build, PrecClosedFrom]
    refine ⟨?_, fun v _ => build_pc le hle T h0 r (pre ++ [t]) (by simpa using he) _⟩
    have : pre ++ [t] = (ext le).take (pre.length + 1) := by
      rw [← he, List.take_append]; simp
    rw [this]
    exact take_closed le hle _

theorem exists_pc [DecidableEq H] (le : Fin m → Fin m → Prop) (hle : IsPartialOrderRel le)
    (T : Fin m → H → ℕ) (Hs : Finset H) (hid : Identifiable T Hs) (hne : Hs.Nonempty) :
    ∃ D, IsPCTree le T Hs D := by
  refine ⟨build T hne.choose (ext le) Hs, build_valid T _ _ Hs hne ?_,
    build_pc le hle T _ _ [] (by simp) Hs⟩
  intro h₁ h₁m h₂ h₂m hall
  by_contra hne'
  obtain ⟨t, ht⟩ := hid h₁ h₁m h₂ h₂m hne'
  exact ht (hall t (mem_ext le t))

theorem valid_mono [DecidableEq H] (T : Fin m → H → ℕ) (D : DTree m H) :
    ∀ Hs Hs' : Finset H, Hs' ⊆ Hs → Hs'.Nonempty → Valid T Hs D → Valid T Hs' D := by
  induction D with
  | leaf h =>
    intro Hs Hs' hsub hne hv
    simp only [Valid] at hv ⊢
    subst hv
    rcases Finset.subset_singleton_iff.1 hsub with h' | h'
    · subst h'; exact absurd hne (by simp)
    · exact h'
  | node t c ih =>
    intro Hs Hs' hsub _ hv
    simp only [Valid] at hv ⊢
    intro v hv'
    have hs : block T Hs' t v ⊆ block T Hs t v := Finset.filter_subset_filter _ hsub
    exact ih v _ _ hs hv' (hv v (hv'.mono hs))

theorem pc_mono [DecidableEq H] (le : Fin m → Fin m → Prop) (T : Fin m → H → ℕ)
    (D : DTree m H) :
    ∀ (pre : List (Fin m)) (Hs Hs' : Finset H), Hs' ⊆ Hs →
      PrecClosedFrom le T pre Hs D → PrecClosedFrom le T pre Hs' D := by
  induction D with
  | leaf h => intros; trivial
  | node t c ih =>
    intro pre Hs Hs' hsub hv
    simp only [PrecClosedFrom] at hv ⊢
    refine ⟨hv.1, fun v hv' => ?_⟩
    have hs : block T Hs' t v ⊆ block T Hs t v := Finset.filter_subset_filter _ hsub
    exact ih v _ _ _ hs (hv.2 v (hv'.mono hs))

theorem main [DecidableEq H] (le : Fin m → Fin m → Prop) (T : Fin m → H → ℕ)
    (Hs Hs' : Finset H) (hle : IsPartialOrderRel le)
    (hid : Identifiable T Hs) (hne : Hs'.Nonempty) (hsub : Hs' ⊆ Hs) :
    optA le T Hs' ≤ optA le T Hs ∧ optW le T Hs' ≤ optW le T Hs := by
  have hneH : Hs.Nonempty := hne.mono hsub
  obtain ⟨D0, hD0⟩ := exists_pc le hle T Hs hid hneH
  have restrict : ∀ D, IsPCTree le T Hs D → IsPCTree le T Hs' D := fun D hD =>
    ⟨valid_mono T D Hs Hs' hsub hne hD.1, pc_mono le T D [] Hs Hs' hsub hD.2⟩
  constructor
  · have hmem : optA le T Hs ∈ {c | ∃ D : DTree m H, IsPCTree le T Hs D ∧ costA T Hs D = c} :=
      Nat.sInf_mem ⟨_, D0, hD0, rfl⟩
    obtain ⟨D, hD, hc⟩ := hmem
    rw [← hc]
    refine (Nat.sInf_le (show costA T Hs' D ∈
      {c | ∃ D : DTree m H, IsPCTree le T Hs' D ∧ costA T Hs' D = c} from
        ⟨D, restrict D hD, rfl⟩)).trans ?_
    exact Finset.sum_le_sum_of_subset hsub
  · have hmem : optW le T Hs ∈ {c | ∃ D : DTree m H, IsPCTree le T Hs D ∧ costW T Hs D = c} :=
      Nat.sInf_mem ⟨_, D0, hD0, rfl⟩
    obtain ⟨D, hD, hc⟩ := hmem
    rw [← hc]
    refine (Nat.sInf_le (show costW T Hs' D ∈
      {c | ∃ D : DTree m H, IsPCTree le T Hs' D ∧ costW T Hs' D = c} from
        ⟨D, restrict D hD, rfl⟩)).trans ?_
    exact Finset.sup_mono hsub

end L31

end PrecDTree.Main

open PrecDTree.Main in
theorem solution {m : ℕ} {H : Type} [DecidableEq H] (le : Fin m → Fin m → Prop)
    (T : Fin m → H → ℕ) (Hs Hs' : Finset H) (hle : IsPartialOrderRel le)
    (hid : Identifiable T Hs) (hne : Hs'.Nonempty) (hsub : Hs' ⊆ Hs) :
    optA le T Hs' ≤ optA le T Hs ∧ optW le T Hs' ≤ optW le T Hs :=
  L31.main le T Hs Hs' hle hid hne hsub

#print axioms solution
