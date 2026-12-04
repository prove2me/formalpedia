-- Prove2me | solution 1 for ErdosHajnal.substitution
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-04T20:53:56.497872+00:00
-- url     : https://prove2.me/submissions/04e9f004-a135-4b92-9c46-012d81760fab

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Theorems.hex_46.hex_84.Thm_ErdosHajnal_substitution_one_block

set_option autoImplicit false

open SimpleGraph
open scoped Classical
open ErdosHajnal

namespace ErdosHajnal

/-- If two forbidden graphs are isomorphic, they define the same Erdős–Hajnal property. -/
lemma isIndContained_congr_left {V V' W : Type} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (X : SimpleGraph W) : G ⊴ X ↔ G' ⊴ X := by
  rw [isIndContained_iff_exists_iso_induce, isIndContained_iff_exists_iso_induce]
  exact exists_congr fun s => ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The Erdős–Hajnal property is invariant under graph isomorphism. -/
lemma eh_of_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : ErdosHajnalConjectureFor G ↔ ErdosHajnalConjectureFor G' := by
  unfold ErdosHajnalConjectureFor
  refine exists_congr fun c => ?_
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    intro X _ Y hY
    refine h (V := X) Y ?_
    intro hG
    exact hY ((isIndContained_congr_left e Y).1 hG)
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    intro X _ Y hY
    refine h (V := X) Y ?_
    intro hG
    exact hY ((isIndContained_congr_left e Y).2 hG)

/-- A graph on at most one vertex has the Erdős–Hajnal property. -/
lemma eh_of_subsingleton {V : Type} [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    ErdosHajnalConjectureFor G := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro W _ X hX
  have hW : ¬ Nonempty W := by
    intro hne
    obtain ⟨w⟩ := hne
    let f : G ↪g X :=
      { toFun := fun _ => w
        inj' := fun a b _ => Subsingleton.elim a b
        map_rel_iff' := by
          intro a b
          have hab : a = b := Subsingleton.elim a b
          cases hab
          exact ⟨fun h => (X.irrefl h).elim, fun h => (G.irrefl h).elim⟩ }
    exact hX ⟨f⟩
  haveI : IsEmpty W := not_nonempty_iff.mp hW
  have hcard : Fintype.card W = 0 := Fintype.card_eq_zero_iff.mpr ‹IsEmpty W›
  refine ⟨∅, Or.inl ?_, ?_⟩
  · simpa using X.isClique_empty
  · rw [hcard]
    simp

/-- A graph on at most one vertex has the Erdős–Hajnal property. -/
lemma eh_of_card_le_one {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 1) : ErdosHajnalConjectureFor G := by
  haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h
  exact eh_of_subsingleton G

section SpecialPartition

namespace HomPartition

variable {V : Type} [Fintype V] {ι : Type} {G : SimpleGraph V} (P : HomPartition G ι)

/-- The index type of the partition obtained from `P` by keeping the block `B i0` and
replacing every other block by a singleton. -/
abbrev specialIndex (i0 : ι) := Option {x : V // x ∉ P.block i0}

/-- The blocks of the special partition: the block `B i0` and the singletons outside it. -/
noncomputable abbrev specialBlock (i0 : ι) : P.specialIndex i0 → Finset V
  | none => P.block i0
  | some x => {x.1}

omit [Fintype V] in
lemma mem_specialBlock_none {i0 : ι} {v : V} :
    v ∈ P.specialBlock i0 none ↔ v ∈ P.block i0 := Iff.rfl

omit [Fintype V] in
lemma mem_specialBlock_some {i0 : ι} {x : {x : V // x ∉ P.block i0}} {v : V} :
    v ∈ P.specialBlock i0 (some x) ↔ v = x.1 := by
  simp [specialBlock]

/-- The homogeneous partition with the block `B i0` and all other blocks singletons. -/
noncomputable def specialPartition (i0 : ι) : HomPartition G (P.specialIndex i0) where
  block := P.specialBlock i0
  nonempty := by
    intro i
    cases i with
    | none => exact P.nonempty i0
    | some x => exact ⟨x.1, by simp [specialBlock]⟩
  pairwiseDisjoint := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some y =>
        rw [specialBlock, specialBlock]
        exact Finset.disjoint_left.mpr fun z hz hy => y.2 (by rw [← Finset.mem_singleton.mp hy]; exact hz)
    | some x =>
      cases b with
      | none =>
        rw [specialBlock, specialBlock]
        exact Finset.disjoint_left.mpr fun z hz hy => x.2 (by rw [← Finset.mem_singleton.mp hz]; exact hy)
      | some y =>
        have hxy : x.1 ≠ y.1 := fun h => hab (by rw [Subtype.ext h])
        rw [specialBlock, specialBlock]
        exact Finset.disjoint_left.mpr fun z hz hy => hxy ((Finset.mem_singleton.mp hz).symm.trans (Finset.mem_singleton.mp hy))
  cover := by
    intro v
    by_cases hv : v ∈ P.block i0
    · exact ⟨none, by simpa [specialBlock] using hv⟩
    · exact ⟨some ⟨v, hv⟩, by simp [specialBlock]⟩
  homogeneous := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some y =>
        obtain ⟨j, hj⟩ := P.cover y.1
        have hji : j ≠ i0 := fun h => y.2 (h ▸ hj)
        rcases P.homogeneous i0 j hji.symm with h | h
        · left
          intro u hu v hv
          rw [mem_specialBlock_some] at hv
          subst hv
          exact h u hu y.1 hj
        · right
          intro u hu v hv
          rw [mem_specialBlock_some] at hv
          subst hv
          exact h u hu y.1 hj
    | some x =>
      cases b with
      | none =>
        obtain ⟨j, hj⟩ := P.cover x.1
        have hji : j ≠ i0 := fun h => x.2 (h ▸ hj)
        rcases P.homogeneous j i0 hji with h | h
        · left
          intro u hu v hv
          rw [mem_specialBlock_some] at hu
          subst hu
          exact h x.1 hj v hv
        · right
          intro u hu v hv
          rw [mem_specialBlock_some] at hu
          subst hu
          exact h x.1 hj v hv
      | some y =>
        by_cases hxy : G.Adj x.1 y.1
        · left
          intro u hu v hv
          rw [mem_specialBlock_some] at hu hv
          subst hu
          subst hv
          exact hxy
        · right
          intro u hu v hv
          rw [mem_specialBlock_some] at hu hv
          subst hu
          subst hv
          exact hxy

@[simp] lemma specialPartition_block (i0 : ι) (i : P.specialIndex i0) :
    (P.specialPartition i0).block i = P.specialBlock i0 i := rfl

/-- The contraction map from `V` to the index type of the special partition: vertices in the
block `B i0` are all sent to `none`, and every other vertex is sent to itself. -/
noncomputable def contract (i0 : ι) (v : V) : P.specialIndex i0 :=
  if h : v ∈ P.block i0 then none else some ⟨v, h⟩

lemma contract_eq_none {i0 : ι} {v : V} : P.contract i0 v = none ↔ v ∈ P.block i0 := by
  classical
  by_cases h : v ∈ P.block i0
  · rw [show P.contract i0 v = none from dif_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [show P.contract i0 v = some ⟨v, h⟩ from dif_neg h]
    exact ⟨fun h' => (Option.some_ne_none (⟨v, h⟩ : {x : V // x ∉ P.block i0}) h').elim, fun hB => (h hB).elim⟩

lemma contract_eq_some_iff {i0 : ι} {v : V} {u : {x : V // x ∉ P.block i0}} :
    P.contract i0 v = some u ↔ ∃ (h : v ∉ P.block i0), u = ⟨v, h⟩ := by
  classical
  by_cases h : v ∈ P.block i0
  · rw [show P.contract i0 v = none from dif_pos h]
    exact ⟨fun h' => (Option.some_ne_none u h'.symm).elim, fun ⟨h', _⟩ => (h' h).elim⟩
  · rw [show P.contract i0 v = some ⟨v, h⟩ from dif_neg h]
    constructor
    · intro h'
      exact ⟨h, (Option.some.inj h').symm⟩
    · rintro ⟨h', rfl⟩
      exact congrArg some (Subtype.ext rfl)

lemma contract_of_mem {i0 : ι} {v : V} (h : v ∈ P.block i0) : P.contract i0 v = none :=
  (contract_eq_none (P := P) (i0 := i0) (v := v)).mpr h

lemma contract_of_not_mem {i0 : ι} {v : V} (h : v ∉ P.block i0) :
    P.contract i0 v = some ⟨v, h⟩ :=
  (contract_eq_some_iff (P := P) (i0 := i0) (v := v) (u := ⟨v, h⟩)).mpr ⟨h, rfl⟩

lemma contract_val {i0 : ι} {v : V} {u : {x : V // x ∉ P.block i0}}
    (h : P.contract i0 v = some u) : v = u.1 := by
  rw [contract_eq_some_iff] at h
  obtain ⟨_, rfl⟩ := h
  rfl

/-- The blocks of the partition of the quotient induced by the original partition: the block
`B i0` becomes the singleton `{none}`, and every other block `B j` becomes its image under the
contraction map. -/
noncomputable def quotientBlock (i0 : ι) (j : ι) : Finset (P.specialIndex i0) :=
  (P.block j).image (P.contract i0)

lemma mem_quotientBlock {i0 j : ι} {u : P.specialIndex i0} :
    u ∈ P.quotientBlock i0 j ↔ ∃ x ∈ P.block j, P.contract i0 x = u := by
  classical
  simp [quotientBlock]

lemma contract_mem_of_mem {i0 j : ι} {v : V} (h : v ∈ P.block j) :
    P.contract i0 v ∈ P.quotientBlock i0 j :=
  (mem_quotientBlock (P := P) (i0 := i0) (j := j) (u := P.contract i0 v)).mpr ⟨v, h, rfl⟩

lemma quotientBlock_self (i0 : ι) : P.quotientBlock i0 i0 = {none} := by
  ext u
  constructor
  · intro hu
    obtain ⟨x, hx, hxu⟩ :=
      (mem_quotientBlock (P := P) (i0 := i0) (j := i0) (u := u)).mp hu
    rw [contract_of_mem (P := P) hx] at hxu
    rw [← hxu]
    exact Finset.mem_singleton_self none
  · intro hu
    rw [Finset.mem_singleton] at hu
    subst hu
    obtain ⟨x, hx⟩ := P.nonempty i0
    have hmem := contract_mem_of_mem (P := P) (i0 := i0) (j := i0) hx
    rwa [contract_of_mem (P := P) hx] at hmem

lemma contract_inj_on {i0 j : ι} (hji : j ≠ i0) {x y : V} (hx : x ∈ P.block j)
    (hy : y ∈ P.block j) (h : P.contract i0 x = P.contract i0 y) : x = y := by
  have hx' : x ∉ P.block i0 := fun hm => Finset.disjoint_left.mp (P.pairwiseDisjoint hji) hx hm
  have hy' : y ∉ P.block i0 := fun hm => Finset.disjoint_left.mp (P.pairwiseDisjoint hji) hy hm
  rw [contract_of_not_mem (P := P) hx', contract_of_not_mem (P := P) hy'] at h
  exact congrArg Subtype.val (Option.some.inj h)


lemma special_quotient_adj_iff (i0 : ι) (u v : P.specialIndex i0) :
    (P.specialPartition i0).quotient.Adj u v ↔
      u ≠ v ∧ ∀ a ∈ (P.specialPartition i0).block u,
        ∀ b ∈ (P.specialPartition i0).block v, G.Adj a b := by
  rw [HomPartition.quotient, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, hr | hr⟩
    · exact ⟨hne, hr⟩
    · exact ⟨hne, fun a ha b hb => (hr b hb a ha).symm⟩
  · rintro ⟨hne, hr⟩
    exact ⟨hne, Or.inl hr⟩

lemma special_quotient_adj {i0 j j' : ι} (hjj' : j ≠ j')
    (x : V) (hx : x ∈ P.block j) (y : V) (hy : y ∈ P.block j') :
    (P.specialPartition i0).quotient.Adj (P.contract i0 x) (P.contract i0 y) ↔ G.Adj x y := by
  classical
  by_cases hj : j = i0
  · cases hj
    have hy' : y ∉ P.block i0 := fun hm =>
      Finset.disjoint_left.mp (P.pairwiseDisjoint hjj') hm hy
    rw [contract_of_mem (P := P) hx, contract_of_not_mem (P := P) hy',
      special_quotient_adj_iff (P := P) (i0 := i0)]
    constructor
    · rintro ⟨_, hr⟩
      exact hr x hx y (by simp [specialPartition, specialBlock])
    · intro hxy
      refine ⟨fun h => Option.some_ne_none (⟨y, hy'⟩ : {x : V // x ∉ P.block i0}) h.symm, ?_⟩
      intro a ha b hb
      have hb' : b = y := by simpa [specialBlock] using hb
      cases hb'
      rcases P.homogeneous i0 j' hjj' with hall | hnone
      · exact hall a ha y hy
      · exact absurd hxy (hnone x hx y hy)
  · by_cases hj' : j' = i0
    · cases hj'
      have hx' : x ∉ P.block i0 := fun hm =>
        Finset.disjoint_left.mp (P.pairwiseDisjoint hj) hx hm
      rw [contract_of_not_mem (P := P) hx', contract_of_mem (P := P) hy,
        special_quotient_adj_iff (P := P) (i0 := i0)]
      constructor
      · rintro ⟨_, hr⟩
        exact hr x (by simp [specialPartition, specialBlock]) y hy
      · intro hxy
        refine ⟨fun h => Option.some_ne_none (⟨x, hx'⟩ : {x : V // x ∉ P.block i0}) h, ?_⟩
        intro a ha b hb
        have ha' : a = x := by simpa [specialBlock] using ha
        cases ha'
        rcases P.homogeneous j i0 hj with hall | hnone
        · exact hall x hx b hb
        · exact absurd hxy (hnone x hx y hy)
    · have hx' : x ∉ P.block i0 := fun hm =>
        Finset.disjoint_left.mp (P.pairwiseDisjoint hj) hx hm
      have hy' : y ∉ P.block i0 := fun hm =>
        Finset.disjoint_left.mp (P.pairwiseDisjoint hj') hy hm
      rw [contract_of_not_mem (P := P) hx', contract_of_not_mem (P := P) hy',
        special_quotient_adj_iff (P := P) (i0 := i0)]
      constructor
      · rintro ⟨_, hr⟩
        exact hr x (by simp [specialPartition, specialBlock]) y (by simp [specialPartition, specialBlock])
      · intro hxy
        refine ⟨fun h => by
          have hxy : x = y := congrArg Subtype.val (Option.some.inj h)
          exact Finset.disjoint_left.mp (P.pairwiseDisjoint hjj') hx (hxy ▸ hy), ?_⟩
        intro a ha b hb
        have ha' : a = x := by simpa [specialBlock] using ha
        have hb' : b = y := by simpa [specialBlock] using hb
        cases ha'
        cases hb'
        exact hxy


/-- The partition of the quotient of the special partition induced by the original partition. -/
noncomputable def quotientPartition (i0 : ι) :
    HomPartition (P.specialPartition i0).quotient ι where
  block := P.quotientBlock i0
  nonempty := by
    intro j
    obtain ⟨x, hx⟩ := P.nonempty j
    exact ⟨P.contract i0 x, contract_mem_of_mem (P := P) hx⟩
  pairwiseDisjoint := by
    intro j j' hjj'
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨x, hx, rfl⟩ :=
      (mem_quotientBlock (P := P) (i0 := i0) (j := j) (u := u)).mp hu
    obtain ⟨y, hy, hxy⟩ :=
      (mem_quotientBlock (P := P) (i0 := i0) (j := j') (u := P.contract i0 x)).mp hu'
    by_cases hj : j = i0
    · have hx0 : P.contract i0 x = none := contract_of_mem (P := P) (hj ▸ hx)
      have hy0 : y ∈ P.block i0 := (contract_eq_none (P := P)).mp (hxy.trans hx0)
      exact Finset.disjoint_left.mp (P.pairwiseDisjoint (Ne.symm hjj')) hy (hj ▸ hy0)
    · by_cases hj' : j' = i0
      · have hy0 : P.contract i0 y = none := contract_of_mem (P := P) (hj' ▸ hy)
        have hx0 : x ∈ P.block i0 := (contract_eq_none (P := P)).mp (hxy.symm.trans hy0)
        exact Finset.disjoint_left.mp (P.pairwiseDisjoint hjj') hx (hj' ▸ hx0)
      · have hx' : x ∉ P.block i0 := fun hm =>
          Finset.disjoint_left.mp (P.pairwiseDisjoint hj) hx hm
        have hy' : y ∉ P.block i0 := fun hm =>
          Finset.disjoint_left.mp (P.pairwiseDisjoint hj') hy hm
        rw [contract_of_not_mem (P := P) hx', contract_of_not_mem (P := P) hy'] at hxy
        have hxy' : x = y := (congrArg Subtype.val (Option.some.inj hxy)).symm
        exact Finset.disjoint_left.mp (P.pairwiseDisjoint hjj') hx (hxy' ▸ hy)
  cover := by
    intro u
    cases u with
    | none =>
      obtain ⟨x, hx⟩ := P.nonempty i0
      refine ⟨i0, ?_⟩
      have hmem := contract_mem_of_mem (P := P) (i0 := i0) (j := i0) hx
      rwa [contract_of_mem (P := P) hx] at hmem
    | some v =>
      obtain ⟨j, hj⟩ := P.cover v.1
      have hji : j ≠ i0 := fun h => v.2 (h ▸ hj)
      refine ⟨j, ?_⟩
      have hmem := contract_mem_of_mem (P := P) (i0 := i0) (j := j) hj
      rwa [contract_of_not_mem (P := P) v.2] at hmem
  homogeneous := by
    intro j j' hjj'
    rcases P.homogeneous j j' hjj' with hall | hnone
    · left
      intro u hu v hv
      obtain ⟨x, hx, rfl⟩ :=
        (mem_quotientBlock (P := P) (i0 := i0) (j := j) (u := u)).mp hu
      obtain ⟨y, hy, rfl⟩ :=
        (mem_quotientBlock (P := P) (i0 := i0) (j := j') (u := v)).mp hv
      exact (special_quotient_adj (P := P) hjj' x hx y hy).mpr (hall x hx y hy)
    · right
      intro u hu v hv
      obtain ⟨x, hx, rfl⟩ :=
        (mem_quotientBlock (P := P) (i0 := i0) (j := j) (u := u)).mp hu
      obtain ⟨y, hy, rfl⟩ :=
        (mem_quotientBlock (P := P) (i0 := i0) (j := j') (u := v)).mp hv
      exact fun h => hnone x hx y hy ((special_quotient_adj (P := P) hjj' x hx y hy).mp h)

@[simp] lemma quotientPartition_block (i0 : ι) (i : ι) :
    (P.quotientPartition i0).block i = P.quotientBlock i0 i := rfl

lemma quotientBlock_adj_iff {i0 j j' : ι} (hjj' : j ≠ j') :
    (∀ u ∈ P.quotientBlock i0 j, ∀ v ∈ P.quotientBlock i0 j',
        (P.specialPartition i0).quotient.Adj u v) ↔
      (∀ x ∈ P.block j, ∀ y ∈ P.block j', G.Adj x y) := by
  constructor
  · intro h x hx y hy
    exact (special_quotient_adj (P := P) hjj' x hx y hy).mp
      (h (P.contract i0 x) (contract_mem_of_mem (P := P) hx)
         (P.contract i0 y) (contract_mem_of_mem (P := P) hy))
  · intro h u hu v hv
    obtain ⟨x, hx, rfl⟩ :=
      (mem_quotientBlock (P := P) (i0 := i0) (j := j) (u := u)).mp hu
    obtain ⟨y, hy, rfl⟩ :=
      (mem_quotientBlock (P := P) (i0 := i0) (j := j') (u := v)).mp hv
    exact (special_quotient_adj (P := P) hjj' x hx y hy).mpr (h x hx y hy)

lemma quotientPartition_adj_iff (i0 j j' : ι) :
    (P.quotientPartition i0).quotient.Adj j j' ↔ P.quotient.Adj j j' := by
  classical
  by_cases hjj' : j = j'
  · subst hjj'
    simp [HomPartition.quotient, SimpleGraph.fromRel_adj]
  · have h1 := quotientBlock_adj_iff (P := P) (i0 := i0) hjj'
    have h2 := quotientBlock_adj_iff (P := P) (i0 := i0) (Ne.symm hjj')
    simp only [HomPartition.quotient, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, hr | hr⟩
      · exact ⟨hjj', Or.inl (h1.mp hr)⟩
      · exact ⟨hjj', Or.inr (h2.mp hr)⟩
    · rintro ⟨_, hr | hr⟩
      · exact ⟨hjj', Or.inl (h1.mpr hr)⟩
      · exact ⟨hjj', Or.inr (h2.mpr hr)⟩

/-- The quotient of the induced partition is isomorphic to the original quotient. -/
noncomputable def quotientPartitionIso (i0 : ι) :
    (P.quotientPartition i0).quotient ≃g P.quotient where
  toEquiv := Equiv.refl ι
  map_rel_iff' := by
    intro j j'
    exact (quotientPartition_adj_iff (P := P) (i0 := i0) j j').symm


lemma special_quotient_adj_same {i0 j : ι} (hji : j ≠ i0) {x y : V}
    (hx : x ∈ P.block j) (hy : y ∈ P.block j) :
    (P.specialPartition i0).quotient.Adj (P.contract i0 x) (P.contract i0 y) ↔ G.Adj x y := by
  classical
  have hx' : x ∉ P.block i0 := fun hm =>
    Finset.disjoint_left.mp (P.pairwiseDisjoint hji) hx hm
  have hy' : y ∉ P.block i0 := fun hm =>
    Finset.disjoint_left.mp (P.pairwiseDisjoint hji) hy hm
  rw [contract_of_not_mem (P := P) hx', contract_of_not_mem (P := P) hy',
    special_quotient_adj_iff (P := P) (i0 := i0)]
  constructor
  · rintro ⟨_, hr⟩
    exact hr x (by simp [specialPartition, specialBlock]) y (by simp [specialPartition, specialBlock])
  · intro hxy
    refine ⟨?_, ?_⟩
    · intro h
      have hxy' : x = y := congrArg Subtype.val (Option.some.inj h)
      exact G.irrefl (hxy' ▸ hxy)
    · intro a ha b hb
      have ha' : a = x := by simpa [specialPartition, specialBlock] using ha
      have hb' : b = y := by simpa [specialPartition, specialBlock] using hb
      cases ha'
      cases hb'
      exact hxy

/-- The vertices of the `i`-th block of the quotient partition correspond to the vertices of the
`i`-th block of the original partition. -/
noncomputable def blockEquiv (i0 i : ι) (h : i ≠ i0) :
    (P.block i) ≃ (P.quotientBlock i0 i) :=
  Equiv.ofBijective
    (fun x : P.block i => ⟨P.contract i0 x.1, contract_mem_of_mem (P := P) x.2⟩)
    ⟨fun x y hxy =>
        Subtype.ext (contract_inj_on (P := P) h x.2 y.2 (congrArg Subtype.val hxy)),
     fun u => by
       obtain ⟨x, hx, hxu⟩ :=
         (mem_quotientBlock (P := P) (i0 := i0) (j := i) (u := u.1)).mp u.2
       exact ⟨⟨x, hx⟩, Subtype.ext hxu⟩⟩

/-- The induced subgraph on the `i`-th block of the quotient partition is isomorphic to the
induced subgraph on the `i`-th block of the original partition. -/
noncomputable def blockIso (i0 i : ι) (h : i ≠ i0) :
    (G.induce (P.block i : Set V)) ≃g
      ((P.specialPartition i0).quotient.induce
        (P.quotientBlock i0 i : Set (P.specialIndex i0))) where
  toEquiv := blockEquiv (P := P) i0 i h
  map_rel_iff' := by
    intro x y
    exact special_quotient_adj_same (P := P) h x.2 y.2


end HomPartition

lemma card_specialIndex {V : Type} [Fintype V] {ι : Type} {G : SimpleGraph V}
    (P : HomPartition G ι) (i0 : ι) :
    Fintype.card (P.specialIndex i0) = Fintype.card V - (P.block i0).card + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]

lemma card_specialIndex_lt {V : Type} [Fintype V] {ι : Type} {G : SimpleGraph V}
    (P : HomPartition G ι) (i0 : ι) (h : 2 ≤ (P.block i0).card) :
    Fintype.card (P.specialIndex i0) < Fintype.card V := by
  rw [card_specialIndex]
  have hle : (P.block i0).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

end SpecialPartition

theorem substitution_aux (n : ℕ) :
    ∀ (V : Type) [Fintype V], Fintype.card V = n →
    ∀ (ι : Type) [Fintype ι] (G : SimpleGraph V) (P : HomPartition G ι),
    ErdosHajnalConjectureFor P.quotient →
    (∀ i : ι, ErdosHajnalConjectureFor (G.induce (P.block i : Set V))) →
    ErdosHajnalConjectureFor G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ hV ι _ G P hQ hB
    classical
    by_cases hne : Nonempty V
    · have hι : Nonempty ι := by
        obtain ⟨v⟩ := hne
        obtain ⟨i, _⟩ := P.cover v
        exact ⟨i⟩
      by_cases hex : ∃ i : ι, 2 ≤ (P.block i).card
      · obtain ⟨i0, hi0⟩ := hex
        have hcard : Fintype.card (P.specialIndex i0) < n := by
          rw [← hV]
          exact card_specialIndex_lt P i0 hi0
        have hQ' : ErdosHajnalConjectureFor (P.specialPartition i0).quotient := by
          refine ih (Fintype.card (P.specialIndex i0)) hcard (P.specialIndex i0) rfl ι
            (P.specialPartition i0).quotient (P.quotientPartition i0) ?_ ?_
          · exact (eh_of_iso (P.quotientPartitionIso i0)).mpr hQ
          · intro i
            by_cases hi : i = i0
            · rw [hi]
              rw [HomPartition.quotientPartition_block, HomPartition.quotientBlock_self (P := P) i0]
              apply eh_of_card_le_one
              simp
            · exact (eh_of_iso (P.blockIso i0 i hi)).mp (hB i)
        have hone : ∀ i : P.specialIndex i0,
            i ≠ none → ((P.specialPartition i0).block i).card = 1 := by
          intro i hi
          cases i with
          | none => exact absurd rfl hi
          | some x => simp [HomPartition.specialPartition, HomPartition.specialBlock]
        have hblocks : ∀ i : P.specialIndex i0,
            ErdosHajnalConjectureFor
              (G.induce ((P.specialPartition i0).block i : Set V)) := by
          intro i
          cases i with
          | none => exact hB i0
          | some x =>
            haveI : Subsingleton
                ↥((P.specialPartition i0).block (some x) : Set V) :=
              Set.Subsingleton.coe_sort (by
                rw [show ((P.specialPartition i0).block (some x) : Set V) = {x.1} by
                  simp [HomPartition.specialPartition, HomPartition.specialBlock]]
                exact Set.subsingleton_singleton)
            exact eh_of_subsingleton _
        exact substitution_one_block (P := P.specialPartition i0) G none hone hQ' hblocks
      · push_neg at hex
        obtain ⟨i0⟩ := hι
        refine substitution_one_block (P := P) G i0 ?_ hQ hB
        intro i _
        have hpos : 0 < (P.block i).card := Finset.card_pos.mpr (P.nonempty i)
        have hlt : (P.block i).card < 2 := hex i
        omega
    · haveI : IsEmpty V := not_nonempty_iff.mp hne
      refine ⟨1, one_pos, ?_⟩
      intro W _ X hX
      exact absurd SimpleGraph.IsIndContained.of_isEmpty hX

/-- The Erdős–Hajnal property is closed under substitution (internal form). -/
theorem substitution_of_homPartition {V ι : Type} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (P : HomPartition G ι) :
    ErdosHajnalConjectureFor P.quotient →
    (∀ i : ι, ErdosHajnalConjectureFor (G.induce (P.block i : Set V))) →
    ErdosHajnalConjectureFor G :=
  substitution_aux (Fintype.card V) V rfl ι G P

end ErdosHajnal

/-- The Erdős–Hajnal property is closed under substitution. -/
theorem solution {V ι : Type} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (P : HomPartition G ι) :
    ErdosHajnalConjectureFor P.quotient →
    (∀ i : ι, ErdosHajnalConjectureFor (G.induce (P.block i : Set V))) →
    ErdosHajnalConjectureFor G :=
  ErdosHajnal.substitution_of_homPartition G P
