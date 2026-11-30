-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.dense_uniform_hypergraph_packing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:30:41.138897+00:00
-- url     : https://prove2.me/submissions/f38b771b-56fa-4645-8643-0ea5126414ff

import Theorems.hex_b9.hex_64.Thm_HSElemKernel_packing_eq_1
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TeacherRunPackingCombinatorics
open scoped BigOperators

theorem packing_or_small_hit {α : Type*} [DecidableEq α]
    (U : Finset α) (k a : ℕ) (hk : 0<k) (bad : Finset α→Prop) :
    (∃F : Finset (Finset α),(F : Set (Finset α)).PairwiseDisjoint id ∧
      (∀V∈F,V⊆U ∧ V.card=k ∧ bad V) ∧ a≤F.card) ∨
    ∃B : Finset α,B⊆U ∧ B.card≤k*a ∧
      ∀V⊆U,V.card=k → bad V → (V∩B).Nonempty := by
  classical
  let n := Fintype.card {x : α // x∈U}
  let e : {x : α // x∈U} ≃ Fin n := Fintype.equivFin _
  let dec : Fin n ↪ α := ⟨fun j=>(e.symm j).val,by
    intro j l h
    exact e.symm.injective (Subtype.ext h)⟩
  have hdec : ∀j,dec j∈U := fun j=>(e.symm j).property
  have represent : ∀V⊆U,∃s : Finset (Fin n),s.map dec=V := by
    intro V hVU
    let s := Finset.univ.filter fun j=>dec j∈V
    refine ⟨s,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hj).2
    · intro hx
      let j := e ⟨x,hVU hx⟩
      have hj : dec j=x := by
        change (e.symm (e ⟨x,hVU hx⟩)).val=x
        simp only [Equiv.symm_apply_apply]
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [hj]⟩,hj⟩
  let S := (Finset.univ.powersetCard k).filter fun s : Finset (Fin n)=>bad (s.map dec)
  have hS : ∀s∈S,s.card=k ∧ bad (s.map dec) := by
    intro s hs
    exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2,(Finset.mem_filter.mp hs).2⟩
  let A : Finset (Finset (Finset (Fin n))) :=
    S.powerset.filter fun P : Finset (Finset (Fin n))=>(P : Set (Finset (Fin n))).PairwiseDisjoint id
  have hA : A.Nonempty := ⟨∅,by simp [A]⟩
  obtain ⟨P,hPA,hmax⟩ := A.exists_max_image Finset.card hA
  have hPS : P⊆S := Finset.mem_powerset.mp (Finset.mem_filter.mp hPA).1
  have hd : (P : Set (Finset (Fin n))).PairwiseDisjoint id := (Finset.mem_filter.mp hPA).2
  let emb : Finset (Fin n) ↪ Finset α := ⟨Finset.map dec,Finset.map_injective dec⟩
  by_cases hbig : a≤P.card
  · left
    refine ⟨P.map emb,?_,?_,by simpa using hbig⟩
    · intro V hV T hT hVT
      obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hV
      obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hT
      exact (Finset.disjoint_map dec).mpr (hd hs ht (fun he=>hVT (congrArg (Finset.map dec) he)))
    · intro V hV
      obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hV
      refine ⟨?_,?_,(hS s (hPS hs)).2⟩
      · intro x hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
        exact hdec j
      · change (s.map dec).card=k
        simpa using (hS s (hPS hs)).1
  · right
    let I : HSElemKernel.HSInstance := ⟨n,S,0⟩
    have hI : HSElemKernel.IsDHS k I := fun s hs=>(hS s hs).1.le
    have hmaximal : ∀P' : Finset (Finset (Fin n)),P⊆P' → P'⊆S →
        (P' : Set (Finset (Fin n))).PairwiseDisjoint id → P'=P := by
      intro P' hPP' hP'S hd'
      have hmem : P'∈A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP'S,hd'⟩
      exact (Finset.eq_of_subset_of_card_le hPP' (hmax P' hmem)).symm
    have hpack := HSElemKernel.packing_eq_1 k I hI P hPS hd hmaximal
    have hnil : (∅ : Finset (Fin n))∉I.S := by
      intro hh
      have he := (hS ∅ hh).1
      simp only [Finset.card_empty] at he
      omega
    let B := (P.biUnion id).map dec
    refine ⟨B,?_,?_,?_⟩
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
      exact hdec j
    · change ((P.biUnion id).map dec).card≤k*a
      rw [Finset.card_map]
      exact hpack.2.1.trans (Nat.mul_le_mul_left k (Nat.le_of_lt (Nat.lt_of_not_ge hbig)))
    · intro V hVU hVk hbad
      obtain ⟨s,he⟩ := represent V hVU
      have hsc : s.card=k := by simpa only [←he,Finset.card_map] using hVk
      have hs : s∈I.S := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hsc⟩,by rwa [he]⟩
      obtain ⟨j,hj⟩ := hpack.2.2.1 hnil s hs
      obtain ⟨hjs,hjB⟩ := Finset.mem_inter.mp hj
      refine ⟨dec j,Finset.mem_inter.mpr ⟨?_,Finset.mem_map.mpr ⟨j,hjB,rfl⟩⟩⟩
      rw [←he]
      exact Finset.mem_map.mpr ⟨j,hjs,rfl⟩

theorem pairwise_disjoint_hit_card {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (B : Finset α)
    (hd : (F : Set (Finset α)).PairwiseDisjoint id)
    (hhit : ∀V∈F,(V∩B).Nonempty) : F.card≤B.card := by
  classical
  let g : F→B := fun V=>⟨Classical.choose (hhit V V.property),
    (Finset.mem_inter.mp (Classical.choose_spec (hhit V V.property))).2⟩
  have hg : Function.Injective g := by
    intro V T he
    apply Subtype.ext
    by_contra hne
    have hdis := hd V.property T.property hne
    have hVm : (g V).val∈V.val := (Finset.mem_inter.mp (Classical.choose_spec (hhit V V.property))).1
    have hTm : (g T).val∈T.val := (Finset.mem_inter.mp (Classical.choose_spec (hhit T T.property))).1
    have heval := congrArg Subtype.val he
    exact (Finset.disjoint_left.mp hdis) hVm (by rw [heval];exact hTm)
  exact Finset.card_le_card_of_injective (f:=g) hg
end StudentTeacher976.Adaptivity.TeacherRunPackingCombinatorics
end

section
set_option autoImplicit false
open scoped BigOperators Classical
namespace StudentTeacher976.Adaptivity.DenseTeacherRunPacking

private theorem hit_count {α : Type*} [DecidableEq α]
    (U B : Finset α) (k : ℕ) (hk : 0 < k) (hBU : B ⊆ U)
    (bad : Finset α → Prop) [DecidablePred bad]
    (hhit : ∀ V ⊆ U, V.card = k → bad V → (V ∩ B).Nonempty) :
    ((U.powersetCard k).filter bad).card ≤ B.card*(U.card-1).choose (k-1) := by
  classical
  let H := (U.powersetCard k).filter bad
  let I := fun x => (U.powersetCard k).filter fun V => x ∈ V
  have hsub : H ⊆ B.biUnion I := by
    intro V hV
    obtain ⟨hVpower,hbad⟩ := Finset.mem_filter.mp hV
    obtain ⟨hVU,hVk⟩ := Finset.mem_powersetCard.mp hVpower
    obtain ⟨x,hx⟩ := hhit V hVU hVk hbad
    obtain ⟨hxV,hxB⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_biUnion.mpr ⟨x,hxB,Finset.mem_filter.mpr ⟨hVpower,hxV⟩⟩
  have hI : ∀ x ∈ B, (I x).card = (U.card-1).choose (k-1) := by
    intro x hx
    have he := Finset.card_filter_powersetCard_subset ({x} : Finset α) U k
      (by simpa using hBU hx) (by simpa using Nat.succ_le_of_lt hk)
    simpa only [I,Finset.card_singleton,Finset.singleton_subset_iff] using he
  calc
    H.card ≤ (B.biUnion I).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ B, (I x).card := Finset.card_biUnion_le
    _ = _ := by simp only [Finset.sum_congr rfl hI,Finset.sum_const,Nat.nsmul_eq_mul]

/-- More than half of all k-sets being bad forces a quantitative disjoint packing. -/
theorem packing {α : Type*} [DecidableEq α] (U : Finset α) (k a : ℕ)
    (hk : 0 < k) (hku : k ≤ U.card) (bad : Finset α → Prop) [DecidablePred bad]
    (hdense : U.card.choose k < 2*((U.powersetCard k).filter bad).card)
    (hsize : 2*k^2*a ≤ U.card) :
    ∃ F : Finset (Finset α), (F : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ V ∈ F, V ⊆ U ∧ V.card = k ∧ bad V) ∧ a ≤ F.card := by
  classical
  rcases TeacherRunPackingCombinatorics.packing_or_small_hit U k a hk bad with hp | ⟨B,hBU,hB,hhit⟩
  · exact hp
  · have hcount := hit_count U B k hk hBU bad hhit
    have hN : 0 < U.card := hk.trans_le hku
    have hid : U.card.choose k*k = U.card*(U.card-1).choose (k-1) := by
      have he := Nat.add_one_mul_choose_eq (U.card-1) (k-1)
      simpa only [Nat.sub_add_cancel hN,Nat.sub_add_cancel hk] using he.symm
    have hu : 2*((U.powersetCard k).filter bad).card*k ≤ U.card.choose k*k := by
      calc
        _ ≤ 2*(B.card*(U.card-1).choose (k-1))*k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hcount)
        _ ≤ 2*((k*a)*(U.card-1).choose (k-1))*k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hB))
        _ = (2*k^2*a)*(U.card-1).choose (k-1) := by ring
        _ ≤ U.card*(U.card-1).choose (k-1) := Nat.mul_le_mul_right _ hsize
        _ = _ := hid.symm
    exact False.elim ((Nat.not_lt_of_ge hu) (Nat.mul_lt_mul_of_pos_right hdense hk))
end StudentTeacher976.Adaptivity.DenseTeacherRunPacking
end

section
open StudentTeacher976.Adaptivity
open scoped Classical
theorem solution {α : Type*} [DecidableEq α] (U : Finset α) (k a : ℕ)
    (hk : 0 < k) (hku : k ≤ U.card) (bad : Finset α → Prop) [DecidablePred bad]
    (hdense : U.card.choose k < 2*((U.powersetCard k).filter bad).card)
    (hsize : 2*k^2*a ≤ U.card) :
    ∃ F : Finset (Finset α), (F : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ V ∈ F, V ⊆ U ∧ V.card = k ∧ bad V) ∧ a ≤ F.card := DenseTeacherRunPacking.packing U k a hk hku bad hdense hsize
end
