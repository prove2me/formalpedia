-- Prove2me | solution 1 for QuasiKernelBounds.smallBoundOfOverlap
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-17T13:56:04.68429+00:00
-- url     : https://prove2.me/submissions/a14cdde1-de1c-4f91-b1cb-555cb8751f0d

import Definitions.hex_20.hex_a2.Def_QuasiKernelOverlap
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

set_option autoImplicit false

/- SPDX-License-Identifier: Apache-2.0
   Conditional quasi-kernel bounds under bounded overlap.
   The proof derives the eligible-vertex estimate before passing
   to the covering family. It imports no open theorem. -/

/- Basic -/

/- Adapted from the Apache-2.0 project quasi-kernel-bounds-lean,
   KernelBasics, KernelExchange and CoveringStructure. Adjusted imports,
   statements and dependencies for the finite overlap environment. -/


namespace QuasiKernelBounds

open BorelGraphMission

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
@[simp] theorem mem_closedOut (D : Digraph V) (S : Finset V) (y : V) :
    y ∈ closedOut D S ↔ y ∈ S ∨ ∃ x ∈ S, D.Arc x y := by
  classical
  simp [closedOut]

omit [DecidableEq V] in
theorem subset_closedOut (D : Digraph V) (S : Finset V) : S ⊆ closedOut D S :=
  fun _ hx => (mem_closedOut D S _).mpr (Or.inl hx)

omit [DecidableEq V] in
theorem closedOut_mono (D : Digraph V) {S T : Finset V} (hST : S ⊆ T) :
    closedOut D S ⊆ closedOut D T := by
  intro y hy
  rw [mem_closedOut] at hy ⊢
  exact hy.imp (fun h => hST h) (fun ⟨x, hx, hxy⟩ => ⟨x, hST hx, hxy⟩)

abbrev subtypeEmbedding (P : V → Prop) : Subtype P ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

omit [DecidableEq V] in
theorem closedOut_induce_map (D : Digraph V) (P : Set V) [DecidablePred (· ∈ P)]
    (T : Finset P) :
    (closedOut (D.induce P) T).map (subtypeEmbedding (· ∈ P)) ⊆
      closedOut D (T.map (subtypeEmbedding (· ∈ P))) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  rcases (mem_closedOut _ _ _).mp hz with hz | ⟨x,hx,hxz⟩
  · exact subset_closedOut _ _ (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
  · exact (mem_closedOut _ _ _).mpr (Or.inr ⟨x, Finset.mem_map.mpr ⟨x,hx,rfl⟩, hxz⟩)

theorem liftQuasiKernel (D : Digraph V) (I : Finset V)
    (hI : D.IsIndependent (I : Set V)) (T : Finset {x : V // x ∉ closedOut D I})
    (hT : OutwardQuasiKernel (D.induce {x | x ∉ closedOut D I}) T) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
      T.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Q ∧ I ⊆ closedOut D Q := by
  let R : Set V := {x | x ∉ closedOut D I}
  let emb := subtypeEmbedding (· ∈ R)
  let U := T.map emb
  let Q := U ∪ (I \ closedOut D U)
  have hU : U ⊆ Q := Finset.subset_union_left
  have hUI (x : V) (hx : x ∈ U) : x ∉ closedOut D I := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    exact z.property
  have hCover : I ⊆ closedOut D Q := by
    intro x hx
    by_cases h : x ∈ closedOut D U
    · exact closedOut_mono _ hU h
    · exact subset_closedOut _ _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩))
  have hi : D.IsIndependent (Q : Set V) := by
    intro x y hx hy hxy
    change x ∈ Q at hx
    change y ∈ Q at hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact hT.1 ha hb hxy
    · exact (Finset.mem_sdiff.mp hy).2 ((mem_closedOut _ _ _).mpr (Or.inr ⟨x,hx,hxy⟩))
    · exact hUI y hy ((mem_closedOut _ _ _).mpr (Or.inr ⟨x,(Finset.mem_sdiff.mp hx).1,hxy⟩))
    · exact hI (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  refine ⟨Q, ⟨hi, fun y => ?_⟩, hU, hCover⟩
  by_cases hy : y ∈ closedOut D I
  · exact closedOut_mono D hCover hy
  · let z : R := ⟨y,hy⟩
    have hz := hT.2 z
    have h1 := closedOut_induce_map D R (closedOut (D.induce R) T)
      (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
    have h2 := closedOut_induce_map D R T
    exact closedOut_mono D (h2.trans (closedOut_mono D hU)) h1

theorem complement_closedOut_card (D : Digraph V) (I : Finset V) :
    Fintype.card {x : V // x ∉ closedOut D I} = (closedOut D I)ᶜ.card := by
  exact Fintype.card_of_subtype _ (fun x => Finset.mem_compl)

theorem existsOutwardQuasiKernel (D : Digraph V) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ E : Digraph W, ∃ Q : Finset W, OutwardQuasiKernel E Q from h _ V rfl D
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ hn E
    by_cases hW : Nonempty W
    · obtain ⟨x⟩ := hW
      let I : Finset W := {x}
      have hIndependent : E.IsIndependent (I : Set W) := by
        intro a b ha hb
        have hax : a = x := Finset.mem_singleton.mp ha
        have hbx : b = x := Finset.mem_singleton.mp hb
        rw [hax,hbx]
        exact E.loopless x
      let R := {y : W // y ∉ closedOut E I}
      have hR : Fintype.card R < n := by
        rw [← hn, complement_closedOut_card]
        exact (Finset.card_compl_lt_iff_nonempty _).mpr ⟨x, subset_closedOut _ _ (by simp [I])⟩
      obtain ⟨T,hT⟩ := ih _ hR R rfl (E.induce {y | y ∉ closedOut E I})
      obtain ⟨Q,hQ,_,_⟩ := liftQuasiKernel E I hIndependent T hT
      exact ⟨Q,hQ⟩
    · let : IsEmpty W := not_nonempty_iff.mp hW
      exact ⟨∅, (fun {x} => isEmptyElim x), isEmptyElim⟩

end QuasiKernelBounds


namespace QuasiKernelBounds

open BorelGraphMission
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A minimum quasi-kernel exists in a finite digraph. -/
theorem exists_minimum_quasiKernel (D : Digraph V) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
      ∀ T : Finset V, OutwardQuasiKernel D T → Q.card ≤ T.card := by
  classical
  let candidates := (Finset.univ : Finset V).powerset.filter (OutwardQuasiKernel D)
  obtain ⟨T,hT⟩ := existsOutwardQuasiKernel D
  have hne : candidates.Nonempty := ⟨T, by simp [candidates,hT]⟩
  obtain ⟨Q,hQ,hMin⟩ := candidates.exists_min_image Finset.card hne
  exact ⟨Q,(Finset.mem_filter.mp hQ).2,fun R hR => hMin R (by simp [candidates,hR])⟩

omit [DecidableEq V] in
private theorem twice_mono (D : Digraph V) {P Q : Finset V} (hPQ : P ⊆ Q) :
    closedOut D (closedOut D P) ⊆ closedOut D (closedOut D Q) :=
  closedOut_mono D (closedOut_mono D hPQ)

/-- Compare the cardinality of a smallest quasi-kernel with a covering family
on the induced subgraph of vertices at distance two. -/
theorem minimumKernel_exchange (D : Digraph V) (hSource : SourceFree D)
    (Q : Finset V) (hQ : OutwardQuasiKernel D Q)
    (hMin : ∀ T : Finset V, OutwardQuasiKernel D T → Q.card ≤ T.card)
    (t : ℕ) (T : Fin t → Finset {x : V // x ∉ closedOut D Q})
    (hT : ∀ i, OutwardQuasiKernel (D.induce {x | x ∉ closedOut D Q}) (T i))
    (hCover : ∀ x : {x : V // x ∉ closedOut D Q},
      ∃ i, x ∈ closedOut (D.induce {x | x ∉ closedOut D Q}) (T i)) :
    Fintype.card V ≤ 2 * (Fintype.card V - Q.card) + (Fintype.card V - Q.card) * t := by
  classical
  let A := closedOut D Q \ Q
  let F : Set V := {x | x ∉ closedOut D Q}
  let e := subtypeEmbedding (· ∈ F)
  let j := Fintype.card V - Q.card
  have hPredA (x : A) : ∃ q ∈ Q, D.Arc q x.val := by
    rcases (mem_closedOut _ _ _).mp (Finset.mem_sdiff.mp x.property).1 with h | h
    · exact ((Finset.mem_sdiff.mp x.property).2 h).elim
    · exact h
  choose pred hPredQ hPredArc using hPredA
  let Q₁ : Finset V := Finset.univ.image pred
  let Q₂ := Q \ Q₁
  have hQ₁Q : Q₁ ⊆ Q := by
    intro q hq
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
    exact hPredQ x
  have hAcard : A.card ≤ j := by
    exact Finset.card_le_card (t := Finset.univ \ Q) (fun _ hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hx).2⟩) |>.trans
        (by simp [j,Finset.card_sdiff_of_subset])
  have hQ₁card : Q₁.card ≤ j := calc
    _ ≤ Fintype.card A := Finset.card_image_le.trans_eq Finset.card_univ
    _ ≤ _ := by simpa only [Fintype.card_coe] using hAcard
  have hPart : Q₂.card + Q₁.card = Q.card := Finset.card_sdiff_add_card_eq_card hQ₁Q
  have hCoverA : A ⊆ closedOut D Q₁ := by
    intro x hx
    let a : A := ⟨x,hx⟩
    exact (mem_closedOut _ _ _).mpr
      (Or.inr ⟨pred a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, hPredArc a⟩)
  have hQFar {q x : V} (hq : q ∈ Q) (hx : x ∈ F) : ¬ D.Arc q x :=
    fun h => hx ((mem_closedOut _ _ _).mpr (Or.inr ⟨q,hq,h⟩))
  have hOutside (x : V) (hx : x ∉ Q) : x ∈ closedOut D (closedOut D Q₁) := by
    by_cases h : x ∈ closedOut D Q
    · exact subset_closedOut _ _ (hCoverA (Finset.mem_sdiff.mpr ⟨h,hx⟩))
    · rcases (mem_closedOut _ _ _).mp (hQ.2 x) with hx' | ⟨y,hy,hyx⟩
      · exact (h hx').elim
      · have hyn : y ∉ Q := fun hyQ => hQFar hyQ h hyx
        exact (mem_closedOut _ _ _).mpr (Or.inr ⟨y,
          hCoverA (Finset.mem_sdiff.mpr ⟨hy,hyn⟩), hyx⟩)
  have hPredFar (q : V) (hq : q ∈ Q₂) : ∃ x ∈ F, D.Arc x q := by
    obtain ⟨x,hxq⟩ := hSource q
    have hq' := (Finset.mem_sdiff.mp hq).1
    have hx : x ∉ Q := fun h => hQ.1 h hq' hxq
    refine ⟨x,?_ ,hxq⟩
    intro hxC
    let Q' := Q.erase q
    have hSub : Q₁ ⊆ Q' := by
      intro y hy
      exact Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hy),hQ₁Q hy⟩
    have hNew : OutwardQuasiKernel D Q' := by
      refine ⟨fun _ _ hy hz h => hQ.1 (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hz) h,
        fun y => ?_⟩
      by_cases hy : y ∈ Q
      · by_cases h : y = q
        · subst y
          exact (mem_closedOut _ _ _).mpr (Or.inr ⟨x,
            closedOut_mono D hSub (hCoverA (Finset.mem_sdiff.mpr ⟨hxC,hx⟩)),hxq⟩)
        · exact subset_closedOut _ _ (subset_closedOut _ _ (Finset.mem_erase.mpr ⟨h,hy⟩))
      · exact twice_mono D hSub (hOutside y hy)
    exact (not_lt_of_ge (hMin Q' hNew)) (Finset.card_erase_lt_of_mem hq')
  let R (i : Fin t) := (T i).map e
  let C (i : Fin t) := Q₂ ∩ closedOut D (closedOut D (R i))
  have hC (i : Fin t) : (C i).card ≤ (T i).card := by
    let R' := R i
    let C' := C i
    let S := R' ∪ ((Q₂ \ C') ∪ (Q₁ \ closedOut D R'))
    have hRsub : R' ⊆ S := Finset.subset_union_left
    have hQR : (Q₂ \ C') ∪ (Q₁ \ closedOut D R') ⊆ Q := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
      · exact hQ₁Q (Finset.mem_sdiff.mp hx).1
    have hI : D.IsIndependent (S : Set V) := by
      intro x y hx hy hxy
      change x ∈ S at hx
      change y ∈ S at hy
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
        exact (hT i).1 ha hb hxy
      · have hOne := (mem_closedOut D R' y).mpr (Or.inr ⟨x,hx,hxy⟩)
        rcases Finset.mem_union.mp hy with hy | hy
        · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mpr
            ⟨(Finset.mem_sdiff.mp hy).1,subset_closedOut _ _ hOne⟩)
        · exact (Finset.mem_sdiff.mp hy).2 hOne
      · obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
        exact hQFar (hQR hx) b.property hxy
      · exact hQ.1 (hQR hx) (hQR hy) hxy
    have hQ₁Cover : Q₁ ⊆ closedOut D S := by
      intro x hx
      by_cases h : x ∈ closedOut D R'
      · exact closedOut_mono D hRsub h
      · exact subset_closedOut _ _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)))
    have hReach : ∀ y : V, y ∈ closedOut D (closedOut D S) := by
      intro y
      by_cases hF : y ∈ F
      · let z : F := ⟨y,hF⟩
        have hz := (hT i).2 z
        have h1 := closedOut_induce_map D F (closedOut (D.induce F) (T i))
          (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
        have h2 := closedOut_induce_map D F (T i)
        exact closedOut_mono D (h2.trans (closedOut_mono D hRsub)) h1
      · by_cases hQy : y ∈ Q
        · by_cases hQ₁y : y ∈ Q₁
          · exact subset_closedOut _ _ (hQ₁Cover hQ₁y)
          · have h2 : y ∈ Q₂ := Finset.mem_sdiff.mpr ⟨hQy,hQ₁y⟩
            by_cases hCy : y ∈ C'
            · exact twice_mono D hRsub (Finset.mem_inter.mp hCy).2
            · exact subset_closedOut _ _ (subset_closedOut _ _
                (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h2,hCy⟩))))
        · have hyC : y ∈ closedOut D Q := not_not.mp hF
          exact closedOut_mono D hQ₁Cover (hCoverA (Finset.mem_sdiff.mpr ⟨hyC,hQy⟩))
    have hCount : S.card ≤ (T i).card + ((Q₂.card - C'.card) + Q₁.card) := by
      refine (Finset.card_union_le _ _).trans ?_
      have hClose := Finset.card_union_le (Q₂ \ C') (Q₁ \ closedOut D R')
      have hSdiff : (Q₂ \ C').card = Q₂.card - C'.card :=
        Finset.card_sdiff_of_subset Finset.inter_subset_left
      have hLe : (Q₁ \ closedOut D R').card ≤ Q₁.card := Finset.card_le_card Finset.sdiff_subset
      change R'.card + ((Q₂ \ C') ∪ (Q₁ \ closedOut D R')).card ≤ _
      have hR' : R'.card = (T i).card := Finset.card_map _
      rw [hR']
      exact Nat.add_le_add_left
        ((hClose.trans (Nat.add_le_add_left hLe _)).trans_eq (by rw [hSdiff])) _
    have hMin' := hMin S ⟨hI,hReach⟩
    have hSub : C'.card ≤ Q₂.card := Finset.card_le_card Finset.inter_subset_left
    change C'.card ≤ (T i).card
    have hJoin := hMin'.trans hCount
    omega
  have hCover₂ : Q₂ ⊆ Finset.univ.biUnion C := by
    intro q hq
    obtain ⟨x,hx,hxq⟩ := hPredFar q hq
    obtain ⟨i,hi⟩ := hCover ⟨x,hx⟩
    have hx' : x ∈ closedOut D (R i) :=
      closedOut_induce_map D F (T i) (Finset.mem_map.mpr ⟨⟨x,hx⟩,hi,rfl⟩)
    have hq' := (mem_closedOut _ _ _).mpr (Or.inr ⟨x,hx',hxq⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hq,hq'⟩⟩
  have hFcard : Fintype.card F ≤ j := by
    change Fintype.card {x : V // x ∉ closedOut D Q} ≤ j
    rw [complement_closedOut_card, Finset.card_compl]
    exact Nat.sub_le_sub_left (Finset.card_le_card (subset_closedOut D Q)) _
  have hQ₂card : Q₂.card ≤ j * t := by
    calc
      _ ≤ (Finset.univ.biUnion C).card := Finset.card_le_card hCover₂
      _ ≤ ∑ i, (C i).card := Finset.card_biUnion_le
      _ ≤ ∑ i, (T i).card := Finset.sum_le_sum fun i _ => hC i
      _ ≤ ∑ _i : Fin t, j :=
        Finset.sum_le_sum fun i _ => (Finset.card_le_univ (T i)).trans hFcard
      _ = _ := by simp [Nat.mul_comm]
  have hUpper : Q.card ≤ Fintype.card V := Finset.card_le_univ Q
  dsimp [j] at hQ₁card hQ₂card
  omega

end QuasiKernelBounds


namespace QuasiKernelBounds

open BorelGraphMission

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- All vertices that occur in at least one quasi-kernel. -/
noncomputable def eligibleVertices (D : Digraph V) : Finset V := by
  classical
  exact Finset.univ.filter (Eligible D)

omit [DecidableEq V] in
@[simp] theorem mem_eligibleVertices (D : Digraph V) (x : V) :
    x ∈ eligibleVertices D ↔ Eligible D x := by
  classical
  simp [eligibleVertices]

omit [DecidableEq V] in
theorem subset_eligibleVertices (D : Digraph V) (Q : Finset V) (hQ : OutwardQuasiKernel D Q) :
    Q ⊆ eligibleVertices D :=
  fun _ hx => (mem_eligibleVertices _ _).2 ⟨Q,hQ,hx⟩

omit [DecidableEq V] in
theorem quasiKernel_nonempty [Nonempty V] (D : Digraph V) (Q : Finset V)
    (hQ : OutwardQuasiKernel D Q) : Q.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty V›
  by_contra h
  have he : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have he' : closedOut D (∅ : Finset V) = ∅ := by
    ext y
    simp [mem_closedOut]
  have hx := hQ.2 x
  rw [he,he',he'] at hx
  exact Finset.notMem_empty x hx

theorem exists_max_eligible_coverage (D : Digraph V) :
    ∃ Q : Finset V, OutwardQuasiKernel D Q ∧
      ∀ T : Finset V, OutwardQuasiKernel D T →
        ((closedOut D T) ∩ eligibleVertices D).card ≤ ((closedOut D Q) ∩ eligibleVertices D).card := by
  classical
  let candidates := (Finset.univ : Finset V).powerset.filter (OutwardQuasiKernel D)
  obtain ⟨T,hT⟩ := existsOutwardQuasiKernel D
  have hne : candidates.Nonempty := ⟨T, by simp [candidates,hT]⟩
  obtain ⟨Q,hQ,hMax⟩ := candidates.exists_max_image
    (fun Q => ((closedOut D Q) ∩ eligibleVertices D).card) hne
  exact ⟨Q,(Finset.mem_filter.mp hQ).2,fun R hR => hMax R (by simp [candidates,hR])⟩

theorem eligible_residual_subset (D : Digraph V) (I : Finset V) (hI : D.IsIndependent (I : Set V)) :
    (eligibleVertices (D.induce {x | x ∉ closedOut D I})).map
        (subtypeEmbedding (fun x => x ∉ closedOut D I)) ⊆
      eligibleVertices D \ closedOut D I := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨T,hT,hyT⟩ := (mem_eligibleVertices _ _).mp hy
  obtain ⟨Q,hQ,hTQ,_⟩ := liftQuasiKernel D I hI T hT
  exact Finset.mem_sdiff.mpr
    ⟨subset_eligibleVertices D Q hQ (hTQ (Finset.mem_map.mpr ⟨y,hyT,rfl⟩)), y.property⟩

theorem eligible_residual_card_le (D : Digraph V) (I : Finset V)
    (hI : D.IsIndependent (I : Set V)) :
    (eligibleVertices (D.induce {x | x ∉ closedOut D I})).card ≤
      (eligibleVertices D).card - ((closedOut D I) ∩ eligibleVertices D).card := by
  have h := Finset.card_le_card (eligible_residual_subset D I hI)
  rw [Finset.card_map] at h
  have hDiff : eligibleVertices D \ closedOut D I =
      eligibleVertices D \ (closedOut D I ∩ eligibleVertices D) := by
    ext x
    simp [Finset.mem_sdiff]
  rw [hDiff,Finset.card_sdiff_of_subset Finset.inter_subset_right] at h
  exact h

/-- Every member is a quasi-kernel, and their closed out-neighborhoods cover the graph. -/
def IsCoveringFamily (D : Digraph V) {k : ℕ} (Q : Fin k → Finset V) : Prop :=
  (∀ i, OutwardQuasiKernel D (Q i)) ∧ ∀ x : V, ∃ i, x ∈ closedOut D (Q i)

end QuasiKernelBounds

/- Residual -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Work on subsets of one fixed vertex type, including the intermediate vertex
of every path of length two. -/
structure Inside (D : Digraph V) (S Q : Finset V) : Prop where
  sub : Q ⊆ S
  ind : D.IsIndependent (Q : Set V)
  reach : S ⊆ closedOut D (closedOut D Q ∩ S)

structure MaximalQ (D : Digraph V) (S Q : Finset V) : Prop extends Inside D S Q where
  back : ∀ x ∈ S, x ∉ closedOut D Q → ∃ y ∈ Q, D.Arc x y

/-- All the bookkeeping needed from a chain of pivots. -/
structure Below (D : Digraph V) (S J : Finset V) : Prop where
  sub : J ⊆ S
  lift : ∀ R, Inside D J R → ∃ Q, Inside D S Q ∧ R ⊆ Q

variable {D : Digraph V} {S Q I J K : Finset V}

theorem inside_univ : Inside D univ Q ↔ OutwardQuasiKernel D Q := by
  constructor
  · intro h
    exact ⟨h.ind,fun y => closedOut_mono D inter_subset_left (h.reach (mem_univ y))⟩
  · intro h
    refine ⟨subset_univ _,h.1,?_⟩
    rw [inter_univ]
    exact fun y _ => h.2 y

theorem Below.refl (D : Digraph V) (S : Finset V) : Below D S S :=
  ⟨Subset.rfl, fun R h => ⟨R,h,Subset.rfl⟩⟩

theorem Below.trans (h : Below D S J) (g : Below D J K) : Below D S K := by
  refine ⟨g.sub.trans h.sub,fun R hR => ?_⟩
  obtain ⟨Q,hQ,hrq⟩ := g.lift R hR
  obtain ⟨T,hT,hqt⟩ := h.lift Q hQ
  exact ⟨T,hT,hrq.trans hqt⟩

theorem lift_pivot (hi : I ⊆ S) (hind : D.IsIndependent (I : Set V))
    (hr : Inside D (S \ closedOut D I) Q) :
    ∃ K, Inside D S K ∧ Q ⊆ K ∧ I ⊆ closedOut D K := by
  let T := Q ∪ (I \ closedOut D Q)
  have hQ : Q ⊆ T := subset_union_left
  have hc : I ⊆ closedOut D T := by
    intro v hv
    by_cases hv' : v ∈ closedOut D Q
    · exact closedOut_mono _ hQ hv'
    exact subset_closedOut _ _ (mem_union_right _ (mem_sdiff.mpr ⟨hv,hv'⟩))
  refine ⟨T,⟨?_,?_,?_⟩,hQ,hc⟩
  · exact union_subset (hr.sub.trans sdiff_subset) (sdiff_subset.trans hi)
  · intro x y hx hy hxy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hr.ind hx hy hxy
    · exact (mem_sdiff.mp hy).2 ((mem_closedOut _ _ _).mpr (.inr ⟨x,hx,hxy⟩))
    · exact (mem_sdiff.mp (hr.sub hy)).2 ((mem_closedOut _ _ _).mpr
        (.inr ⟨x,(mem_sdiff.mp hx).1,hxy⟩))
    · exact hind (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hxy
  · intro x hx
    by_cases h : x ∈ closedOut D I
    · exact closedOut_mono _ (subset_inter hc hi) h
    exact closedOut_mono _ (inter_subset_inter (closedOut_mono D hQ) sdiff_subset)
      (hr.reach (mem_sdiff.mpr ⟨hx,h⟩))

theorem pivot (hi : I ⊆ S) (hind : D.IsIndependent (I : Set V)) :
    Below D S (S \ closedOut D I) := by
  refine ⟨sdiff_subset,fun R hR => ?_⟩
  obtain ⟨T,ht,hq,_⟩ := lift_pivot hi hind hR
  exact ⟨T,ht,hq⟩

omit [Fintype V] [DecidableEq V] in
theorem single_ind (D : Digraph V) (x : V) : D.IsIndependent (({x} : Finset V) : Set V) := by
  intro y z hy hz
  rw [show y=x from mem_singleton.mp hy,show z=x from mem_singleton.mp hz]
  exact D.loopless x

theorem exists_inside (D : Digraph V) (S : Finset V) : ∃ Q, Inside D S Q := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,empty_subset _,by simp [Digraph.IsIndependent],empty_subset _⟩
    have h := pivot (singleton_subset_iff.mpr hx) (single_ind D x)
    have hs : S \ closedOut D {x} ⊂ S := by
      refine ⟨sdiff_subset,fun h' => ?_⟩
      exact (mem_sdiff.mp (h' hx)).2 (subset_closedOut D _ (mem_singleton_self _))
    obtain ⟨Q,hQ⟩ := ih _ hs
    obtain ⟨K,hK,_⟩ := h.lift Q hQ
    exact ⟨K,hK⟩

theorem Inside.extend (h : Inside D S Q) :
    ∃ K, MaximalQ D S K ∧ Q ⊆ K := by
  classical
  let F := S.powerset.filter fun U => Inside D S U ∧ Q ⊆ U
  have hQ : Q ∈ F := mem_filter.mpr ⟨mem_powerset.mpr h.sub,h,Subset.rfl⟩
  obtain ⟨K,hK,hmax⟩ := F.exists_max_image card ⟨Q,hQ⟩
  obtain ⟨hk,hqk⟩ := (mem_filter.mp hK).2
  refine ⟨K,⟨hk,?_⟩,hqk⟩
  intro x hx hx'
  by_contra! hbad
  have hno : x ∉ K := fun h' => hx' (subset_closedOut _ _ h')
  have hplus : Inside D S (insert x K) := by
    refine ⟨insert_subset hx hk.sub,?_,hk.reach.trans (closedOut_mono _
      (inter_subset_inter (closedOut_mono D (subset_insert _ _)) Subset.rfl))⟩
    intro y z hy0 hz0 hyz
    rcases mem_insert.mp hy0 with rfl|hy <;> rcases mem_insert.mp hz0 with rfl|hz
    · exact D.loopless _ hyz
    · exact hbad _ hz hyz
    · exact hx' ((mem_closedOut _ _ _).mpr (.inr ⟨_,hy,hyz⟩))
    · exact hk.ind hy hz hyz
  have hm := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hplus.sub,hplus,hqk.trans (subset_insert x K)⟩)
  rw [card_insert_of_notMem hno] at hm
  omega

noncomputable def choices (D : Digraph V) (S : Finset V) : Finset (Finset V) := by
  classical
  exact S.powerset.filter (MaximalQ D S)

@[simp] theorem mem_choices : Q ∈ choices D S ↔ MaximalQ D S Q := by
  classical
  rw [choices,mem_filter,mem_powerset]
  exact and_iff_right_of_imp fun h => h.sub

theorem choices_nonempty (D : Digraph V) (S : Finset V) : (choices D S).Nonempty := by
  obtain ⟨Q,hQ⟩ := exists_inside D S
  obtain ⟨K,hK,_⟩ := hQ.extend
  exact ⟨K,mem_choices.mpr hK⟩

theorem Below.extend (h : Below D S J) (hq : Inside D J Q) :
    ∃ K ∈ choices D S, Q ⊆ K := by
  obtain ⟨U,hU,hu⟩ := h.lift _ hq
  obtain ⟨T,ht,ht'⟩ := hU.extend
  exact ⟨T,mem_choices.mpr ht,hu.trans ht'⟩

theorem Below.eligible (h : Below D univ J) (hq : Inside D J Q) :
    Q ⊆ eligibleVertices D := by
  obtain ⟨U,hU,hu⟩ := h.lift _ hq
  exact hu.trans (subset_eligibleVertices D U (inside_univ.mp hU))

theorem Below.count (h : Below D univ J) :
    (choices D J).card ≤ 2 ^ (eligibleVertices D).card := by
  rw [← card_powerset]
  exact card_le_card fun _ hh => mem_powerset.mpr (h.eligible (mem_choices.mp hh).toInside)

end QuasiKernelBounds.Overlap

/- Sparse -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

/-- A discrete replacement for the exponential estimate on a short block. -/
theorem pow_block (n : ℕ) (hn : 0 < n) :
    (1 + 2*n)^n ≤ 2 * (2*n)^n := by
  have aux (j : ℕ) (hj : j ≤ n) :
      (2*n-j) * (1+2*n)^j ≤ 2*n * (2*n)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh : (2*n-(j+1)) * (1+2*n) ≤ (2*n-j) * (2*n) := by
        have ha : 2*n-j = 2*n-(j+1)+1 := by omega
        rw [ha]
        have hle : 2*n-(j+1) ≤ 2*n := Nat.sub_le _ _
        linarith only [hle]
      rw [pow_succ,pow_succ]
      calc
        _ = ((2*n-(j+1)) * (1+2*n)) * (1+2*n)^j := by ring
        _ ≤ ((2*n-j) * (2*n)) * (1+2*n)^j := Nat.mul_le_mul_right _ hh
        _ = (2*n-j) * (1+2*n)^j * (2*n) := by ring
        _ ≤ (2*n * (2*n)^j) * (2*n) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = _ := by ring
  have h := aux n le_rfl
  rw [show 2*n-n=n by omega] at h
  apply Nat.le_of_mul_le_mul_left _ hn
  exact h.trans_eq (by ring)

theorem pow_blocks {n l u : ℕ} (hn : 0 < n) (hl : l ≤ n*u) :
    (1+2*n)^l ≤ 2^u * (2*n)^l := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*n)^(n*u-l) by positivity)
  calc
    _ ≤ (1+2*n)^l * (1+2*n)^(n*u-l) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    _ = ((1+2*n)^n)^u := by rw [← pow_add, Nat.add_sub_of_le hl, pow_mul]
    _ ≤ (2 * (2*n)^n)^u := Nat.pow_le_pow_left (pow_block n hn) _
    _ = _ := by
      rw [mul_pow,← pow_mul,mul_assoc,← pow_add,Nat.add_sub_of_le hl]

variable {V : Type} [DecidableEq V]

def sparse (S : Finset V) (u : ℕ) : Finset (Finset V) :=
  S.powerset.filter fun T => T.card ≤ u

omit [DecidableEq V] in
@[simp] theorem mem_sparse {S T : Finset V} {u : ℕ} :
    T ∈ sparse S u ↔ T ⊆ S ∧ T.card ≤ u := by simp [sparse]

/-- Count unions with at most u members using a weighted sum over the powerset. -/
theorem sparse_le {S : Finset V} {u n : ℕ} (hn : 0 < n) (hs : S.card ≤ n*u) :
    (sparse S u).card ≤ (4*n)^u := by
  let b := 2*n
  have hb : 0 < b := by unfold b; positivity
  have mass : (∑ T ∈ S.powerset, b ^ (S \ T).card) = (1+b)^S.card := by
    simpa using (prod_add (fun _ : V => (1:ℕ)) (fun _ => b) S).symm
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b^S.card by positivity)
  calc
    _ = ∑ _T ∈ sparse S u, b^S.card := by simp
    _ ≤ ∑ T ∈ sparse S u, b ^ (S \ T).card * b^u := by
      apply sum_le_sum
      intro T hT
      obtain ⟨ht,hu⟩ := mem_sparse.mp hT
      rw [← pow_add]
      apply Nat.pow_le_pow_right hb
      exact (card_sdiff_add_card_eq_card ht).symm.le.trans (Nat.add_le_add_left hu _)
    _ ≤ ∑ T ∈ S.powerset, b ^ (S \ T).card * b^u :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = (1+b)^S.card * b^u := by rw [← sum_mul,mass]
    _ ≤ 2^u * b^S.card * b^u := Nat.mul_le_mul_right _ (pow_blocks hn hs)
    _ = (4*n)^u * b^S.card := by
      rw [show 4*n=2*b by unfold b; ring,mul_pow 2 b u]
      exact mul_right_comm _ _ _

theorem sparse_bits {E : Finset V} {A : ℕ} (ha : 4*E.card ≤ 2^A) (u : ℕ) :
    (sparse E u).card ≤ 2^(A*u) := by
  rcases eq_or_ne u 0 with rfl|hu
  · have hs : sparse E 0 ⊆ {∅} := by
      intro T ht
      exact mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_sparse.mp ht).2))
    simpa using card_le_card hs
  rcases E.eq_empty_or_nonempty with rfl|he
  · exact (card_le_card (filter_subset _ (∅ : Finset V).powerset)).trans
      (by rw [card_powerset,card_empty,pow_zero]; exact Nat.succ_le_of_lt (by positivity))
  rw [pow_mul]
  exact (sparse_le (card_pos.mpr he) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu))).trans
    (Nat.pow_le_pow_left ha _)

end QuasiKernelBounds.Overlap

/- Volume -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {E W S J Q T K : Finset V}

/-- Cardinality inside a fixed pool. -/
def vol (E S : Finset V) : ℕ := (S ∩ E).card

noncomputable def block (D : Digraph V) (S Q : Finset V) : Finset V := closedOut D Q ∩ S

noncomputable def deg (D : Digraph V) (E S : Finset V) (x : V) : ℕ := vol E (block D S {x})

omit [Fintype V] in
theorem vol_step (E S T : Finset V) :
    vol E (S \ T) + vol E (T ∩ S) = vol E S := by
  unfold vol
  have he : (S \ T) ∩ E = (S ∩ E) \ (T ∩ S ∩ E) := by
    ext x
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [he]
  exact card_sdiff_add_card_eq_card (inter_subset_inter inter_subset_right Subset.rfl)

omit [Fintype V] in
theorem vol_mono (E : Finset V) (h : J ⊆ S) : vol E J ≤ vol E S :=
  card_le_card (inter_subset_inter h Subset.rfl)

omit [Fintype V] in
theorem vol_ant (S : Finset V) (h : J ⊆ E) : vol J S ≤ vol E S :=
  card_le_card (inter_subset_inter Subset.rfl h)

omit [Fintype V] in
theorem vol_le (E S : Finset V) : vol E S ≤ E.card := card_le_card inter_subset_right

theorem deg_mono (D : Digraph V) (E : Finset V) (h : J ⊆ S) (x : V) :
    deg D E J x ≤ deg D E S x := vol_mono E (inter_subset_inter Subset.rfl h)

theorem block_mono (D : Digraph V) (h : J ⊆ S) (hq : Q ⊆ K) :
    block D J Q ⊆ block D S K := inter_subset_inter (closedOut_mono D hq) h

/-- A direct coverage cap on the ambient graph is also a cap at every later pivot. -/
def Cap (D : Digraph V) (E S : Finset V) (r : ℕ) : Prop :=
  ∀ Q, Inside D S Q → vol E (block D S Q) ≤ r

theorem Cap.below {r : ℕ} (h : Cap D E S r) (hj : Below D S J) : Cap D E J r := by
  intro Q hQ
  obtain ⟨K,hK,ht⟩ := hj.lift _ hQ
  exact (vol_mono _ (block_mono D hj.sub ht)).trans (h _ hK)

theorem Cap.cost {r : ℕ} (h : Cap D E S r) (hq : Inside D S Q) :
    vol E S ≤ vol E (S \ closedOut D Q) + r :=
  (vol_step E S (closedOut D Q)).symm.le.trans (Nat.add_le_add_left (h Q hq) _)

theorem Below.from_pivot (h : Below D J S) (hq : Inside D S Q) :
    Below D J (S \ closedOut D Q) := h.trans (pivot hq.sub hq.ind)

theorem count_incidence {α β : Type} [DecidableEq β] (X : Finset α) (Y : Finset β) (f : α → Finset β) :
    (∑ x ∈ X, (Y ∩ f x).card) =
      ∑ y ∈ Y, (X.filter (fun x => y ∈ f x)).card := by
  classical
  simp_rw [show ∀ x, Y ∩ f x = Y.filter (· ∈ f x) from by intro x; ext; simp,
    card_filter]
  rw [sum_comm]

omit [Fintype V] in
theorem halve_by_hits {s r : ℕ} (hs : 0 < s) (hr : S.card ≤ r) (f : V → Finset V)
    (hf : ∀ v ∈ T, s ≤ (S ∩ f v).card) :
    ∃ B ⊆ S, B.card ≤ 2*r/s ∧
      2 * (T.filter (fun v => Disjoint B (f v))).card ≤ T.card := by
  classical
  let left (B : Finset V) := T.filter (fun x => Disjoint B (f x))
  by_contra! bad
  have go (i : ℕ) (hi : i ≤ 2*r/s) :
      ∃ B ⊆ S, B.card ≤ i ∧ i * (T.card*s) ≤ 2*r*(T.card-(left B).card) := by
    induction i with
    | zero => exact ⟨∅,empty_subset _,by simp⟩
    | succ i ih =>
      obtain ⟨B,hb,hc,hh⟩ := ih (by omega)
      have hb' : T.card < 2*(left B).card := bad B hb (by omega)
      have ht : (left B).Nonempty := card_pos.mp (by omega)
      obtain ⟨v,hv⟩ := ht
      have hs' : S.Nonempty := card_pos.mp ((hs.trans_le (hf v (mem_filter.mp hv).1)).trans_le
        (card_le_card inter_subset_left))
      let hits (y : V) := (left B).filter fun x => y ∈ f x
      obtain ⟨y,hy,hmax⟩ := S.exists_max_image (fun y => (hits y).card) hs'
      have lower : (left B).card * s ≤ r * (hits y).card := calc
        _ = ∑ _x ∈ left B, s := by simp
        _ ≤ ∑ x ∈ left B, (S ∩ f x).card := sum_le_sum fun x hx => hf x (mem_filter.mp hx).1
        _ = ∑ z ∈ S, (hits z).card := count_incidence (left B) S f
        _ ≤ ∑ _z ∈ S, (hits y).card := sum_le_sum hmax
        _ = S.card * (hits y).card := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hr
      have step : T.card*s ≤ 2*r*(hits y).card := by
        have := Nat.mul_le_mul_right s hb'.le
        linarith only [this,lower]
      have he : left (insert y B) = left B \ hits y := by
        ext x
        simp only [left,hits,mem_sdiff,mem_filter,disjoint_insert_left]
        tauto
      have htotal : (hits y).card + (T.card - (left B).card) =
          T.card - (left (insert y B)).card := by
        have hsub : hits y ⊆ left B := filter_subset _ _
        rw [he, card_sdiff_of_subset hsub]
        have h1 : (hits y).card ≤ (left B).card := card_filter_le _ _
        have h2 : (left B).card ≤ T.card := card_filter_le _ _
        omega
      refine ⟨insert y B,insert_subset hy hb,(card_insert_le _ _).trans (by omega),?_⟩
      rw [← htotal,Nat.mul_add (2*r),Nat.succ_mul]
      omega
  obtain ⟨B,hb,hc,hh⟩ := go (2*r/s) le_rfl
  have hb' : T.card < 2*(left B).card := bad B hb hc
  have hp : 0 < T.card := by
    have : (left B).card ≤ T.card := card_filter_le _ _
    omega
  have hr' : s ≤ r := by
    obtain ⟨v,hv⟩ := card_pos.mp hp
    exact (hf v hv).trans ((card_le_card inter_subset_left).trans hr)
  have hx : r ≤ 2*r/s*s := by
    have h1 := Nat.mod_lt (2*r) hs
    have h2 := Nat.mod_add_div (2*r) s
    rw [Nat.mul_comm (2*r/s) s]
    omega
  have h3 : 2 * (T.card - (left B).card) < T.card := by omega
  have h4 := Nat.mul_lt_mul_of_pos_left h3 (hs.trans_le hr')
  have h5 := Nat.mul_le_mul_right T.card hx
  linarith only [h4,h5,hh]

end QuasiKernelBounds.Overlap

/- Book -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A branch is specified by a few members of its pivot. In the first counting
argument we record the entire pivot. In the second we use labels in its block. -/
structure Menu (D : Digraph V) (E P S : Finset V) (full : Prop) (k h p : ℕ)
    (F : Finset (Finset V)) (w lab : Finset V → Finset V) : Prop where
  maximal : ∀ Q ∈ F, MaximalQ D S Q
  sub : ∀ Q ∈ F, w Q ⊆ Q
  small : ∀ Q ∈ F, (w Q ∩ P).card ≤ k
  high : ∀ Q ∈ F, w Q \ P ∈ sparse E h
  tags : ∀ Q ∈ F, lab Q ∈ sparse E p
  loc : ∀ Q ∈ F, lab Q ⊆ block D S Q
  key : ∀ Q ∈ F, ∀ R ∈ F, w Q = w R → Q = R
  all : full → ∀ Q ∈ F, w Q = Q
  hit : ¬full → ∀ Q ∈ F, ∀ x ∈ w Q ∩ P, ∃ y ∈ lab Q, y ∈ closedOut D {x}

def Rich (D : Digraph V) (E P S : Finset V) (full : Prop) (k h p n : ℕ) : Prop :=
  ∃ (F : Finset (Finset V)) (w lab : Finset V → Finset V), n ≤ F.card ∧ Menu D E P S full k h p F w lab

abbrev Book (V : Type) (t : ℕ) :=
  Finset V × (Fin t → Finset V × Finset V)

/-- We need only a superset of the realized codes, so no sequence space is needed. -/
structure Fits (D : Digraph V) (E P S : Finset V) (full : Prop)
    (k h p t : ℕ) (z : Book V t) : Prop where
  pool : z.1 ⊆ P
  here : z.1 ⊆ S
  size : z.1.card ≤ t*k
  owner : ∃ K ∈ choices D S, z.1 ⊆ closedOut D K
  boxes : ∀ i, (z.2 i).1 ∈ sparse E h ∧ (z.2 i).2 ∈ sparse E p
  loc : ∀ i, (z.2 i).2 ⊆ S
  hit : ¬full → ∀ x ∈ z.1, ∃ i, ∃ y ∈ (z.2 i).2, y ∈ closedOut D {x}

noncomputable def books (D : Digraph V) (E P S : Finset V) (full : Prop)
    (k h p t : ℕ) : Finset (Book V t) := by
  classical
  exact univ.filter (Fits D E P S full k h p t)

variable {D : Digraph V} {E P S J Q R : Finset V} {full : Prop} {k h p t : ℕ}
variable {F : Finset (Finset V)} {w lab : Finset V → Finset V}

@[simp] theorem mem_books {z : Book V t} :
    z ∈ books D E P S full k h p t ↔ Fits D E P S full k h p t z := by
  classical
  simp [books]

theorem books_zero (D : Digraph V) (E P S : Finset V) (full : Prop)
    (k h p : ℕ) : 1 ≤ (books D E P S full k h p 0).card := by
  obtain ⟨K,hK⟩ := choices_nonempty D S
  exact card_pos.mpr ⟨(∅,Fin.elim0),mem_books.mpr
    ⟨empty_subset _,empty_subset _,by simp,⟨K,hK,empty_subset _⟩,
      fun i => i.elim0,fun i => i.elim0,by simp⟩⟩

def prepend (P : Finset V) (w lab : Finset V → Finset V) (Q : Finset V)
    (z : Book V t) : Book V (t+1) :=
  ((w Q ∩ P) ∪ z.1, Fin.cons (α:=fun _ => Finset V × Finset V) (w Q \ P,lab Q) z.2)

theorem Menu.prepend_fits (m : Menu D E P S full k h p F w lab) (hq : Q ∈ F)
    {z : Book V t} (hz : Fits D E P (S \ closedOut D Q) full k h p t z) :
    Fits D E P S full k h p (t+1) (prepend P w lab Q z) := by
  have hq' := m.maximal _ hq
  have hsub : w Q ∩ P ⊆ Q := inter_subset_left.trans (m.sub _ hq)
  refine ⟨union_subset inter_subset_right hz.pool,
    union_subset (hsub.trans hq'.sub) (hz.here.trans sdiff_subset),?_,?_,?_,?_,?_⟩
  · change ((w Q ∩ P) ∪ z.1).card ≤ (t+1)*k
    rw [Nat.add_mul,one_mul, Nat.add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add (m.small _ hq) hz.size)
  · obtain ⟨U,hU,hu⟩ := hz.owner
    obtain ⟨K,hK,hsub',hh⟩ := lift_pivot hq'.sub hq'.ind (mem_choices.mp hU).toInside
    obtain ⟨K',hk,hkk⟩ := hK.extend
    exact ⟨K',mem_choices.mpr hk,union_subset
      (hsub.trans (hh.trans (closedOut_mono _ hkk))) (hu.trans (closedOut_mono _ (hsub'.trans hkk)))⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [prepend] using And.intro (m.high _ hq) (m.tags _ hq)
    | succ j => simpa [prepend] using hz.boxes j
  · intro i
    cases i using Fin.cases with
    | zero => simpa [prepend] using (m.loc _ hq).trans inter_subset_right
    | succ j => simpa [prepend] using (hz.loc j).trans sdiff_subset
  · intro hf x hx
    rcases mem_union.mp hx with hx|hx
    · exact ⟨0,by simpa [prepend] using m.hit hf Q hq x hx⟩
    obtain ⟨i,hi⟩ := hz.hit hf x hx
    exact ⟨i.succ,by simpa [prepend] using hi⟩

end QuasiKernelBounds.Overlap

/- Recovery -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {E P S J Q R : Finset V} {full : Prop} {k h p t : ℕ}
variable {F : Finset (Finset V)} {w lab : Finset V → Finset V}

/-- Recover the witnesses of the first pivot. For full pivots use the sinks.
For partial witnesses the later labels detect exactly the later witnesses. -/
theorem Menu.recover (m : Menu D E P S full k h p F w lab) (hq : Q ∈ F) (hr : R ∈ F)
    {z z' : Book V t}
    (hz : Fits D E P (S \ closedOut D Q) full k h p t z)
    (hz' : Fits D E P (S \ closedOut D R) full k h p t z')
    (he : prepend P w lab Q z = prepend P w lab R z') :
    w Q ⊆ w R := by
  have hu : w Q ∩ P ∪ z.1 = w R ∩ P ∪ z'.1 := congrArg Prod.fst he
  have hhi : w Q \ P = w R \ P := by
    simpa [prepend] using congrArg (fun a : Book V (t+1) => (a.2 0).1) he
  intro x hx
  by_cases hp : x ∈ P
  · have hm : x ∈ w R ∩ P ∪ z'.1 := hu ▸ mem_union_left z.1 (mem_inter.mpr ⟨hx,hp⟩)
    rcases mem_union.mp hm with hh|hh
    · exact (mem_inter.mp hh).1
    exfalso
    have hxQ := m.sub _ hq hx
    have bad {y : V} (hy : y ∈ S \ closedOut D Q) (ha : y ∈ closedOut D {x}) : False :=
      (mem_sdiff.mp hy).2 (closedOut_mono _ (singleton_subset_iff.mpr hxQ) ha)
    by_cases hf : full
    · obtain ⟨hxs,hxr⟩ := mem_sdiff.mp (hz'.here hh)
      obtain ⟨y,hy,hxy⟩ := (m.maximal _ hr).back x hxs hxr
      have hy' : y ∈ w R := (m.all hf _ hr).symm ▸ hy
      by_cases hyp : y ∈ P
      · have hyu : y ∈ w Q ∩ P ∪ z.1 := hu.symm ▸ mem_union_left z'.1 (mem_inter.mpr ⟨hy',hyp⟩)
        rcases mem_union.mp hyu with h0|h0
        · exact (m.maximal _ hq).ind hxQ (m.sub _ hq (mem_inter.mp h0).1) hxy
        · exact bad (hz.here h0) ((mem_closedOut _ _ _).mpr (.inr ⟨x,mem_singleton_self _,hxy⟩))
      have hyq : y ∈ w Q \ P := hhi.symm ▸ mem_sdiff.mpr ⟨hy',hyp⟩
      exact (m.maximal _ hq).ind hxQ (m.sub _ hq (mem_sdiff.mp hyq).1) hxy
    · obtain ⟨i,y,hy,hxy⟩ := hz'.hit hf x hh
      have hf' : (z.2 i).2 = (z'.2 i).2 := by
        simpa [prepend] using congrArg (fun a : Book V (t+1) => (a.2 i.succ).2) he
      exact bad (hz.loc i (hf'.symm ▸ hy)) hxy
  · have hx' : x ∈ w R \ P := hhi ▸ mem_sdiff.mpr ⟨hx,hp⟩
    exact (mem_sdiff.mp hx').1

theorem Menu.inject (m : Menu D E P S full k h p F w lab) (hq : Q ∈ F) (hr : R ∈ F)
    {z z' : Book V t}
    (hz : z ∈ books D E P (S \ closedOut D Q) full k h p t)
    (hz' : z' ∈ books D E P (S \ closedOut D R) full k h p t)
    (he : prepend P w lab Q z = prepend P w lab R z') :
    Q = R ∧ z = z' := by
  have a := mem_books.mp hz
  have b := mem_books.mp hz'
  have heq := m.key _ hq _ hr (Subset.antisymm (m.recover hq hr a b he)
    (m.recover hr hq b a he.symm))
  subst R
  refine ⟨rfl,Prod.ext ?_ ?_⟩
  · have hu : w Q ∩ P ∪ z.1 = w Q ∩ P ∪ z'.1 := congrArg Prod.fst he
    have hd : Disjoint (w Q ∩ P) z.1 := by
      exact disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (a.here hx')).2
        (subset_closedOut D _ (m.sub _ hq (mem_inter.mp hx).1))
    have hd' : Disjoint (w Q ∩ P) z'.1 := by
      exact disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (b.here hx')).2
        (subset_closedOut D _ (m.sub _ hq (mem_inter.mp hx).1))
    ext x
    constructor
    · intro hx
      exact (mem_union.mp (hu ▸ mem_union_right (w Q ∩ P) hx)).resolve_left
        (fun hx' => disjoint_left.mp hd hx' hx)
    · intro hx
      exact (mem_union.mp (hu.symm ▸ mem_union_right (w Q ∩ P) hx)).resolve_left
        (fun hx' => disjoint_left.mp hd' hx' hx)
  · funext i
    simpa [prepend] using congrArg (fun a : Book V (t+1) => a.2 i.succ) he

end QuasiKernelBounds.Overlap

/- Count -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {E P S J : Finset V} {full : Prop} {k h p t r n A : ℕ}

theorem books_lower (hc : Cap D E S r)
    (hb : ∀ J, Below D S J → vol E S ≤ vol E J + t*r → Rich D E P J full k h p n) :
    n^t ≤ (books D E P S full k h p t).card := by
  classical
  induction t generalizing S with
  | zero => rw [pow_zero]; exact books_zero D E P S full k h p
  | succ t ih =>
    obtain ⟨F,w,lab,hn,hm⟩ := hb S (Below.refl _ _) (by omega)
    let rest := fun (Q : Finset V) => books D E P (S \ closedOut D Q) full k h p t
    let out := fun Q => (rest Q).image (prepend P w lab Q)
    have hi (Q : Finset V) (hq : Q ∈ F) : n^t ≤ (out Q).card := by
      have hp := (hm.maximal Q hq).toInside
      have hrest : n^t ≤ (rest Q).card := by
        apply ih (hc.below (pivot hp.sub hp.ind))
        intro J hj hv
        apply hb J ((pivot hp.sub hp.ind).trans hj)
        have := hc.cost hp
        rw [Nat.succ_mul]
        omega
      have hInj : Set.InjOn (prepend (t:=t) P w lab Q) (rest Q) := by
        intro x hx y hy he
        exact (hm.inject (t:=t) hq hq hx hy he).2
      exact hrest.trans_eq (card_image_iff.mpr hInj).symm
    have hd : (↑F : Set (Finset V)).PairwiseDisjoint out := by
      intro Q hq R hr hne
      refine disjoint_left.mpr ?_
      intro y hy hy'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨u,hu,hu'⟩ := mem_image.mp hy'
      exact hne (hm.inject hq hr hz hu hu'.symm).1
    calc
      _ = n*n^t := by ring
      _ ≤ F.card*n^t := Nat.mul_le_mul_right _ hn
      _ = ∑ _Q ∈ F, n^t := by simp
      _ ≤ ∑ Q ∈ F, (out Q).card := sum_le_sum hi
      _ = (F.biUnion out).card := (card_biUnion hd).symm
      _ ≤ _ := by
        apply card_le_card
        intro y hy
        obtain ⟨Q,hq,hy'⟩ := mem_biUnion.mp hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy'
        exact mem_books.mpr (hm.prepend_fits hq (mem_books.mp hz))

noncomputable def hull (D : Digraph V) (P S Q : Finset V) : Finset V := by
  classical
  exact block D S Q ∩ P

theorem books_upper {B : ℕ} (hA : 4*E.card ≤ 2^A)
    (hb : ∀ K ∈ choices D S, (sparse (hull D P S K) (t*k)).card ≤ B) :
    (books D E P S full k h p t).card ≤
      (choices D S).card * B * 2^(t*A*(h+p)) := by
  classical
  let A0 := sparse E h ×ˢ sparse E p
  let f : (Fin t → A0) → (Fin t → Finset V × Finset V) := fun u i => (u i).val
  let W := univ.image f
  have hW : W.card ≤ 2^(t*A*(h+p)) := calc
    _ ≤ (univ : Finset (Fin t → A0)).card := card_image_le
    _ = ((sparse E h).card * (sparse E p).card)^t := by
      rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      simp [A0]
    _ ≤ (2^(A*h)*2^(A*p))^t := Nat.pow_le_pow_left (Nat.mul_le_mul
      (sparse_bits hA h) (sparse_bits hA p)) _
    _ = _ := by rw [← pow_add,← pow_mul,show (A*h+A*p)*t=t*A*(h+p) by ring]
  let X := (choices D S).biUnion fun K => sparse (hull D P S K) (t*k)
  have hx : X.card ≤ (choices D S).card * B :=
    card_biUnion_le.trans ((sum_le_sum hb).trans_eq (by simp))
  have hs : books D E P S full k h p t ⊆ X ×ˢ W := by
    intro z hz
    have g := mem_books.mp hz
    obtain ⟨K,hk,hh⟩ := g.owner
    refine mem_product.mpr ⟨mem_biUnion.mpr ⟨K,hk,mem_sparse.mpr
      ⟨subset_inter (subset_inter hh g.here) g.pool,g.size⟩⟩,?_⟩
    exact mem_image.mpr ⟨(fun i => ⟨z.2 i,mem_product.mpr (g.boxes i)⟩),mem_univ _,rfl⟩
  exact (card_le_card hs).trans ((card_product _ _).le.trans (Nat.mul_le_mul hx hW))

theorem count_books {B : ℕ} (hA : 4*E.card ≤ 2^A) (hc : Cap D E S r)
    (hb : ∀ K ∈ choices D S, (sparse (hull D P S K) (t*k)).card ≤ B)
    (hh : ∀ J, Below D S J → vol E S ≤ vol E J + t*r → Rich D E P J full k h p n) :
    n^t ≤ (choices D S).card * B * 2^(t*A*(h+p)) :=
  (books_lower hc hh).trans (books_upper hA hb)

end QuasiKernelBounds.Overlap

/- Normalize -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {E P S J : Finset V} {h t r n A m u : ℕ}

structure Controls (D : Digraph V) (E P S : Finset V) (h n : ℕ) : Prop where
  elig : ∀ J, Below D S J → ∀ Q ∈ choices D J, Q ⊆ E
  high : ∀ J, Below D S J → ∀ Q ∈ choices D J, (Q \ P).card ≤ h
  pool : ∀ J, Below D S J → ∀ Q ∈ choices D J, (hull D P J Q).card ≤ n

theorem Controls.below (g : Controls D E P S h n) (hj : Below D S J) :
    Controls D E P J h n :=
  ⟨fun _ hk => g.elig _ (hj.trans hk),fun _ hk => g.high _ (hj.trans hk),
    fun _ hk => g.pool _ (hj.trans hk)⟩

theorem Controls.menu (g : Controls D E P S h n) {b : ℕ} (hmin : b ≤ (choices D S).card) :
    Rich D E P S True E.card h 0 b := by
  have hs := g.elig _ (Below.refl D S)
  refine ⟨choices D S,id,fun _ => ∅,hmin,fun _ hq => mem_choices.mp hq,
    fun _ _ => Subset.rfl,fun Q hq => card_le_card (inter_subset_left.trans (hs _ hq)),
    fun Q hq => mem_sparse.mpr ⟨sdiff_subset.trans (hs Q hq),g.high _ (Below.refl D S) Q hq⟩,
    fun _ _ => by simp,fun _ _ => empty_subset _,fun _ _ _ _ he => he,fun _ _ _ => rfl,
    fun hf => (hf trivial).elim⟩

theorem Controls.shrink (g : Controls D E P S h n) (hc : Cap D E S r)
    (hA : 4*E.card ≤ 2^A) (ht : 0 < t) (hw : n ≤ t*u) (hh : A*h ≤ u)
    (hm : (choices D S).card ≤ 2^(t*m)) :
    ∃ J, Below D S J ∧ vol E S ≤ vol E J + t*r ∧ (choices D J).card ≤ 2^(m+2*u) := by
  classical
  let X := S.powerset.filter fun J => Below D S J ∧ vol E S ≤ vol E J + t*r
  have hx : S ∈ X := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,Below.refl _ _,by omega⟩
  obtain ⟨J,hj,hmin⟩ := X.exists_min_image (fun J => (choices D J).card) ⟨S,hx⟩
  obtain ⟨hj1,hj2⟩ := (mem_filter.mp hj).2
  refine ⟨J,hj1,hj2,?_⟩
  have bound (K : Finset V) (hk : K ∈ choices D S) :
      (sparse (hull D P S K) (t*E.card)).card ≤ 2^(t*u) := by
    refine (card_le_card (filter_subset _ (hull D P S K).powerset)).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) ((g.pool _ (Below.refl _ _) K hk).trans hw)
  have branch (U : Finset V) (hu : Below D S U) (hu' : vol E S ≤ vol E U + t*r) :
      Rich D E P U True E.card h 0 (choices D J).card :=
    (g.below hu).menu (hmin U (mem_filter.mpr ⟨mem_powerset.mpr hu.sub,hu,hu'⟩))
  apply (Nat.pow_le_pow_iff_left ht.ne').mp
  calc
    _ ≤ (choices D S).card * 2^(t*u) * 2^(t*A*(h+0)) := count_books hA hc bound branch
    _ ≤ 2^(t*m) * 2^(t*u) * 2^(t*A*(h+0)) := by gcongr
    _ ≤ (2^(m+2*u))^t := by
      rw [← pow_add,← pow_add,← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.mul_le_mul_left t hh
      linarith only [this]

theorem Controls.normalize (g : Controls D E P S h n) (hc : Cap D E S r)
    (hA : 4*E.card ≤ 2^A) (ht : 3 ≤ t) (hw : n ≤ t*u) (hh : A*h ≤ u)
    (he : E.card ≤ t^3*u) :
    ∃ J, Below D S J ∧ vol E S ≤ vol E J + 3*t*r ∧ (choices D J).card ≤ 2^(4*u) := by
  have ht0 : 0 < t := by omega
  have hm0 : (choices D S).card ≤ 2^(t*(t^2*u)) := by
    rw [show t*(t^2*u) = t^3*u by ring]
    have hs : choices D S ⊆ E.powerset :=
      fun Q hQ => mem_powerset.mpr (g.elig _ (Below.refl _ _) Q hQ)
    have h0 := card_le_card hs
    rw [card_powerset] at h0
    exact h0.trans (Nat.pow_le_pow_right (by decide) he)
  obtain ⟨J,hj,hjv,hjm⟩ := g.shrink hc hA ht0 hw hh hm0
  have h1 : (choices D J).card ≤ 2^(t*((t+1)*u)) := by
    apply hjm.trans
    apply Nat.pow_le_pow_right (by decide)
    linarith only [Nat.mul_le_mul_right u ht,Nat.zero_le u]
  obtain ⟨K,hk,hkv,hkm⟩ := (g.below hj).shrink (hc.below hj) hA ht0 hw hh h1
  have h2 : (choices D K).card ≤ 2^(t*(2*u)) := by
    apply hkm.trans
    apply Nat.pow_le_pow_right (by decide)
    linarith only [Nat.mul_le_mul_right u ht]
  have hsk := hj.trans hk
  obtain ⟨U,hu,huv,hum⟩ := (g.below hsk).shrink (hc.below hsk) hA ht0 hw hh h2
  refine ⟨U,hsk.trans hu,?_,?_⟩
  · linarith only [hjv,hkv,huv]
  · rwa [show 2*u+2*u=4*u by ring] at hum

end QuasiKernelBounds.Overlap

/- Pairs -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {E W S J Q T K : Finset V}

omit [Fintype V] in
theorem hit_stars {s r A : ℕ} (hs : 0 < s) (hr : S.card ≤ r) (f : V → Finset V)
    (hf : ∀ v ∈ T, s ≤ (S ∩ f v).card) (ht : T.card < 2^A) :
    ∃ B ⊆ S, B.card ≤ A*(2*r/s) ∧ ∀ v ∈ T, ∃ y ∈ B, y ∈ f v := by
  classical
  induction A generalizing T with
  | zero =>
    have he : T = ∅ := card_eq_zero.mp (by rw [pow_zero] at ht; omega)
    exact ⟨∅,empty_subset _,by simp [he]⟩
  | succ A ih =>
    obtain ⟨B,hB,hc,hsmall⟩ := halve_by_hits hs hr f hf
    let R := T.filter fun x => Disjoint B (f x)
    have hr' : R.card < 2^A := by
      rw [pow_succ] at ht
      change 2 * R.card ≤ _ at hsmall
      omega
    obtain ⟨U,hU,hu,hh⟩ := ih (fun _ hv => hf _ (mem_filter.mp hv).1) hr'
    refine ⟨U ∪ B,union_subset hU hB,(card_union_le _ _).trans ?_,?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hu hc
    intro v hv
    by_cases hv' : Disjoint B (f v)
    · obtain ⟨y,hy,hf'⟩ := hh v (mem_filter.mpr ⟨hv,hv'⟩)
      exact ⟨y,mem_union_left _ hy,hf'⟩
    obtain ⟨y,hy,hf'⟩ := not_disjoint_iff.mp hv'
    exact ⟨y,mem_union_right _ hy,hf'⟩

omit [Fintype V] in
/-- A two-term union estimate with ordered intersections. -/
theorem pair_count (f : V → Finset V) {L a : ℕ}
    (hp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x ∩ f y).card ≤ L)
    (hsize : ∀ x ∈ T, a ≤ (f x).card) :
    T.card * a ≤ (T.biUnion f).card + T.card^2 * L := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have ht : T ⊆ insert x T := subset_insert _ _
    have hind := ih (fun i hi j hj => hp i (ht hi) j (ht hj))
      (fun i hi => hsize i (ht hi))
    have hi : (f x ∩ T.biUnion f).card ≤ T.card * L := by
      calc
        _ ≤ (T.biUnion fun y => f x ∩ f y).card := by
          apply card_le_card
          intro v hv
          obtain ⟨h1,h2⟩ := mem_inter.mp hv
          obtain ⟨y,hy,hv'⟩ := mem_biUnion.mp h2
          exact mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨h1,hv'⟩⟩
        _ ≤ ∑ y ∈ T, (f x ∩ f y).card := card_biUnion_le
        _ ≤ ∑ _y ∈ T, L := sum_le_sum fun y hy =>
          hp x (mem_insert_self _ _) y (ht hy) (by rintro rfl; contradiction)
        _ = _ := by simp
    rw [card_insert_of_notMem hx,show (insert x T).biUnion f = f x ∪ T.biUnion f by ext; simp]
    have h1 := card_union_add_card_inter (f x) (T.biUnion f)
    have h2 := hsize x (mem_insert_self _ _)
    linarith only [h1,h2,hind,hi,Nat.zero_le (T.card * L),Nat.zero_le L]

omit [Fintype V] in
theorem few_large {r L a : ℕ} (ha : 0 < a) (hl : 16*r*L ≤ a^2)
    (f : V → Finset V)
    (hp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x ∩ f y).card ≤ L)
    (hsize : ∀ x ∈ T, a ≤ (f x).card) (hu : (T.biUnion f).card ≤ r) :
    T.card ≤ 2*r/a := by
  classical
  by_contra! h
  have hne : T.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt h)
  obtain ⟨x,hx⟩ := hne
  have har : a ≤ r := (hsize _ hx).trans
    ((card_le_card (show f x ⊆ T.biUnion f from fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩)).trans hu)
  obtain ⟨U,ht,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  have hlow : 2*r < U.card*a := by
    rw [hc,Nat.succ_mul (2*r/a) a]
    have := Nat.mod_lt (2*r) ha
    have hm := Nat.mod_add_div (2*r) a
    rw [Nat.mul_comm (2*r/a) a]
    omega
  have hhi : U.card*a ≤ 3*r := by
    rw [hc,Nat.succ_mul (2*r/a) a]
    have := Nat.div_mul_le_self (2*r) a
    omega
  have hsq : U.card^2*L ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 16*r by omega)
    calc
      _ = U.card^2 * (16*r*L) := by ring
      _ ≤ U.card^2 * a^2 := Nat.mul_le_mul_left _ hl
      _ = (U.card*a)^2 := (mul_pow _ _ _).symm
      _ ≤ (3*r)^2 := Nat.pow_le_pow_left hhi _
      _ ≤ r*(16*r) := by nlinarith
  have hb := pair_count f (T:=U) (a:=a) (L:=L)
    (fun i hi j hj => hp i (ht hi) j (ht hj)) (fun i hi => hsize _ (ht hi))
  have hsub : (U.biUnion f).card ≤ r := by
    refine (card_le_card ?_).trans hu
    intro v hv
    obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨y,ht hy,hy'⟩
  omega

theorem many_arcs {L r a : ℕ} (ha : 0 < a) (hl : 16*r*L ≤ a^2)
    (ho : OverlapAtMost D L) (hc : Cap D (eligibleVertices D) univ r)
    (hj : Below D univ J) (hq : Inside D J Q) (ht : T ⊆ Q)
    (hh : ∀ v ∈ T, a ≤ deg D (eligibleVertices D) univ v) :
    T.card ≤ 2*r/a := by
  classical
  obtain ⟨U,hU,hq'⟩ := hj.lift _ hq
  let f := fun x : V => block D univ {x} ∩ eligibleVertices D
  have hs := ht.trans hq'
  refine few_large ha hl f ?_ hh ?_
  · intro x hx y hy hxy
    refine (card_le_card ?_).trans (ho U (inside_univ.mp hU) x (hs hx) y (hs hy) hxy)
    intro z hz
    obtain ⟨hxz,hyz⟩ := mem_inter.mp hz
    have h1 := (mem_closedOut _ _ _).mp (mem_inter.mp (mem_inter.mp hxz).1).1
    have h2 := (mem_closedOut _ _ _).mp (mem_inter.mp (mem_inter.mp hyz).1).1
    simp only [mem_singleton,exists_eq_left] at h1 h2
    have hn1 : z ≠ x := by
      intro hx'
      subst z
      exact h2.elim hxy (hU.ind (hs hy) (hs hx))
    have hn2 : z ≠ y := by
      intro hy'
      subst z
      exact h1.elim hxy.symm (hU.ind (hs hx) (hs hy))
    exact mem_filter.mpr ⟨mem_univ _,h1.resolve_left hn1,h2.resolve_left hn2,
      (mem_eligibleVertices _ _).mp (mem_inter.mp hxz).2⟩
  · refine (card_le_card ?_).trans (hc _ hU)
    intro z hz
    obtain ⟨x,hx,hz'⟩ := mem_biUnion.mp hz
    exact inter_subset_inter (block_mono D Subset.rfl (singleton_subset_iff.mpr (hs hx)))
      Subset.rfl hz'

end QuasiKernelBounds.Overlap

/- Offers -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {G W S Q : Finset V} {F : Finset (Finset V)}

/-- The family realizes every feasible set of at most k witnesses. -/
def Offers (D : Digraph V) (G : Finset V) (F : Finset (Finset V)) (k : ℕ) : Prop :=
  ∀ Q, Inside D G Q → ∀ T ⊆ Q, T.card ≤ k → ∃ U ∈ F, T ⊆ U

theorem Offers.next {k : ℕ} (h : Offers D G F (k+1)) {x : V} (hx : x ∈ G) :
    Offers D (G \ closedOut D {x}) (F.filter (fun U => x ∈ closedOut D U)) k := by
  intro Q hQ T ht hc
  obtain ⟨K,hK,hq,hx'⟩ := lift_pivot (singleton_subset_iff.mpr hx) (single_ind D x) hQ
  have hy : ∃ y ∈ K, x ∈ closedOut D {y} := by
    rcases (mem_closedOut _ _ _).mp (hx' (mem_singleton_self _)) with hp|⟨y,hy,hyx⟩
    · exact ⟨x,hp,subset_closedOut _ _ (mem_singleton_self _)⟩
    · exact ⟨y,hy,(mem_closedOut _ _ _).mpr (.inr ⟨y,mem_singleton_self _,hyx⟩)⟩
  obtain ⟨y,hy,hyx⟩ := hy
  obtain ⟨U,hU,ht'⟩ := h K hK (insert y T) (insert_subset hy (ht.trans hq))
    ((card_insert_le y T).trans (Nat.add_le_add_right hc 1))
  exact ⟨U,mem_filter.mpr ⟨hU,closedOut_mono D
    (singleton_subset_iff.mpr (ht' (mem_insert_self _ _))) hyx⟩,(subset_insert _ _).trans ht'⟩

theorem Offers.not_empty {k : ℕ} (h : Offers D G F k) : F.Nonempty := by
  obtain ⟨Q,hQ⟩ := exists_inside D G
  obtain ⟨U,hu,_⟩ := h Q hQ ∅ (empty_subset _) (by simp)
  exact ⟨U,hu⟩

theorem branch_average {w t p : ℕ} (hw : 0 < w)
    (h1 : w ≤ 8 * W.card)
    (h2 : ∀ x ∈ W, p ≤ (F.filter (fun U => x ∈ closedOut D U)).card)
    (h3 : ∀ U ∈ F, 32*t*(W ∩ closedOut D U).card ≤ w) :
    p * (4*t) ≤ F.card := by
  have hb : 32*t * (W.card*p) ≤ F.card*w := calc
    _ = 32*t * ∑ _x ∈ W, p := by simp
    _ ≤ 32*t * ∑ x ∈ W, (F.filter (fun U => x ∈ closedOut D U)).card :=
      Nat.mul_le_mul_left _ (sum_le_sum h2)
    _ = 32*t * ∑ U ∈ F, (W ∩ closedOut D U).card := by rw [count_incidence F W (closedOut D)]
    _ = ∑ U ∈ F, 32*t*(W ∩ closedOut D U).card := mul_sum _ _ _
    _ ≤ ∑ _U ∈ F, w := sum_le_sum h3
    _ = _ := by simp
  apply Nat.le_of_mul_le_mul_right _ hw
  exact (Nat.mul_le_mul_left _ h1).trans ((show p*(4*t)*(8*W.card)=32*t*(W.card*p) by ring).le.trans hb)

/-- Count lists by induction on their length. The incidence sum replaces
an explicit type of ordered lists. -/
theorem many_offers {w t r d : ℕ} (hw : 0 < w) (ht : 0 < t) (hr : 0 < r)
    (k : ℕ) (h : Offers D G F (k+1)) (hG : W ⊆ G)
    (h1 : 4*t*r*w + k*(w*d) ≤ 32*t*r*W.card)
    (h2 : ∀ x ∈ W, 32*t*r*(W ∩ closedOut D {x}).card ≤ w*d)
    (h3 : ∀ U ∈ F, 32*t*(W ∩ closedOut D U).card ≤ w) :
    (4*t)^(k+1) ≤ F.card := by
  induction k generalizing G W F with
  | zero =>
    rw [pow_succ]
    apply branch_average hw _ _ h3
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*t*r by positivity)
      linarith only [h1]
    · intro x hx
      rw [pow_zero]
      exact card_pos.mpr (h.next (hG hx)).not_empty
  | succ k ih =>
    rw [pow_succ]
    apply branch_average hw _ _ h3
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*t*r by positivity)
      linarith only [h1,Nat.zero_le ((k+1)*(w*d))]
    · intro x hx
      let U := W \ closedOut D {x}
      have ht' : U ⊆ W := sdiff_subset
      have hs : U ⊆ G \ closedOut D {x} := sdiff_subset_sdiff hG Subset.rfl
      refine ih (h.next (hG hx)) hs ?_ ?_ ?_
      · have he : U.card + (W ∩ closedOut D {x}).card = W.card := by
          exact card_sdiff_add_card_inter W _
        have hmul := congrArg (fun i => 32*t*r*i) he
        change 32*t*r * (U.card + (W ∩ closedOut D {x}).card) = 32*t*r*W.card at hmul
        linarith only [h1,hmul,h2 x hx]
      · intro y hy
        exact (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter ht' Subset.rfl))).trans
          (h2 y (ht' hy))
      · intro T hT
        exact (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter ht' Subset.rfl))).trans
          (h3 T (mem_filter.mp hT).1)

/-- The number of witnesses allowed per layer. -/
def width (t r d : ℕ) := t*r/d+1
def total (t r d : ℕ) := t * width t r d

theorem width_spec (t r : ℕ) {d : ℕ} (hd : 0 < d) : t*r ≤ width t r d * d := by
  unfold width
  rw [Nat.add_mul,one_mul,Nat.mul_comm (t*r/d)]
  have := Nat.mod_lt (t*r) hd
  have := Nat.mod_add_div (t*r) d
  omega

theorem total_spec (t r : ℕ) {d : ℕ} (hd : 0 < d) : t^2*r ≤ total t r d * d := by
  have hh := Nat.mul_le_mul_left t (width_spec t r hd)
  unfold total
  linarith only [hh]

theorem many {w t r d : ℕ} (hw : 0 < w) (ht : 0 < t) (hr : 0 < r)
    (h : Offers D G F (width t r d)) (hG : W ⊆ G)
    (h1 : w ≤ 4*W.card)
    (h2 : ∀ x ∈ W, 32*t*r*(W ∩ closedOut D {x}).card ≤ w*d)
    (h3 : ∀ U ∈ F, 32*t*(W ∩ closedOut D U).card ≤ w) :
    (4*t)^(width t r d) ≤ F.card := by
  apply many_offers hw ht hr _ h hG _ h2 h3
  have hl := Nat.mul_le_mul_left w (Nat.div_mul_le_self (t*r) d)
  have hu := Nat.mul_le_mul_left (8*t*r) h1
  linarith only [hl,hu,Nat.zero_le (t*r*w)]

end QuasiKernelBounds.Overlap

/- Labels -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {E P S J G : Finset V} {h t r n A k s : ℕ}

theorem full_offers (D : Digraph V) (S : Finset V) (k : ℕ) :
    Offers D S (choices D S) k := by
  intro Q hQ T hT _
  obtain ⟨R,hR,hr⟩ := hQ.extend
  exact ⟨R,mem_choices.mpr hR,hT.trans hr⟩

theorem covers_offer (hj : Below D S G) (k : ℕ) :
    ∃ (F : Finset (Finset V)) (w : Finset V → Finset V), Offers D G F k ∧
      (∀ Q ∈ F, MaximalQ D S Q ∧ w Q ⊆ Q ∧ (w Q).card ≤ k ∧ w Q ⊆ G) ∧
      (∀ Q ∈ F, ∀ R ∈ F, w Q = w R → Q = R) := by
  classical
  let X := G.powerset.filter fun T =>
    T.card ≤ k ∧ ∃ U, Inside D G U ∧ T ⊆ U
  have ext (T : Finset V) (ht : T ∈ X) : ∃ Q, MaximalQ D S Q ∧ T ⊆ Q := by
    obtain ⟨U,hU,hT⟩ := (mem_filter.mp ht).2.2
    obtain ⟨Q,hQ,hq⟩ := hj.extend hU
    exact ⟨Q,mem_choices.mp hQ,hT.trans hq⟩
  choose! f hf using ext
  let F := X.image f
  have rev (Q : Finset V) (hq : Q ∈ F) : ∃ T ∈ X, f T = Q := mem_image.mp hq
  choose! w hw using rev
  refine ⟨F,w,?_,?_,?_⟩
  · intro U hU T ht hc
    have hmem : T ∈ X := mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hU.sub),hc,U,hU,ht⟩
    exact ⟨f T,mem_image_of_mem _ hmem,(hf T hmem).2⟩
  · intro Q hq
    obtain ⟨hw',he⟩ := hw Q hq
    have hc := hf _ hw'
    rw [he] at hc
    exact ⟨hc.1,hc.2,(mem_filter.mp hw').2.1,mem_powerset.mp (mem_filter.mp hw').1⟩
  · intro Q hq R hr he
    exact (hw Q hq).2.symm.trans ((congrArg f he).trans (hw R hr).2)

/-- Clearing all small surviving stars in a temporary graph allows us to encode
the layers of the selected witnesses using only points in the actual blocks. -/
theorem Controls.labeled (g : Controls D E P S h n) (hc : Cap D E S r)
    (ha : E.card < 2^A) (hs : 0 < s) (hj : Below D S G)
    (hh : ∀ x ∈ G ∩ E, s ≤ deg D E S x) (k : ℕ) :
    ∃ F w lab, Offers D G F k ∧ Menu D E P S False k h (A*(2*r/s)) F w lab := by
  classical
  obtain ⟨F,w,hf,hw,hkey⟩ := covers_offer hj k
  have el (Q : Finset V) (hq : Q ∈ F) : Q ⊆ E :=
    g.elig S (Below.refl _ _) Q (mem_choices.mpr (hw Q hq).1)
  have loc (Q : Finset V) (hq : Q ∈ F) :
      ∃ B ⊆ block D S Q ∩ E, B.card ≤ A*(2*r/s) ∧
        ∀ x ∈ w Q, ∃ y ∈ B, y ∈ closedOut D {x} := by
    obtain ⟨hQ,hsub,_,hwG⟩ := hw Q hq
    have he := hsub.trans (el Q hq)
    refine hit_stars hs (hc _ hQ.toInside) (fun x => closedOut D {x}) ?_
      ((card_le_card he).trans_lt ha)
    intro x hx
    refine (hh _ (mem_inter.mpr ⟨hwG hx,he hx⟩)).trans (card_le_card ?_)
    intro y hy
    obtain ⟨h1,h2⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨block_mono D Subset.rfl
      (singleton_subset_iff.mpr (hsub hx)) h1,h2⟩,(mem_inter.mp h1).1⟩
  choose! lab hl using loc
  refine ⟨F,w,lab,hf,fun _ hq => (hw _ hq).1,fun _ hq => (hw _ hq).2.1,
    fun _ hq => (card_le_card inter_subset_left).trans (hw _ hq).2.2.1,?_,?_,?_,hkey,
    fun hf => hf.elim,?_⟩
  · intro Q hq
    have hsub := (hw Q hq).2.1
    exact mem_sparse.mpr ⟨sdiff_subset.trans (hsub.trans (el Q hq)),
      (card_le_card (sdiff_subset_sdiff hsub Subset.rfl)).trans
        (g.high _ (Below.refl _ _) Q (mem_choices.mpr (hw Q hq).1))⟩
  · exact fun Q hq => mem_sparse.mpr ⟨(hl Q hq).1.trans inter_subset_right,(hl Q hq).2.1⟩
  · exact fun Q hq => (hl Q hq).1.trans inter_subset_left
  · exact fun _ Q hq x hx => (hl Q hq).2.2 _ (mem_inter.mp hx).1

end QuasiKernelBounds.Overlap

/- Halving -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {E W S J G F : Finset V} {t r d : ℕ}

def Halve (D : Digraph V) (E W S : Finset V) (r t : ℕ) : Prop :=
  ∃ J, Below D S J ∧ vol E S ≤ vol E J + 32*t*r ∧ 2*vol W J ≤ W.card

/-- Failure gives a residual in which the same bound on the cost of further
losses applies to *all* continuations, even ones using different pivot sizes. -/
structure Stuck (D : Digraph V) (E W J : Finset V) (r t d : ℕ) : Prop where
  marks : 0 < W.card
  dense : W.card ≤ 2*vol W J
  ratio : ∀ G, Below D J G →
    32*t*r*(vol W J - vol W G) ≤ W.card*(vol E J - vol E G)
  cost : Cap D E J r
  degree : ∀ x ∈ W, deg D E J x ≤ d

theorem stuck_of_fail (hc : Cap D E S r) (hw : W ⊆ S) (hw' : 0 < W.card)
    (hd : ∀ x ∈ W, deg D E S x ≤ d) (hf : ¬Halve D E W S r t) :
    ∃ J, Below D S J ∧ Stuck D E W J r t d := by
  classical
  let X := S.powerset.filter (Below D S)
  let score (J : Finset V) := W.card*vol E J + 32*t*r*(W.card - vol W J)
  have hs : S ∈ X := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,Below.refl _ _⟩
  obtain ⟨J,hj,hmax⟩ := X.exists_max_image score ⟨S,hs⟩
  have hb := (mem_filter.mp hj).2
  have h0 := hmax S hs
  have he : vol W S = W.card := by unfold vol; rw [inter_eq_right.mpr hw]
  unfold score at h0
  rw [he,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at h0
  have hu : vol E S ≤ vol E J + 32*t*r := by
    apply Nat.le_of_mul_le_mul_left _ hw'
    have hsub := Nat.mul_le_mul_left (32*t*r) (Nat.sub_le W.card (vol W J))
    linarith only [h0,hsub]
  refine ⟨J,hb,hw',?_,?_,hc.below hb, fun x hx =>
    (deg_mono D E hb.sub x).trans (hd x hx)⟩
  · by_contra! had
    exact hf ⟨J,hb,hu,had.le⟩
  intro G hg
  have hx := hmax G (mem_filter.mpr ⟨mem_powerset.mpr (hg.sub.trans hb.sub),hb.trans hg⟩)
  unfold score at hx
  have heq : W.card - vol W G = W.card - vol W J + (vol W J - vol W G) := by
    have := vol_le W J
    have := vol_mono W hg.sub
    omega
  rw [heq] at hx
  have hv := Nat.sub_add_cancel (vol_mono E hg.sub)
  have hmul := Nat.mul_le_mul_left W.card hv.ge
  linarith only [hx,hmul]

theorem Stuck.survive (g : Stuck D E W J r t d) (ht : 0 < t) (hr : 0 < r)
    (hg : Below D J G) (hcost : vol E J ≤ vol E G + 5*t*r) :
    W.card ≤ 4*vol W G := by
  have hv := g.ratio G hg
  have h1 := Nat.mul_le_mul_left W.card (show vol E J - vol E G ≤ 5*t*r by omega)
  have h2 := Nat.mul_le_mul_left (32*t*r) (Nat.sub_add_cancel (vol_mono W hg.sub)).ge
  have h3 := Nat.mul_le_mul_left (16*t*r) g.dense
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t*r by positivity)
  linarith only [hv,h1,h2,h3,Nat.zero_le (t*r*W.card)]

theorem Stuck.one (g : Stuck D E W J r t d) (hi : F ⊆ J)
    (hind : D.IsIndependent (F : Set V)) :
    32*t*r*vol W (block D J F) ≤ W.card*vol E (block D J F) := by
  have hh := g.ratio _ (pivot hi hind)
  have hv (Y : Finset V) : vol Y J - vol Y (J \ closedOut D F) = vol Y (block D J F) := by
    unfold block
    rw [← vol_step Y J (closedOut D F),Nat.add_sub_cancel_left]
  rw [hv W,hv E] at hh
  exact hh

theorem Stuck.cover (g : Stuck D E W J r t d) (hr : 0 < r)
    (hs : Below D J S) (hq : Inside D S F) :
    32*t*vol W (block D S F) ≤ W.card := by
  obtain ⟨Q,hQ,ht⟩ := hs.lift _ hq
  refine (Nat.mul_le_mul_left _ (vol_mono W (block_mono D hs.sub ht))).trans ?_
  apply Nat.le_of_mul_le_mul_right _ hr
  have h1 := g.one hQ.sub hQ.ind
  have h2 := Nat.mul_le_mul_left W.card (g.cost Q hQ)
  linarith only [h1,h2]

theorem Stuck.many (g : Stuck D E W J r t d) (ht : 0 < t) (hr : 0 < r)
    (hs : Below D J S) (hg : Below D S G) (hcost : vol E J ≤ vol E G + 5*t*r)
    {U : Finset (Finset V)} (hu : Offers D G U (width t r d))
    (hF : ∀ Q ∈ U, MaximalQ D S Q) :
    (4*t)^(width t r d) ≤ U.card := by
  have hbg := hs.trans hg
  have hx : G ∩ W ⊆ G := inter_subset_left
  apply QuasiKernelBounds.Overlap.many g.marks ht hr hu hx (g.survive ht hr hbg hcost)
  · intro x hxx
    obtain ⟨hxg,hxw⟩ := mem_inter.mp hxx
    have h1 := g.one (singleton_subset_iff.mpr (hbg.sub hxg)) (single_ind D x)
    have h2 := g.degree x hxw
    have hh : G ∩ W ∩ closedOut D {x} ⊆ block D J {x} ∩ W :=
      fun y hy => by
        obtain ⟨hgy,hwy⟩ := mem_inter.mp (mem_inter.mp hy).1
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hy).2,hbg.sub hgy⟩,hwy⟩
    exact (Nat.mul_le_mul_left _ (card_le_card hh)).trans (h1.trans (Nat.mul_le_mul_left _ h2))
  · intro Q hq
    have hh : G ∩ W ∩ closedOut D Q ⊆ block D S Q ∩ W :=
      fun y hy => by
        obtain ⟨hgy,hwy⟩ := mem_inter.mp (mem_inter.mp hy).1
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hy).2,hg.sub hgy⟩,hwy⟩
    exact (Nat.mul_le_mul_left _ (card_le_card hh)).trans (g.cover hr hs (hF _ hq).toInside)

end QuasiKernelBounds.Overlap

/- Compress -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {E W P S J : Finset V} {t r d A n h s b : ℕ}

/-- In the initial regime the full union gives enough compression. -/
theorem Stuck.base (g : Stuck D E W J r t d) (hA : 4*E.card ≤ 2^A)
    (ht : 16 ≤ t) (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ t^2)
    (he : E.card ≤ t^3*r)
    (hel : ∀ S, Below D J S → ∀ Q ∈ choices D S, Q ⊆ E) : False := by
  let u := total t r d
  have ht0 : 0 < t := by omega
  have hru : r ≤ u := by
    apply Nat.le_of_mul_le_mul_right _ hd
    exact (show r*d ≤ t^2*r by rw [Nat.mul_comm r]; exact Nat.mul_le_mul_right _ hd').trans
      (total_spec t r hd)
  have hh : Controls D E E J 0 r := by
    refine ⟨hel,?_,?_⟩
    · intro S hs Q hq
      rw [sdiff_eq_empty_iff_subset.mpr (hel _ hs _ hq)]
      simp
    · exact fun S hs Q hq => g.cost.below hs Q (mem_choices.mp hq).toInside
  obtain ⟨K,hk,hk1,hk2⟩ := hh.normalize (u:=u) g.cost hA (by omega : 3 ≤ t)
    (hru.trans (Nat.le_mul_of_pos_left _ ht0)) (by simp) (he.trans (Nat.mul_le_mul_left _ hru))
  have bound (Q : Finset V) (hq : Q ∈ choices D K) :
      (sparse (hull D E K Q) (t*E.card)).card ≤ 2^r := by
    refine (card_le_card (filter_subset _ (hull D E K Q).powerset)).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (hh.pool _ hk _ hq)
  have branch (S : Finset V) (hs : Below D K S) (hv : vol E K ≤ vol E S + t*r) :
      Rich D E E S True E.card 0 0 ((4*t)^width t r d) := by
    have hs' := hk.trans hs
    apply (hh.below hs').menu
    exact g.many ht0 hr hs' (Below.refl _ _)
      (by linarith only [hk1,hv,Nat.zero_le (t*r)]) (full_offers D S _) (fun _ hq => mem_choices.mp hq)
  have hx : (4*t)^u ≤ (2^5)^u := calc
    _ = ((4*t)^width t r d)^t := by unfold u total; rw [← pow_mul,Nat.mul_comm t (width t r d)]
    _ ≤ (choices D K).card * 2^r * 2^(t*A*(0+0)) := count_books hA (g.cost.below hk) bound branch
    _ ≤ 2^(4*u)*2^u*1 := by
      rw [show t*A*(0+0)=0 by simp,pow_zero]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hk2 (Nat.pow_le_pow_right (by decide) hru))
    _ = _ := by rw [mul_one,← pow_add,← pow_mul,show 4*u+u=5*u by omega]
  have := (Nat.pow_le_pow_iff_left (hr.trans_le hru).ne').mp hx
  omega

/-- Before an actual step, temporarily clear all small stars. -/
def Clearing (D : Digraph V) (E J : Finset V) (r t s : ℕ) : Prop :=
  ∀ S, Below D J S → ∃ G, Below D S G ∧ vol E S ≤ vol E G + t*r ∧
    ∀ x ∈ G ∩ E, s ≤ deg D E S x

theorem Stuck.refined (g : Stuck D E W J r t d) (c : Controls D E P J h n)
    (hA : 4*E.card ≤ 2^A) (hA' : E.card < 2^A) (ht : 3 ≤ t) (hr : 0 < r)
    (hs : 0 < s) (hb : 0 < b) (hbt : 128*b ≤ t)
    (he : E.card ≤ t^3 * total t r d) (hw : n ≤ b*total t r d)
    (hh : A*h ≤ width t r d) (hp : A*(A*(2*r/s)) ≤ width t r d)
    (clear : Clearing D E J r t s) : False := by
  let u := total t r d
  let p := A*(2*r/s)
  have ht0 : 0 < t := by omega
  have htu : width t r d ≤ u := Nat.le_mul_of_pos_left _ ht0
  have hut : n ≤ t*u := hw.trans (Nat.mul_le_mul_right _ (by omega : b ≤ t))
  obtain ⟨K,hk,hk1,hk2⟩ := c.normalize g.cost hA ht hut (hh.trans htu) he
  have bound (Q : Finset V) (hq : Q ∈ choices D K) :
      (sparse (hull D P K Q) (t*width t r d)).card ≤ (4*b)^u :=
    sparse_le hb ((c.pool K hk Q hq).trans hw)
  have branch (S : Finset V) (hs' : Below D K S) (hv : vol E K ≤ vol E S + t*r) :
      Rich D E P S False (width t r d) h p ((4*t)^width t r d) := by
    have hj := hk.trans hs'
    obtain ⟨G,hg,hcost,hG⟩ := clear S hj
    obtain ⟨F,w,l,hf,hm⟩ := (c.below hj).labeled (g.cost.below hj) hA' hs hg hG (width t r d)
    exact ⟨F,w,l,g.many ht0 hr hj hg (by linarith only [hk1,hv,hcost]) hf hm.maximal,hm⟩
  have hexp : t*A*(h+p) ≤ 2*u := by
    change A*p ≤ _ at hp
    unfold u total
    linarith only [Nat.mul_le_mul_left t hh,Nat.mul_le_mul_left t hp]
  have hx : (4*t)^u ≤ (2^4*(4*b)*2^2)^u := calc
    _ = ((4*t)^width t r d)^t := by unfold u total; rw [← pow_mul,Nat.mul_comm t (width t r d)]
    _ ≤ (choices D K).card * (4*b)^u * 2^(t*A*(h+p)) := count_books hA (g.cost.below hk) bound branch
    _ ≤ 2^(4*u)*(4*b)^u*2^(2*u) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hk2) (Nat.pow_le_pow_right (by decide) hexp)
    _ = _ := by rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
  have hu : 0 < u := Nat.mul_pos ht0 (Nat.succ_pos _)
  have := (Nat.pow_le_pow_iff_left hu.ne').mp hx
  omega

end QuasiKernelBounds.Overlap

/- Sweep -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {E W P S J : Finset V} {t r d A : ℕ}

theorem halve_iter (D : Digraph V) (E P S : Finset V) (r t : ℕ)
    (hh : ∀ J, Below D S J → 0 < vol P J → Halve D E (J ∩ P) J r t)
    (i : ℕ) :
    ∃ K, Below D S K ∧ vol E S ≤ vol E K + i*(32*t*r) ∧ 2^i*vol P K ≤ vol P S := by
  induction i with
  | zero => exact ⟨S,Below.refl _ _,by simp⟩
  | succ i ih =>
    obtain ⟨J,hj,hc,hv⟩ := ih
    by_cases hy : 0 < vol P J
    · obtain ⟨K,hk,hk1,hk2⟩ := hh J hj hy
      have he : vol (J ∩ P) K = vol P K := by
        unfold vol
        rw [← inter_assoc,inter_eq_left.mpr hk.sub]
      rw [he] at hk2
      refine ⟨K,hj.trans hk,?_,?_⟩
      · rw [Nat.succ_mul i]
        omega
      · rw [pow_succ,mul_assoc]
        exact (Nat.mul_le_mul_left _ hk2).trans hv
    · refine ⟨J,hj,?_,?_⟩
      · rw [Nat.succ_mul i]
        omega
      · simp [show vol P J = 0 by omega]

theorem sweep (D : Digraph V) (E P S : Finset V) (r t : ℕ)
    (ha : P.card < 2^A)
    (hh : ∀ J, Below D S J → 0 < vol P J → Halve D E (J ∩ P) J r t) :
    ∃ K, Below D S K ∧ vol E S ≤ vol E K + A*(32*t*r) ∧ Disjoint K P := by
  obtain ⟨K,hk,hc,hv⟩ := halve_iter D E P S r t hh A
  refine ⟨K,hk,hc,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp ?_)⟩
  change vol P K = 0
  by_contra! hp
  exact (Nat.le_mul_of_pos_right (2^A) (Nat.pos_of_ne_zero hp)).not_gt
    (hv.trans_lt ((vol_le P S).trans_lt ha))

/-- A uniform halving result for degrees bounded in the current graph. -/
def Uniform (D : Digraph V) (E : Finset V) (r t d : ℕ) : Prop :=
  ∀ S, Below D univ S → ∀ W : Finset V, W ⊆ S → 0 < W.card →
    (∀ x ∈ W, deg D E S x ≤ d) → Halve D E W S r t

theorem Uniform.clear {t' : ℕ} (g : Uniform D E r t d)
    (ha : E.card < 2^A) (ht : 32*A*t ≤ t') (hj : Below D univ J) :
    Clearing D E J r t' d := by
  intro S hs
  let P := E.filter fun x => deg D E S x ≤ d
  have hp : P.card < 2^A := (card_filter_le _ _).trans_lt ha
  have hh (K : Finset V) (hk : Below D S K) (hx : 0 < vol P K) :
      Halve D E (K ∩ P) K r t := by
    apply g K ((hj.trans hs).trans hk) _ inter_subset_left hx
    exact fun x hy => (deg_mono D E hk.sub x).trans (mem_filter.mp (mem_inter.mp hy).2).2
  obtain ⟨G,hg,hc,hdis⟩ := sweep D E P S r t hp hh
  refine ⟨G,hg,?_,?_⟩
  · linarith only [hc,Nat.mul_le_mul_right r ht]
  · intro x hx
    by_contra! he
    exact disjoint_left.mp hdis (mem_inter.mp hx).1
      (mem_filter.mpr ⟨(mem_inter.mp hx).2,he.le⟩)

/-- Bounds fixed for the proof on one ambient graph. -/
structure Ambient (D : Digraph V) (E : Finset V) (r A : ℕ) : Prop where
  pos : 0 < r
  size : 4*E.card ≤ 2^A
  cap : Cap D E univ r
  elig : ∀ S, Below D univ S → ∀ Q ∈ choices D S, Q ⊆ E

theorem Ambient.lt (g : Ambient D E r A) : E.card < 2^A := by
  have := g.size
  have : 0 < (2:ℕ)^A := by positivity
  omega

theorem Ambient.base (g : Ambient D E r A)
    (ht : 16 ≤ t) (he : E.card ≤ t^3*r) : Uniform D E r t (t^2) := by
  intro S hs W hw hw' hd
  by_contra hf
  obtain ⟨J,hj,st⟩ := stuck_of_fail (g.cap.below hs) hw hw' hd hf
  exact st.base g.size ht g.pos (by positivity) le_rfl he
    (fun _ hk => g.elig _ ((hs.trans hj).trans hk))

theorem Ambient.next (g : Ambient D E r A) {b s t₀ : ℕ}
    (g₀ : Uniform D E r t₀ s) (ht₀ : 32*A*t₀ ≤ t) (hs : 0 < s)
    (ht : 3 ≤ t) (hb : 0 < b) (hbt : 128*b ≤ t) (hd : 0 < d)
    (he : E.card*d ≤ t^5*r) (hw : d ≤ b*t^2) (hp : 2*A^2*d ≤ t*s) :
    Uniform D E r t d := by
  intro S hS W hW hw' hdeg
  by_contra hf
  obtain ⟨J,hj,st⟩ := stuck_of_fail (g.cap.below hS) hW hw' hdeg hf
  have hj' := hS.trans hj
  have c : Controls D E E J 0 r := by
    refine ⟨fun K hk => g.elig K (hj'.trans hk),?_,?_⟩
    · intro K hk Q hq
      rw [sdiff_eq_empty_iff_subset.mpr (g.elig _ (hj'.trans hk) Q hq)]
      simp
    · exact fun K hk Q hq => st.cost.below hk Q (mem_choices.mp hq).toInside
  refine st.refined c g.size g.lt ht g.pos hs hb hbt ?_ ?_ (by simp) ?_
    (g₀.clear g.lt ht₀ hj')
  · apply Nat.le_of_mul_le_mul_right _ hd
    have := Nat.mul_le_mul_left (t^3) (total_spec t r hd)
    linarith only [he,this]
  · apply Nat.le_of_mul_le_mul_right _ hd
    have := Nat.mul_le_mul_left b (total_spec t r hd)
    linarith only [Nat.mul_le_mul_right r hw,this]
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hd hs)
    have h1 := Nat.mul_le_mul_left (A^2*d) (Nat.div_mul_le_self (2*r) s)
    have h2 := Nat.mul_le_mul_right s (width_spec t r hd)
    linarith only [h1,h2,Nat.mul_le_mul_right r hp]

end QuasiKernelBounds.Overlap

/- Threshold -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {E S J : Finset V} {t r d A b s : ℕ}

noncomputable def light (D : Digraph V) (E : Finset V) (a : ℕ) : Finset V :=
  E.filter fun x => deg D E univ x ≤ a

/-- The only consequence of the overlap hypothesis needed for the counting argument. -/
def Heavy (D : Digraph V) (E : Finset V) (r d : ℕ) : Prop :=
  ∀ a ≥ d, ∀ S, Below D univ S → ∀ Q ∈ choices D S, (Q \ light D E a).card ≤ 2*r/a

theorem heavy_overlap {L : ℕ} (hd : 0 < d) (hl : 16*r*L ≤ d^2)
    (ho : OverlapAtMost D L) (hc : Cap D (eligibleVertices D) univ r) :
    Heavy D (eligibleVertices D) r d := by
  intro a ha S hS Q hq
  have hq' := (mem_choices.mp hq).toInside
  refine many_arcs (hd.trans_le ha) (hl.trans (Nat.pow_le_pow_left ha _)) ho hc
    hS hq' sdiff_subset ?_
  intro x hx
  obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
  by_contra! h
  exact hx2 (mem_filter.mpr ⟨hS.eligible hq' hx1,h.le⟩)

theorem Ambient.adaptive (g : Ambient D E r A) (heavy : Heavy D E r d)
    {t₀ : ℕ} (g₀ : Uniform D E r t₀ s) (ht₀ : 32*A*t₀ ≤ t)
    (hs : 0 < s) (hd : 0 < d) (ht : 3 ≤ t) (hb : 0 < b) (hbt : 128*b ≤ t)
    (he : E.card*d ≤ t^5*r) (hh : 2*A ≤ t) (hp : 2*A^2*d ≤ t*s)
    (hS : Below D univ S) (hw : 0 < vol (light D E d) S)
    (hl : vol (light D E d) S * d ≤ 32*b*t^3*r) :
    Halve D E (S ∩ light D E d) S r t := by
  by_contra hf
  let P := light D E d
  let W := S ∩ P
  have hW : ∀ x ∈ W, deg D E S x ≤ d := by
    intro x hx
    exact (deg_mono D E (subset_univ _) _).trans (mem_filter.mp (mem_inter.mp hx).2).2
  obtain ⟨J,hj,st⟩ := stuck_of_fail (g.cap.below hS) inter_subset_left hw hW hf
  have hj' := hS.trans hj
  let n := W.card/(32*t)
  have c : Controls D E P J (2*r/d) n := by
    refine ⟨fun K hk => g.elig K (hj'.trans hk),fun K hk => heavy d le_rfl K (hj'.trans hk),?_⟩
    intro K hk Q hq
    have hs' := hk.sub.trans hj.sub
    have hsub : hull D P K Q ⊆ block D K Q ∩ W := by
      intro x hx
      obtain ⟨hu,hv⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨hu,mem_inter.mpr ⟨hs' (mem_inter.mp hu).2,hv⟩⟩
    apply (Nat.le_div_iff_mul_le (show 0 < 32*t by positivity)).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans
      (st.cover g.pos hk (mem_choices.mp hq).toInside)
  refine st.refined c g.size g.lt ht g.pos hs hb hbt ?_ ?_ ?_ ?_
    (g₀.clear g.lt ht₀ hj')
  · apply Nat.le_of_mul_le_mul_right _ hd
    have := Nat.mul_le_mul_left (t^3) (total_spec t r hd)
    linarith only [he,this]
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 32*t*d by positivity)
    have h1 : n*(32*t) ≤ W.card := Nat.div_mul_le_self _ _
    change W.card * d ≤ _ at hl
    have h2 := Nat.mul_le_mul_left (32*t*b) (total_spec t r hd)
    linarith only [Nat.mul_le_mul_right d h1,h2,hl]
  · apply Nat.le_of_mul_le_mul_right _ hd
    have h1 := Nat.mul_le_mul_left A (Nat.div_mul_le_self (2*r) d)
    linarith only [h1,Nat.mul_le_mul_right r hh,width_spec t r hd]
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hd hs)
    have h1 := Nat.mul_le_mul_left (A^2*d) (Nat.div_mul_le_self (2*r) s)
    have h2 := Nat.mul_le_mul_right s (width_spec t r hd)
    linarith only [h1,h2,Nat.mul_le_mul_right r hp]

theorem Ambient.large_degree (g : Ambient D E r A) (heavy : Heavy D E r d)
    (ha0 : 0 < A) (hd : 0 < d) {a : ℕ} (ha : d ≤ a)
    (hS : Below D univ S) (hdis : Disjoint S (light D E a)) :
    ∃ U, Below D S U ∧ vol E S ≤ vol E U + A*(32*(8*A)*r) ∧
      Disjoint U (light D E (2*a)) := by
  have ha' := hd.trans_le ha
  refine sweep D E (light D E (2*a)) S r (8*A) ((card_filter_le _ _).trans_lt g.lt) ?_
  intro J hj hw
  by_contra hf
  have hdeg : ∀ x ∈ J ∩ light D E (2*a), deg D E J x ≤ 2*a := by
    intro x hx
    exact (deg_mono D E (subset_univ _) _).trans (mem_filter.mp (mem_inter.mp hx).2).2
  obtain ⟨K,hk,st⟩ := stuck_of_fail (g.cap.below (hS.trans hj)) inter_subset_left hw hdeg hf
  have hb := (hS.trans hj).trans hk
  have hsub : choices D K ⊆ sparse E (2*r/a) := by
    intro Q hQ
    have h := heavy a ha K hb Q hQ
    have hqs := (mem_choices.mp hQ).sub.trans (hk.sub.trans hj.sub)
    have hd' : Disjoint Q (light D E a) := Disjoint.mono_left hqs hdis
    rw [sdiff_eq_self_of_disjoint hd'] at h
    exact mem_sparse.mpr ⟨g.elig _ hb Q hQ,h⟩
  have hm := st.many (by positivity) g.pos (Below.refl _ _) (Below.refl _ _)
    (by omega) (full_offers D K _) (fun _ hq => mem_choices.mp hq)
  have hn : (2:ℕ) ^ width (8*A) r (2*a) ≤ 2^(A*(2*r/a)) :=
    (Nat.pow_le_pow_left (by omega : 2 ≤ 4*(8*A)) _).trans
      (hm.trans ((card_le_card hsub).trans (sparse_bits g.size _)))
  have hx := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp hn
  have h1 := Nat.mul_le_mul_right (2*a) hx
  have h2 := Nat.mul_le_mul_left (2*A) (Nat.div_mul_le_self (2*r) a)
  have h3 := width_spec (8*A) r (show 0 < 2*a by omega)
  have h4 := Nat.mul_pos ha0 g.pos
  linarith only [h1,h2,h3,h4]

end QuasiKernelBounds.Overlap

/- Scales -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {A e r : ℕ}

/-- Work at a coarse power scale. This keeps every cost, sample count and
exponent integral, including the transition between the three regimes. -/
structure Window (A e r : ℕ) : Prop where
  big : 16 ≤ A
  lo : 2^28*A^32*r ≤ e
  hi : e ≤ 2^60*A^32*r

def part (A i : ℕ) := (1024*A^32)/2^i
def batch (A i : ℕ) := A^31 + part A i

theorem scale {a b m n : ℕ} (ha : 16 ≤ A) (hm : m ≤ n) (hc : a ≤ b*16^(n-m)) :
    a*A^m ≤ b*A^n := by
  calc
    _ ≤ b*16^(n-m)*A^m := Nat.mul_le_mul_right _ hc
    _ ≤ b*A^(n-m)*A^m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

theorem part_next (A i : ℕ) : 2 * part A (i+1) ≤ part A i := by
  unfold part
  rw [pow_succ 2 i,← Nat.div_div_eq_div_mul,Nat.mul_comm 2]
  exact Nat.div_mul_le_self _ _

theorem batch_lower (ha : 0 < A) (i : ℕ) : 1024*A^32 ≤ batch A i * 2^i := by
  unfold batch part
  have h : 1 ≤ A^31 := Nat.succ_le_of_lt (by positivity)
  have hd := width_spec 1024 (A^32) (show 0 < 2^i by positivity)
  exact hd.trans (Nat.mul_le_mul_right _ (by unfold width; omega))

theorem Window.fourth (z : Window A e r) {i w : ℕ} (h : 16^i*w ≤ e) :
    w*A^96 ≤ 32*batch A i * (128*batch A i)^3*r := by
  have ha := z.big
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^i by positivity)
  have hm := Nat.pow_le_pow_left (batch_lower (show 0 < A by omega) i) 4
  calc
    _ = 16^i*w*A^96 := by ring
    _ ≤ 2^60*A^32*r*A^96 := Nat.mul_le_mul_right _ (h.trans z.hi)
    _ = 2^20*(1024*A^32)^4*r := by ring
    _ ≤ 2^26*(batch A i*2^i)^4*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hm)
    _ = _ := by rw [show 16^i=(2^i)^4 by rw [← pow_mul,mul_comm i,pow_mul]; rfl]; ring

variable {V : Type} [Fintype V] [DecidableEq V] {D : Digraph V} {E S : Finset V}

theorem Ambient.auxiliary (g : Ambient D E r A) (z : Window A E.card r) :
    Uniform D E r (A^26) (A^68) := by
  have ha := z.big
  have ha' : 0 < A := by omega
  have h0 : Uniform D E r (A^23) ((A^23)^2) := by
    apply g.base
    · exact ha.trans (Nat.le_self_pow (by decide) _)
    apply z.hi.trans
    apply Nat.mul_le_mul_right
    calc
      _ ≤ 1*A^69 := scale ha (by decide) (by decide)
      _ = _ := by ring
  apply g.next (b:=A^24) h0
  · calc
      _ = 32*A^24 := by ring
      _ ≤ 1*A^26 := scale ha (by decide) (by decide)
      _ = _ := one_mul _
  · positivity
  · exact (show 3 ≤ A by omega).trans (Nat.le_self_pow (by decide) _)
  · positivity
  · exact (scale ha (m:=24) (n:=26) (a:=128) (b:=1) (by decide) (by decide)).trans_eq (one_mul _)
  · positivity
  · calc
      _ ≤ 2^60*A^32*r*A^68 := Nat.mul_le_mul_right _ z.hi
      _ = 2^60*A^100*r := by ring
      _ ≤ 1*A^130*r := Nat.mul_le_mul_right _ (scale ha (by decide) (by decide))
      _ = _ := by ring
  · calc
      _ = 1*A^68 := (one_mul _).symm
      _ ≤ 1*A^76 := scale ha (by decide) (by decide)
      _ = _ := by ring
  · calc
      _ = 2*A^70 := by ring
      _ ≤ 1*A^72 := scale ha (by decide) (by decide)
      _ = _ := by ring

theorem Ambient.pass (g : Ambient D E r A) (z : Window A E.card r)
    (heavy : Heavy D E r (A^96)) (i : ℕ) (hS : Below D univ S)
    (hw : 0 < vol (light D E (A^96)) S)
    (hw' : 16^i*vol (light D E (A^96)) S ≤ E.card) :
    Halve D E (S ∩ light D E (A^96)) S r (128*batch A i) := by
  have ha := z.big
  have ha' : 0 < A := by omega
  have hb : A^31 ≤ batch A i := Nat.le_add_right _ _
  have hb' : A ≤ batch A i := (Nat.le_self_pow (by decide) _).trans hb
  have ht := Nat.mul_le_mul_left 128 hb
  refine g.adaptive heavy (g.auxiliary z) ?_ (by positivity) (by positivity) ?_
    (show 0 < batch A i by omega) le_rfl ?_ (by omega) ?_ hS hw (z.fourth hw')
  · calc
      _ = 32*A^27 := by ring
      _ ≤ 128*A^31 := scale ha (by decide) (by decide)
      _ ≤ _ := ht
  · omega
  · calc
      _ ≤ 2^60*A^32*r*A^96 := Nat.mul_le_mul_right _ z.hi
      _ = 2^60*A^128*r := by ring
      _ ≤ 128^5*A^155*r := Nat.mul_le_mul_right _ (scale ha (by decide) (by decide))
      _ = (128*A^31)^5*r := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
  · calc
      _ = 2*A^98 := by ring
      _ ≤ 128*A^99 := scale ha (by decide) (by decide)
      _ = 128*A^31*A^68 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ht

end QuasiKernelBounds.Overlap

/- Budget -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

variable {D : Digraph V} {E S : Finset V} {r A d : ℕ}

/-- Four halvings at each scale give a factor of 16 in the remaining marks.
The extra term on the left pays for all subsequent geometric terms. -/
theorem Ambient.decrease (g : Ambient D E r A) (z : Window A E.card r)
    (heavy : Heavy D E r (A^96)) (i : ℕ) :
    ∃ S, Below D univ S ∧ 16^i * vol (light D E (A^96)) S ≤ E.card ∧
      E.card + 2*part A i * (16384*r) ≤
        vol E S + (i*A^31+2*part A 0)*(16384*r) := by
  let P := light D E (A^96)
  induction i with
  | zero =>
    refine ⟨univ,Below.refl _ _,?_,?_⟩
    · simpa [vol] using (show P.card ≤ E.card from card_filter_le _ _)
    · simp [vol]
  | succ i ih =>
    obtain ⟨S,hS,hw,hp⟩ := ih
    have hh (J : Finset V) (hj : Below D S J) (hw' : 0 < vol P J) :
        Halve D E (J ∩ P) J r (128*batch A i) :=
      g.pass z heavy i (hS.trans hj) hw' ((Nat.mul_le_mul_left _ (vol_mono _ hj.sub)).trans hw)
    obtain ⟨K,hk,hc,hl⟩ := halve_iter D E P S r (128*batch A i) hh 4
    refine ⟨K,hS.trans hk,?_,?_⟩
    · rw [pow_succ 16 i,mul_assoc]
      exact (Nat.mul_le_mul_left _ hl).trans hw
    · have hq := Nat.mul_le_mul_right r (part_next A i)
      unfold batch at hc
      linarith only [hq,hc,hp]

theorem Ambient.light_sweep (g : Ambient D E r A) (z : Window A E.card r)
    (heavy : Heavy D E r (A^96)) :
    ∃ S, Below D univ S ∧ Disjoint S (light D E (A^96)) ∧
      E.card ≤ vol E S + (2049*A^32)*(16384*r) := by
  obtain ⟨S,hs,hw,hp⟩ := g.decrease z heavy A
  refine ⟨S,hs,?_,?_⟩
  · apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    change vol (light D E (A^96)) S = 0
    by_contra! hx
    have h1 := (Nat.le_mul_of_pos_right (16^A) (Nat.pos_of_ne_zero hx)).trans hw
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 16) A).not_gt (h1.trans_lt g.lt)
  · have hp0 : part A 0 = 1024*A^32 := by simp [part]
    rw [hp0] at hp
    linarith only [hp,Nat.zero_le (part A A*r)]

theorem Ambient.high_sweep (g : Ambient D E r A) (heavy : Heavy D E r d)
    (ha : 0 < A) (hd : 0 < d) (hS : Below D univ S) (hs : Disjoint S (light D E d)) :
    vol E S ≤ 256*A^3*r := by
  have hit (i : ℕ) : ∃ K, Below D univ K ∧ Disjoint K (light D E (2^i*d)) ∧
      vol E S ≤ vol E K + i*(A*(32*(8*A)*r)) := by
    induction i with
    | zero => exact ⟨S,hS,by simpa using hs,by simp⟩
    | succ i ih =>
      obtain ⟨K,hk,hdis,hc⟩ := ih
      have hle : d ≤ 2^i*d := Nat.le_mul_of_pos_left _ (by positivity)
      obtain ⟨U,hu,hv,hd'⟩ := g.large_degree heavy ha hd hle hk hdis
      rw [show 2^(i+1)*d = 2*(2^i*d) by ring]
      exact ⟨U,hk.trans hu,hd',by rw [Nat.succ_mul i]; omega⟩
  obtain ⟨K,_,hk,hc⟩ := hit A
  have hsub : E ⊆ light D E (2^A*d) := by
    intro x hx
    exact mem_filter.mpr ⟨hx,(vol_le _ _).trans (g.lt.le.trans (Nat.le_mul_of_pos_right _ hd))⟩
  have he : vol E K = 0 := card_eq_zero.mpr
    (disjoint_iff_inter_eq_empty.mp (Disjoint.mono_right hsub hk))
  linarith only [hc,he]

theorem Ambient.contradiction (g : Ambient D E r A) (z : Window A E.card r)
    (heavy : Heavy D E r (A^96)) : False := by
  have h0 := z.big
  have ha : 0 < A := by omega
  obtain ⟨S,hS,hs,hp⟩ := g.light_sweep z heavy
  have hu := g.high_sweep heavy ha (by positivity) hS hs
  have hpow := Nat.mul_le_mul_right r (Nat.pow_le_pow_right ha (by decide : 3 ≤ 32))
  have hn := Nat.mul_pos (show 0 < A^32 by positivity) g.pos
  linarith only [hp,hu,hpow,hn,z.lo]

end QuasiKernelBounds.Overlap

/- Window -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {A C e r L : ℕ}

theorem slow_power {x m : ℕ} (h : 2*m ≤ x) (hx : 0 < x) : (x+1)^m ≤ 2*x^m := by
  have aux (j : ℕ) (hj : j ≤ m) : (x-j)*(x+1)^j ≤ x*x^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (x-(j+1)) * (x+1) ≤ (x-j) * x := by
        rw [show x-j = x-(j+1)+1 by omega]
        linarith only [Nat.sub_le x (j+1)]
      have h2 := Nat.mul_le_mul_right x (ih (by omega))
      have h3 := Nat.mul_le_mul_right ((x+1)^j) h1
      rw [pow_succ (x+1) j, pow_succ x j]
      linarith only [h2,h3]
  apply Nat.le_of_mul_le_mul_left _ hx
  have h0 : x ≤ 2*(x-m) := by omega
  have h1 := Nat.mul_le_mul_right ((x+1)^m) h0
  linarith only [aux m le_rfl,h1]

/-- A bit budget that absorbs all label costs. -/
theorem bit_budget (ha : 8192 ≤ A) : 4 * (2^60 * A^224) ≤ 2^A := by
  induction A,ha using Nat.le_induction with
  | base =>
    have step (i j k l n : ℕ) (hle : i+(j+k*l) ≤ n) :
        (2:ℕ)^i * (2^j * (2^k)^l) ≤ 2^n := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) hle
    exact step 2 60 13 224 8192 (by decide)
  | succ a ha ih =>
    have h1 := slow_power (x:=a) (m:=224) (by omega) (by omega)
    calc
      _ ≤ 4*(2^60*(2*a^224)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = 4*(2^60*a^224)*2 := by ring
      _ ≤ _ := by rw [pow_succ 2 a]; exact Nat.mul_le_mul_right _ ih

theorem window_exists (hr : 0 < r) (he : 2^28 * 8192^32 * r ≤ e) :
    ∃ A, 8192 ≤ A ∧ Window A e r := by
  let X := (range (e+1)).filter fun j => 2^28*j^32*r ≤ e
  have mem (j : ℕ) (h : 2^28*j^32*r ≤ e) : j ∈ X := by
    have hje : j ≤ e := calc
      _ ≤ j^32 := Nat.le_self_pow (by decide) _
      _ ≤ 2^28*j^32 := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2^28*j^32*r := Nat.le_mul_of_pos_right _ hr
      _ ≤ _ := h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hje),h⟩
  obtain ⟨a,ha,hm⟩ := X.exists_max_image id ⟨8192,mem _ he⟩
  have ha' : 8192 ≤ a := hm _ (mem _ he)
  refine ⟨a,ha',by omega,(mem_filter.mp ha).2,?_⟩
  have hnext : e < 2^28*(a+1)^32*r := by
    by_contra! h
    exact (Nat.lt_succ_self a).not_ge (hm (a+1) (mem _ h))
  calc
    _ ≤ 2^28*(a+1)^32*r := hnext.le
    _ ≤ 2^28*(2*a)^32*r := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = 2^60*a^32*r := by ring

theorem window_of_failure (hr : 0 < r)
    (hsmall : (2^28 * 8192^32)^6 ≤ C) (hlarge : 16*(2^60)^6 ≤ C)
    (hf : C * (L+1) * r^7 < e^6) :
    ∃ A, Window A e r ∧ 4*e ≤ 2^A ∧ 16*r*L ≤ (A^96)^2 := by
  have he : 2^28 * 8192^32 * r ≤ e := by
    by_contra! h
    have h1 : (2^28 * 8192^32)^6 ≤ C * (L+1) :=
      hsmall.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    refine hf.not_ge ?_
    calc
      _ ≤ (2^28 * 8192^32 * r)^6 := Nat.pow_le_pow_left h.le _
      _ = (2^28 * 8192^32)^6 * r^6 := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul h1 (Nat.pow_le_pow_right hr (by decide))
  obtain ⟨a,ha,z⟩ := window_exists hr he
  have hs : 16*r*(L+1) ≤ a^192 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^60)^6 * r^6 by positivity)
    calc
      _ = 16*(2^60)^6 * (L+1) * r^7 := by ring
      _ ≤ C*(L+1)*r^7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlarge)
      _ ≤ e^6 := hf.le
      _ ≤ (2^60*a^32*r)^6 := Nat.pow_le_pow_left z.hi _
      _ = _ := by ring
  refine ⟨a,z,?_,?_⟩
  · have h1 : r ≤ a^192 := (show r ≤ 16*r*(L+1) from
      (show r ≤ 16*r by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans hs
    calc
      _ ≤ 4*(2^60*a^32*r) := Nat.mul_le_mul_left _ z.hi
      _ ≤ 4*(2^60*a^32*a^192) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = 4*(2^60*a^224) := by ring
      _ ≤ _ := bit_budget ha
  · rw [← pow_mul]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ L)).trans hs

end QuasiKernelBounds.Overlap

/- Family -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The single-step bound is counted on the eligible vertices only. -/
def StepBound (C : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (D : Digraph W) (L : ℕ),
  OverlapAtMost D L → ∃ Q, OutwardQuasiKernel D Q ∧
    (eligibleVertices D).card ^ 6 ≤ C * (L+1) * ((closedOut D Q ∩ eligibleVertices D).card) ^ 7

theorem overlap_induce (D : Digraph V) {L : ℕ} (h : OverlapAtMost D L)
    (I : Finset V) (hi : D.IsIndependent (I : Set V)) :
    OverlapAtMost (D.induce {x | x ∉ closedOut D I}) L := by
  classical
  let R := {x : V | x ∉ closedOut D I}
  let f := subtypeEmbedding (· ∈ R)
  intro Q hQ x hx y hy hxy
  obtain ⟨U,hU,hsub,_⟩ := liftQuasiKernel D I hi Q hQ
  have hsmall := h U hU x.val (hsub (mem_map.mpr ⟨x,hx,rfl⟩)) y.val
    (hsub (mem_map.mpr ⟨y,hy,rfl⟩)) (fun h' => hxy (Subtype.ext h'))
  let T := commonEligible (D.induce R) x y
  have hs : T.map f ⊆ commonEligible D x.val y.val := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
    obtain ⟨ha,hb,he⟩ := (mem_filter.mp hz).2
    have hh := (mem_sdiff.mp (eligible_residual_subset D I hi
      (mem_map.mpr ⟨z,(mem_eligibleVertices (D.induce R) z).mpr he,rfl⟩))).1
    exact mem_filter.mpr ⟨mem_univ _,ha,hb,(mem_eligibleVertices _ _).mp hh⟩
  exact (card_map (f := f) (s := T)) ▸ (card_le_card hs).trans hsmall

/-- Discrete potential estimate. Each step pays for the next unit of the seventh root. -/
theorem pay {C e r k : ℕ} (he : 0 < e) (hr : r ≤ e)
    (h : e ^ 6 ≤ C * r ^ 7) (hk : k ^ 7 ≤ 7 ^ 7 * C * (e-r)) :
    (k+1)^7 ≤ 7^7 * C * e := by
  by_contra! hx
  have hr0 : 0 < r := by
    by_contra! h0
    have := Nat.eq_zero_of_le_zero h0
    rw [this] at h
    have hh : 0 < e^6 := by positivity
    norm_num at h
    omega
  have htr : 7 * e < (k+1)*r := by
    by_contra! hh
    have hh' := Nat.pow_le_pow_left hh 7
    have hstrict : (7*e)^7 < ((k+1)*r)^7 := calc
      _ = 7^7 * e * e^6 := by ring
      _ ≤ 7^7 * e * (C * r^7) := Nat.mul_le_mul_left _ h
      _ = 7^7 * C * e * r^7 := by ring
      _ < (k+1)^7 * r^7 := Nat.mul_lt_mul_of_pos_right hx (by positivity)
      _ = _ := by ring
    exact hh'.not_gt hstrict
  have hd : (k+1)^7 ≤ k^7 + 7*(k+1)^6 := by
    have hp : 0 ≤ 21*k^5+70*k^4+105*k^3+84*k^2+35*k+6 := Nat.zero_le _
    linarith only [hp]
  have h1 : k^7 * e ≤ (k+1)^7 * (e-r) := calc
    _ ≤ (7^7 * C * (e-r)) * e := Nat.mul_le_mul_right _ hk
    _ = 7^7 * C * e * (e-r) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hx.le
  have h2 : 7 * (k+1)^6 * e < (k+1)^7 * r := by
    have hp := Nat.mul_lt_mul_of_pos_left htr (show 0 < (k+1)^6 by positivity)
    linarith only [hp]
  have h3 := Nat.mul_le_mul_right e hd
  have h4 : (k+1)^7 * (e-r) + (k+1)^7 * r = (k+1)^7 * e := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hr]
  linarith only [h1,h2,h3,h4]

theorem family {C : ℕ} (hstep : StepBound C) (D : Digraph V)
    (L : ℕ) (h : OverlapAtMost D L) :
    ∃ (k : ℕ) (T : Fin k → Finset V), k^7 ≤ 7^7 * (C * (L+1)) * (eligibleVertices D).card ∧
      IsCoveringFamily D T := by
  classical
  suffices hh : ∀ n : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ E : Digraph W, OverlapAtMost E L →
      ∃ (k : ℕ) (T : Fin k → Finset W), k^7 ≤ 7^7 * (C * (L+1)) * (eligibleVertices E).card ∧
        IsCoveringFamily E T from hh _ V rfl D h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ hW E hE
    by_cases hNe : Nonempty W
    · let : Nonempty W := hNe
      obtain ⟨Q,hQ,hDrop⟩ := hstep W E L hE
      let R : Set W := {x | x ∉ closedOut E Q}
      have hR : Fintype.card R < n := by
        change Fintype.card {x : W // x ∉ closedOut E Q} < n
        rw [complement_closedOut_card, ← hW]
        apply (card_compl_lt_iff_nonempty _).mpr
        exact (quasiKernel_nonempty E Q hQ).mono (subset_closedOut E Q)
      obtain ⟨k,T,hk,hT,hCover⟩ := ih _ hR R rfl (E.induce R) (overlap_induce E hE Q hQ.1)
      have hLift (i : Fin k) : ∃ P : Finset W, OutwardQuasiKernel E P ∧
          (closedOut (E.induce R) (T i)).map (subtypeEmbedding (· ∈ R)) ⊆ closedOut E P := by
        obtain ⟨P,hP,hTP,_⟩ := liftQuasiKernel E Q hQ.1 (T i) (hT i)
        exact ⟨P,hP,(closedOut_induce_map E R (T i)).trans (closedOut_mono E hTP)⟩
      choose P hP hCP using hLift
      refine ⟨k+1,Fin.cases Q P,?_ ,?_ ,?_⟩
      · have he := card_pos.mpr ((quasiKernel_nonempty E Q hQ).mono (subset_eligibleVertices E Q hQ))
        exact pay he (card_le_card inter_subset_right) hDrop
          (hk.trans (Nat.mul_le_mul_left _ (eligible_residual_card_le E Q hQ.1)))
      · intro i
        exact Fin.cases hQ hP i
      · intro x
        by_cases hx : x ∈ closedOut E Q
        · exact ⟨0,hx⟩
        · let y : R := ⟨x,hx⟩
          obtain ⟨i,hi⟩ := hCover y
          exact ⟨i.succ,hCP i (mem_map.mpr ⟨y,hi,rfl⟩)⟩
    · let : IsEmpty W := not_nonempty_iff.mp hNe
      exact ⟨0,Fin.elim0,by simp,fun i => i.elim0,isEmptyElim⟩

end QuasiKernelBounds.Overlap

/- Consequences -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

variable {V : Type} [Fintype V] [DecidableEq V]

theorem small_of_step {C : ℕ} (hC : 0 < C) (hstep : StepBound C) :
    ∃ c : ℕ, 0 < c ∧ ∀ (n L : ℕ) (D : Digraph (Fin n)), OverlapAtMost D L → SourceFree D →
      ∃ Q, OutwardQuasiKernel D Q ∧ n ^ 7 ≤ c * (L + 1) * (n-Q.card) ^ 8 := by
  classical
  refine ⟨3^7 * (7^7 * C), by positivity, ?_⟩
  intro n L D h hSrc
  obtain ⟨Q,hQ,hmin⟩ := exists_minimum_quasiKernel D
  refine ⟨Q,hQ,?_⟩
  let R : Set (Fin n) := {x | x ∉ closedOut D Q}
  let z := n - Q.card
  obtain ⟨k,T,hk,hT,hCov⟩ := family hstep (D.induce R) L (overlap_induce D h Q hQ.1)
  have hc := minimumKernel_exchange D hSrc Q hQ hmin k T hT hCov
  rw [Fintype.card_fin] at hc
  have he : (eligibleVertices (D.induce R)).card ≤ z := by
    refine (card_le_univ _).trans ?_
    change Fintype.card {x : Fin n // x ∉ closedOut D Q} ≤ n - Q.card
    rw [complement_closedOut_card, card_compl, Fintype.card_fin]
    exact Nat.sub_le_sub_left (card_le_card (subset_closedOut D Q)) _
  change n ≤ 2 * z + z * k at hc
  by_cases hz : z = 0
  · simp [hz] at hc
    exact (show n^7 = 0 by simp [hc]).le.trans (Nat.zero_le _)
  have hz' := Nat.pos_of_ne_zero hz
  let m := max 1 k
  have hm : m ^ 7 ≤ 7^7 * (C * (L+1)) * z := by
    rcases le_total 1 k with h'|h'
    · show (max 1 k)^7 ≤ _
      rw [max_eq_right h']
      exact hk.trans (Nat.mul_le_mul_left _ he)
    · show (max 1 k)^7 ≤ _
      rw [max_eq_left h',one_pow]
      exact Nat.succ_le_of_lt (by positivity)
  have hnm : n ≤ 3*z*m := calc
    _ ≤ 2*z+z*k := hc
    _ = 2*z*1+z*k := by ring
    _ ≤ 2*z*m+z*m := Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
        (Nat.mul_le_mul_left _ (le_max_right _ _))
    _ = _ := by ring
  change n ^ 7 ≤ 3^7*(7^7*C)*(L+1)*z^8
  calc
    _ ≤ (3*z*m)^7 := Nat.pow_le_pow_left hnm _
    _ = (3*z)^7*m^7 := mul_pow _ _ _
    _ ≤ (3*z)^7*(7^7 * (C * (L+1)) * z) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

end QuasiKernelBounds.Overlap

/- Main -/

namespace QuasiKernelBounds.Overlap

open BorelGraphMission Finset

/-- The single-step bound on eligible vertices. All constants are independent
of the graph, its order and the overlap parameter. -/
theorem eligible_bound : ∃ C : ℕ, 0 < C ∧ StepBound C := by
  let C := max ((2^28 * 8192^32)^6 : ℕ) (16*(2^60)^6)
  refine ⟨C,lt_of_lt_of_le (show 0 < 16*(2^60 : ℕ)^6 by positivity) (le_max_right _ _),?_⟩
  intro W _ _ _ D L hL
  obtain ⟨Q,hQ,hmax⟩ := exists_max_eligible_coverage D
  refine ⟨Q,hQ,?_⟩
  let E := eligibleVertices D
  let r := (closedOut D Q ∩ E).card
  have hr : 0 < r := card_pos.mpr ((quasiKernel_nonempty D Q hQ).mono
    (subset_inter (subset_closedOut D Q) (subset_eligibleVertices D Q hQ)))
  have hc : Cap D E univ r := by
    intro T hT
    simpa only [vol,block,inter_univ] using hmax T (inside_univ.mp hT)
  by_contra! hf
  obtain ⟨a,z,ha,hpair⟩ := window_of_failure hr (le_max_left _ _) (le_max_right _ _) hf
  have h0 := z.big
  have g : Ambient D E r a := ⟨hr,ha,hc,fun S hs K hk => hs.eligible (mem_choices.mp hk).toInside⟩
  exact g.contradiction z (heavy_overlap (by positivity) hpair hL hc)

end QuasiKernelBounds.Overlap

open BorelGraphMission QuasiKernelBounds

theorem solution :
    ∃ C : ℕ, 0 < C ∧ ∀ (n L : ℕ) (D : Digraph (Fin n)),
      OverlapAtMost D L → SourceFree D →
      ∃ Q : Finset (Fin n), OutwardQuasiKernel D Q ∧
        n ^ 7 ≤ C * (L + 1) * (n - Q.card) ^ 8 := by
  obtain ⟨C,hC,hstep⟩ := QuasiKernelBounds.Overlap.eligible_bound
  exact QuasiKernelBounds.Overlap.small_of_step hC hstep
