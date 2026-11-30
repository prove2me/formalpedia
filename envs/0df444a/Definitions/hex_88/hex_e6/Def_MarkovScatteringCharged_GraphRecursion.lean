-- Prove2me | Definitions.hex_88.hex_e6.Def_MarkovScatteringCharged_GraphRecursion
-- name    : MarkovScatteringCharged_GraphRecursion
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:50:06.353144+00:00
-- url     : https://prove2.me/theorems/88e64167-3276-5d2c-9b94-d48313bd29fb
-- title:
--   Shared-site coefficient context · GraphRecursion
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/GraphRecursion.lean

import Definitions.hex_e9.hex_79.Def_MarkovScatteringCharged_Components
import Definitions.hex_86.hex_ef.Def_MarkovScatteringCharged_ShuffleOrders

/-!
# The component deletion formula

For a finite set of vertices, `orderSum` sums over every ordering. The graph
lets us evaluate the same expression by deleting one vertex and multiplying
the answers for the connected components that remain. Only slack values on
subsets of the given vertices enter the theorem.
-/

namespace MarkovScattering

variable {V K : Type*} [DecidableEq V] [Field K]

/-- The slack adds on disjoint sets with no edge between them. -/
def AdditiveOn (G : SimpleGraph V) (D : Finset V → K) (S : Finset V) : Prop :=
  ∀ ⦃A B : Finset V⦄, A ∪ B ⊆ S → Separated G A B → D (A ∪ B) = D A + D B

/-- All nonempty subsets of `S` have nonzero slack. -/
def NonzeroOn (D : Finset V → K) (S : Finset V) : Prop :=
  ∀ ⦃T : Finset V⦄, T ⊆ S → T.Nonempty → D T ≠ 0

theorem AdditiveOn.mono {G : SimpleGraph V} {D : Finset V → K} {S T : Finset V}
    (h : AdditiveOn G D S) (hT : T ⊆ S) : AdditiveOn G D T :=
  fun _ _ hAB hsep => h (hAB.trans hT) hsep

omit [DecidableEq V] in
theorem NonzeroOn.mono {D : Finset V → K} {S T : Finset V}
    (h : NonzeroOn D S) (hT : T ⊆ S) : NonzeroOn D T :=
  fun _ hU => h (hU.trans hT)

theorem AdditiveOn.empty {G : SimpleGraph V} {D : Finset V → K} {S : Finset V}
    (h : AdditiveOn G D S) : D ∅ = 0 := by
  have he : D ∅ = D ∅ + D ∅ := by
    simpa using h (A := ∅) (B := ∅) (by simp) ⟨by simp, by simp⟩
  exact add_left_cancel (show D ∅ + D ∅ = D ∅ + 0 by simpa only [add_zero] using he.symm)

omit [DecidableEq V] in
private theorem Separated.mono {G : SimpleGraph V} {A B U W : Finset V}
    (h : Separated G A B) (hU : U ⊆ A) (hW : W ⊆ B) : Separated G U W :=
  ⟨h.1.mono hU hW, fun _ hu _ hw => h.2 _ (hU hu) _ (hW hw)⟩

/-- The shuffle identity summed over the two independent orders of separated sets. -/
theorem orderSum_union_of_separated (G : SimpleGraph V) (D : Finset V → K) {A B : Finset V}
    (hsep : Separated G A B) (hadd : AdditiveOn G D (A ∪ B)) (hnz : NonzeroOn D (A ∪ B)) :
    orderSum D (A ∪ B) = orderSum D A * orderSum D B := by
  unfold orderSum
  rw [sum_orders_interleavings _ _ _ hsep.1, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hU := ((mem_orders A u).mp hu).2
  have hV := ((mem_orders B v).mp hv).2
  apply sum_shuffles_orderWeight D u v hadd.empty
  · simpa only [hU, hV] using hsep.1
  · intro P hP Q hQ
    rw [hU] at hP
    rw [hV] at hQ
    exact hadd (Finset.union_subset_union hP hQ) (hsep.mono hP hQ)
  · intro P hP Q hQ
    rw [hU] at hP
    rw [hV] at hQ
    exact hnz (Finset.union_subset_union hP hQ)

private theorem orderSum_partition (G : SimpleGraph V) (D : Finset V → K)
    (blocks : Finset (Finset V))
    (hpair : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Separated G A B)
    (hadd : AdditiveOn G D (blocks.biUnion id)) (hnz : NonzeroOn D (blocks.biUnion id)) :
    orderSum D (blocks.biUnion id) = ∏ B ∈ blocks, orderSum D B := by
  induction blocks using Finset.induction_on with
  | empty => simp
  | @insert A blocks hA ih =>
    have hsepBlock (B) (hB : B ∈ blocks) : Separated G A B :=
      hpair _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem hB)
        (fun e => hA (e.symm ▸ hB))
    have hsep : Separated G A (blocks.biUnion id) := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro x hx hxU
        obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hxU
        exact Finset.disjoint_left.mp (hsepBlock B hB).1 hx hxB
      · intro x hx y hy
        obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp hy
        exact (hsepBlock B hB).2 x hx y hyB
    simp only [Finset.biUnion_insert, id_eq] at hadd hnz ⊢
    rw [Finset.prod_insert hA, orderSum_union_of_separated G D hsep hadd hnz]
    rw [ih (fun B hB C hC => hpair B (Finset.mem_insert_of_mem hB) C (Finset.mem_insert_of_mem hC))
      (hadd.mono Finset.subset_union_right) (hnz.mono Finset.subset_union_right)]

/-- Factorization over the actual reachability classes of the induced graph. -/
theorem orderSum_components (G : SimpleGraph V) (D : Finset V → K) (S : Finset V)
    (hadd : AdditiveOn G D S) (hnz : NonzeroOn D S) :
    orderSum D S = ∏ B ∈ components G S, orderSum D B := by
  have hcover := components_union G S
  simpa only [hcover] using orderSum_partition G D (components G S)
    (fun _ hA _ hB => components_separated hA hB) (hcover.symm ▸ hadd) (hcover.symm ▸ hnz)

/-- Omitting the full prefix gives the root formula even when `D S = 0`.
Every denominator that remains belongs to a proper nonempty subset of `S`. -/
theorem rootOrderSum_graphDeletion (G : SimpleGraph V) (D : Finset V → K) (S : Finset V)
    (hS : S.Nonempty) (hadd : AdditiveOn G D S)
    (hnz : ∀ ⦃T : Finset V⦄, T ⊂ S → T.Nonempty → D T ≠ 0) :
    rootOrderSum D S = ∑ a ∈ S, ∏ B ∈ components G (S.erase a), orderSum D B := by
  rw [rootOrderSum_delete D S hS]
  apply Finset.sum_congr rfl
  intro a ha
  exact orderSum_components G D (S.erase a) (hadd.mono (Finset.erase_subset _ _))
    (fun _ hT => hnz (Finset.ssubset_of_subset_of_ssubset hT (Finset.erase_ssubset ha)))

/-- The full-prefix version has the additional denominator `D S`. -/
theorem orderSum_graphDeletion (G : SimpleGraph V) (D : Finset V → K) (S : Finset V)
    (hS : S.Nonempty) (hadd : AdditiveOn G D S) (hnz : NonzeroOn D S) :
    orderSum D S = (∑ a ∈ S, ∏ B ∈ components G (S.erase a), orderSum D B) / D S := by
  rw [orderSum_delete D S hS, ← rootOrderSum_delete D S hS]
  rw [rootOrderSum_graphDeletion G D S hS hadd (fun _ hT => hnz hT.1)]

end MarkovScattering


