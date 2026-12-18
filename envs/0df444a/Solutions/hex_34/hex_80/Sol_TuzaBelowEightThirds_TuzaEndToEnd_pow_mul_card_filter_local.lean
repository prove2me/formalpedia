-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.pow_mul_card_filter_local
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:01.34369+00:00
-- url     : https://prove2.me/submissions/007500ef-8585-4778-b29c-7fe3a53eede9

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (f : Fin k ↪ V) (pred : (Fin k → Bool) → Prop) [DecidablePred pred] :
    2 ^ k * (Finset.univ.filter (fun c : V → Bool => pred (fun i => c (f i)))).card =
      (Finset.univ.filter pred).card * 2 ^ Fintype.card V := by
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hS_le : k ≤ Fintype.card V := hScard ▸ Finset.card_le_univ S
  let eFinS : Fin k ≃ { v : V // v ∈ S } :=
    Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      ⟨fun i j h => f.injective (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
        exact ⟨i, Subtype.ext hi⟩⟩
  let eSplit : (V → Bool) ≃ ({ v : V // v ∈ S } → Bool) × ({ v : V // v ∉ S } → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ S) (fun _ => Bool)
  let eTotal : (V → Bool) ≃ (Fin k → Bool) × ({ v : V // v ∉ S } → Bool) :=
    eSplit.trans (Equiv.prodCongr (Equiv.arrowCongr eFinS.symm (Equiv.refl Bool)) (Equiv.refl _))
  have heTotal_fst : ∀ (c : V → Bool) (i : Fin k), (eTotal c).1 i = c (f i) := by
    intro c i
    simp only [eTotal, eSplit, eFinS, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.arrowCongr_apply, Equiv.symm_symm, Prod.map_fst,
      Equiv.piEquivPiSubtypeProd_apply]
    rfl
  let A : Finset (V → Bool) := Finset.univ.filter (fun c => pred (fun i => c (f i)))
  let B : Finset ((Fin k → Bool) × ({ v : V // v ∉ S } → Bool)) :=
    (Finset.univ.filter pred) ×ˢ (Finset.univ : Finset ({ v : V // v ∉ S } → Bool))
  have hcardAB : A.card = B.card := by
    refine Finset.card_bij (fun c _ => eTotal c) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      have hfun : (eTotal c).1 = (fun i => c (f i)) := funext (heTotal_fst c)
      rw [hfun]
      exact hc.2
    · intro c₁ _ c₂ _ hEq
      exact eTotal.injective hEq
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      refine ⟨eTotal.symm p, ?_, eTotal.apply_symm_apply p⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hfst : (fun i => eTotal.symm p (f i)) = p.1 := by
        funext i
        have h := heTotal_fst (eTotal.symm p) i
        rw [eTotal.apply_symm_apply] at h
        exact h.symm
      rw [hfst]
      exact hp.1.2
  have hcardB : B.card = (Finset.univ.filter pred).card * 2 ^ (Fintype.card V - k) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    congr 2
    have hcomp : Fintype.card { v : V // v ∉ S } = (Finset.univ \ S).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext v
      simp
    rw [hcomp, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_univ, hScard]
  calc
    2 ^ k * A.card = 2 ^ k * ((Finset.univ.filter pred).card * 2 ^ (Fintype.card V - k)) := by
      rw [hcardAB, hcardB]
    _ = (Finset.univ.filter pred).card * (2 ^ k * 2 ^ (Fintype.card V - k)) := by ring
    _ = (Finset.univ.filter pred).card * 2 ^ (k + (Fintype.card V - k)) := by rw [← pow_add]
    _ = (Finset.univ.filter pred).card * 2 ^ Fintype.card V := by
      rw [Nat.add_sub_cancel' hS_le]
