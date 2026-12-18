-- Prove2me | solution 1 for Gratzer2026.cor52_count
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:57:22.740482+00:00
-- url     : https://prove2.me/submissions/f37ac7ac-9d44-457b-93d9-b26f16c2f2f1

import Theorems.hex_8f.hex_c4.Thm_Gratzer2026_between_isSublattice
import Theorems.hex_1e.hex_d2.Thm_Gratzer2026_main_eq_iff
import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

open Gratzer2026

theorem solution {L : Type*} [Lattice L] [Fintype L] (S : Sublattice L) (hS : (S : Set L).Nonempty) (h : cd L = cd S) :
    Nat.card {T : Sublattice L // S ≤ T} = 2 ^ (Nat.card L - Nat.card S) := by
  classical
  let D := {x : L // x ∉ S}
  let f (T : {T : Sublattice L // S ≤ T}) : Set D := {x | x.val ∈ T.val}
  have inj : Function.Injective f := by
    intro T U e
    apply Subtype.ext
    apply SetLike.ext
    intro x
    by_cases hx : x ∈ S
    · exact iff_of_true (T.property hx) (U.property hx)
    · exact Set.ext_iff.mp e ⟨x,hx⟩
  have surj : Function.Surjective f := by
    intro R
    let W : Set L := (S : Set L) ∪ Subtype.val '' R
    obtain ⟨T,ht⟩ := between_isSublattice S ((main_eq_iff S hS).mp h) W Set.subset_union_left
    have st : S ≤ T := by change (S : Set L) ⊆ (T : Set L); rw [ht]; exact Set.subset_union_left
    refine ⟨⟨T,st⟩,?_⟩
    ext x
    change x.val ∈ (T : Set L) ↔ x ∈ R
    rw [ht]
    exact ⟨fun k => (k.resolve_left x.property).elim fun y hy => (Subtype.ext hy.2 : y = x) ▸ hy.1,
      fun k => Or.inr ⟨x,k,rfl⟩⟩
  have size : Nat.card S + Nat.card D = Nat.card L := by
    rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl (· ∈ S))
  let _ := Fintype.ofFinite D
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),show Nat.card L - Nat.card S = Nat.card D by omega,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_set]
