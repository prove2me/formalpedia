-- Prove2me | solution 1 for GlobalTheory.LocM.SharedLaws.nonempty_maximal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:13:28.007931+00:00
-- url     : https://prove2.me/submissions/89554ac5-2d8a-4286-bc17-977b8d276227

import Mathlib
open TopologicalSpace
theorem solution {X : Type} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X] [T0Space X] {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    Nonempty {x : X // x ∈ F ∧ ∀ x' : X, x' ∈ F → x' ⤳ x → x' = x} := by
  obtain ⟨x0, hx0⟩ := hne
  have : QuasiSober F := hF.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨Z, hZ, -⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    ({⟨x0, hx0⟩} : Set F) isIrreducible_singleton
  have hZirr : IsIrreducible Z := hZ.1
  have hZcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  let g : F := hZirr.genericPoint
  have hg : IsGenericPoint g Z := by
    have := hZirr.isGenericPoint_genericPoint_closure; rwa [hZcl.closure_eq] at this
  refine ⟨⟨g.1, g.2, fun x' hx' hsp => ?_⟩⟩
  have hsp' : (⟨x', hx'⟩ : F) ⤳ g := by
    exact (Topology.IsInducing.subtypeVal.specializes_iff).mp hsp
  have hsub : Z ⊆ closure {(⟨x', hx'⟩ : F)} := by
    rw [← hg.def]; exact specializes_iff_closure_subset.mp hsp'
  have heq : closure {(⟨x', hx'⟩ : F)} = Z :=
    le_antisymm (hZ.2 isIrreducible_singleton.closure hsub) hsub
  have hsp2 : g ⤳ (⟨x', hx'⟩ : F) := by
    rw [specializes_iff_closure_subset, hg.def, ← heq]
  have := (hsp'.antisymm hsp2).eq
  exact congrArg Subtype.val this
