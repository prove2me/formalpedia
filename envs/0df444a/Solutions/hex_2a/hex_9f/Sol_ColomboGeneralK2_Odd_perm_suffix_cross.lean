-- Prove2me | solution 1 for ColomboGeneralK2.Odd.perm_suffix_cross
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:18:23.147144+00:00
-- url     : https://prove2.me/submissions/bbd35fce-18e9-4d57-8c97-b58d882582bd

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem solution {k : Nat} (σ : Equiv.Perm (Fin k)) (t : Fin k) :
    ∃ i : Fin k, t ≤ i ∧ σ i ≤ t := by
  by_contra h
  push Not at h
  let A : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => t ≤ i)
  let B : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => t < j)
  have hsub : A.image σ ⊆ B := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩
  have hssub : B ⊂ A := by
    refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hx).2⟩, ?_⟩
    intro hAB
    have htA : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    exact (lt_irrefl t) (Finset.mem_filter.mp (hAB htA)).2
  have hcard1 : A.card ≤ B.card := by
    rw [← Finset.card_image_of_injective A σ.injective]
    exact Finset.card_le_card hsub
  have hcard2 : B.card < A.card := Finset.card_lt_card hssub
  omega
