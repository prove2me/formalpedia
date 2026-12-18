-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.classify_four_face
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:04.772918+00:00
-- url     : https://prove2.me/submissions/c59c5642-ba8d-4106-b113-87f062f3a3d7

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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {T₁ T₂ T₃ T₄ : Finset V}
    (h1c : T₁.card = 3) (h2c : T₂.card = 3) (h3c : T₃.card = 3) (h4c : T₄.card = 3)
    (hm12 : ¬ Disjoint (triEdges T₁) (triEdges T₂))
    (hm23 : ¬ Disjoint (triEdges T₂) (triEdges T₃))
    (hm34 : ¬ Disjoint (triEdges T₃) (triEdges T₄))
    (hd13 : Disjoint (triEdges T₁) (triEdges T₃))
    (hd14 : Disjoint (triEdges T₁) (triEdges T₄))
    (hd24 : Disjoint (triEdges T₂) (triEdges T₄))
    (hne12 : T₁ ≠ T₂) (hne23 : T₂ ≠ T₃) (hne34 : T₃ ≠ T₄) :
    Nonempty (FourFaceCase V T₁ T₂ T₃ T₄) := by
  obtain ⟨v₀, w₀, c, d, hv₀w₀, hv₀c, hw₀c, hv₀d, hw₀d, hcd, hT₂₀, hT₃₀, _⟩ :=
    two_tris_sharing_edge_destruct h2c h3c hne23 hm23
  -- The shared edge of T₁ and T₂ cannot be s(v₀, w₀) because Disjoint (triEdges T₁) (triEdges T₃).
  rw [Finset.not_disjoint_iff] at hm12
  obtain ⟨e12, he12_1, he12_2⟩ := hm12
  rw [hT₂₀, triEdges_triple hv₀w₀ hv₀c hw₀c] at he12_2
  have he12_ne : e12 ≠ s(v₀, w₀) := by
    intro hEq
    subst hEq
    exact Finset.disjoint_left.mp hd13 he12_1 (hT₃₀ ▸ mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hv₀w₀⟩)
  -- Swap v₀, w₀ if needed so that s(v, c) ∈ triEdges T₁.
  have hsym : ∃ v w : V, v ≠ w ∧ v ≠ c ∧ w ≠ c ∧ v ≠ d ∧ w ≠ d ∧
      T₂ = {v, w, c} ∧ T₃ = {v, w, d} ∧ s(v, c) ∈ triEdges T₁ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he12_2
    rcases he12_2 with h | h | h
    · exact (he12_ne h).elim
    · exact ⟨v₀, w₀, hv₀w₀, hv₀c, hw₀c, hv₀d, hw₀d, hT₂₀, hT₃₀, h ▸ he12_1⟩
    · refine ⟨w₀, v₀, hv₀w₀.symm, hw₀c, hv₀c, hw₀d, hv₀d, ?_, ?_, h ▸ he12_1⟩
      · rw [hT₂₀]; ext a; simp [or_left_comm]
      · rw [hT₃₀]; ext a; simp [or_left_comm]
  obtain ⟨v, w, hvw, hvc, hwc, hvd, hwd, hT₂, hT₃, hvc1⟩ := hsym
  obtain ⟨x, _, hvx, hcx, hT₁, _⟩ := tri_destruct_of_mem_triEdges h1c hvc1
  have hwx : w ≠ x := by
    intro h; subst h
    apply hne12
    rw [hT₁, hT₂]; ext a; simp [or_left_comm, or_comm]
  have hdx : d ≠ x := by
    intro h; subst h
    exact Finset.disjoint_left.mp hd13
      (by rw [hT₁]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩)
      (by rw [hT₃]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩)
  -- Now locate the shared edge of T₃ and T₄.
  rw [Finset.not_disjoint_iff] at hm34
  obtain ⟨e34, he34_3, he34_4⟩ := hm34
  rw [hT₃, triEdges_triple hvw hvd hwd] at he34_3
  have he34_ne : e34 ≠ s(v, w) := by
    intro hEq; subst hEq
    exact Finset.disjoint_left.mp hd24
      (by rw [hT₂]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvw⟩) he34_4
  simp only [Finset.mem_insert, Finset.mem_singleton] at he34_3
  rcases he34_3 with h | h | h
  · exact (he34_ne h).elim
  · -- Case 3: e34 = s(v, d) ∈ triEdges T₄
    have hvd4 : s(v, d) ∈ triEdges T₄ := h ▸ he34_4
    obtain ⟨z, _, hvz, hdz, hT₄, _⟩ := tri_destruct_of_mem_triEdges h4c hvd4
    have hwz : w ≠ z := by
      intro h; subst h
      apply hne34
      rw [hT₃, hT₄]; ext a; simp [or_left_comm, or_comm]
    have hcz : c ≠ z := by
      intro h; subst h
      exact Finset.disjoint_left.mp hd24
        (by rw [hT₂]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvc⟩)
        (by rw [hT₄]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvc⟩)
    have hxz : x ≠ z := by
      intro h; subst h
      exact Finset.disjoint_left.mp hd14
        (by rw [hT₁]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩)
        (by rw [hT₄]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩)
    exact ⟨FourFaceCase.case3 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz
      hdx hdz hxz hT₁ hT₂ hT₃ hT₄⟩
  · -- Case 1 or 2: e34 = s(w, d) ∈ triEdges T₄
    have hwd4 : s(w, d) ∈ triEdges T₄ := h ▸ he34_4
    obtain ⟨z, _, hwz, hdz, hT₄, _⟩ := tri_destruct_of_mem_triEdges h4c hwd4
    have hvz : v ≠ z := by
      intro h; subst h
      apply hne34
      rw [hT₃, hT₄]; ext a; simp [or_left_comm, or_comm]
    have hcz : c ≠ z := by
      intro h; subst h
      exact Finset.disjoint_left.mp hd24
        (by rw [hT₂]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hwc⟩)
        (by rw [hT₄]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hwc⟩)
    by_cases hxz : x = z
    · subst hxz
      exact ⟨FourFaceCase.case2 v w c d x hvw hvc hvd hvx hwc hwd hwx hcd hcx hdx hT₁ hT₂ hT₃ hT₄⟩
    · exact ⟨FourFaceCase.case1 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz
        hdx hdz hxz hT₁ hT₂ hT₃ hT₄⟩
