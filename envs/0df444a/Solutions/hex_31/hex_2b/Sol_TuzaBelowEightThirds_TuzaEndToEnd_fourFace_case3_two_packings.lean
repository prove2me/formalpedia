-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.fourFace_case3_two_packings
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:06.249491+00:00
-- url     : https://prove2.me/submissions/23d58358-aac1-4b59-8b30-8f7d93ec9630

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

theorem solution {G : SimpleGraph V}
    {T₁ T₂ T₃ T₄ : Finset V} {v w c d x z : V}
    (hvw : v ≠ w) (hvc : v ≠ c) (hvd : v ≠ d) (hvx : v ≠ x) (hvz : v ≠ z)
    (hwc : w ≠ c) (hwd : w ≠ d) (hwx : w ≠ x) (hwz : w ≠ z)
    (hcd : c ≠ d) (hcx : c ≠ x) (hcz : c ≠ z)
    (hdx : d ≠ x) (hdz : d ≠ z) (hxz : x ≠ z)
    (hT₁ : T₁ = {v, c, x}) (hT₂ : T₂ = {v, w, c})
    (hT₃ : T₃ = {v, w, d}) (hT₄ : T₄ = {v, d, z})
    (hT1G : G.IsNClique 3 T₁) (hT2G : G.IsNClique 3 T₂)
    (hT3G : G.IsNClique 3 T₃) (hT4G : G.IsNClique 3 T₄)
    (hxwG : s(x, w) ∈ G.edgeSet) (hwzG : s(w, z) ∈ G.edgeSet) (hxzG : s(x, z) ∈ G.edgeSet) :
    (∃ P₁ : Finset (Finset V), IsTrianglePacking G P₁ ∧ P₁.card = 3 ∧
      packEdges P₁ ⊆
        (triEdges T₁ ∪ triEdges T₂ ∪ triEdges T₃ ∪ triEdges T₄) ∪ {s(x, z), s(w, z)}) ∧
    (∃ P₂ : Finset (Finset V), IsTrianglePacking G P₂ ∧ P₂.card = 3 ∧
      packEdges P₂ ⊆
        (triEdges T₁ ∪ triEdges T₂ ∪ triEdges T₃ ∪ triEdges T₄) ∪ {s(x, z), s(x, w)}) := by
  have hvxG : s(v, x) ∈ G.edgeSet :=
    triEdges_subset_edgeSet_of_isNClique hT1G
      (by rw [hT₁]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvx⟩)
  have hcxG : s(c, x) ∈ G.edgeSet :=
    triEdges_subset_edgeSet_of_isNClique hT1G
      (by rw [hT₁]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hcx⟩)
  have hwcG : s(w, c) ∈ G.edgeSet :=
    triEdges_subset_edgeSet_of_isNClique hT2G
      (by rw [hT₂]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hwc⟩)
  have hwdG : s(w, d) ∈ G.edgeSet :=
    triEdges_subset_edgeSet_of_isNClique hT3G
      (by rw [hT₃]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hwd⟩)
  have hvzG : s(v, z) ∈ G.edgeSet :=
    triEdges_subset_edgeSet_of_isNClique hT4G
      (by rw [hT₄]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hvz⟩)
  have hdzG : s(d, z) ∈ G.edgeSet :=
    triEdges_subset_edgeSet_of_isNClique hT4G
      (by rw [hT₄]; exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hdz⟩)
  let Fvxz : Finset V := {v, x, z}
  let Fwdz : Finset V := {w, d, z}
  let Fxcw : Finset V := {x, c, w}
  have hFvxz : G.IsNClique 3 Fvxz := tri_of_edges_mem hvxG hvzG hxzG
  have hFwdz : G.IsNClique 3 Fwdz := tri_of_edges_mem hwdG hwzG hdzG
  have hFxcw : G.IsNClique 3 Fxcw :=
    tri_of_edges_mem (by simpa [Sym2.eq_swap] using hcxG) hxwG
      (by simpa [Sym2.eq_swap] using hwcG)
  have hE_vxz : triEdges Fvxz = {s(v, x), s(v, z), s(x, z)} := triEdges_triple hvx hvz hxz
  have hE_wdz : triEdges Fwdz = {s(w, d), s(w, z), s(d, z)} := triEdges_triple hwd hwz hdz
  have hE_xcw : triEdges Fxcw = {s(x, c), s(x, w), s(c, w)} :=
    triEdges_triple hcx.symm hwx.symm hwc.symm
  have hE_T1 : triEdges T₁ = {s(v, c), s(v, x), s(c, x)} := hT₁ ▸ triEdges_triple hvc hvx hcx
  have hE_T2 : triEdges T₂ = {s(v, w), s(v, c), s(w, c)} := hT₂ ▸ triEdges_triple hvw hvc hwc
  have hE_T3 : triEdges T₃ = {s(v, w), s(v, d), s(w, d)} := hT₃ ▸ triEdges_triple hvw hvd hwd
  have hE_T4 : triEdges T₄ = {s(v, d), s(v, z), s(d, z)} := hT₄ ▸ triEdges_triple hvd hvz hdz
  have hd_vxz_T2 : Disjoint (triEdges Fvxz) (triEdges T₂) := by
    rw [hE_vxz, hE_T2, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      (rw [Sym2.eq_iff] at h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all)
  have hd_vxz_wdz : Disjoint (triEdges Fvxz) (triEdges Fwdz) := by
    rw [hE_vxz, hE_wdz, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      (rw [Sym2.eq_iff] at h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all)
  have hd_T2_wdz : Disjoint (triEdges T₂) (triEdges Fwdz) := by
    rw [hE_T2, hE_wdz, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      (rw [Sym2.eq_iff] at h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all)
  have hd_vxz_T3 : Disjoint (triEdges Fvxz) (triEdges T₃) := by
    rw [hE_vxz, hE_T3, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      (rw [Sym2.eq_iff] at h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all)
  have hd_vxz_xcw : Disjoint (triEdges Fvxz) (triEdges Fxcw) := by
    rw [hE_vxz, hE_xcw, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      (rw [Sym2.eq_iff] at h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all)
  have hd_T3_xcw : Disjoint (triEdges T₃) (triEdges Fxcw) := by
    rw [hE_T3, hE_xcw, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      (rw [Sym2.eq_iff] at h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all)
  constructor
  · refine ⟨{Fvxz, T₂, Fwdz}, ?_, ?_, ?_⟩
    · have h1 : IsTrianglePacking G {Fwdz} := isTrianglePacking_singleton hFwdz
      have h2 : IsTrianglePacking G (insert T₂ {Fwdz}) :=
        h1.insert hT2G (by simpa using hd_T2_wdz)
      exact h2.insert hFvxz (by
        rw [packEdges_insert, packEdges_singleton, Finset.disjoint_union_right]
        exact ⟨hd_vxz_T2, hd_vxz_wdz⟩)
    · have hne1 : T₂ ≠ Fwdz := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three hT2G.card_eq
        exact Finset.disjoint_left.mp hd_T2_wdz he (h ▸ he)
      have hne2 : Fvxz ≠ T₂ := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three hFvxz.card_eq
        exact Finset.disjoint_left.mp hd_vxz_T2 he (h ▸ he)
      have hne3 : Fvxz ≠ Fwdz := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three hFvxz.card_eq
        exact Finset.disjoint_left.mp hd_vxz_wdz he (h ▸ he)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne1]
      · simp [hne2, hne3]
    · intro e he
      simp only [packEdges_insert, packEdges_singleton, hE_vxz, hE_T2, hE_wdz,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
      rw [hE_T1, hE_T2, hE_T3, hE_T4]
      rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        (simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto)
  · refine ⟨{Fvxz, T₃, Fxcw}, ?_, ?_, ?_⟩
    · have h1 : IsTrianglePacking G {Fxcw} := isTrianglePacking_singleton hFxcw
      have h2 : IsTrianglePacking G (insert T₃ {Fxcw}) :=
        h1.insert hT3G (by simpa using hd_T3_xcw)
      exact h2.insert hFvxz (by
        rw [packEdges_insert, packEdges_singleton, Finset.disjoint_union_right]
        exact ⟨hd_vxz_T3, hd_vxz_xcw⟩)
    · have hne1 : T₃ ≠ Fxcw := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three hT3G.card_eq
        exact Finset.disjoint_left.mp hd_T3_xcw he (h ▸ he)
      have hne2 : Fvxz ≠ T₃ := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three hFvxz.card_eq
        exact Finset.disjoint_left.mp hd_vxz_T3 he (h ▸ he)
      have hne3 : Fvxz ≠ Fxcw := fun h => by
        obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three hFvxz.card_eq
        exact Finset.disjoint_left.mp hd_vxz_xcw he (h ▸ he)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne1]
      · simp [hne2, hne3]
    · intro e he
      simp only [packEdges_insert, packEdges_singleton, hE_vxz, hE_T3, hE_xcw,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
      rw [hE_T1, hE_T2, hE_T3, hE_T4]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Sym2.eq_swap))))))
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Sym2.eq_swap))))))
