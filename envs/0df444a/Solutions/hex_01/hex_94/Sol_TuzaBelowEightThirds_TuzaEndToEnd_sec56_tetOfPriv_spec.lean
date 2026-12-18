-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_tetOfPriv_spec
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:29.581257+00:00
-- url     : https://prove2.me/submissions/1242be1a-6265-42f3-a694-ecaaa041097e

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_b1.hex_5b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_edgesVertexDisjoint_mk_iff

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q : Finset V} (hq : q ∈ Q_L_priv lt) :
    let u := sec56_tetOfPriv lt hq
    G.IsNClique 4 u.verts ∧
    tetEdges u.verts = triEdges q ∪ triEdges (singlePage lt q) ∪ hingeEdgeSet lt q ∧
    u.desig1 ∈ tetEdges u.verts ∧
    u.desig2 ∈ tetEdges u.verts ∧
    EdgesVertexDisjoint u.desig1 u.desig2 ∧
    isRed lt.O u.desig1 ∧
    isRed lt.O u.desig2 ∧
    u.desig2 ∉ packEdges lt.K ∧
    hingeEdgeSet lt q = {u.desig2} ∧
    sourceBaseSet lt.O q = {u.desig1} := by
  intro u
  have hpriv : IsPrivateSource lt q := (Finset.mem_filter.mp hq).2
  have hqQ : q ∈ lt.Q := Q_L_subset_Q lt (Q_L_priv_subset lt hq)
  have hqS : q ∈ singleSources lt := Q_L_subset_singleSources lt (Q_L_priv_subset lt hq)
  have hqred : redCount lt.O q = 1 := (mem_Q_iff.mp hqQ).2
  obtain ⟨_, J, hJ, hcs⟩ := hpriv
  obtain ⟨_, a, b, z, x, hab, haz, hbz, hax, hbx, hzx, hq_eq, hbase, hgates, hverts, hapex,
      _, hfree, hFp, hJ'_chk, _, hred_zx, hzx_unocc⟩ := one_gate_private_exists hJ hcs
  have hsp_eq : singlePage lt q = {a, b, x} :=
    (singleSides_destruct hab hq_eq hbase hverts hfree).1
  have hverts_u : u.verts = {a, b, z, x} := by
    change q ∪ singlePage lt q = {a, b, z, x}
    rw [hsp_eq, hq_eq]
    ext v; simp
  have hdes1_eq : u.desig1 = s(a, b) := by
    have h1 := sourceBaseSet_eq_singleton (O := lt.O) (q := q) hqred
    exact Finset.singleton_injective (h1.symm.trans hbase)
  have hhinge_eq : hingeEdgeSet lt q = {s(z, x)} := hingeEdgeSet_eq_singleton hapex hfree
  have hdes2_eq : u.desig2 = s(z, x) := by
    have h1 : hingeEdgeSet lt q = {u.desig2} :=
      Classical.choose_spec (Finset.card_eq_one.mp (card_hingeEdgeSet hqS))
    exact Finset.singleton_injective (h1.symm.trans hhinge_eq)
  have hcard4 : u.verts.card = 4 := by
    rw [hverts_u, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hzx]
    · simp [hbz, hbx]
    · simp [hab, haz, hax]
  have hqG : G.IsNClique 3 ({a, b, z} : Finset V) := hq_eq ▸ lt.Q_pack_G.1 q hqQ
  have hFpG : G.IsNClique 3 ({a, b, x} : Finset V) := (isNClique_deleteEdges_iff.mp hFp.2.1).1
  have hJ'G : G.IsNClique 3 ({b, z, x} : Finset V) := (isNClique_deleteEdges_iff.mp hJ'_chk.1).1
  have hK4 : G.IsNClique 4 u.verts := by
    refine ⟨?_, hcard4⟩
    intro v₁ hv₁ v₂ hv₂ hne
    rw [hverts_u] at hv₁ hv₂
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    rcases hv₁ with rfl | rfl | rfl | rfl <;> rcases hv₂ with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hqG.isClique (by simp) (by simp) hab
    · exact hqG.isClique (by simp) (by simp) haz
    · exact hFpG.isClique (by simp) (by simp) hax
    · exact hqG.isClique (by simp) (by simp) hab.symm
    · exact (hne rfl).elim
    · exact hqG.isClique (by simp) (by simp) hbz
    · exact hFpG.isClique (by simp) (by simp) hbx
    · exact hqG.isClique (by simp) (by simp) haz.symm
    · exact hqG.isClique (by simp) (by simp) hbz.symm
    · exact (hne rfl).elim
    · exact hJ'G.isClique (by simp) (by simp) hzx
    · exact hFpG.isClique (by simp) (by simp) hax.symm
    · exact hFpG.isClique (by simp) (by simp) hbx.symm
    · exact hJ'G.isClique (by simp) (by simp) hzx.symm
    · exact (hne rfl).elim
  have htetE : tetEdges u.verts = triEdges q ∪ triEdges (singlePage lt q) ∪ hingeEdgeSet lt q := by
    rw [hverts_u, hsp_eq, hhinge_eq, hq_eq, triEdges_triple hab haz hbz,
      triEdges_triple hab hax hbx]
    ext e
    refine Sym2.ind (fun p r => ?_) e
    simp only [mem_tetEdges_mk_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff]
    constructor
    · rintro ⟨hp, hr, hpr⟩
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl
      · exact (hpr rfl).elim
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩)))
      · exact (hpr rfl).elim
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      · exact (hpr rfl).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact (hpr rfl).elim
    · rintro ((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) |
        ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact ⟨by simp, by simp, hab⟩
      · exact ⟨by simp, by simp, hab.symm⟩
      · exact ⟨by simp, by simp, haz⟩
      · exact ⟨by simp, by simp, haz.symm⟩
      · exact ⟨by simp, by simp, hbz⟩
      · exact ⟨by simp, by simp, hbz.symm⟩
      · exact ⟨by simp, by simp, hab⟩
      · exact ⟨by simp, by simp, hab.symm⟩
      · exact ⟨by simp, by simp, hax⟩
      · exact ⟨by simp, by simp, hax.symm⟩
      · exact ⟨by simp, by simp, hbx⟩
      · exact ⟨by simp, by simp, hbx.symm⟩
      · exact ⟨by simp, by simp, hzx⟩
      · exact ⟨by simp, by simp, hzx.symm⟩
  have hred1 : isRed lt.O u.desig1 := sourceBase_isRed hqred
  refine ⟨hK4, htetE, ?_, ?_, ?_, hred1, hdes2_eq ▸ hred_zx, hdes2_eq ▸ hzx_unocc, ?_, ?_⟩
  · rw [hdes1_eq, hverts_u]; exact mem_tetEdges_mk_iff.mpr ⟨by simp, by simp, hab⟩
  · rw [hdes2_eq, hverts_u]; exact mem_tetEdges_mk_iff.mpr ⟨by simp, by simp, hzx⟩
  · rw [hdes1_eq, hdes2_eq]; exact edgesVertexDisjoint_mk_iff.mpr ⟨haz, hax, hbz, hbx⟩
  · rw [hhinge_eq, hdes2_eq]
  · rw [hbase, hdes1_eq]
