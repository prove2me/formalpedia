-- Prove2me | Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
-- name    : TuzaBelowEightThirds_TuzaAppendixB_part3
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T20:43:19.873982+00:00
-- url     : https://prove2.me/theorems/47bfb541-79b2-5c7c-bb3d-633de925e4a2
-- title:
--   One-gate and two-gate contact characterizations and single-source free-page geometry (Appendix B, part 3/5)
-- statement:
--   This module provides the structural classification of one-gate and two-gate check-triangle contacts together with the single-source free-page, blue-side, hinge, and wing-triangle primitives needed for greedy page grouping in Appendix B.
--
--   - **One-gate contact characterization:** `one_gate_private` and `one_gate_private_exists` prove that if a check triangle $J = \{a, z, x\}$ meets $Q$ solely in the gate $az$ of $q = \{a, b, z\}$, then $q$ is a single source with unique free apex $x$ and unique free page $\{a, b, x\}$, the companion triangle $\{b, z, x\}$ is also a one-gate check triangle of $q$, and their shared red hinge $zx$ lies in $E(H) \setminus E(K)$.
--   - **Two-gate contact characterization:** `two_gate_contact` proves that if a check triangle $J$ meets $Q$ in two sources $q_1, q_2$, then $J = \{w, u, v\}$ with red witness $uv$, both sources are single of the form $q_1 = \{w, a, u\}$ and $q_2 = \{w, b, v\}$ sharing the common tail $w$, and their unique free pages $\{w, a, x\}$ and $\{w, b, x\}$ share a common apex $x$ and common unoccupied blue side $wx$.
--   - **Single-source page geometry:** For a single source $q \in \mathrm{singleSources}(\mathrm{lt})$, `singlePage` constructs its unique free page $\mathrm{sourceBaseVerts}(O, q) \cup X(q)$, `singleSides` extracts its two unoccupied blue sides, `hingeEdgeSet` extracts its singleton hinge edge set $\{zx\}$, and `singleWingTris` forms its pair of wing vertex-triples $\{\{a, z, x\}, \{b, z, x\}\}$, accompanied by destructuring, subset, union, and cardinality API lemmas.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix B (TuzaAppendixB.lean)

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

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section SourceDecomposition

variable {V : Type*} [DecidableEq V]


end SourceDecomposition


section ReplacementAndCollisions

variable {V : Type*} [DecidableEq V]


end ReplacementAndCollisions


section ContactClassification

variable {V : Type*} [DecidableEq V]


/-- Proposition B.2 (1): One-gate contact / private source characterization.
If check triangle `J = {a, z, x}` meets `lt.Q` solely in the gate `s(a, z)` of
`q = {a, b, z}`, then `q ∈ singleSources lt` with unique free page `{a, b, x}`,
`{b, z, x}` is also a one-gate check triangle of `q`, and the red hinge `s(z, x)`
is unoccupied in `lt.K`. -/
theorem one_gate_private {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q : Finset V} {a b z x : V}
    (hJ : IsCheckTri lt J) (hcs : checkSources lt J = {q})
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hax : a ≠ x) (hzx : z ≠ x)
    (hq_eq : q = {a, b, z}) (hbase : sourceBaseSet lt.O q = {s(a, b)})
    (hgates : sourceGates lt.O q = {s(a, z), s(b, z)})
    (hverts : sourceBaseVerts lt.O q = {a, b})
    (hJ_eq : J = {a, z, x}) :
    x ≠ b ∧
    q ∈ singleSources lt ∧
    freeApices lt q = {x} ∧
    IsFreePage lt q {a, b, x} ∧
    IsCheckTri lt {b, z, x} ∧
    checkSources lt {b, z, x} = {q} ∧
    isRed lt.O s(z, x) ∧
    s(z, x) ∉ packEdges lt.K ∧
    s(z, x) ∈ lt.H.edgeSet := by
  have hqQ : q ∈ lt.Q := checkSources_subset_Q lt J (by rw [hcs]; simp)
  have hJ_edges : triEdges J = {s(a, z), s(a, x), s(z, x)} := by
    rw [hJ_eq, triEdges_triple haz hax hzx]
  have hbase_not_J : s(a, b) ∉ triEdges J := by
    intro hmem
    exact Finset.disjoint_left.mp hJ.2.2.1 hmem
      (Finset.mem_biUnion.mpr ⟨q, hqQ, by rw [hbase]; simp⟩)
  have hb_not_J : b ∉ J :=
    source_other_base_notMem_of_gate_mem (z := z) hab (by rw [hJ_edges]; simp) hbase_not_J
  have hxb : x ≠ b := fun h => hb_not_J (by rw [hJ_eq, h]; simp)
  have hJ_disj_rest : Disjoint (triEdges J) (packEdges (lt.Q \ {q})) :=
    hcs ▸ disjoint_Q_sdiff_checkSources lt J
  -- Every free apex y of q must equal x by Lemma B.1
  have hy_eq_x : ∀ y ∈ freeApices lt q, y = x := by
    intro y hy
    have hndisj : ¬ Disjoint (triEdges (freePageOf lt.O q y)) (triEdges J) := by
      intro hdisj
      exact replacement_criterion_Q lt (Finset.singleton_subset_iff.mpr hqQ) hJ.1 hJ.2.1
        hJ_disj_rest (x := fun _ => y)
        (fun q' hq' => by rw [Finset.mem_singleton.mp hq']; exact hy)
        (by simp)
        (fun q' hq' => by rw [Finset.mem_singleton.mp hq']; exact hdisj)
    have hyJ : y ∈ J := by
      by_contra hy_not_J
      exact hndisj ((freePage_disjoint_tri_iff hq_eq hbase hverts hab
        (by rw [hJ_eq]; simp) hb_not_J hy).mpr hy_not_J)
    have hynotq : y ∉ q := notMem_of_isFreePage_freePageOf (mem_freeApices_iff.mp hy)
    rw [hJ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyJ
    rcases hyJ with rfl | rfl | rfl
    · exact (hynotq (by rw [hq_eq]; simp)).elim
    · exact (hynotq (by rw [hq_eq]; simp)).elim
    · rfl
  have hne_free : (freeApices lt q).Nonempty :=
    hJ.freeApices_nonempty_of_mem_checkSources (by rw [hcs]; simp)
  obtain ⟨y0, hy0⟩ := hne_free
  have hx_free : x ∈ freeApices lt q := hy_eq_x y0 hy0 ▸ hy0
  have hfree_eq : freeApices lt q = {x} := by
    ext y
    simp only [Finset.mem_singleton]
    exact ⟨hy_eq_x y, fun h => h ▸ hx_free⟩
  have hq_single : q ∈ singleSources lt :=
    Finset.mem_filter.mpr ⟨hqQ, by rw [hfree_eq, Finset.card_singleton]⟩
  obtain ⟨_, _, _, hFp_eq, _, hFp_H, hax_free, hbx_free⟩ :=
    freePage_destruct hq_eq hbase hverts hab hx_free
  have hFp : IsFreePage lt q {a, b, x} := hFp_eq ▸ mem_freeApices_iff.mp hx_free
  -- Identify the red witness s(z, x) of J
  have hblue_az : isBlue lt.O s(a, z) :=
    (Finset.mem_inter.mp (by rw [hgates]; simp : s(a, z) ∈ sourceGates lt.O q)).2
  have hblue_ax : isBlue lt.O s(a, x) := (Finset.mem_sdiff.mp hax_free).1
  have hred_zx : isRed lt.O s(z, x) := by
    by_contra hblue_zx
    simp only [isRed, not_not] at hblue_zx
    have hsub : triEdges J ⊆ packEdges lt.O := by
      intro e he
      rw [hJ_edges, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hblue_az
      · exact hblue_ax
      · exact hblue_zx
    have hred0 := redCount_eq_zero_iff.mpr hsub
    have hJred := hJ.2.1
    omega
  have hzx_baseJ : s(z, x) ∈ sourceBaseSet lt.O J :=
    Finset.mem_sdiff.mpr ⟨by rw [hJ_edges]; simp, hred_zx⟩
  have hzx_unocc : s(z, x) ∉ packEdges lt.K := hJ.red_edge_unoccupied hzx_baseJ
  have hzx_H : s(z, x) ∈ lt.H.edgeSet :=
    triEdges_subset_edgeSet_of_isNClique hJ.1 (by rw [hJ_edges]; simp)
  -- Show J' = {b, z, x} is also a one-gate check triangle of q
  have hbz_H : s(b, z) ∈ lt.H.edgeSet :=
    triEdges_subset_edgeSet_of_isNClique (lt.Q_pack_H.1 q hqQ)
      (sourceGates_subset_triEdges lt.O q (by rw [hgates]; simp))
  have hbx_H : s(b, x) ∈ lt.H.edgeSet :=
    triEdges_subset_edgeSet_of_isNClique hFp_H (mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hxb.symm⟩)
  have hJ'_H : lt.H.IsNClique 3 ({b, z, x} : Finset V) :=
    tri_of_edges_mem hbz_H hbx_H hzx_H
  have hJ'_edges : triEdges ({b, z, x} : Finset V) = {s(b, z), s(b, x), s(z, x)} :=
    triEdges_triple hbz hxb.symm hzx
  have hblue_bz : isBlue lt.O s(b, z) :=
    (Finset.mem_inter.mp (by rw [hgates]; simp : s(b, z) ∈ sourceGates lt.O q)).2
  have hblue_bx : isBlue lt.O s(b, x) := (Finset.mem_sdiff.mp hbx_free).1
  have hJ'_red : redCount lt.O ({b, z, x} : Finset V) = 1 := by
    have heq : triEdges ({b, z, x} : Finset V) \ packEdges lt.O = {s(z, x)} := by
      ext e
      simp only [Finset.mem_sdiff, hJ'_edges, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hnot⟩
        · exact (hnot hblue_bz).elim
        · exact (hnot hblue_bx).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hred_zx⟩
    unfold redCount
    rw [heq, Finset.card_singleton]
  have hJ'_disj_bases : Disjoint (triEdges ({b, z, x} : Finset V)) (allSelectedBases lt) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨q', _, heq'⟩ := Finset.mem_biUnion.mp he2
    have heRed : isRed lt.O e := (Finset.mem_sdiff.mp heq').2
    have heK : e ∈ packEdges lt.K :=
      mem_packEdges_iff.mpr ⟨q', lt.Q_subset_K (by assumption),
        sourceBaseSet_subset_triEdges lt.O q' heq'⟩
    rw [hJ'_edges, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he1
    rcases he1 with rfl | rfl | rfl
    · exact heRed hblue_bz
    · exact heRed hblue_bx
    · exact hzx_unocc heK
  have hJ'_disj_zero : Disjoint (triEdges ({b, z, x} : Finset V)) (zeroFreeGates lt) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨q', hq'0, heq'⟩ := Finset.mem_biUnion.mp he2
    have hq'Q : q' ∈ lt.Q := zeroFreeSources_subset_Q lt hq'0
    have heK : e ∈ packEdges lt.K :=
      mem_packEdges_iff.mpr ⟨q', lt.Q_subset_K hq'Q, sourceGates_subset_triEdges lt.O q' heq'⟩
    rw [hJ'_edges, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he1
    rcases he1 with rfl | rfl | rfl
    · have hEq : q' = q := owner_eq_of_mem_triEdges lt.Q_pack_G hq'Q hqQ
        (sourceGates_subset_triEdges lt.O q' heq')
        (sourceGates_subset_triEdges lt.O q (by rw [hgates]; simp))
      exact Finset.disjoint_left.mp (disjoint_zeroFree_single lt) (hEq ▸ hq'0) hq_single
    · exact (Finset.mem_sdiff.mp hbx_free).2 heK
    · exact hzx_unocc heK
  have hJ'_check : IsCheckTri lt ({b, z, x} : Finset V) :=
    ⟨hJ'_H, hJ'_red, hJ'_disj_bases, hJ'_disj_zero⟩
  have hJ'_cs : checkSources lt ({b, z, x} : Finset V) = {q} := by
    ext q'
    simp only [checkSources, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq'Q, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨e, heJ', heq'⟩ := hnd
      have heK : e ∈ packEdges lt.K := mem_packEdges_iff.mpr ⟨q', lt.Q_subset_K hq'Q, heq'⟩
      rw [hJ'_edges, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at heJ'
      rcases heJ' with rfl | rfl | rfl
      · exact owner_eq_of_mem_triEdges lt.Q_pack_G hq'Q hqQ heq'
          (sourceGates_subset_triEdges lt.O q (by rw [hgates]; simp))
      · exact ((Finset.mem_sdiff.mp hbx_free).2 heK).elim
      · exact (hzx_unocc heK).elim
    · rintro hEq
      rw [hEq]
      refine ⟨hqQ, ?_⟩
      rw [Finset.not_disjoint_iff]
      exact ⟨s(b, z), by rw [hJ'_edges]; simp,
        sourceGates_subset_triEdges lt.O q (by rw [hgates]; simp)⟩
  exact ⟨hxb, hq_single, hfree_eq, hFp, hJ'_check, hJ'_cs, hred_zx, hzx_unocc, hzx_H⟩

/-- Existential form of Proposition B.2 (1) for any one-gate check triangle. -/
theorem one_gate_private_exists {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q : Finset V}
    (hJ : IsCheckTri lt J) (hcs : checkSources lt J = {q}) :
    q ∈ singleSources lt ∧
    ∃ a b z x : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ a ≠ x ∧ b ≠ x ∧ z ≠ x ∧
      q = {a, b, z} ∧ sourceBaseSet lt.O q = {s(a, b)} ∧
      sourceGates lt.O q = {s(a, z), s(b, z)} ∧
      sourceBaseVerts lt.O q = {a, b} ∧ sourceApexSet lt.O q = {z} ∧
      J = {a, z, x} ∧ freeApices lt q = {x} ∧
      IsFreePage lt q {a, b, x} ∧
      IsCheckTri lt {b, z, x} ∧ checkSources lt {b, z, x} = {q} ∧
      isRed lt.O s(z, x) ∧ s(z, x) ∉ packEdges lt.K := by
  have hqQ : q ∈ lt.Q := checkSources_subset_Q lt J (by rw [hcs]; simp)
  have hnd : ¬ Disjoint (triEdges J) (triEdges q) :=
    (Finset.mem_filter.mp (by rw [hcs]; simp : q ∈ checkSources lt J)).2
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨e, heJ, heq⟩ := hnd
  have heGate : e ∈ sourceGates lt.O q :=
    hJ.inter_source_subset_gates hqQ (Finset.mem_inter.mpr ⟨heJ, heq⟩)
  obtain ⟨a, b, z, hab, haz, hbz, rfl, hq_eq, _, hbase, hgates, hverts, hapex, _, _, _⟩ :=
    source_destruct_of_gate (lt.Q_pack_G.1 q hqQ).card_eq (mem_Q_iff.mp hqQ).2 heGate
  obtain ⟨x, _, hax, hzx, hJ_eq, _⟩ := tri_destruct_of_mem_triEdges hJ.1.card_eq heJ
  obtain ⟨hxb, hq_single, hfree_eq, hFp, hJ'_chk, hJ'_cs, hred_zx, hzx_unocc, _⟩ :=
    one_gate_private hJ hcs hab haz hbz hax hzx hq_eq hbase hgates hverts hJ_eq
  exact ⟨hq_single, a, b, z, x, hab, haz, hbz, hax, hxb.symm, hzx, hq_eq, hbase, hgates, hverts,
    hapex, hJ_eq, hfree_eq, hFp, hJ'_chk, hJ'_cs, hred_zx, hzx_unocc⟩

/-- Proposition B.2 (2): Two-gate contact characterization.
If check triangle `J` meets `lt.Q` in two sources `q₁, q₂`, then `J = {w, u, v}`
with gates `s(w, u), s(w, v)` and red witness `s(u, v)`; both `q₁, q₂` lie in
`singleSources lt`, share common tail `w`, have bases `s(w, a), s(w, b)`, and
their unique free pages `{w, a, x}, {w, b, x}` share the side `s(w, x)` with
common apex `x`. -/
theorem two_gate_contact {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J : Finset V}
    (hJ : IsCheckTri lt J) (hcard2 : (checkSources lt J).card = 2) :
    ∃ q₁ q₂ : Finset V, ∃ w u v a b x : V,
      q₁ ≠ q₂ ∧ checkSources lt J = {q₁, q₂} ∧
      w ≠ u ∧ w ≠ v ∧ u ≠ v ∧
      w ≠ a ∧ a ≠ u ∧ w ≠ b ∧ b ≠ v ∧
      x ≠ w ∧ x ≠ a ∧ x ≠ b ∧ x ≠ u ∧ x ≠ v ∧
      J = {w, u, v} ∧
      sourceBaseSet lt.O J = {s(u, v)} ∧
      sourceGates lt.O J = {s(w, u), s(w, v)} ∧
      q₁ ∈ singleSources lt ∧ q₂ ∈ singleSources lt ∧
      q₁ = {w, a, u} ∧ sourceBaseSet lt.O q₁ = {s(w, a)} ∧
      sourceGates lt.O q₁ = {s(w, u), s(a, u)} ∧
      sourceBaseVerts lt.O q₁ = {w, a} ∧ sourceApexSet lt.O q₁ = {u} ∧
      q₂ = {w, b, v} ∧ sourceBaseSet lt.O q₂ = {s(w, b)} ∧
      sourceGates lt.O q₂ = {s(w, v), s(b, v)} ∧
      sourceBaseVerts lt.O q₂ = {w, b} ∧ sourceApexSet lt.O q₂ = {v} ∧
      freeApices lt q₁ = {x} ∧ freeApices lt q₂ = {x} ∧
      freePageOf lt.O q₁ x = {w, a, x} ∧ freePageOf lt.O q₂ x = {w, b, x} ∧
      s(w, x) ∈ packEdges lt.O \ packEdges lt.K := by
  obtain ⟨u, v, w, huv, huw, hvw, hJ_eq0, hJ_E0, hJ_base, hJ_gates0, _, _, hred_uv, _, _⟩ :=
    source_destruct hJ.1.card_eq hJ.2.1
  have hwu : w ≠ u := huw.symm
  have hwv : w ≠ v := hvw.symm
  have hJ_eq : J = {w, u, v} := by rw [hJ_eq0]; ext t; simp; tauto
  have hJ_gates : sourceGates lt.O J = {s(w, u), s(w, v)} := by
    rw [hJ_gates0, Sym2.eq_swap (a := u) (b := w), Sym2.eq_swap (a := v) (b := w)]
  have hJ_E : triEdges J = {s(u, v), s(w, u), s(w, v)} := by
    rw [hJ_E0, Sym2.eq_swap (a := u) (b := w), Sym2.eq_swap (a := v) (b := w)]
  obtain ⟨r₁, r₂, hrne, hcs_eq⟩ := Finset.card_eq_two.mp hcard2
  have hr1_cs : r₁ ∈ checkSources lt J := by rw [hcs_eq]; simp
  have hr2_cs : r₂ ∈ checkSources lt J := by rw [hcs_eq]; simp
  have hr1Q : r₁ ∈ lt.Q := checkSources_subset_Q lt J hr1_cs
  have hr2Q : r₂ ∈ lt.Q := checkSources_subset_Q lt J hr2_cs
  -- Each of r₁, r₂ meets J in a gate in {s(w, u), s(w, v)}, and they use distinct gates
  have hpick : ∀ r ∈ checkSources lt J, ∃ e ∈ ({s(w, u), s(w, v)} : Finset (Sym2 V)),
      e ∈ sourceGates lt.O r := by
    intro r hr
    have hrQ := checkSources_subset_Q lt J hr
    have hnd := (Finset.mem_filter.mp hr).2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨e, heJ, her⟩ := hnd
    have heGate := hJ.inter_source_subset_gates hrQ (Finset.mem_inter.mpr ⟨heJ, her⟩)
    have heJGate : e ∈ sourceGates lt.O J :=
      Finset.mem_inter.mpr ⟨heJ, (Finset.mem_inter.mp heGate).2⟩
    rw [hJ_gates] at heJGate
    exact ⟨e, heJGate, heGate⟩
  obtain ⟨e₁, he1_in, he1_r1⟩ := hpick r₁ hr1_cs
  obtain ⟨e₂, he2_in, he2_r2⟩ := hpick r₂ hr2_cs
  have he12_ne : e₁ ≠ e₂ := by
    intro hEq
    exact hrne (owner_eq_of_mem_triEdges lt.Q_pack_G hr1Q hr2Q
      (sourceGates_subset_triEdges lt.O r₁ he1_r1)
      (hEq ▸ sourceGates_subset_triEdges lt.O r₂ he2_r2))
  -- Order q₁, q₂ so that s(w, u) ∈ sourceGates lt.O q₁ and s(w, v) ∈ sourceGates lt.O q₂
  have hordered : ∃ q₁ q₂ : Finset V, q₁ ≠ q₂ ∧ checkSources lt J = {q₁, q₂} ∧
      s(w, u) ∈ sourceGates lt.O q₁ ∧ s(w, v) ∈ sourceGates lt.O q₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1_in he2_in
    rcases he1_in with rfl | rfl <;> rcases he2_in with h2 | h2
    · exact (he12_ne h2.symm).elim
    · exact ⟨r₁, r₂, hrne, hcs_eq, he1_r1, h2 ▸ he2_r2⟩
    · refine ⟨r₂, r₁, hrne.symm, ?_, h2 ▸ he2_r2, he1_r1⟩
      rw [hcs_eq]; ext t; simp; tauto
    · exact (he12_ne h2.symm).elim
  obtain ⟨q₁, q₂, hqne, hcs_12, hg1_wu, hg2_wv⟩ := hordered
  have hq1_cs : q₁ ∈ checkSources lt J := by rw [hcs_12]; simp
  have hq2_cs : q₂ ∈ checkSources lt J := by rw [hcs_12]; simp
  have hq1Q : q₁ ∈ lt.Q := checkSources_subset_Q lt J hq1_cs
  have hq2Q : q₂ ∈ lt.Q := checkSources_subset_Q lt J hq2_cs
  -- Destructure q₁ on gate s(w, u) and q₂ on gate s(w, v)
  obtain ⟨a₁, b₁, z₁, hab1, haz1, hbz1, hwu_eq, hq1_eq, _, hbase1, hgates1, hverts1, hapex1,
      _, _, _⟩ :=
    source_destruct_of_gate (lt.Q_pack_G.1 q₁ hq1Q).card_eq (mem_Q_iff.mp hq1Q).2 hg1_wu
  obtain ⟨a₂, b₂, z₂, hab2, haz2, hbz2, hwv_eq, hq2_eq, _, hbase2, hgates2, hverts2, hapex2,
      _, _, _⟩ :=
    source_destruct_of_gate (lt.Q_pack_G.1 q₂ hq2Q).card_eq (mem_Q_iff.mp hq2Q).2 hg2_wv
  have hg1_J : s(a₁, z₁) ∈ triEdges J := by rw [← hwu_eq, hJ_E]; simp
  have hg2_J : s(a₂, z₂) ∈ triEdges J := by rw [← hwv_eq, hJ_E]; simp
  have hb1J : b₁ ∉ J := source_other_base_notMem_of_gate_mem hab1 hg1_J (fun hm =>
    Finset.disjoint_left.mp hJ.2.2.1 hm (Finset.mem_biUnion.mpr ⟨q₁, hq1Q, by rw [hbase1]; simp⟩))
  have hb2J : b₂ ∉ J := source_other_base_notMem_of_gate_mem hab2 hg2_J (fun hm =>
    Finset.disjoint_left.mp hJ.2.2.1 hm (Finset.mem_biUnion.mpr ⟨q₂, hq2Q, by rw [hbase2]; simp⟩))
  -- No free apex of q₁ or q₂ lies in J (all edges of J are occupied or red)
  have hfree_not_J : ∀ (q : Finset V) (a' b' z' : V),
      q = {a', b', z'} → sourceBaseSet lt.O q = {s(a', b')} →
      sourceBaseVerts lt.O q = {a', b'} → a' ≠ b' → s(a', z') ∈ triEdges J →
      ∀ y ∈ freeApices lt q, y ∉ J := by
    intro q a' b' z' hqe hbe hve hab' hge y hy hyJ
    obtain ⟨hya', _, _, _, _, _, hax_free, _⟩ := freePage_destruct hqe hbe hve hab' hy
    have ha'J : a' ∈ J := (mem_triEdges_mk_iff.mp hge).1
    have he_in_J : s(a', y) ∈ triEdges J := mem_triEdges_mk_iff.mpr ⟨ha'J, hyJ, hya'.symm⟩
    rw [hJ_E, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he_in_J
    rcases he_in_J with h | h | h
    · exact hred_uv (h ▸ (Finset.mem_sdiff.mp hax_free).1)
    · exact (Finset.mem_sdiff.mp hax_free).2
        (h ▸ mem_packEdges_iff.mpr ⟨q₁, lt.Q_subset_K hq1Q,
          sourceGates_subset_triEdges lt.O q₁ hg1_wu⟩)
    · exact (Finset.mem_sdiff.mp hax_free).2
        (h ▸ mem_packEdges_iff.mpr ⟨q₂, lt.Q_subset_K hq2Q,
          sourceGates_subset_triEdges lt.O q₂ hg2_wv⟩)
  have hy1_not_J : ∀ y₁ ∈ freeApices lt q₁, y₁ ∉ J :=
    hfree_not_J q₁ a₁ b₁ z₁ hq1_eq hbase1 hverts1 hab1 hg1_J
  have hy2_not_J : ∀ y₂ ∈ freeApices lt q₂, y₂ ∉ J :=
    hfree_not_J q₂ a₂ b₂ z₂ hq2_eq hbase2 hverts2 hab2 hg2_J
  -- By Lemma B.1 and collision classification, every pair (y₁, y₂) has common-tail collision
  have hJ_disj_rest : Disjoint (triEdges J) (packEdges (lt.Q \ {q₁, q₂})) :=
    hcs_12 ▸ disjoint_Q_sdiff_checkSources lt J
  have hpair_tail : ∀ y₁ ∈ freeApices lt q₁, ∀ y₂ ∈ freeApices lt q₂, a₁ = a₂ ∧ y₁ = y₂ := by
    intro y₁ hy1 y₂ hy2
    have hdisj1 : Disjoint (triEdges (freePageOf lt.O q₁ y₁)) (triEdges J) :=
      (freePage_disjoint_tri_iff hq1_eq hbase1 hverts1 hab1
        (mem_triEdges_mk_iff.mp hg1_J).1 hb1J hy1).mpr (hy1_not_J y₁ hy1)
    have hdisj2 : Disjoint (triEdges (freePageOf lt.O q₂ y₂)) (triEdges J) :=
      (freePage_disjoint_tri_iff hq2_eq hbase2 hverts2 hab2
        (mem_triEdges_mk_iff.mp hg2_J).1 hb2J hy2).mpr (hy2_not_J y₂ hy2)
    have hcoll : ¬ Disjoint (triEdges (freePageOf lt.O q₁ y₁))
        (triEdges (freePageOf lt.O q₂ y₂)) := by
      intro hdisj12
      let xf : Finset V → V := fun q => if q = q₁ then y₁ else y₂
      have hsub : ({q₁, q₂} : Finset (Finset V)) ⊆ lt.Q := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      exact replacement_criterion_Q lt hsub hJ.1 hJ.2.1 hJ_disj_rest (x := xf)
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · simpa [xf] using hy1
          · simpa [xf, hqne.symm] using hy2)
        (fun r₁ h1 r₂ h2 hrne' => by
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact (hrne' rfl).elim
          · simpa [xf, hqne.symm] using hdisj12
          · simpa [xf, hqne.symm] using hdisj12.symm
          · exact (hrne' rfl).elim)
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · simpa [xf] using hdisj1
          · simpa [xf, hqne.symm] using hdisj2)
    have hcls := freePage_collision_classification hq1Q hq2Q hqne hJ.1
      hab1 haz1 hbz1 hab2 haz2 hbz2 hq1_eq hq2_eq hbase1 hbase2 hverts1 hverts2
      hg1_J hg2_J hb1J hb2J hy1 hy2 (hy1_not_J y₁ hy1) (hy2_not_J y₂ hy2) hcoll
    rcases hcls with htail | ⟨hz_eq, _, _, hblue_a12⟩
    · exact htail
    · exfalso
      -- Common head z₁ = z₂ forces z₁ = z₂ = w, so s(a₁, a₂) = s(u, v) is red, contradiction!
      rw [Sym2.eq_iff] at hwu_eq hwv_eq
      rcases hwu_eq with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hwv_eq with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact huv (h1b.trans (hz_eq.trans h2b.symm))
      · exact huw (h1b.trans (hz_eq.trans h2a.symm))
      · exact hvw (h2b.trans (hz_eq.symm.trans h1a.symm))
      · rw [← h1b, ← h2b] at hblue_a12
        exact hred_uv hblue_a12
  -- Extract unique common apex x and common tail w
  obtain ⟨x, hx1⟩ := hJ.freeApices_nonempty_of_mem_checkSources hq1_cs
  obtain ⟨y20, hy20⟩ := hJ.freeApices_nonempty_of_mem_checkSources hq2_cs
  have ⟨ha12, hxy20⟩ := hpair_tail x hx1 y20 hy20
  have hx2 : x ∈ freeApices lt q₂ := hxy20 ▸ hy20
  have hfree1_eq : freeApices lt q₁ = {x} := by
    ext y
    simp only [Finset.mem_singleton]
    exact ⟨fun hy => (hpair_tail y hy x hx2).2, fun h => h ▸ hx1⟩
  have hfree2_eq : freeApices lt q₂ = {x} := by
    ext y
    simp only [Finset.mem_singleton]
    exact ⟨fun hy => (hpair_tail x hx1 y hy).2.symm, fun h => h ▸ hx2⟩
  have hq1_single : q₁ ∈ singleSources lt :=
    Finset.mem_filter.mpr ⟨hq1Q, by rw [hfree1_eq, Finset.card_singleton]⟩
  have hq2_single : q₂ ∈ singleSources lt :=
    Finset.mem_filter.mpr ⟨hq2Q, by rw [hfree2_eq, Finset.card_singleton]⟩
  -- Deduce a₁ = a₂ = w, z₁ = u, z₂ = v
  have hident : a₁ = w ∧ z₁ = u ∧ a₂ = w ∧ z₂ = v := by
    rw [Sym2.eq_iff] at hwu_eq hwv_eq
    rcases hwu_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hwv_eq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
    · exfalso; exact hwv (h1.trans (ha12.trans h4.symm))
    · exfalso; exact hwu (h3.trans (ha12.symm.trans h2.symm))
    · exfalso; exact huv (h2.trans (ha12.trans h4.symm))
  rcases hident with ⟨ha1w, hz1u, ha2w, hz2v⟩
  subst ha1w; subst hz1u; subst ha2w; subst hz2v
  obtain ⟨hxw, hxb1, hxu, hFp1, _, _, hwx_free, _⟩ :=
    freePage_destruct hq1_eq hbase1 hverts1 hab1 hx1
  obtain ⟨_, hxb2, hxv, hFp2, _, _, _, _⟩ :=
    freePage_destruct hq2_eq hbase2 hverts2 hab2 hx2
  exact ⟨q₁, q₂, a₂, z₁, z₂, b₁, b₂, x, hqne, hcs_12, hwu, hwv, huv, hab1, hbz1, hab2, hbz2,
    hxw, hxb1, hxb2, hxu, hxv, hJ_eq, hJ_base, hJ_gates, hq1_single, hq2_single,
    hq1_eq, hbase1, hgates1, hverts1, hapex1,
    hq2_eq, hbase2, hgates2, hverts2, hapex2,
    hfree1_eq, hfree2_eq, hFp1, hFp2, hwx_free⟩


end ContactClassification


section GreedyGrouping

variable {V : Type*} [DecidableEq V]

/-- For a single source `q ∈ singleSources lt`, its unique free page
`sourceBaseVerts lt.O q ∪ freeApices lt q`. -/
def singlePage {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (q : Finset V) : Finset V :=
  sourceBaseVerts lt.O q ∪ freeApices lt q

/-- The two free blue sides of the unique free page of a single source `q`. -/
def singleSides {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (q : Finset V) : Finset (Sym2 V) :=
  triEdges (singlePage lt q) \ sourceBaseSet lt.O q

/-- The singleton hinge edge set `{s(z, x)}` of a single source `q = {a, b, z}`
with unique free apex `x`. -/
def hingeEdgeSet {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (q : Finset V) : Finset (Sym2 V) :=
  (sourceApexSet lt.O q ×ˢ freeApices lt q).image (fun p => s(p.1, p.2))

/-- For a single source `q = {a, b, z}` with unique free apex `x`, the pair of
wing vertex-triples `{{a, z, x}, {b, z, x}}`. -/
def singleWingTris {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (q : Finset V) : Finset (Finset V) :=
  (sourceBaseVerts lt.O q).image (fun v => insert v (sourceApexSet lt.O q ∪ freeApices lt q))

theorem singlePage_eq_freePageOf {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {x : V}
    (hfree : freeApices lt q = {x}) :
    singlePage lt q = freePageOf lt.O q x := by
  unfold singlePage freePageOf
  rw [hfree]
  ext v; simp

theorem singlePage_isFreePage {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} (hq : q ∈ singleSources lt) :
    IsFreePage lt q (singlePage lt q) := by
  have hcard1 : (freeApices lt q).card = 1 := (Finset.mem_filter.mp hq).2
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
  rw [singlePage_eq_freePageOf hx_eq]
  exact mem_freeApices_iff.mp (by rw [hx_eq]; simp)


theorem singleSides_destruct {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {a b z x : V}
    (hab : a ≠ b) (hq_eq : q = {a, b, z})
    (hbase : sourceBaseSet lt.O q = {s(a, b)})
    (hverts : sourceBaseVerts lt.O q = {a, b})
    (hfree : freeApices lt q = {x}) :
    singlePage lt q = {a, b, x} ∧
    singleSides lt q = {s(a, x), s(b, x)} ∧
    (singleSides lt q).card = 2 := by
  have hx : x ∈ freeApices lt q := by rw [hfree]; simp
  obtain ⟨hxa, hxb, _, hFp_eq, hE, _, _, _⟩ := freePage_destruct hq_eq hbase hverts hab hx
  have hsp : singlePage lt q = {a, b, x} := (singlePage_eq_freePageOf hfree).trans hFp_eq
  have hne_ax : s(a, x) ≠ s(a, b) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hxb h2
    · exact hab h1
  have hne_bx : s(b, x) ≠ s(a, b) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab h1.symm
    · exact hxa h2
  have hne_ax_bx : s(a, x) ≠ s(b, x) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hxa h1.symm
  have hsides : singleSides lt q = {s(a, x), s(b, x)} := by
    unfold singleSides
    rw [singlePage_eq_freePageOf hfree, hE, hbase]
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · exact (hnot rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hne_ax⟩
      · exact ⟨Or.inr (Or.inr rfl), hne_bx⟩
  exact ⟨hsp, hsides, by rw [hsides, Finset.card_pair hne_ax_bx]⟩

theorem card_singleSides {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} (hq : q ∈ singleSources lt) :
    (singleSides lt q).card = 2 := by
  have hqQ : q ∈ lt.Q := singleSources_subset_Q lt hq
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hq).2
  obtain ⟨a, b, z, hab, _, _, hq_eq, _, hbase, _, hverts, _, _, _, _⟩ :=
    source_destruct (lt.Q_pack_G.1 q hqQ).card_eq (mem_Q_iff.mp hqQ).2
  exact (singleSides_destruct hab hq_eq hbase hverts hx_eq).2.2

theorem singleSides_subset_freeBlue {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} (hq : q ∈ singleSources lt) :
    singleSides lt q ⊆ packEdges lt.O \ packEdges lt.K :=
  (singlePage_isFreePage hq).2.2.2

theorem singleSides_union_base {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} (hq : q ∈ singleSources lt) :
    singleSides lt q ∪ sourceBaseSet lt.O q = triEdges (singlePage lt q) :=
  Finset.sdiff_union_of_subset (singlePage_isFreePage hq).2.2.1

theorem hingeEdgeSet_eq_singleton {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {z x : V}
    (hapex : sourceApexSet lt.O q = {z}) (hfree : freeApices lt q = {x}) :
    hingeEdgeSet lt q = {s(z, x)} := by
  unfold hingeEdgeSet
  rw [hapex, hfree]
  simp

theorem card_hingeEdgeSet {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} (hq : q ∈ singleSources lt) :
    (hingeEdgeSet lt q).card = 1 := by
  have hqQ : q ∈ lt.Q := singleSources_subset_Q lt hq
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hq).2
  obtain ⟨_, _, z, _, _, _, _, _, _, _, _, hapex, _, _, _⟩ :=
    source_destruct (lt.Q_pack_G.1 q hqQ).card_eq (mem_Q_iff.mp hqQ).2
  rw [hingeEdgeSet_eq_singleton hapex hx_eq, Finset.card_singleton]

theorem singleWingTris_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {a b z x : V}
    (hverts : sourceBaseVerts lt.O q = {a, b})
    (hapex : sourceApexSet lt.O q = {z})
    (hfree : freeApices lt q = {x}) :
    singleWingTris lt q = {{a, z, x}, {b, z, x}} := by
  unfold singleWingTris
  rw [hverts, hapex, hfree]
  have hzx : ({z} : Finset V) ∪ {x} = {z, x} := by ext v; simp
  rw [hzx]
  simp


end GreedyGrouping


section PageCovers

variable {V : Type*} [DecidableEq V]


end PageCovers

end TuzaEndToEnd

end TuzaBelowEightThirds


