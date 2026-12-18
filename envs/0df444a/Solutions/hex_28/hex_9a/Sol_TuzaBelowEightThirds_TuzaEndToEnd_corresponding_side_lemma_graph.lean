-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.corresponding_side_lemma_graph
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:39.535963+00:00
-- url     : https://prove2.me/submissions/45ccfb8b-5c5a-4ef4-9759-ee10b744903a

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
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Theorems.hex_7c.hex_e8.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_meets_source_iff_blue
import Theorems.hex_08.hex_2c.Thm_TuzaBelowEightThirds_TuzaEndToEnd_untouched_boundary_source_and_free_page

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgeLemmas

variable {V : Type*} [DecidableEq V]


theorem isFreePageA_iff_isFreePage {G : SimpleGraph V} {lt : LexTriple G}
    {q F : Finset V} (hq : q ∈ lt.Q) :
    IsFreePageA G lt.O lt.A lt.P q F ↔ IsFreePage lt q F := by
  have hred : redCount lt.O q = 1 := (mem_Q_iff.mp hq).2
  have hbase_eq : sourceBaseSet lt.O q = {sourceBase lt.O q hred} :=
    sourceBaseSet_eq_singleton hred
  constructor
  · rintro ⟨hFH, e, heq, heRed, heF, hother⟩
    have he_in_base : e ∈ sourceBaseSet lt.O q := Finset.mem_sdiff.mpr ⟨heq, heRed⟩
    rw [hbase_eq, Finset.mem_singleton] at he_in_base
    refine ⟨hq, hFH, ?_, ?_⟩
    · rw [hbase_eq, Finset.singleton_subset_iff, ← he_in_base]
      exact heF
    · intro e' he'
      rw [Finset.mem_sdiff, hbase_eq, Finset.mem_singleton, ← he_in_base] at he'
      exact Finset.mem_sdiff.mpr (hother e' he'.1 he'.2)
  · rintro ⟨_, hFH, hbase_sub, hsides⟩
    refine ⟨hFH, sourceBase lt.O q hred, sourceBase_mem_triEdges hred,
      sourceBase_isRed hred, hbase_sub (by rw [hbase_eq]; simp), ?_⟩
    intro e' he'F he'ne
    have hmem : e' ∈ triEdges F \ sourceBaseSet lt.O q := by
      rw [hbase_eq]
      exact Finset.mem_sdiff.mpr ⟨he'F, by simp [he'ne]⟩
    exact Finset.mem_sdiff.mp (hsides hmem)


end BridgeLemmas


section SetAsideExclusions

variable {V : Type*} [DecidableEq V]

/-- Helper: four elements inside a 3-element finset cannot be pairwise distinct. -/
 theorem fourth_eq_in_triple_local {T : Finset V} {y w b z : V}
    (hT : T.card = 3) (hy : y ∈ T) (hw : w ∈ T) (hb : b ∈ T) (hz : z ∈ T)
    (hyw : y ≠ w) (hyb : y ≠ b) (hyz : y ≠ z) (hbz : b ≠ z) :
    w = b ∨ w = z := by
  by_contra h
  push Not at h
  have hsub : ({y, w, b, z} : Finset V) ⊆ T := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({y, w, b, z} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbz]
    · simp [h.1, h.2]
    · simp [hyw, hyb, hyz]
  have hle := Finset.card_le_card hsub
  omega

/-- Helper: every edge of `outerPageOf O A R` other than `spineOf O A hRp` is red. -/
 theorem outerPage_nonspine_isRed {G : SimpleGraph V} (lt : LexTriple G)
    {R : Finset V} (hRp : R ∈ pairedRoots lt.O lt.A) {e : Sym2 V}
    (heAR : e ∈ triEdges (outerPageOf lt.O lt.A R))
    (hne : e ≠ spineOf lt.O lt.A hRp) :
    isRed lt.O e := by
  intro heO
  let A_R := outerPageOf lt.O lt.A R
  have hAR : A_R ∈ lt.A := outerPageOf_mem hRp
  have h1b : blueCount lt.O A_R = 1 := lt.valid.A_one_blue A_R hAR
  have hsp_mem := spineOf_mem_spineEdgeSet hRp
  rw [spineEdgeSet, Finset.mem_inter] at hsp_mem
  have hsp_in : spineOf lt.O lt.A hRp ∈ triEdges A_R ∩ packEdges lt.O :=
    Finset.mem_inter.mpr ⟨hsp_mem.2, mem_packEdges_iff.mpr ⟨R, pairedRoots_subset _ _ hRp, hsp_mem.1⟩⟩
  have he_in : e ∈ triEdges A_R ∩ packEdges lt.O := Finset.mem_inter.mpr ⟨heAR, heO⟩
  obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp h1b
  rw [he0, Finset.mem_singleton] at hsp_in he_in
  exact hne (he_in.trans hsp_in.symm)


/-- Helper: the outer gate `g` of a boundary triangle lies in `outerPageOf (posOfBoundary T)`
and differs from its spine. -/
 theorem boundary_outerGate_mem_outerPage [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hT : IsBoundaryTri G lt.O lt.A lt.P T)
    {g e rho : Sym2 V} (hET : triEdges T = {g, e, rho})
    (hg : g ∈ packEdges lt.A \ packEdges lt.O)
    (heNotA : e ∉ packEdges lt.A)
    (hrho : rho ∉ E_init G lt.O lt.A (Q lt.O lt.P)) :
    g ∈ triEdges (outerPageOf lt.O lt.A (posOfBoundary lt.O lt.A T)) ∧
    g ≠ spineOf lt.O lt.A (posOfBoundary_spec lt hT).1 := by
  have hspec := posOfBoundary_spec lt hT
  have hm := hspec.2.1
  rw [Finset.not_disjoint_iff] at hm
  obtain ⟨x, hxT, hxAR⟩ := hm
  have hxA : x ∈ packEdges lt.A :=
    mem_packEdges_iff.mpr ⟨_, outerPageOf_mem hspec.1, hxAR⟩
  have hrhoNotA : rho ∉ packEdges lt.A := fun h =>
    hrho (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxT
  have hgAR : g ∈ triEdges (outerPageOf lt.O lt.A (posOfBoundary lt.O lt.A T)) := by
    rcases hxT with rfl | rfl | rfl
    · exact hxAR
    · exact (heNotA hxA).elim
    · exact (hrhoNotA hxA).elim
  refine ⟨hgAR, fun hEq => ?_⟩
  have hsp_R := (Finset.mem_inter.mp (spineOf_mem_spineEdgeSet hspec.1)).1
  have hsp_O : spineOf lt.O lt.A hspec.1 ∈ packEdges lt.O :=
    mem_packEdges_iff.mpr ⟨_, pairedRoots_subset _ _ hspec.1, hsp_R⟩
  exact (Finset.mem_sdiff.mp hg).2 (hEq ▸ hsp_O)


end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]


end CheckRules


section SetAsideCap

variable {V : Type*} [DecidableEq V]


end SetAsideCap


end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {Theta q R R' : Finset V} {a b z x : V}
    (hTheta : IsSetAsideBoundary G lt.O lt.A lt.P Theta)
    (hq_bs : boundarySource lt.O lt.P Theta = q)
    (hR'_pos : posOfBoundary lt.O lt.A Theta = R')
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hq_eq : q = {a, b, z})
    (hbase : sourceBaseSet lt.O q = {s(a, b)})
    (hverts : sourceBaseVerts lt.O q = {a, b})
    (hfree : freeApices lt q = {x})
    (hR_paired : R ∈ pairedRoots lt.O lt.A)
    (haz_R : s(a, z) ∈ triEdges R) :
    s(b, x) ∈ triEdges R' ∧ s(a, x) ∉ triEdges R' := by
  have hTb : IsBoundaryTri G lt.O lt.A lt.P Theta := hTheta.1
  have hR'_unt : R' ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P) := hR'_pos ▸ hTheta.2.1
  have hR'p : R' ∈ pairedRoots lt.O lt.A := untouchedPairedRoots_subset _ _ _ hR'_unt
  have hR'O : R' ∈ lt.O := pairedRoots_subset _ _ hR'p
  have hR'_card : R'.card = 3 := (lt.valid.O_pack.1 R' hR'O).card_eq
  set A_R' := outerPageOf lt.O lt.A R'
  have hAR'_mem : A_R' ∈ lt.A := outerPageOf_mem hR'p
  have hAR'_card : A_R'.card = 3 := (lt.valid.A_pack.1 A_R' hAR'_mem).card_eq
  set s' := spineOf lt.O lt.A hR'p
  have hs'_sp := Finset.mem_inter.mp (spineOf_mem_spineEdgeSet hR'p)
  have hs'_R' : s' ∈ triEdges R' := hs'_sp.1
  have hs'_AR' : s' ∈ triEdges A_R' := hs'_sp.2
  have hs'_K : s' ∈ packEdges lt.K :=
    mem_packEdges_iff.mpr ⟨A_R', lt.A_subset_K hAR'_mem, hs'_AR'⟩
  have hspec := untouched_boundary_source_and_free_page lt hTb (hR'_pos.symm ▸ hR'_unt)
  rw [hq_bs, hR'_pos] at hspec
  have hqQ : q ∈ lt.Q := hspec.1
  have hqE : triEdges q = {s(a, b), s(a, z), s(b, z)} := hq_eq ▸ triEdges_triple hab haz hbz
  have hred_ab : isRed lt.O s(a, b) :=
    (Finset.mem_sdiff.mp (by rw [hbase]; simp : s(a, b) ∈ sourceBaseSet lt.O q)).2
  have hab_not_A : s(a, b) ∉ packEdges lt.A :=
    Finset.disjoint_left.mp (isNClique_deleteEdges_iff.mp (lt.Q_pack_H.1 q hqQ)).2
      (by rw [hqE]; simp)
  have haz_blue : isBlue lt.O s(a, z) :=
    mem_packEdges_iff.mpr ⟨R, pairedRoots_subset _ _ hR_paired, haz_R⟩
  -- Free page properties
  have hx_mem : x ∈ freeApices lt q := by rw [hfree]; simp
  obtain ⟨hxa, hxb, hxz, _, hF_E, _, hax_f, hbx_f⟩ :=
    freePage_destruct hq_eq hbase hverts hab hx_mem
  have hFA : IsFreePageA G lt.O lt.A lt.P q (freePageOf lt.O q x) :=
    (isFreePageA_iff_isFreePage hqQ).mpr (mem_freeApices_iff.mp hx_mem)
  have hF_meet : s(a, x) ∈ triEdges R' ∨ s(b, x) ∈ triEdges R' := by
    have hnd := hspec.2.2.2.2 _ hFA
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨ed, hedF, hedR'⟩ := hnd
    rw [hF_E, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hedF
    rcases hedF with rfl | rfl | rfl
    · exact (hred_ab (mem_packEdges_iff.mpr ⟨R', hR'O, hedR'⟩)).elim
    · exact Or.inl hedR'
    · exact Or.inr hedR'
  -- Theta edges: blue edge must be s(b, z), and s(a, z) ∉ triEdges R'
  obtain ⟨g, e, rho, hET, _, hgr, her, hg, ⟨R_u, hRu, heRu⟩, _, hrho, heO, heNotA, _, _, _, _⟩ :=
    hTb.edges_props
  have ⟨hg_AR'0, hg_ne_s'0⟩ := boundary_outerGate_mem_outerPage lt hTb hET hg heNotA hrho
  have hg_AR' : g ∈ triEdges A_R' := by simpa only [A_R', hR'_pos] using hg_AR'0
  have hg_ne_s' : g ≠ s' := by
    intro hEq
    have h1 : g ∈ spineEdgeSet lt.O lt.A R' := hEq ▸ spineOf_mem_spineEdgeSet hR'p
    rw [← hR'_pos, spineEdgeSet_eq_singleton lt.valid.O_pack lt.valid.A_pack lt.valid.A_one_blue
      (posOfBoundary_spec lt hTb).1, Finset.mem_singleton] at h1
    exact hg_ne_s'0 h1
  have he_q : e ∈ triEdges q :=
    (boundary_meets_source_iff_blue lt hET hg hrho hqQ).mp hspec.2.1
  have he_eq : e = s(b, z) := by
    rw [hqE, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he_q
    rcases he_q with rfl | rfl | rfl
    · exact (hred_ab heO).elim
    · exfalso
      have hRRu : R = R_u := owner_eq_of_mem_triEdges lt.valid.O_pack
        (pairedRoots_subset _ _ hR_paired) (unpairedRoots_subset _ _ hRu) haz_R heRu
      exact (Finset.mem_sdiff.mp hRu).2 (hRRu ▸ hR_paired)
    · rfl
  subst he_eq
  have hR_ne_R' : R ≠ R' := by
    intro hEq
    subst hEq
    have hRt : R ∈ touchedPairedRoots lt.O lt.A (Q lt.O lt.P) :=
      mem_touchedPairedRoots_iff.mpr ⟨hR_paired, q, hqQ,
        fun hd => Finset.disjoint_left.mp hd (by rw [hqE]; simp) haz_R⟩
    exact (Finset.mem_sdiff.mp hR'_unt).2 hRt
  have haz_not_R' : s(a, z) ∉ triEdges R' := fun h =>
    hR_ne_R' (owner_eq_of_mem_triEdges lt.valid.O_pack
      (pairedRoots_subset _ _ hR_paired) hR'O haz_R h)
  -- Refute s(a, x) ∈ triEdges R'
  have hax_not_R' : s(a, x) ∉ triEdges R' := by
    intro hax_R'
    obtain ⟨u, _, hau, hxu, hR'_eq, hR'_E⟩ := tri_destruct_of_mem_triEdges hR'_card hax_R'
    have hub : u ≠ b := by
      intro h; subst h
      exact hred_ab (mem_packEdges_iff.mpr ⟨R', hR'O, by rw [hR'_E]; simp⟩)
    have huz : u ≠ z := by
      intro h; subst h
      exact haz_not_R' (by rw [hR'_E]; simp)
    have hs'_cases : s' = s(a, u) ∨ s' = s(x, u) := by
      rw [hR'_E, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs'_R'
      rcases hs'_R' with h | h | h
      · exact ((Finset.mem_sdiff.mp hax_f).2 (h ▸ hs'_K)).elim
      · exact Or.inl h
      · exact Or.inr h
    -- Helper: given spine s' = s(p, r) with p, r ∉ {b, z}, A_R' = {p, r, w} with w ∈ {b, z}
    have hforce_w : ∀ p r : V, p ≠ r → p ≠ b → p ≠ z → r ≠ b → r ≠ z →
        s' = s(p, r) → ∃ w : V, p ≠ w ∧ r ≠ w ∧
          triEdges A_R' = {s(p, r), s(p, w), s(r, w)} ∧ (w = b ∨ w = z) := by
      intro p r hpr hpb hpz hrb hrz hs'_pr
      have hpr_AR' : s(p, r) ∈ triEdges A_R' := hs'_pr ▸ hs'_AR'
      obtain ⟨w, _, hpw, hrw, _, hE_AR'⟩ := tri_destruct_of_mem_triEdges hAR'_card hpr_AR'
      have hg_pr : g = s(p, w) ∨ g = s(r, w) := by
        have hg_in := hg_AR'
        rw [hE_AR', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hg_in
        rcases hg_in with h | h | h
        · exact (hg_ne_s' (h.trans hs'_pr.symm)).elim
        · exact Or.inl h
        · exact Or.inr h
      have he_Th : s(b, z) ∈ triEdges Theta := by rw [hET]; simp
      have hb_Th := (mem_triEdges_mk_iff.mp he_Th).1
      have hz_Th := (mem_triEdges_mk_iff.mp he_Th).2.1
      have hw_bz : w = b ∨ w = z := by
        rcases hg_pr with hgp | hgr'
        · have hg_Th : s(p, w) ∈ triEdges Theta := by rw [← hgp, hET]; simp
          exact fourth_eq_in_triple_local hTb.1.card_eq
            (mem_triEdges_mk_iff.mp hg_Th).1 (mem_triEdges_mk_iff.mp hg_Th).2.1
            hb_Th hz_Th hpw hpb hpz hbz
        · have hg_Th : s(r, w) ∈ triEdges Theta := by rw [← hgr', hET]; simp
          exact fourth_eq_in_triple_local hTb.1.card_eq
            (mem_triEdges_mk_iff.mp hg_Th).1 (mem_triEdges_mk_iff.mp hg_Th).2.1
            hb_Th hz_Th hrw hrb hrz hbz
      exact ⟨w, hpw, hrw, hE_AR', hw_bz⟩
    rcases hs'_cases with hs'_au | hs'_xu
    · obtain ⟨w, _, _, hE_AR', hw_bz⟩ := hforce_w a u hau hab haz hub huz hs'_au
      rcases hw_bz with hwb | hwz
      · -- Case 1: (s(a, u), b) puts s(a, b) in packEdges A
        subst w
        exact hab_not_A (mem_packEdges_iff.mpr ⟨A_R', hAR'_mem, by rw [hE_AR']; simp⟩)
      · -- Case 2: (s(a, u), z) makes s(a, z) a red outer gate of A_R'
        subst w
        have haz_ne_s' : s(a, z) ≠ s' := by
          intro h; rw [hs'_au, Sym2.eq_iff] at h
          rcases h with ⟨_, hzu⟩ | ⟨_, hza⟩
          · exact huz hzu.symm
          · exact haz hza.symm
        exact outerPage_nonspine_isRed lt hR'p (by rw [hE_AR']; simp) haz_ne_s' haz_blue
    · obtain ⟨w, hxw, huw, hE_AR', hw_bz⟩ := hforce_w x u hxu hxb hxz hub huz hs'_xu
      rcases hw_bz with hwb | hwz
      · -- Case 3: (s(x, u), b) makes s(b, x) a red outer gate of A_R'
        subst w
        have hbx_ne_s' : s(x, b) ≠ s' := by
          intro h; rw [hs'_xu, Sym2.eq_iff] at h
          rcases h with ⟨_, hbu⟩ | ⟨hxu', _⟩
          · exact hub hbu.symm
          · exact hxu hxu'
        exact outerPage_nonspine_isRed lt hR'p (by rw [hE_AR']; simp) hbx_ne_s'
          (by simpa [Sym2.eq_swap] using (Finset.mem_sdiff.mp hbx_f).1)
      · -- Case 4: (s(x, u), z), outer gates s(x, z) and s(u, z)
        subst w
        have hg_cases : g = s(x, z) ∨ g = s(u, z) := by
          have hg_in := hg_AR'
          rw [hE_AR', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hg_in
          rcases hg_in with h | h | h
          · exact (hg_ne_s' (h.trans hs'_xu.symm)).elim
          · exact Or.inl h
          · exact Or.inr h
        have he_Th : s(b, z) ∈ triEdges Theta := by rw [hET]; simp
        have hb_Th := (mem_triEdges_mk_iff.mp he_Th).1
        have hz_Th := (mem_triEdges_mk_iff.mp he_Th).2.1
        rcases hg_cases with hgx | hgu
        · -- Subcase 4a: g = s(x, z) forces rho = s(b, x) ∈ E_init
          have hg_Th : s(x, z) ∈ triEdges Theta := by rw [← hgx, hET]; simp
          have hsub : ({x, b, z} : Finset V) ⊆ Theta := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · exact (mem_triEdges_mk_iff.mp hg_Th).1
            · exact hb_Th
            · exact hz_Th
          have hcard3 : ({x, b, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hbz]
            simp [hxb, hxz]
          have hTh_card : Theta.card = 3 := hTb.1.card_eq
          have hTh_eq : Theta = {x, b, z} :=
            (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hrho_mem : rho ∈ triEdges ({x, b, z} : Finset V) := by
            rw [← hTh_eq, hET]; simp
          rw [triEdges_triple hxb hxz hbz, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at hrho_mem
          rcases hrho_mem with rfl | rfl | rfl
          · rw [Sym2.eq_swap] at hrho
            exact hrho (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mp hbx_f).1)))
          · exact hgr hgx
          · exact her rfl
        · -- Subcase 4b: g = s(u, z) forces rho = s(b, u), yielding 1-blue triangle {a, b, u} in H
          have hg_Th : s(u, z) ∈ triEdges Theta := by rw [← hgu, hET]; simp
          have hsub : ({u, b, z} : Finset V) ⊆ Theta := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · exact (mem_triEdges_mk_iff.mp hg_Th).1
            · exact hb_Th
            · exact hz_Th
          have hcard3 : ({u, b, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hbz]
            simp [hub, huz]
          have hTh_card : Theta.card = 3 := hTb.1.card_eq
          have hTh_eq : Theta = {u, b, z} :=
            (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hrho_eq : rho = s(b, u) := by
            have hrho_mem : rho ∈ triEdges ({u, b, z} : Finset V) := by
              rw [← hTh_eq, hET]; simp
            rw [triEdges_triple hub huz hbz, Finset.mem_insert, Finset.mem_insert,
              Finset.mem_singleton] at hrho_mem
            rcases hrho_mem with rfl | rfl | rfl
            · exact Sym2.eq_swap
            · exact (hgr hgu).elim
            · exact (her rfl).elim
          have hau_R' : s(a, u) ∈ triEdges R' := by rw [hR'_E]; simp
          have hau_ne_s' : s(a, u) ≠ s' := by
            intro h; rw [hs'_xu, Sym2.eq_iff] at h
            rcases h with ⟨hax', _⟩ | ⟨hau', _⟩
            · exact hxa hax'.symm
            · exact hau hau'
          have hau_not_A : s(a, u) ∉ packEdges lt.A :=
            pairedRoot_nonspine_not_A lt hR'p hau_R' hau_ne_s'
          have hbu_not_init : s(b, u) ∉ E_init G lt.O lt.A (Q lt.O lt.P) := hrho_eq ▸ hrho
          have hbu_not_O : s(b, u) ∉ packEdges lt.O := fun h =>
            hbu_not_init (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
          have hbu_not_A : s(b, u) ∉ packEdges lt.A := fun h =>
            hbu_not_init (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          have hE_abu : triEdges ({a, b, u} : Finset V) = {s(a, b), s(a, u), s(b, u)} :=
            triEdges_triple hab hau hub.symm
          have habu_card : ({a, b, u} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hub.symm]
            simp [hab, hau]
          have habu_G : G.IsNClique 3 ({a, b, u} : Finset V) := by
            apply isNClique_of_triEdges_subset_edgeSet habu_card
            intro ed hed
            rw [Finset.mem_coe, hE_abu, Finset.mem_insert, Finset.mem_insert,
              Finset.mem_singleton] at hed
            rcases hed with rfl | rfl | rfl
            · exact triEdges_subset_edgeSet_of_isNClique (lt.Q_pack_G.1 q hqQ) (by rw [hqE]; simp)
            · exact triEdges_subset_edgeSet_of_isNClique (lt.valid.O_pack.1 R' hR'O) hau_R'
            · exact triEdges_subset_edgeSet_of_isNClique hTb.1 (by rw [hET, hrho_eq]; simp)
          have habu_H : lt.H.IsNClique 3 ({a, b, u} : Finset V) := by
            apply isNClique_deleteEdges_iff.mpr
            refine ⟨habu_G, ?_⟩
            rw [hE_abu, Finset.disjoint_left]
            intro ed hed
            simp only [Finset.mem_insert, Finset.mem_singleton] at hed
            rcases hed with rfl | rfl | rfl
            · exact hab_not_A
            · exact hau_not_A
            · exact hbu_not_A
          have hblue_ge2 := lt.H_blueCount_ge_two habu_H
          have hblue_eq1 : blueCount lt.O ({a, b, u} : Finset V) = 1 := by
            have hinter : triEdges ({a, b, u} : Finset V) ∩ packEdges lt.O = {s(a, u)} := by
              ext ed
              rw [hE_abu]
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hO⟩
                · exact (hred_ab hO).elim
                · rfl
                · exact (hbu_not_O hO).elim
              · rintro rfl
                exact ⟨Or.inr (Or.inl rfl), mem_packEdges_iff.mpr ⟨R', hR'O, hau_R'⟩⟩
            unfold blueCount
            rw [hinter, Finset.card_singleton]
          omega
  rcases hF_meet with hax_R' | hbx_R'
  · exact (hax_not_R' hax_R').elim
  · exact ⟨hbx_R', hax_not_R'⟩
