-- Prove2me | Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
-- name    : TuzaBelowEightThirds_TuzaSection34_part1
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T20:45:39.996484+00:00
-- url     : https://prove2.me/theorems/e080bdb4-29ee-5ace-b0f1-e01d1570da98
-- title:
--   Canonical Census Extraction, Central Contact Graph, and Local Check-Rule Primitives (Part 1/2)
-- statement:
--   First half of the Section 3-4 definitions supporting the refined two-coloring rule system and boundary-exclusion arguments on a lexicographically optimal three-packing $(O, A, P)$ of a finite simple graph $G = (V, E)$.
--
--   - **Census bridge (`lexCounts`, `pairedRoots_eq_pairedRootsB`, `unpairedRoots_eq_unpairedRootsB`, `pairedRoot_nonspine_not_A`):** extracts the integer census record $(k, \tau, a, p, m, u, v, j)$ from a lexicographically optimal triple and a representative private-source subset $R_{\mathrm{rep}}$, reconciles paired and unpaired root definitions across Appendices A and B, and confirms that non-spine edges of paired roots avoid $E(A)$.
--   - **Central and noncentral single-source geometry (`single_source_group_destruct`, `centralTailSet`, `noncentralTailSet`, `centralGateSet`, `noncentralGateSet`, `noncentralSideSet`):** decomposes each single source $q = \{a, b, z\}$ relative to a greedy group center edge $e_c = \{a, x\}$ into its central tail $a$, noncentral tail $b$, central gate $\{a, z\}$, noncentral gate $\{b, z\}$, and noncentral side $\{b, x\}$.
--   - **Central contact graph (`two_gate_contact_of_gate_mem`, `CentralAdj`, `centralAdj_geom`, `centralAdj_triangleFree`):** characterizes two-gate check triangles incident to a fixed gate, defines the central contact adjacency relation $G_c$ on the sources of a greedy page group $g$, proves that centrally adjacent sources share the same central tail with a red edge joining their apices, and establishes that $G_c$ is triangle-free (since a triangle in $G_c$ would force an all-red triangle in $G$).
--   - **Local coloring rules and page selection (`crossGateRule`, `bothGatesCrossRules`, `privHingeRule`, `gatePartnersRule`, `singletonHingeRules`, `selectedSet`, `unselectedSet`, `noncentralPartnerHeads`):** defines the weight-$4$ unconditional crossing rule, the weight-$8$ dual-gate crossing list, the weight-$3$ private-source hinge rule, the conditional gate-partners rule, the singleton-group hinge rule list, the $4$-page truncation of each greedy group into selected and unselected sources, and the set of remaining partner apices along a noncentral side.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Sections 3-4 (TuzaSection34.lean)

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
import Definitions.hex_19.hex_76.Def_TuzaBelowEightThirds_Contacts
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


/-- Canonical `Tuza.Counts` package extracted from a lexicographically optimal
three-packing `lt : LexTriple G` and a representative private-source subset `R_rep`. -/
noncomputable def lexCounts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (R_rep : Finset (Finset V)) : Tuza.Counts where
  k := lt.O.card
  tau := tau G
  a := lt.A.card
  p := lt.Q.card
  m := lt.P.card
  u := (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card
  v := (R_rep ∩ links lt.O lt.A (Q lt.O lt.P)).card
  j := (H_L lt).card


section BridgeLemmas

variable {V : Type*} [DecidableEq V]

theorem pairedRoots_eq_pairedRootsB (O A : Finset (Finset V)) :
    pairedRoots O A = pairedRootsB O A := by
  ext R
  simp only [pairedRoots, pairedRootsB, Finset.mem_filter, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨hRO, T, hTA, e, heT, heR⟩
    exact ⟨hRO, e, heR, mem_packEdges_iff.mpr ⟨T, hTA, heT⟩⟩
  · rintro ⟨hRO, e, heR, heA⟩
    obtain ⟨T, hTA, heT⟩ := mem_packEdges_iff.mp heA
    exact ⟨hRO, T, hTA, e, heT, heR⟩

theorem unpairedRoots_eq_unpairedRootsB (O A : Finset (Finset V)) :
    unpairedRoots O A = unpairedRootsB O A := by
  unfold unpairedRoots unpairedRootsB
  rw [pairedRoots_eq_pairedRootsB]


end BridgeLemmas


section SetAsideExclusions

variable {V : Type*} [DecidableEq V]


/-- Helper: every edge of paired root `R` other than `spineOf O A hRp` avoids `packEdges lt.A`. -/
 theorem pairedRoot_nonspine_not_A {G : SimpleGraph V} (lt : LexTriple G)
    {R : Finset V} (hRp : R ∈ pairedRoots lt.O lt.A) {e : Sym2 V}
    (heR : e ∈ triEdges R) (hne : e ≠ spineOf lt.O lt.A hRp) :
    e ∉ packEdges lt.A := by
  intro heA
  obtain ⟨T, hTA, heT⟩ := mem_packEdges_iff.mp heA
  have hTeq : T = outerPageOf lt.O lt.A R :=
    (outerPageOf_eq_of_mem lt.valid.O_pack (fun _ h => lt.card_le_O_card h)
      lt.valid.A_pack lt.valid.A_one_blue (pairedRoots_subset _ _ hRp) hTA
      (fun hd => Finset.disjoint_left.mp hd heT heR)).symm
  have he_sp : e ∈ spineEdgeSet lt.O lt.A R :=
    Finset.mem_inter.mpr ⟨heR, hTeq ▸ heT⟩
  rw [spineEdgeSet_eq_singleton lt.valid.O_pack lt.valid.A_pack lt.valid.A_one_blue hRp,
    Finset.mem_singleton] at he_sp
  exact hne he_sp


end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]

/-- Extract the unique element of a cardinality-1 finset without requiring `Inhabited`. -/
 noncomputable def uniqElem {α : Type*} {s : Finset α} (h : s.card = 1) : α :=
  Classical.choose (Finset.card_eq_one.mp h)

 theorem uniqElem_mem {α : Type*} {s : Finset α} (h : s.card = 1) :
    uniqElem h ∈ s := by
  have hs := Classical.choose_spec (Finset.card_eq_one.mp h)
  exact Eq.mp (congrArg (fun S : Finset α => Classical.choose (Finset.card_eq_one.mp h) ∈ S) hs.symm)
    (Finset.mem_singleton_self _)

 theorem uniqElem_eq {α : Type*} {s : Finset α} {x : α} (h : s.card = 1) (hx : s = {x}) :
    uniqElem h = x := by
  have hm := uniqElem_mem h
  have hm' : uniqElem h ∈ ({x} : Finset α) := hx ▸ hm
  exact Finset.mem_singleton.mp hm'

/-- Destructure a single source `q` together with one of its free-page sides `e_c`
so that `e_c = s(a, x)` is the central side and `s(b, x)` is the noncentral side. -/
theorem single_source_group_destruct [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {e_c : Sym2 V}
    (hq : q ∈ singleSources lt) (he : e_c ∈ singleSides lt q) :
    ∃ a b z x : V,
      a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ a ≠ x ∧ b ≠ x ∧ z ≠ x ∧
      q = {a, b, z} ∧
      sourceBaseSet lt.O q = {s(a, b)} ∧
      sourceGates lt.O q = {s(a, z), s(b, z)} ∧
      sourceBaseVerts lt.O q = {a, b} ∧
      sourceApexSet lt.O q = {z} ∧
      freeApices lt q = {x} ∧
      singlePage lt q = {a, b, x} ∧
      singleSides lt q = {s(a, x), s(b, x)} ∧
      e_c = s(a, x) ∧
      isRed lt.O s(a, b) ∧ isBlue lt.O s(a, z) ∧ isBlue lt.O s(b, z) ∧
      s(a, x) ∈ packEdges lt.O \ packEdges lt.K ∧
      s(b, x) ∈ packEdges lt.O \ packEdges lt.K := by
  have hqQ : q ∈ lt.Q := singleSources_subset_Q lt hq
  obtain ⟨a0, b0, z, hab0, haz0, hbz0, hq0, _, hbase0, hgates0, hverts0, hapex0,
      hr0, hba0, hbb0⟩ :=
    source_destruct (lt.Q_pack_G.1 q hqQ).card_eq (mem_Q_iff.mp hqQ).2
  obtain ⟨x, hfree⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hq).2
  have hx_mem : x ∈ freeApices lt q := by rw [hfree]; simp
  obtain ⟨hxa0, hxb0, hxz, _, _, _, hax0_f, hbx0_f⟩ :=
    freePage_destruct hq0 hbase0 hverts0 hab0 hx_mem
  obtain ⟨hsp0, hsides0, _⟩ := singleSides_destruct hab0 hq0 hbase0 hverts0 hfree
  rw [hsides0, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨a0, b0, z, x, hab0, haz0, hbz0, hxa0.symm, hxb0.symm, hxz.symm,
      hq0, hbase0, hgates0, hverts0, hapex0, hfree, hsp0, hsides0, rfl,
      hr0, hba0, hbb0, hax0_f, hbx0_f⟩
  · refine ⟨b0, a0, z, x, hab0.symm, hbz0, haz0, hxb0.symm, hxa0.symm, hxz.symm,
      hq0.trans (Finset.insert_comm a0 b0 {z}),
      by rw [hbase0, Sym2.eq_swap],
      hgates0.trans (Finset.pair_comm s(a0, z) s(b0, z)),
      hverts0.trans (Finset.pair_comm a0 b0),
      hapex0, hfree,
      hsp0.trans (Finset.insert_comm a0 b0 {x}),
      hsides0.trans (Finset.pair_comm s(a0, x) s(b0, x)),
      rfl, by simpa [Sym2.eq_swap] using hr0, hbb0, hba0, hbx0_f, hax0_f⟩

/-- Singleton finset of the base vertex of `q` incident to side `e_c`. -/
def centralTailSet {G : SimpleGraph V} (lt : LexTriple G) (e_c : Sym2 V) (q : Finset V) :
    Finset V :=
  (sourceBaseVerts lt.O q).filter (fun v => v ∈ e_c)

/-- Singleton finset of the base vertex of `q` not incident to side `e_c`. -/
def noncentralTailSet {G : SimpleGraph V} (lt : LexTriple G) (e_c : Sym2 V) (q : Finset V) :
    Finset V :=
  (sourceBaseVerts lt.O q).filter (fun v => v ∉ e_c)

/-- Singleton finset of the gate of `q` corresponding to side `e_c`. -/
def centralGateSet {G : SimpleGraph V} (lt : LexTriple G) (e_c : Sym2 V) (q : Finset V) :
    Finset (Sym2 V) :=
  (centralTailSet lt e_c q ×ˢ sourceApexSet lt.O q).image (fun p => s(p.1, p.2))

/-- Singleton finset of the gate of `q` opposite side `e_c`. -/
def noncentralGateSet {G : SimpleGraph V} (lt : LexTriple G) (e_c : Sym2 V) (q : Finset V) :
    Finset (Sym2 V) :=
  (noncentralTailSet lt e_c q ×ˢ sourceApexSet lt.O q).image (fun p => s(p.1, p.2))

/-- Singleton finset of the noncentral side of `q` relative to `e_c`. -/
def noncentralSideSet {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (e_c : Sym2 V) (q : Finset V) : Finset (Sym2 V) :=
  (singleSides lt q).erase e_c

theorem central_noncentral_sets_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {a b z x : V}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hverts : sourceBaseVerts lt.O q = {a, b})
    (hapex : sourceApexSet lt.O q = {z})
    (hsides : singleSides lt q = {s(a, x), s(b, x)}) :
    centralTailSet lt s(a, x) q = {a} ∧
    noncentralTailSet lt s(a, x) q = {b} ∧
    centralGateSet lt s(a, x) q = {s(a, z)} ∧
    noncentralGateSet lt s(a, x) q = {s(b, z)} ∧
    noncentralSideSet lt s(a, x) q = {s(b, x)} := by
  have hct : centralTailSet lt s(a, x) q = {a} := by
    unfold centralTailSet; rw [hverts]
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
    constructor
    · rintro ⟨rfl | rfl, h1 | h2⟩
      · rfl
      · rfl
      · exact (hab h1.symm).elim
      · exact (hbx h2).elim
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hnct : noncentralTailSet lt s(a, x) q = {b} := by
    unfold noncentralTailSet; rw [hverts]
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff, not_or]
    constructor
    · rintro ⟨rfl | rfl, h1, _⟩
      · exact (h1 rfl).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hab.symm, hbx⟩
  have hcg : centralGateSet lt s(a, x) q = {s(a, z)} := by
    unfold centralGateSet; rw [hct, hapex]; simp
  have hncg : noncentralGateSet lt s(a, x) q = {s(b, z)} := by
    unfold noncentralGateSet; rw [hnct, hapex]; simp
  have hne_sides : s(a, x) ≠ s(b, x) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hax h1
  have hncs : noncentralSideSet lt s(a, x) q = {s(b, x)} := by
    unfold noncentralSideSet; rw [hsides]
    ext e
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact (hne rfl).elim
      · rfl
    · rintro rfl
      exact ⟨hne_sides.symm, Or.inr rfl⟩
  exact ⟨hct, hnct, hcg, hncg, hncs⟩

theorem central_noncentral_cards [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {e_c : Sym2 V}
    (hq : q ∈ singleSources lt) (he : e_c ∈ singleSides lt q) :
    (centralTailSet lt e_c q).card = 1 ∧
    (noncentralTailSet lt e_c q).card = 1 ∧
    (centralGateSet lt e_c q).card = 1 ∧
    (noncentralGateSet lt e_c q).card = 1 ∧
    (noncentralSideSet lt e_c q).card = 1 ∧
    (sourceApexSet lt.O q).card = 1 := by
  obtain ⟨a, b, z, x, hab, _, _, hax, hbx, _, _, _, _, hverts, hapex, _, _, hsides, rfl, _⟩ :=
    single_source_group_destruct hq he
  obtain ⟨h1, h2, h3, h4, h5⟩ := central_noncentral_sets_eq hab hax hbx hverts hapex hsides
  rw [h1, h2, h3, h4, h5, hapex]
  simp

theorem centralGateSet_union_noncentralGateSet [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {e_c : Sym2 V}
    (hq : q ∈ singleSources lt) (he : e_c ∈ singleSides lt q) :
    centralGateSet lt e_c q ∪ noncentralGateSet lt e_c q = sourceGates lt.O q := by
  obtain ⟨a, b, z, x, hab, _, _, hax, hbx, _, _, _, hgates, hverts, hapex, _, _, hsides, rfl, _⟩ :=
    single_source_group_destruct hq he
  obtain ⟨_, _, hcg, hncg, _⟩ := central_noncentral_sets_eq hab hax hbx hverts hapex hsides
  rw [hcg, hncg, hgates]
  ext e; simp

theorem noncentralGateSet_subset_sourceGates [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {e_c : Sym2 V}
    (hq : q ∈ singleSources lt) (he : e_c ∈ singleSides lt q) :
    noncentralGateSet lt e_c q ⊆ sourceGates lt.O q := by
  rw [← centralGateSet_union_noncentralGateSet hq he]
  exact Finset.subset_union_right

/-- Master geometric characterization of any two-gate check triangle `J` meeting
`q₁ = {w₀, d₀, z₀}` on its gate `s(w₀, z₀)` (with unique free apex `x₀`):
the partner `q₂` has unique apex `v` with `J = {w₀, z₀, v}`, `s(w₀, x₀) ∈ singleSides lt q₂`,
`w₀ ∈ sourceBaseVerts lt.O q₂`, `G.Adj z₀ v`, and `isRed lt.O s(z₀, v)`. -/
theorem two_gate_contact_of_gate_mem [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {J q₁ q₂ : Finset V} {w₀ d₀ z₀ x₀ : V}
    (hJ : IsCheckTri lt J) (hcs : checkSources lt J = {q₁, q₂}) (hqne : q₁ ≠ q₂)
    (hwd : w₀ ≠ d₀) (hwz : w₀ ≠ z₀) (hdz : d₀ ≠ z₀)
    (hq1_eq : q₁ = {w₀, d₀, z₀})
    (hq1_base : sourceBaseSet lt.O q₁ = {s(w₀, d₀)})
    (hq1_verts : sourceBaseVerts lt.O q₁ = {w₀, d₀})
    (hq1_apex : sourceApexSet lt.O q₁ = {z₀})
    (hq1_free : freeApices lt q₁ = {x₀})
    (hgate_J : s(w₀, z₀) ∈ triEdges J) :
    ∃ v : V,
      sourceApexSet lt.O q₂ = {v} ∧
      w₀ ≠ v ∧ z₀ ≠ v ∧
      J = {w₀, z₀, v} ∧
      s(w₀, v) ∈ sourceGates lt.O q₂ ∧
      s(w₀, x₀) ∈ singleSides lt q₂ ∧
      w₀ ∈ sourceBaseVerts lt.O q₂ ∧
      G.Adj z₀ v ∧ isRed lt.O s(z₀, v) := by
  have hcard2 : (checkSources lt J).card = 2 := by rw [hcs, Finset.card_pair hqne]
  obtain ⟨r₁, r₂, w, u, v, a, b, x, hrne, hcs_r, hwu, hwv, huv, hwa, _, hwb, _,
      _, _, _, _, _, hJ_eq, hJ_base, hJ_gates, _, _,
      hr1_eq, hr1_base, hr1_gates, hr1_verts, hr1_apex,
      hr2_eq, hr2_base, hr2_gates, hr2_verts, hr2_apex,
      hr1_free, hr2_free, _, _, _⟩ := two_gate_contact hJ hcard2
  -- Identify which of r₁, r₂ equals q₁
  have hpair_eq : ({q₁, q₂} : Finset (Finset V)) = {r₁, r₂} := hcs.symm.trans hcs_r
  have hcases : (q₁ = r₁ ∧ q₂ = r₂) ∨ (q₁ = r₂ ∧ q₂ = r₁) := by
    have h1 : q₁ ∈ ({r₁, r₂} : Finset (Finset V)) := by rw [← hpair_eq]; simp
    have h2 : q₂ ∈ ({r₁, r₂} : Finset (Finset V)) := by rw [← hpair_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (hqne rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hqne rfl).elim
  have hJ_G : G.IsNClique 3 J := (isNClique_deleteEdges_iff.mp hJ.1).1
  have hred_J : ∀ a' b' : V, sourceBaseSet lt.O J = {s(a', b')} →
      G.Adj a' b' ∧ isRed lt.O s(a', b') := by
    intro a' b' hb'
    have hmem : s(a', b') ∈ sourceBaseSet lt.O J := by rw [hb']; simp
    have hE : s(a', b') ∈ G.edgeSet :=
      triEdges_subset_edgeSet_of_isNClique hJ_G (sourceBaseSet_subset_triEdges lt.O J hmem)
    exact ⟨hE, (Finset.mem_sdiff.mp hmem).2⟩
  -- Helper handling ordered (r1, r2) with q₁ = r1, q₂ = r2
  have hstep : ∀ (w u v a b x : V),
      w ≠ u → w ≠ v → u ≠ v → w ≠ a → w ≠ b →
      J = {w, u, v} → sourceBaseSet lt.O J = {s(u, v)} →
      q₁ = {w, a, u} → sourceGates lt.O q₁ = {s(w, u), s(a, u)} →
      sourceApexSet lt.O q₁ = {u} →
      q₂ = {w, b, v} → sourceBaseSet lt.O q₂ = {s(w, b)} →
      sourceGates lt.O q₂ = {s(w, v), s(b, v)} →
      sourceBaseVerts lt.O q₂ = {w, b} → sourceApexSet lt.O q₂ = {v} →
      freeApices lt q₁ = {x} → freeApices lt q₂ = {x} →
      ∃ v' : V,
        sourceApexSet lt.O q₂ = {v'} ∧
        w₀ ≠ v' ∧ z₀ ≠ v' ∧
        J = {w₀, z₀, v'} ∧
        s(w₀, v') ∈ sourceGates lt.O q₂ ∧
        s(w₀, x₀) ∈ singleSides lt q₂ ∧
        w₀ ∈ sourceBaseVerts lt.O q₂ ∧
        G.Adj z₀ v' ∧ isRed lt.O s(z₀, v') := by
    intro w u v a b x hwu' hwv' huv' _ hwb' hJe hJb
      hq1e hq1g hq1a hq2e hq2b hq2g hq2v hq2a hq1f hq2f
    have huz : u = z₀ := Finset.singleton_injective (hq1a.symm.trans hq1_apex)
    have hxx : x = x₀ := Finset.singleton_injective (hq1f.symm.trans hq1_free)
    subst huz; subst hxx
    have hq1Q : q₁ ∈ lt.Q := checkSources_subset_Q lt J (by rw [hcs]; simp)
    have hle1 := hJ.card_inter_source_le_one hq1Q
    have hm1 : s(w₀, u) ∈ triEdges J ∩ triEdges q₁ :=
      Finset.mem_inter.mpr ⟨hgate_J, hq1_eq ▸ mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hwz⟩⟩
    have hm2 : s(w, u) ∈ triEdges J ∩ triEdges q₁ :=
      Finset.mem_inter.mpr ⟨hJe ▸ mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hwu'⟩,
        sourceGates_subset_triEdges lt.O q₁ (by rw [hq1g]; simp)⟩
    have hcard1 : (triEdges J ∩ triEdges q₁).card = 1 := by
      have hpos : 0 < (triEdges J ∩ triEdges q₁).card := Finset.card_pos.mpr ⟨_, hm1⟩
      omega
    obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcard1
    rw [he0, Finset.mem_singleton] at hm1 hm2
    have hweq : w = w₀ := by
      have hsym : s(w, u) = s(w₀, u) := hm2.trans hm1.symm
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact (hwu' h1).elim
    subst hweq
    have hsides2 := (singleSides_destruct hwb' hq2e hq2b hq2v hq2f).2.1
    have ⟨hadj, hred⟩ := hred_J u v hJb
    exact ⟨v, hq2a, hwv', huv', hJe, by rw [hq2g]; simp, by rw [hsides2]; simp,
      by rw [hq2v]; simp, hadj, hred⟩
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hstep w u v a b x hwu hwv huv hwa hwb hJ_eq hJ_base
      hr1_eq hr1_gates hr1_apex hr2_eq hr2_base hr2_gates hr2_verts hr2_apex hr1_free hr2_free
  · exact hstep w v u b a x hwv hwu huv.symm hwb hwa
      (hJ_eq.trans (by rw [Finset.pair_comm u v])) (by rw [hJ_base, Sym2.eq_swap])
      hr2_eq hr2_gates hr2_apex hr1_eq hr1_base hr1_gates hr1_verts hr1_apex hr2_free hr1_free

/-- Adjacency in the central contact graph `G_c` of a greedy page group `g`. -/
def CentralAdj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (g : PageGroup V) (q₁ q₂ : Finset V) : Prop :=
  q₁ ∈ g.sources ∧ q₂ ∈ g.sources ∧ q₁ ≠ q₂ ∧
  ∃ J ∈ triFinset G, IsCheckTri lt J ∧ checkSources lt J = {q₁, q₂} ∧
    ¬ Disjoint (triEdges J) (centralGateSet lt g.center q₁) ∧
    ¬ Disjoint (triEdges J) (centralGateSet lt g.center q₂)

theorem centralAdj_symm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {g : PageGroup V} {q₁ q₂ : Finset V}
    (h : CentralAdj lt g q₁ q₂) : CentralAdj lt g q₂ q₁ := by
  obtain ⟨h1, h2, hne, J, hJT, hJ, hcs, hc1, hc2⟩ := h
  exact ⟨h2, h1, hne.symm, J, hJT, hJ, hcs.trans (Finset.pair_comm q₁ q₂), hc2, hc1⟩


/-- Geometry of a central contact edge `(q₁, q₂)` in group `g ∈ greedyGroups lt`:
both sources share the same central tail `w`, and any witnessing check triangle `J`
is `{w, u₁, u₂}` where `u₁, u₂` are their apices with red edge `s(u₁, u₂)` in `G`. -/
theorem centralAdj_geom [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    {q₁ q₂ : Finset V} (hq1 : q₁ ∈ g.sources) (hq2 : q₂ ∈ g.sources) (hne : q₁ ≠ q₂)
    {J : Finset V} (hJ : IsCheckTri lt J) (hcs : checkSources lt J = {q₁, q₂})
    (hhit1 : ¬ Disjoint (triEdges J) (centralGateSet lt g.center q₁)) :
    ∃ w u₁ u₂ : V,
      centralTailSet lt g.center q₁ = {w} ∧
      centralTailSet lt g.center q₂ = {w} ∧
      sourceApexSet lt.O q₁ = {u₁} ∧
      sourceApexSet lt.O q₂ = {u₂} ∧
      w ≠ u₁ ∧ w ≠ u₂ ∧ u₁ ≠ u₂ ∧
      J = {w, u₁, u₂} ∧
      centralGateSet lt g.center q₁ = {s(w, u₁)} ∧
      centralGateSet lt g.center q₂ = {s(w, u₂)} ∧
      G.Adj u₁ u₂ ∧ isRed lt.O s(u₁, u₂) := by
  have hspec := greedyGroups_spec lt
  have hq1s : q₁ ∈ singleSources lt :=
    hspec.union_eq ▸ mem_groupUnion_iff.mpr ⟨g, hg, hq1⟩
  have hq2s : q₂ ∈ singleSources lt :=
    hspec.union_eq ▸ mem_groupUnion_iff.mpr ⟨g, hg, hq2⟩
  have hc1 : g.center ∈ singleSides lt q₁ := hspec.center_mem_each g hg q₁ hq1
  have hc2 : g.center ∈ singleSides lt q₂ := hspec.center_mem_each g hg q₂ hq2
  obtain ⟨a₁, b₁, z₁, x₁, hab1, haz1, hbz1, hax1, hbx1, _, hq1_eq, hq1_base, _,
      hq1_verts, hq1_apex, hq1_free, _, hq1_sides, hce1, _⟩ :=
    single_source_group_destruct hq1s hc1
  obtain ⟨hct1, _, hcg1, _, _⟩ :=
    central_noncentral_sets_eq hab1 hax1 hbx1 hq1_verts hq1_apex hq1_sides
  rw [← hce1] at hct1 hcg1
  have hgate1_J : s(a₁, z₁) ∈ triEdges J := by
    rw [Finset.not_disjoint_iff] at hhit1
    obtain ⟨ed, hedJ, hedG⟩ := hhit1
    rw [hcg1, Finset.mem_singleton] at hedG
    exact hedG ▸ hedJ
  obtain ⟨u₂, hq2_apex, haw2, hz12, hJ_eq, _, _, ha1_v2, hadj, hred⟩ :=
    two_gate_contact_of_gate_mem hJ hcs hne hab1 haz1 hbz1 hq1_eq hq1_base hq1_verts hq1_apex
      hq1_free hgate1_J
  -- Show centralTailSet lt g.center q₂ = {a₁}
  obtain ⟨a₂, b₂, z₂, x₂, hab2, _, _, hax2, hbx2, _, _, _, _, hq2_verts, hq2_apex2, _, _,
      hq2_sides, hce2, _⟩ :=
    single_source_group_destruct hq2s hc2
  obtain ⟨hct2, _, hcg2, _, _⟩ :=
    central_noncentral_sets_eq hab2 hax2 hbx2 hq2_verts hq2_apex2 hq2_sides
  rw [← hce2] at hct2 hcg2
  have hu2_eq : z₂ = u₂ := Finset.singleton_injective (hq2_apex2.symm.trans hq2_apex)
  subst hu2_eq
  have ha1_in_ct2 : a₁ ∈ centralTailSet lt g.center q₂ := by
    unfold centralTailSet
    refine Finset.mem_filter.mpr ⟨ha1_v2, ?_⟩
    rw [hce1]; exact Sym2.mem_mk_left a₁ x₁
  rw [hct2, Finset.mem_singleton] at ha1_in_ct2
  subst ha1_in_ct2
  exact ⟨a₁, z₁, z₂, hct1, hct2, hq1_apex, hq2_apex, haz1, haw2, hz12, hJ_eq, hcg1, hcg2,
    hadj, hred⟩

/-- The central contact graph `G_c` of any greedy page group `g` is triangle-free. -/
theorem centralAdj_triangleFree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    {q₁ q₂ q₃ : Finset V}
    (h12 : CentralAdj lt g q₁ q₂)
    (h13 : CentralAdj lt g q₁ q₃)
    (h23 : CentralAdj lt g q₂ q₃) : False := by
  obtain ⟨hq1, hq2, hne12, J12, _, hJ12, hcs12, hh12, _⟩ := h12
  obtain ⟨_, hq3, hne13, J13, _, hJ13, hcs13, hh13, _⟩ := h13
  obtain ⟨_, _, hne23, J23, _, hJ23, hcs23, hh23, _⟩ := h23
  obtain ⟨w1, u1, u2, _, _, hap1, hap2, _, _, hu12, _, _, _, hadj12, hred12⟩ :=
    centralAdj_geom hg hq1 hq2 hne12 hJ12 hcs12 hh12
  obtain ⟨_, u1', u3, _, _, hap1', hap3, _, _, hu13, _, _, _, hadj13, hred13⟩ :=
    centralAdj_geom hg hq1 hq3 hne13 hJ13 hcs13 hh13
  obtain ⟨_, u2', u3', _, _, hap2', hap3', _, _, hu23, _, _, _, hadj23, hred23⟩ :=
    centralAdj_geom hg hq2 hq3 hne23 hJ23 hcs23 hh23
  have hu1_eq : u1' = u1 := Finset.singleton_injective (hap1'.symm.trans hap1)
  have hu2_eq : u2' = u2 := Finset.singleton_injective (hap2'.symm.trans hap2)
  have hu3_eq : u3' = u3 := Finset.singleton_injective (hap3'.symm.trans hap3)
  subst u1'; subst u2'; subst u3'
  have hcard3 : ({u1, u2, u3} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hu23]
    simp [hu12, hu13]
  have hE3 : triEdges ({u1, u2, u3} : Finset V) = {s(u1, u2), s(u1, u3), s(u2, u3)} :=
    triEdges_triple hu12 hu13 hu23
  have hT_G : G.IsNClique 3 ({u1, u2, u3} : Finset V) := by
    apply isNClique_of_triEdges_subset_edgeSet hcard3
    intro ed hed
    rw [Finset.mem_coe, hE3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hed
    rcases hed with rfl | rfl | rfl
    · exact hadj12
    · exact hadj13
    · exact hadj23
  have hge1 := lt.no_all_red_tri hT_G
  have hzero : blueCount lt.O ({u1, u2, u3} : Finset V) = 0 := by
    apply blueCount_eq_zero_iff.mpr
    rw [hE3, Finset.disjoint_left]
    intro ed hed
    simp only [Finset.mem_insert, Finset.mem_singleton] at hed
    rcases hed with rfl | rfl | rfl
    · exact hred12
    · exact hred13
    · exact hred23
  omega


/-- Unconditional crossing rule on edge `e` (weight 4). -/
def crossGateRule (e : Sym2 V) : ColorRule V :=
  ⟨e, fun c => isCross c e⟩

/-- Unconditional crossing rules on both blue gates of a source `q` (weight 8). -/
noncomputable def bothGatesCrossRules {G : SimpleGraph V} (lt : LexTriple G) (q : Finset V) :
    List (ColorRule V) :=
  (sourceGates lt.O q).toList.map crossGateRule


/-- Private-source hinge rule for a private source `q = {a, b, z}` with free apex `x` (weight 3). -/
 noncomputable def privHingeRule [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q : Finset V} (hpriv : IsPrivateSource lt q) : ColorRule V :=
  let h := one_gate_private_exists (Classical.choose_spec hpriv.2).1 (Classical.choose_spec hpriv.2).2
  let a := Classical.choose h.2
  let b := Classical.choose (Classical.choose_spec h.2)
  let z := Classical.choose (Classical.choose_spec (Classical.choose_spec h.2))
  let x := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2)))
  ⟨s(z, x), fun c => (!isCross c s(z, x)) && (isCross c s(a, z) || isCross c s(b, z))⟩


/-- Helper: if a check triangle `J` avoids `initRules` under `c`, then every blue edge
of `J` crosses under `c`. -/
 theorem checkTri_blue_crosses [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {J : Finset V} {e : Sym2 V} (heJ : e ∈ triEdges J) (heO : e ∈ packEdges lt.O)
    {c : V → Bool} (huncov : Disjoint (triEdges J) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    isCross c e = true := by
  by_contra hnot
  have hnc : isCross c e = false := Bool.eq_false_iff.mpr hnot
  have heInit : e ∈ E_init G lt.O lt.A (Q lt.O lt.P) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ heO))
  have heFired : e ∈ firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c := by
    refine mem_firedEdges_iff.mpr ⟨⟨e, fun c' => !isCross c' e⟩, ?_, by simp [hnc], rfl⟩
    rw [initRules, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heInit, rfl⟩)
  exact Finset.disjoint_left.mp huncov heJ heFired


/-- Gate-partners rule: selects `s(w, u)` when `s(w, u)` crosses and at least one
partner `s(w, v)` (`v ∈ S`) crosses. -/
def gatePartnersRule (w u : V) (S : Finset V) : ColorRule V :=
  ⟨s(w, u), fun c => decide (c w ≠ c u ∧ ∃ v ∈ S, c w ≠ c v)⟩

/-- Monotonicity connecting `gate_partners_weight` to `TuzaContacts.weight`. -/
 theorem gateWeight_le_contacts_weight {n d : ℕ} (hnd : n ≤ d) (hd : d ≤ 3) :
    (if n = 0 then 0 else if n = 1 then 2 else if n = 2 then 3 else 4) ≤
      TuzaContacts.weight d := by
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl
  · have : n = 0 := by omega
    subst this; decide
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide


 noncomputable def privFilter [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (e : Sym2 V) : Finset (Finset V) :=
  (Q_L_priv lt).filter (fun q => e ∈ hingeEdgeSet lt q)

/-- For each distinct hinge `e ∈ H_L lt`, pick the weight-3 private hinge rule if
exactly one `q ∈ Q_L_priv lt` uses `e`, or the weight-4 noncrossing rule on `e` if
at least two sources in `Q_L_priv lt` share `e`. -/
 noncomputable def singletonHingeRuleFor [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (e : { e : Sym2 V // e ∈ H_L lt }) : ColorRule V :=
  if h1 : (privFilter lt e.1).card = 1 then
    privHingeRule lt (Finset.mem_filter.mp (Finset.mem_filter.mp (uniqElem_mem h1)).1).2
  else
    ⟨e.1, fun c => !isCross c e.1⟩

noncomputable def singletonHingeRules [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : List (ColorRule V) :=
  (H_L lt).attach.toList.map (singletonHingeRuleFor lt)


/-- Selected subset of at most 4 pages of a group `g`. -/
noncomputable def selectedList (g : PageGroup V) : List (Finset V) :=
  g.sources.toList.take 4

noncomputable def selectedSet (g : PageGroup V) : Finset (Finset V) :=
  (selectedList g).toFinset

noncomputable def unselectedSet (g : PageGroup V) : Finset (Finset V) :=
  g.sources \ selectedSet g

 theorem selectedList_nodup {W : Type*} (g : PageGroup W) : (selectedList g).Nodup :=
  (Finset.nodup_toList g.sources).take

 theorem selectedList_length {W : Type*} (g : PageGroup W) :
    (selectedList g).length = min g.sources.card 4 := by
  simp [selectedList, Finset.length_toList, min_comm]

 theorem selectedSet_subset (g : PageGroup V) : selectedSet g ⊆ g.sources := by
  intro q hq
  rw [selectedSet, List.mem_toFinset] at hq
  exact Finset.mem_toList.mp (List.mem_of_mem_take hq)

 theorem card_selectedSet (g : PageGroup V) :
    (selectedSet g).card = min g.sources.card 4 := by
  rw [selectedSet, List.toFinset_card_of_nodup (selectedList_nodup g), selectedList_length]

 theorem card_unselectedSet (g : PageGroup V) :
    (unselectedSet g).card = g.sources.card - min g.sources.card 4 := by
  rw [unselectedSet, Finset.card_sdiff, Finset.inter_eq_left.mpr (selectedSet_subset g),
    card_selectedSet]

/-- Noncentral gate-partners rule for a selected nonprivate source `q` in group `idx`
when `g.sources.card` is 2 or 3. -/
 noncomputable def noncentralPartnerHeads [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (idx : Fin (greedyGroups lt).length) (q : Finset V)
    (hq : q ∈ (greedyGroups lt)[idx.1].sources) : Finset V := by
  classical
  let g := (greedyGroups lt)[idx.1]
  have hspec := greedyGroups_spec lt
  have hqs : q ∈ singleSources lt :=
    hspec.union_eq ▸ mem_groupUnion_iff.mpr ⟨g, List.getElem_mem idx.2, hq⟩
  have hc : g.center ∈ singleSides lt q := hspec.center_mem_each g (List.getElem_mem idx.2) q hq
  have hcards := central_noncentral_cards hqs hc
  let e_nc := uniqElem hcards.2.2.2.2.1
  let rem := groupUnion ((greedyGroups lt).drop idx.1)
  let cands := ((sideSources lt rem e_nc).erase q).filter (fun q' =>
    ∃ J ∈ triFinset G, IsCheckTri lt J ∧ checkSources lt J = {q, q'} ∧
      ¬ Disjoint (triEdges J) (noncentralGateSet lt g.center q))
  exact cands.biUnion (sourceApexSet lt.O)


end CheckRules


section SetAsideCap

variable {V : Type*} [DecidableEq V]


end SetAsideCap


end TuzaEndToEnd

end TuzaBelowEightThirds


