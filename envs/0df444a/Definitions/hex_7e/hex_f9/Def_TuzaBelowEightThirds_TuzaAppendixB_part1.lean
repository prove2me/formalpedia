-- Prove2me | Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
-- name    : TuzaBelowEightThirds_TuzaAppendixB_part1
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T10:59:20.050519+00:00
-- url     : https://prove2.me/theorems/7ef9f432-f179-551c-9f02-6d85434cba78
-- title:
--   Source decomposition, free-page classification, and constructive replacement packing (Appendix B, part 1/5)
-- statement:
--   This module sets up the source-level notation, free-page classification, and constructive packing replacement engine for Appendix B on a lexicographically optimal three-packing $(O, A, P)$ of a finite simple graph $G = (V, E)$.
--
--   - **Triple abbreviations and packing projections:** `LexTriple.Q`, `LexTriple.H` ($G - E(A)$), and `LexTriple.K` ($A \cup P$) provide shorthand for the 1-red source set, residual graph, and combined packing, together with decidability of adjacency under finite edge deletion and subset relations.
--   - **Canonical source decomposition:** For a 1-red triangle $q$ relative to $O$, `sourceBaseSet`, `sourceBase`, `sourceGates`, `sourceBaseVerts`, and `sourceApexSet` extract its unique red base $ab$, its two blue gates $az$ and $bz$, its base vertex pair $\{a, b\}$, and its apex $\{z\}$, packaged by the destructuring theorems `source_destruct` and `source_destruct_of_gate`.
--   - **Free pages and apex sets:** `freePageOf` forms $\{x, a, b\}$ from a candidate apex $x$ and the base vertices of $q$; `IsFreePage` characterizes triangles $F$ in $H$ containing the red base of $q$ whose two other edges lie in $E(O) \setminus E(K)$. Accompanying lemmas prove that every free page is 1-red, meets $E(K)$ exclusively in the red base of $q$, is edge-disjoint from $K \setminus \{q\}$, and uniquely determines its source $q$. The finset `freeApices` collects all valid free-page apices $X(q)$ and partitions $Q$ into `zeroFreeSources` ($|X(q)| = 0$), `singleSources` ($|X(q)| = 1$), and `repeatedSources` ($|X(q)| \ge 2$).
--   - **Constructive replacement packing:** `replacement_packing` shows that replacing a subset $Q_J \subseteq N \subseteq P$ by pairwise edge-disjoint free pages avoiding a triangle $J$ in $H$ and inserting $J$ yields a valid triangle packing $N'$ in $H$ of size $|N| + 1$ in which every replacement page has one red edge.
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

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section SourceDecomposition

variable {V : Type*} [DecidableEq V]

/-- Sources in a lexicographically optimal triple `lt`: 1-red triangles of `lt.P`. -/
abbrev LexTriple.Q {G : SimpleGraph V} (lt : LexTriple G) : Finset (Finset V) :=
  TuzaEndToEnd.Q lt.O lt.P

/-- Residual graph `H = G - E(A)` of a lexicographically optimal triple `lt`. -/
abbrev LexTriple.H {G : SimpleGraph V} (lt : LexTriple G) : SimpleGraph V :=
  G.deleteEdges (packEdges lt.A : Set (Sym2 V))

/-- Combined packing `K = A ∪ P` of a lexicographically optimal triple `lt`. -/
abbrev LexTriple.K {G : SimpleGraph V} (lt : LexTriple G) : Finset (Finset V) :=
  lt.A ∪ lt.P

instance instDecidableRelDeleteEdgesFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) : DecidableRel (G.deleteEdges (S : Set (Sym2 V))).Adj := fun u v =>
  decidable_of_iff (G.Adj u v ∧ s(u, v) ∉ S) (by
    simp [SimpleGraph.deleteEdges_adj])

theorem LexTriple.Q_pack_H {G : SimpleGraph V} (lt : LexTriple G) :
    IsTrianglePacking lt.H lt.Q :=
  lt.valid.P_pack.subset (Q_subset lt.O lt.P)

theorem LexTriple.Q_pack_G {G : SimpleGraph V} (lt : LexTriple G) :
    IsTrianglePacking G lt.Q :=
  lt.P_pack_G.subset (Q_subset lt.O lt.P)

theorem LexTriple.Q_subset_P {G : SimpleGraph V} (lt : LexTriple G) : lt.Q ⊆ lt.P :=
  Q_subset lt.O lt.P

theorem LexTriple.P_subset_K {G : SimpleGraph V} (lt : LexTriple G) : lt.P ⊆ lt.K :=
  Finset.subset_union_right

theorem LexTriple.Q_subset_K {G : SimpleGraph V} (lt : LexTriple G) : lt.Q ⊆ lt.K :=
  lt.Q_subset_P.trans lt.P_subset_K

theorem LexTriple.A_subset_K {G : SimpleGraph V} (lt : LexTriple G) : lt.A ⊆ lt.K :=
  Finset.subset_union_left

/-- The finset of red edges of `q` relative to `O` (a singleton for `q ∈ Q`). -/
def sourceBaseSet (O : Finset (Finset V)) (q : Finset V) : Finset (Sym2 V) :=
  triEdges q \ packEdges O

/-- The finset of blue edges (gates) of `q` relative to `O` (size 2 for `q ∈ Q`). -/
def sourceGates (O : Finset (Finset V)) (q : Finset V) : Finset (Sym2 V) :=
  triEdges q ∩ packEdges O

/-- The endpoints of the red base of `q` relative to `O` (size 2 for `q ∈ Q`). -/
def sourceBaseVerts (O : Finset (Finset V)) (q : Finset V) : Finset V :=
  q.filter (fun v => ∃ e ∈ sourceBaseSet O q, v ∈ e)

/-- The singleton finset containing the apex of `q` relative to `O`. -/
def sourceApexSet (O : Finset (Finset V)) (q : Finset V) : Finset V :=
  q \ sourceBaseVerts O q

theorem card_sourceBaseSet {O : Finset (Finset V)} {q : Finset V} (hq : redCount O q = 1) :
    (sourceBaseSet O q).card = 1 :=
  hq

theorem card_sourceGates {O : Finset (Finset V)} {q : Finset V}
    (hcard : q.card = 3) (hred : redCount O q = 1) :
    (sourceGates O q).card = 2 := by
  have hsum := blueCount_add_redCount (O := O) hcard
  unfold sourceGates
  unfold blueCount at hsum
  omega

theorem sourceBaseSet_union_sourceGates (O : Finset (Finset V)) (q : Finset V) :
    sourceBaseSet O q ∪ sourceGates O q = triEdges q := by
  ext e
  simp only [sourceBaseSet, sourceGates, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  by_cases h : e ∈ packEdges O <;> simp [h]

theorem disjoint_sourceBaseSet_sourceGates (O : Finset (Finset V)) (q : Finset V) :
    Disjoint (sourceBaseSet O q) (sourceGates O q) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2

theorem sourceBaseSet_subset_triEdges (O : Finset (Finset V)) (q : Finset V) :
    sourceBaseSet O q ⊆ triEdges q :=
  Finset.sdiff_subset

theorem sourceGates_subset_triEdges (O : Finset (Finset V)) (q : Finset V) :
    sourceGates O q ⊆ triEdges q :=
  Finset.inter_subset_left

/-- Unique red base of a 1-red triangle `q` relative to `O`. -/
noncomputable def sourceBase (O : Finset (Finset V)) (q : Finset V) (hq : redCount O q = 1) :
    Sym2 V :=
  Classical.choose (Finset.card_eq_one.mp hq)

theorem sourceBaseSet_eq_singleton {O : Finset (Finset V)} {q : Finset V}
    (hq : redCount O q = 1) :
    sourceBaseSet O q = {sourceBase O q hq} :=
  Classical.choose_spec (Finset.card_eq_one.mp hq)

theorem sourceBase_mem_triEdges {O : Finset (Finset V)} {q : Finset V}
    (hq : redCount O q = 1) :
    sourceBase O q hq ∈ triEdges q := by
  have hmem : sourceBase O q hq ∈ sourceBaseSet O q := by
    rw [sourceBaseSet_eq_singleton hq]
    exact Finset.mem_singleton_self _
  exact (Finset.mem_sdiff.mp hmem).1

theorem sourceBase_isRed {O : Finset (Finset V)} {q : Finset V}
    (hq : redCount O q = 1) :
    isRed O (sourceBase O q hq) := by
  have hmem : sourceBase O q hq ∈ sourceBaseSet O q := by
    rw [sourceBaseSet_eq_singleton hq]
    exact Finset.mem_singleton_self _
  exact (Finset.mem_sdiff.mp hmem).2

/-- Canonical destruction of a 1-red triangle `q` into base endpoints `a, b` and apex `z`. -/
theorem source_destruct {O : Finset (Finset V)} {q : Finset V}
    (hcard : q.card = 3) (hred : redCount O q = 1) :
    ∃ a b z : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
      q = {a, b, z} ∧
      triEdges q = {s(a, b), s(a, z), s(b, z)} ∧
      sourceBaseSet O q = {s(a, b)} ∧
      sourceGates O q = {s(a, z), s(b, z)} ∧
      sourceBaseVerts O q = {a, b} ∧
      sourceApexSet O q = {z} ∧
      isRed O s(a, b) ∧ isBlue O s(a, z) ∧ isBlue O s(b, z) := by
  have hbase_mem : sourceBase O q hred ∈ triEdges q := sourceBase_mem_triEdges hred
  obtain ⟨a, _, b, _, hab, hbase_eq⟩ := mem_triEdges_iff.mp hbase_mem
  have hab_mem : s(a, b) ∈ triEdges q := hbase_eq ▸ hbase_mem
  obtain ⟨z, _, haz, hbz, hq_eq, hE_eq⟩ := tri_destruct_of_mem_triEdges hcard hab_mem
  have hbase_set : sourceBaseSet O q = {s(a, b)} := by
    rw [sourceBaseSet_eq_singleton hred, hbase_eq]
  have hred_ab : isRed O s(a, b) := hbase_eq ▸ sourceBase_isRed hred
  have hne_ab_az : s(a, b) ≠ s(a, z) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hbz h2
    · exact haz h1
  have hne_ab_bz : s(a, b) ≠ s(b, z) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact haz h1
  have hblue_az : isBlue O s(a, z) := by
    by_contra hnot
    have hmem : s(a, z) ∈ sourceBaseSet O q :=
      Finset.mem_sdiff.mpr ⟨by rw [hE_eq]; simp, hnot⟩
    rw [hbase_set, Finset.mem_singleton] at hmem
    exact hne_ab_az hmem.symm
  have hblue_bz : isBlue O s(b, z) := by
    by_contra hnot
    have hmem : s(b, z) ∈ sourceBaseSet O q :=
      Finset.mem_sdiff.mpr ⟨by rw [hE_eq]; simp, hnot⟩
    rw [hbase_set, Finset.mem_singleton] at hmem
    exact hne_ab_bz hmem.symm
  have hgates : sourceGates O q = {s(a, z), s(b, z)} := by
    ext e
    simp only [sourceGates, Finset.mem_inter, hE_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hblue⟩
      · exact (hred_ab hblue).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hblue_az⟩
      · exact ⟨Or.inr (Or.inr rfl), hblue_bz⟩
  have hverts : sourceBaseVerts O q = {a, b} := by
    ext v
    unfold sourceBaseVerts
    rw [Finset.mem_filter, hbase_set, hq_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_left, Sym2.mem_iff]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr rfl⟩
  have hapex : sourceApexSet O q = {z} := by
    ext v
    unfold sourceApexSet
    rw [Finset.mem_sdiff, hverts, hq_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact (hnot (Or.inr rfl)).elim
      · rfl
    · rintro rfl
      refine ⟨Or.inr (Or.inr rfl), ?_⟩
      rintro (h | h)
      · exact haz h.symm
      · exact hbz h.symm
  exact ⟨a, b, z, hab, haz, hbz, hq_eq, hE_eq, hbase_set, hgates, hverts, hapex,
    hred_ab, hblue_az, hblue_bz⟩

theorem card_sourceApexSet {O : Finset (Finset V)} {q : Finset V}
    (hcard : q.card = 3) (hred : redCount O q = 1) :
    (sourceApexSet O q).card = 1 := by
  obtain ⟨_, _, z, _, _, _, _, _, _, _, _, hapex, _, _, _⟩ := source_destruct hcard hred
  rw [hapex, Finset.card_singleton]


theorem sourceBaseVerts_union_sourceApexSet (O : Finset (Finset V)) (q : Finset V) :
    sourceBaseVerts O q ∪ sourceApexSet O q = q := by
  ext v
  simp only [sourceBaseVerts, sourceApexSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
  by_cases h : ∃ e ∈ sourceBaseSet O q, v ∈ e <;> simp [h]

theorem source_destruct_of_gate {O : Finset (Finset V)} {q : Finset V} {e : Sym2 V}
    (hcard : q.card = 3) (hred : redCount O q = 1) (he : e ∈ sourceGates O q) :
    ∃ a b z : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
      e = s(a, z) ∧
      q = {a, b, z} ∧
      triEdges q = {s(a, b), s(a, z), s(b, z)} ∧
      sourceBaseSet O q = {s(a, b)} ∧
      sourceGates O q = {s(a, z), s(b, z)} ∧
      sourceBaseVerts O q = {a, b} ∧
      sourceApexSet O q = {z} ∧
      isRed O s(a, b) ∧ isBlue O s(a, z) ∧ isBlue O s(b, z) := by
  obtain ⟨a, b, z, hab, haz, hbz, hq_eq, hE_eq, hbase, hgates, hverts, hapex, hr, hba, hbb⟩ :=
    source_destruct hcard hred
  rw [hgates, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨a, b, z, hab, haz, hbz, rfl, hq_eq, hE_eq, hbase, hgates, hverts, hapex, hr, hba, hbb⟩
  · refine ⟨b, a, z, hab.symm, hbz, haz, rfl, ?_, ?_, ?_, ?_, ?_, hapex, ?_, hbb, hba⟩
    · rw [hq_eq]; ext v; simp; tauto
    · rw [hE_eq, Sym2.eq_swap (a := a) (b := b)]; ext u; simp; tauto
    · rw [hbase, Sym2.eq_swap (a := a) (b := b)]
    · rw [hgates]; ext u; simp; tauto
    · rw [hverts]; ext v; simp; tauto
    · simpa [Sym2.eq_swap] using hr

/-- Candidate free page formed from the base vertices of `q` and a vertex `x`. -/
def freePageOf (O : Finset (Finset V)) (q : Finset V) (x : V) : Finset V :=
  insert x (sourceBaseVerts O q)

/-- `F` is a free page for source `q ∈ lt.Q` if `F` is a triangle in `lt.H`,
contains the red base of `q`, and its other two edges are blue and unoccupied. -/
def IsFreePage {G : SimpleGraph V} (lt : LexTriple G) (q F : Finset V) : Prop :=
  q ∈ lt.Q ∧
  lt.H.IsNClique 3 F ∧
  sourceBaseSet lt.O q ⊆ triEdges F ∧
  triEdges F \ sourceBaseSet lt.O q ⊆ packEdges lt.O \ packEdges lt.K

instance instDecidableIsFreePage {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (q F : Finset V) : Decidable (IsFreePage lt q F) := by
  unfold IsFreePage
  infer_instance

theorem IsFreePage.redCount_eq_one {G : SimpleGraph V} {lt : LexTriple G} {q F : Finset V}
    (hF : IsFreePage lt q F) : redCount lt.O F = 1 := by
  obtain ⟨hqQ, hFH, hbase_sub, hsides⟩ := hF
  have hqcard : q.card = 3 := (lt.Q_pack_G.1 q hqQ).card_eq
  have hqred : redCount lt.O q = 1 := (mem_Q_iff.mp hqQ).2
  obtain ⟨a, b, _, _, _, _, _, _, hbase, _, _, _, hr_ab, _, _⟩ := source_destruct hqcard hqred
  have heq : triEdges F \ packEdges lt.O = {s(a, b)} := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨heF, heRed⟩
      by_contra hne
      have he_in : e ∈ triEdges F \ sourceBaseSet lt.O q := by
        rw [hbase]
        exact Finset.mem_sdiff.mpr ⟨heF, by simp [hne]⟩
      exact heRed (Finset.mem_sdiff.mp (hsides he_in)).1
    · rintro rfl
      refine ⟨hbase_sub (by rw [hbase]; exact Finset.mem_singleton_self _), hr_ab⟩
  unfold redCount
  rw [heq, Finset.card_singleton]

theorem IsFreePage.sourceBaseSet_eq {G : SimpleGraph V} {lt : LexTriple G} {q F : Finset V}
    (hF : IsFreePage lt q F) : sourceBaseSet lt.O F = sourceBaseSet lt.O q := by
  obtain ⟨hqQ, _, hbase_sub, hsides⟩ := hF
  have hqcard : q.card = 3 := (lt.Q_pack_G.1 q hqQ).card_eq
  have hqred : redCount lt.O q = 1 := (mem_Q_iff.mp hqQ).2
  obtain ⟨a, b, _, _, _, _, _, _, hbase, _, _, _, hr_ab, _, _⟩ := source_destruct hqcard hqred
  rw [hbase]
  ext e
  simp only [sourceBaseSet, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨heF, heRed⟩
    by_contra hne
    have he_in : e ∈ triEdges F \ sourceBaseSet lt.O q := by
      rw [hbase]
      exact Finset.mem_sdiff.mpr ⟨heF, by simp [hne]⟩
    exact heRed (Finset.mem_sdiff.mp (hsides he_in)).1
  · rintro rfl
    exact ⟨hbase_sub (by rw [hbase]; exact Finset.mem_singleton_self _), hr_ab⟩

theorem IsFreePage.inter_packEdges_K {G : SimpleGraph V} {lt : LexTriple G} {q F : Finset V}
    (hF : IsFreePage lt q F) :
    triEdges F ∩ packEdges lt.K = sourceBaseSet lt.O q := by
  obtain ⟨hqQ, _, hbase_sub, hsides⟩ := hF
  ext e
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨heF, heK⟩
    by_contra hnot
    exact (Finset.mem_sdiff.mp (hsides (Finset.mem_sdiff.mpr ⟨heF, hnot⟩))).2 heK
  · intro heBase
    refine ⟨hbase_sub heBase, ?_⟩
    exact mem_packEdges_iff.mpr ⟨q, lt.Q_subset_K hqQ, sourceBaseSet_subset_triEdges lt.O q heBase⟩

theorem IsFreePage.disjoint_packEdges_K_erase {G : SimpleGraph V} {lt : LexTriple G}
    {q F : Finset V} (hF : IsFreePage lt q F) :
    Disjoint (triEdges F) (packEdges (lt.K.erase q)) := by
  rw [Finset.disjoint_left]
  intro e heF heK'
  have heK : e ∈ packEdges lt.K :=
    packEdges_mono (Finset.erase_subset q lt.K) heK'
  have heBase : e ∈ sourceBaseSet lt.O q := by
    rw [← hF.inter_packEdges_K]
    exact Finset.mem_inter.mpr ⟨heF, heK⟩
  have heq : e ∈ triEdges q := sourceBaseSet_subset_triEdges lt.O q heBase
  exact Finset.disjoint_left.mp (lt.K_pack.disjoint_triEdges_packEdges_erase (lt.Q_subset_K hF.1))
    heq heK'

theorem IsFreePage.disjoint_packEdges_sdiff {G : SimpleGraph V} {lt : LexTriple G}
    {q F : Finset V} {N Q_J : Finset (Finset V)}
    (hF : IsFreePage lt q F) (hN : N ⊆ lt.K) (hqJ : q ∈ Q_J) :
    Disjoint (triEdges F) (packEdges (N \ Q_J)) := by
  have hsub : N \ Q_J ⊆ lt.K.erase q := by
    intro T hT
    rw [Finset.mem_sdiff] at hT
    exact Finset.mem_erase.mpr ⟨fun hEq => hT.2 (hEq ▸ hqJ), hN hT.1⟩
  exact hF.disjoint_packEdges_K_erase.mono_right (packEdges_mono hsub)

theorem IsFreePage.source_unique {G : SimpleGraph V} {lt : LexTriple G} {q₁ q₂ F : Finset V}
    (h1 : IsFreePage lt q₁ F) (h2 : IsFreePage lt q₂ F) : q₁ = q₂ := by
  have hbase_eq : sourceBaseSet lt.O q₁ = sourceBaseSet lt.O q₂ :=
    h1.sourceBaseSet_eq.symm.trans h2.sourceBaseSet_eq
  have hq1red : redCount lt.O q₁ = 1 := (mem_Q_iff.mp h1.1).2
  have he1 : sourceBase lt.O q₁ hq1red ∈ sourceBaseSet lt.O q₁ := by
    rw [sourceBaseSet_eq_singleton hq1red]; exact Finset.mem_singleton_self _
  have he2 : sourceBase lt.O q₁ hq1red ∈ sourceBaseSet lt.O q₂ := hbase_eq ▸ he1
  exact owner_eq_of_mem_triEdges lt.Q_pack_G h1.1 h2.1
    (sourceBaseSet_subset_triEdges _ _ he1) (sourceBaseSet_subset_triEdges _ _ he2)

/-- The finset of free-page apices `X(q)` for source `q`. -/
def freeApices {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (q : Finset V) : Finset V :=
  Finset.univ.filter (fun x => x ∉ q ∧ IsFreePage lt q (freePageOf lt.O q x))

theorem notMem_of_isFreePage_freePageOf {G : SimpleGraph V} {lt : LexTriple G}
    {q : Finset V} {x : V} (hF : IsFreePage lt q (freePageOf lt.O q x)) : x ∉ q := by
  obtain ⟨hqQ, hFH, _, hsides⟩ := hF
  have hqcard : q.card = 3 := (lt.Q_pack_G.1 q hqQ).card_eq
  have hqred : redCount lt.O q = 1 := (mem_Q_iff.mp hqQ).2
  obtain ⟨a, b, z, hab, haz, hbz, hq_eq, _, hbase, hgates, hverts, _, _, _, _⟩ :=
    source_destruct hqcard hqred
  have hFcard : (freePageOf lt.O q x).card = 3 := hFH.card_eq
  have hFeq : freePageOf lt.O q x = insert x {a, b} := by rw [freePageOf, hverts]
  have hxab : x ∉ ({a, b} : Finset V) := by
    intro hmem
    rw [hFeq, Finset.insert_eq_of_mem hmem, Finset.card_pair hab] at hFcard
    omega
  rw [hq_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl | hxz)
  · exact hxab (Finset.mem_insert_self _ _)
  · exact hxab (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · subst hxz
    have hE : triEdges (freePageOf lt.O q x) = {s(a, b), s(a, x), s(b, x)} := by
      have hset : freePageOf lt.O q x = {a, b, x} := by
        rw [hFeq]; ext v; simp; tauto
      rw [hset, triEdges_triple hab haz hbz]
    have hne : s(a, x) ≠ s(a, b) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hbz h2.symm
      · exact hab h1
    have hsax : s(a, x) ∈ triEdges (freePageOf lt.O q x) \ sourceBaseSet lt.O q := by
      rw [hE, hbase]
      exact Finset.mem_sdiff.mpr ⟨by simp, by simp [hne]⟩
    have hunocc := (Finset.mem_sdiff.mp (hsides hsax)).2
    apply hunocc
    exact mem_packEdges_iff.mpr ⟨q, lt.Q_subset_K hqQ,
      sourceGates_subset_triEdges lt.O q (by rw [hgates]; simp)⟩

theorem mem_freeApices_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {x : V} :
    x ∈ freeApices lt q ↔ IsFreePage lt q (freePageOf lt.O q x) := by
  simp only [freeApices, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact notMem_of_isFreePage_freePageOf

theorem freePageOf_eq_triple {O : Finset (Finset V)} {q : Finset V} {a b x : V}
    (hverts : sourceBaseVerts O q = {a, b}) :
    freePageOf O q x = {a, b, x} := by
  rw [freePageOf, hverts]
  ext v; simp; tauto

theorem freePage_destruct {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {a b z x : V}
    (hq_eq : q = {a, b, z}) (hbase : sourceBaseSet lt.O q = {s(a, b)})
    (hverts : sourceBaseVerts lt.O q = {a, b})
    (hab : a ≠ b) (hx : x ∈ freeApices lt q) :
    x ≠ a ∧ x ≠ b ∧ x ≠ z ∧
    freePageOf lt.O q x = {a, b, x} ∧
    triEdges (freePageOf lt.O q x) = {s(a, b), s(a, x), s(b, x)} ∧
    lt.H.IsNClique 3 {a, b, x} ∧
    s(a, x) ∈ packEdges lt.O \ packEdges lt.K ∧
    s(b, x) ∈ packEdges lt.O \ packEdges lt.K := by
  have hF : IsFreePage lt q (freePageOf lt.O q x) := mem_freeApices_iff.mp hx
  have hxnot : x ∉ q := notMem_of_isFreePage_freePageOf hF
  rw [hq_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at hxnot
  rcases hxnot with ⟨hxa, hxb, hxz⟩
  have hxa' : x ≠ a := hxa
  have hxb' : x ≠ b := hxb
  have hxz' : x ≠ z := hxz
  have hFeq : freePageOf lt.O q x = {a, b, x} := freePageOf_eq_triple hverts
  have hE : triEdges (freePageOf lt.O q x) = {s(a, b), s(a, x), s(b, x)} := by
    rw [hFeq, triEdges_triple hab hxa'.symm hxb'.symm]
  have hne_ax : s(a, x) ≠ s(a, b) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hxb' h2
    · exact hab h1
  have hne_bx : s(b, x) ≠ s(a, b) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab h1.symm
    · exact hxa' h2
  have hax : s(a, x) ∈ packEdges lt.O \ packEdges lt.K :=
    hF.2.2.2 (Finset.mem_sdiff.mpr ⟨by rw [hE]; simp, by rw [hbase]; simp [hne_ax]⟩)
  have hbx : s(b, x) ∈ packEdges lt.O \ packEdges lt.K :=
    hF.2.2.2 (Finset.mem_sdiff.mpr ⟨by rw [hE]; simp, by rw [hbase]; simp [hne_bx]⟩)
  exact ⟨hxa', hxb', hxz', hFeq, hE, hFeq ▸ hF.2.1, hax, hbx⟩


/-- Sources in `Q` with no free pages. -/
def zeroFreeSources {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  lt.Q.filter (fun q => freeApices lt q = ∅)

/-- Single sources in `Q` (exactly one free page; count `s`). -/
def singleSources {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  lt.Q.filter (fun q => (freeApices lt q).card = 1)

/-- Repeated sources in `Q` (at least two free pages; count `h`). -/
def repeatedSources {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  lt.Q.filter (fun q => 2 ≤ (freeApices lt q).card)

theorem zeroFreeSources_subset_Q {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : zeroFreeSources lt ⊆ lt.Q :=
  Finset.filter_subset _ _

theorem singleSources_subset_Q {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : singleSources lt ⊆ lt.Q :=
  Finset.filter_subset _ _

theorem repeatedSources_subset_Q {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : repeatedSources lt ⊆ lt.Q :=
  Finset.filter_subset _ _

theorem disjoint_zeroFree_single {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Disjoint (zeroFreeSources lt) (singleSources lt) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  have he := (Finset.mem_filter.mp h1).2
  have hc := (Finset.mem_filter.mp h2).2
  rw [he, Finset.card_empty] at hc
  omega


theorem disjoint_single_repeated {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Disjoint (singleSources lt) (repeatedSources lt) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  have hc1 := (Finset.mem_filter.mp h1).2
  have hc2 := (Finset.mem_filter.mp h2).2
  omega

theorem Q_eq_source_partition {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    lt.Q = zeroFreeSources lt ∪ singleSources lt ∪ repeatedSources lt := by
  ext q
  simp only [zeroFreeSources, singleSources, repeatedSources, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hq
    rcases Nat.lt_trichotomy (freeApices lt q).card 1 with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hq, Finset.card_eq_zero.mp (by omega)⟩)
    · exact Or.inl (Or.inr ⟨hq, heq⟩)
    · exact Or.inr ⟨hq, by omega⟩
  · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq


end SourceDecomposition


section ReplacementAndCollisions

variable {V : Type*} [DecidableEq V]

/-- Lemma B.1 (constructive part): replacing `Q_J ⊆ N` by pairwise edge-disjoint
free pages avoiding `J`, and adding `J`, yields a triangle packing in `lt.H` of
size `N.card + 1`. -/
theorem replacement_packing {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {N Q_J : Finset (Finset V)} {J : Finset V} {x : Finset V → V}
    (hN_sub : N ⊆ lt.P) (hQJ_sub_N : Q_J ⊆ N)
    (hJ : lt.H.IsNClique 3 J)
    (hJ_disj : Disjoint (triEdges J) (packEdges (N \ Q_J)))
    (hx_free : ∀ q ∈ Q_J, x q ∈ freeApices lt q)
    (hx_pw : (Q_J : Set (Finset V)).Pairwise
      (fun q₁ q₂ => Disjoint (triEdges (freePageOf lt.O q₁ (x q₁)))
                             (triEdges (freePageOf lt.O q₂ (x q₂)))))
    (hx_J : ∀ q ∈ Q_J, Disjoint (triEdges (freePageOf lt.O q (x q))) (triEdges J)) :
    let F := fun q => freePageOf lt.O q (x q)
    let N' := insert J ((N \ Q_J) ∪ Q_J.image F)
    IsTrianglePacking lt.H N' ∧ N'.card = N.card + 1 ∧
      ∀ T ∈ Q_J.image F, redCount lt.O T = 1 := by
  intro F N'
  have hF_free : ∀ q ∈ Q_J, IsFreePage lt q (F q) :=
    fun q hq => mem_freeApices_iff.mp (hx_free q hq)
  have hN_pack : IsTrianglePacking lt.H N := lt.valid.P_pack.subset hN_sub
  have hRest_pack : IsTrianglePacking lt.H (N \ Q_J) := hN_pack.subset Finset.sdiff_subset
  have hF_inj : Set.InjOn F (Q_J : Set (Finset V)) := fun q₁ h1 q₂ h2 hEq =>
    (hF_free q₁ h1).source_unique (hEq ▸ hF_free q₂ h2)
  have hImg_pack : IsTrianglePacking lt.H (Q_J.image F) := by
    refine ⟨?_, ?_⟩
    · intro T hT
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
      exact (hF_free q hq).2.1
    · intro T₁ h1 T₂ h2 hne
      obtain ⟨q₁, hq1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
      obtain ⟨q₂, hq2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
      exact hx_pw hq1 hq2 (fun hEq => hne (by rw [hEq]))
  have hdisj_edges_RI : Disjoint (packEdges (N \ Q_J)) (packEdges (Q_J.image F)) := by
    rw [Finset.disjoint_left]
    intro e heR heI
    obtain ⟨T, hTI, heT⟩ := mem_packEdges_iff.mp heI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hTI
    exact Finset.disjoint_left.mp
      ((hF_free q hq).disjoint_packEdges_sdiff (hN_sub.trans lt.P_subset_K) hq) heT heR
  have hU_pack : IsTrianglePacking lt.H ((N \ Q_J) ∪ Q_J.image F) :=
    hRest_pack.union hImg_pack hdisj_edges_RI
  have hJ_disj_U : Disjoint (triEdges J) (packEdges ((N \ Q_J) ∪ Q_J.image F)) := by
    rw [packEdges_union, Finset.disjoint_union_right]
    refine ⟨hJ_disj, ?_⟩
    rw [Finset.disjoint_left]
    intro e heJ heI
    obtain ⟨T, hTI, heT⟩ := mem_packEdges_iff.mp heI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hTI
    exact Finset.disjoint_left.mp (hx_J q hq) heT heJ
  have hN'_pack : IsTrianglePacking lt.H N' := hU_pack.insert hJ hJ_disj_U
  have hJ_notMem : J ∉ (N \ Q_J) ∪ Q_J.image F :=
    notMem_of_disjoint_packEdges hJ.card_eq hJ_disj_U
  have hdisj_sets_RI : Disjoint (N \ Q_J) (Q_J.image F) :=
    hRest_pack.disjoint_of_disjoint_packEdges hdisj_edges_RI
  have hImg_card : (Q_J.image F).card = Q_J.card := Finset.card_image_of_injOn hF_inj
  have hN'_card : N'.card = N.card + 1 := by
    have hle : Q_J.card ≤ N.card := Finset.card_le_card hQJ_sub_N
    rw [Finset.card_insert_of_notMem hJ_notMem, Finset.card_union_of_disjoint hdisj_sets_RI,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hQJ_sub_N, hImg_card]
    omega
  refine ⟨hN'_pack, hN'_card, ?_⟩
  intro T hT
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
  exact (hF_free q hq).redCount_eq_one


end ReplacementAndCollisions


section ContactClassification

variable {V : Type*} [DecidableEq V]


end ContactClassification


section GreedyGrouping

variable {V : Type*} [DecidableEq V]


end GreedyGrouping


section PageCovers

variable {V : Type*} [DecidableEq V]


end PageCovers

end TuzaEndToEnd

end TuzaBelowEightThirds


