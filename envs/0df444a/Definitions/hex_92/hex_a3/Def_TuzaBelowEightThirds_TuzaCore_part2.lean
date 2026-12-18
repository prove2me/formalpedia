-- Prove2me | Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
-- name    : TuzaBelowEightThirds_TuzaCore_part2
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T10:58:36.323639+00:00
-- url     : https://prove2.me/theorems/92a3bc44-90e8-57a8-ae7e-3ff03e38f38c
-- title:
--   Lexicographically Optimal Three-Packings, Independent Domains, Two-Coloring Calculus, and Bipartite Primitives
-- statement:
--   Continuing `TuzaCore`, this module finishes basic cluster-subgraph properties (`compGraph_le`, `disjoint_compTris`, `compTris_nonempty`) and formalizes the blue/red coloring induced by a triangle packing $O$: edges in `packEdges O` are blue (`isBlue O`) and all other edges are red (`isRed O`), with per-triangle edge counts `blueCount O T` and `redCount O T` summing to $3$ and `Q O P` filtering $P$ to its $1$-red source triangles. The structure `ValidTriple G O A P` requires $O$ to be a packing in $G$, $A$ to be a packing of $1$-blue triangles relative to $O$, and $P$ to be a packing in the residual graph $G - E(A)$; `LexTriple G` further maximizes the quadruple $(|O|, |A|, |Q(O, P)|, |P|)$ lexicographically. Core structural consequences are bundled here, including unique and injective pairing of triangles in $A$ with roots in $O$ (`A_pairs_unique_root`, `A_pairs_injective_of_max_O`), $|O| = \nu(G)$, disjointness of $A$ and $P$ with $|A| + |P| \le |O|$, absence of all-red triangles in $G$, and the guarantee that every triangle in $G - E(A)$ has at least two blue edges (so $P \setminus Q$ consists solely of all-blue triangles).
--
--   The module next defines `Domain G` for the method of independent local choices: a local edge set `edges`, a natural-number packing `quota`, and a nonempty family `options` of triangle packings of size `quota` supported inside `edges`. It then develops the finite two-coloring rule calculus: `isCross c e` tests whether an edge $e \in \mathrm{Sym}^2(V)$ crosses a vertex coloring $c : V \to \mathrm{Bool}$, proved to leave at least one noncrossing edge in every triangle (`exists_noncross_edge_of_tri`, `noncross_of_two_cross`). A `ColorRule V` pairs a target edge with a firing predicate; `ruleCount r` counts the colorings in $\{0, 1\}^V$ on which $r$ fires; `firedEdges rules c` and `firedCount rules c` record the distinct selected edges and firing multiplicity under $c$; and `emb2`, `emb3`, `emb4` build canonical injective embeddings of $\mathrm{Fin}\,2, \mathrm{Fin}\,3, \mathrm{Fin}\,4$ into $V$ for exact local weight computation.
--
--   Finally, the module defines the finite bipartite matching primitives needed for König's theorem: `IsBipMatching R M` (a matching in a relation $R : \alpha \to \beta \to \mathrm{Prop}$), `IsBipCover R CL CR` (a two-sided vertex cover hitting every pair with $R(a, b)$), existence of a maximum-cardinality bipartite matching (`exists_max_bipMatching`), and `IsAltWalk R M n a b` encoding an $M$-alternating walk of length $n$ starting from an unmatched left vertex $a_0 \notin \mathrm{fst}(M)$ and alternating relation edges $(a_i, b_i)$ with matching edges $(a_{i+1}, b_i) \in M$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Sections 2, 3, and Appendix A / TuzaCore.lean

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

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TrianglesAndPackings

variable {V : Type*} [DecidableEq V]


end TrianglesAndPackings

section Invariants

variable {V : Type*} [Fintype V] [DecidableEq V]


end Invariants

section ClusterDecomposition

variable {V : Type*} [DecidableEq V]


variable [Fintype V]


instance instDecidableRelCompGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (triInterGraph G).ConnectedComponent) :
    DecidableRel (compGraph G C).Adj := fun u v =>
  decidable_of_iff (s(u, v) ∈ compEdges G C ∧ u ≠ v) (by
    simp [compGraph, SimpleGraph.fromEdgeSet_adj])

theorem compGraph_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (triInterGraph G).ConnectedComponent) : compGraph G C ≤ G := by
  intro u v huv
  rw [compGraph, SimpleGraph.fromEdgeSet_adj] at huv
  obtain ⟨T, hTC, heT⟩ := mem_packEdges_iff.mp (Finset.mem_coe.mp huv.1)
  obtain ⟨hT, _⟩ := mem_compTris_iff.mp hTC
  exact triEdges_subset_edgeSet_of_isNClique hT heT


theorem disjoint_compTris {G : SimpleGraph V} [DecidableRel G.Adj]
    {C₁ C₂ : (triInterGraph G).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (compTris G C₁) (compTris G C₂) := by
  rw [Finset.disjoint_left]
  intro T h1 h2
  obtain ⟨h1G, hmk1⟩ := mem_compTris_iff.mp h1
  obtain ⟨h2G, hmk2⟩ := mem_compTris_iff.mp h2
  exact hne (hmk1.symm.trans hmk2)

theorem compTris_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : (triInterGraph G).ConnectedComponent) : (compTris G C).Nonempty := by
  obtain ⟨⟨T, hT⟩, hrep⟩ := C.exists_rep
  exact ⟨T, mem_compTris_iff.mpr ⟨hT, hrep⟩⟩


end ClusterDecomposition


section LexOptimal

variable {V : Type*} [DecidableEq V]

/-- Edge color relative to a triangle packing `O`: blue edges lie in `packEdges O`. -/
def isBlue (O : Finset (Finset V)) (e : Sym2 V) : Prop :=
  e ∈ packEdges O

/-- Edge color relative to a triangle packing `O`: red edges lie outside `packEdges O`. -/
def isRed (O : Finset (Finset V)) (e : Sym2 V) : Prop :=
  e ∉ packEdges O

instance instDecidablePredIsBlue (O : Finset (Finset V)) : DecidablePred (isBlue O) :=
  fun _ => inferInstanceAs (Decidable (_ ∈ _))

instance instDecidablePredIsRed (O : Finset (Finset V)) : DecidablePred (isRed O) :=
  fun _ => inferInstanceAs (Decidable (_ ∉ _))

/-- Number of blue edges (edges in `packEdges O`) of a triangle `T`. -/
def blueCount (O : Finset (Finset V)) (T : Finset V) : ℕ :=
  (triEdges T ∩ packEdges O).card

/-- Number of red edges (edges outside `packEdges O`) of a triangle `T`. -/
def redCount (O : Finset (Finset V)) (T : Finset V) : ℕ :=
  (triEdges T \ packEdges O).card

theorem blueCount_add_redCount {O : Finset (Finset V)} {T : Finset V} (hT : T.card = 3) :
    blueCount O T + redCount O T = 3 := by
  unfold blueCount redCount
  rw [Finset.card_inter_add_card_sdiff, card_triEdges_of_card_three hT]


theorem blueCount_eq_zero_iff {O : Finset (Finset V)} {T : Finset V} :
    blueCount O T = 0 ↔ Disjoint (triEdges T) (packEdges O) := by
  rw [blueCount, Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

theorem redCount_eq_zero_iff {O : Finset (Finset V)} {T : Finset V} :
    redCount O T = 0 ↔ triEdges T ⊆ packEdges O := by
  rw [redCount, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]

theorem redCount_of_mem {O : Finset (Finset V)} {T : Finset V} (hTO : T ∈ O) :
    redCount O T = 0 := by
  rw [redCount_eq_zero_iff]
  intro e he
  exact mem_packEdges_iff.mpr ⟨T, hTO, he⟩

theorem blueCount_of_mem {O : Finset (Finset V)} {T : Finset V}
    (hT : T.card = 3) (hTO : T ∈ O) : blueCount O T = 3 := by
  have h1 := blueCount_add_redCount (O := O) hT
  have h2 := redCount_of_mem hTO
  omega

/-- Subfamily of one-red triangles (sources) in `P` relative to `O`. -/
def Q (O P : Finset (Finset V)) : Finset (Finset V) :=
  P.filter (fun T => redCount O T = 1)

@[simp]
theorem mem_Q_iff {O P : Finset (Finset V)} {T : Finset V} :
    T ∈ Q O P ↔ T ∈ P ∧ redCount O T = 1 :=
  Finset.mem_filter

theorem Q_subset (O P : Finset (Finset V)) : Q O P ⊆ P :=
  Finset.filter_subset _ _

/-- A valid three-packing triple `(O, A, P)` in `G`:
`O` is a triangle packing, `A` is a packing of 1-blue triangles relative to `O`,
and `P` is a packing in the residual graph `G.deleteEdges (packEdges A)`. -/
structure ValidTriple (G : SimpleGraph V) (O A P : Finset (Finset V)) : Prop where
  O_pack : IsTrianglePacking G O
  A_pack : IsTrianglePacking G A
  A_one_blue : ∀ T ∈ A, blueCount O T = 1
  P_pack : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) P

instance instDecidableValidTriple (G : SimpleGraph V) [DecidableRel G.Adj]
    (O A P : Finset (Finset V)) : Decidable (ValidTriple G O A P) :=
  decidable_of_iff
    (IsTrianglePacking G O ∧ IsTrianglePacking G A ∧ (∀ T ∈ A, blueCount O T = 1) ∧
      IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) P)
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩


/-- A lexicographically optimal three-packing `(O, A, P)` maximizing
`(|O|, |A|, |Q O P|, |P|)`. -/
structure LexTriple (G : SimpleGraph V) where
  O : Finset (Finset V)
  A : Finset (Finset V)
  P : Finset (Finset V)
  valid : ValidTriple G O A P
  max_O : ∀ O' A' P', ValidTriple G O' A' P' → O'.card ≤ O.card
  max_A : ∀ O' A' P', ValidTriple G O' A' P' → O'.card = O.card → A'.card ≤ A.card
  max_Q : ∀ O' A' P', ValidTriple G O' A' P' → O'.card = O.card → A'.card = A.card →
    (Q O' P').card ≤ (Q O P).card
  max_P : ∀ O' A' P', ValidTriple G O' A' P' → O'.card = O.card → A'.card = A.card →
    (Q O' P').card = (Q O P).card → P'.card ≤ P.card


/-- Under any packing `O` and any family `A` of 1-blue triangles, each
`T ∈ A` shares its unique blue edge with a unique root `R ∈ O`. -/
theorem A_pairs_unique_root {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hAb : ∀ T ∈ A, blueCount O T = 1) :
    ∀ T ∈ A, ∃! R, R ∈ O ∧ ¬ Disjoint (triEdges T) (triEdges R) := by
  intro T hTA
  have h1 : (triEdges T ∩ packEdges O).card = 1 := hAb T hTA
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp h1
  have he_mem : e ∈ triEdges T ∩ packEdges O := he_eq ▸ Finset.mem_singleton_self e
  rw [Finset.mem_inter] at he_mem
  obtain ⟨R, ⟨hRO, heR⟩, hRuniq⟩ := exists_unique_owner_of_mem_packEdges hO he_mem.2
  refine ⟨R, ⟨hRO, fun hdisj => Finset.disjoint_left.mp hdisj he_mem.1 heR⟩, ?_⟩
  rintro R' ⟨hR'O, hndisj⟩
  rw [Finset.not_disjoint_iff] at hndisj
  obtain ⟨e', he'T, he'R'⟩ := hndisj
  have he'_in : e' ∈ triEdges T ∩ packEdges O :=
    Finset.mem_inter.mpr ⟨he'T, mem_packEdges_iff.mpr ⟨R', hR'O, he'R'⟩⟩
  rw [he_eq, Finset.mem_singleton] at he'_in
  subst he'_in
  exact hRuniq R' ⟨hR'O, he'R'⟩

/-- Under any maximum packing `O` and any packing `A` of 1-blue triangles,
distinct members of `A` pair with distinct roots of `O`. -/
theorem A_pairs_injective_of_max_O {G : SimpleGraph V} {O A : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1) :
    ∀ T₁ ∈ A, ∀ T₂ ∈ A, ∀ R ∈ O,
      ¬ Disjoint (triEdges T₁) (triEdges R) →
      ¬ Disjoint (triEdges T₂) (triEdges R) →
      T₁ = T₂ := by
  intro T₁ hT₁ T₂ hT₂ R hRO h1R h2R
  by_contra hne
  have hdisj_erase : ∀ T ∈ A, ¬ Disjoint (triEdges T) (triEdges R) →
      Disjoint (triEdges T) (packEdges (O.erase R)) := by
    intro T hTA hTR
    obtain ⟨R0, _, hR0uniq⟩ := A_pairs_unique_root hO hAb T hTA
    have hReq : R = R0 := hR0uniq R ⟨hRO, hTR⟩
    rw [Finset.disjoint_left]
    intro e heT heO'
    obtain ⟨R', hR'mem, heR'⟩ := mem_packEdges_iff.mp heO'
    rw [Finset.mem_erase] at hR'mem
    have hR'eq : R' = R0 := hR0uniq R' ⟨hR'mem.2, fun hd => Finset.disjoint_left.mp hd heT heR'⟩
    exact hR'mem.1 (hR'eq.trans hReq.symm)
  have hO' : IsTrianglePacking G (O.erase R) := hO.subset (Finset.erase_subset R O)
  have hd1 : Disjoint (triEdges T₁) (packEdges (O.erase R)) := hdisj_erase T₁ hT₁ h1R
  have hd2 : Disjoint (triEdges T₂) (packEdges (O.erase R)) := hdisj_erase T₂ hT₂ h2R
  have hd12 : Disjoint (triEdges T₁) (triEdges T₂) := hA.2 hT₁ hT₂ hne
  have hO1 : IsTrianglePacking G (insert T₂ (O.erase R)) := hO'.insert (hA.1 T₂ hT₂) hd2
  have hd1_O1 : Disjoint (triEdges T₁) (packEdges (insert T₂ (O.erase R))) := by
    rw [packEdges_insert, Finset.disjoint_union_right]
    exact ⟨hd12, hd1⟩
  have hO2 : IsTrianglePacking G (insert T₁ (insert T₂ (O.erase R))) :=
    hO1.insert (hA.1 T₁ hT₁) hd1_O1
  have hnot2 : T₂ ∉ O.erase R :=
    notMem_of_disjoint_packEdges (hA.1 T₂ hT₂).card_eq hd2
  have hnot1 : T₁ ∉ insert T₂ (O.erase R) :=
    notMem_of_disjoint_packEdges (hA.1 T₁ hT₁).card_eq hd1_O1
  have hle := hO_max _ hO2
  rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
    Finset.card_erase_of_mem hRO] at hle
  have hOpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨R, hRO⟩
  omega

theorem LexTriple.card_le_O_card {G : SimpleGraph V} (L : LexTriple G)
    {O' : Finset (Finset V)} (hO' : IsTrianglePacking G O') : O'.card ≤ L.O.card :=
  L.max_O O' ∅ ∅ ⟨hO', isTrianglePacking_empty G,
    fun _ h => (Finset.notMem_empty _ h).elim, isTrianglePacking_empty _⟩

theorem LexTriple.O_card_eq_nu [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : LexTriple G) : L.O.card = nu G := by
  apply le_antisymm (card_le_nu L.valid.O_pack)
  obtain ⟨O', hO', hcard⟩ := exists_max_packing G
  rw [← hcard]
  exact L.card_le_O_card hO'

theorem LexTriple.P_pack_G {G : SimpleGraph V} (L : LexTriple G) :
    IsTrianglePacking G L.P :=
  (isTrianglePacking_deleteEdges_iff.mp L.valid.P_pack).1

theorem LexTriple.disjoint_packEdges_P_A {G : SimpleGraph V} (L : LexTriple G) :
    Disjoint (packEdges L.P) (packEdges L.A) :=
  (isTrianglePacking_deleteEdges_iff.mp L.valid.P_pack).2

theorem LexTriple.K_pack {G : SimpleGraph V} (L : LexTriple G) :
    IsTrianglePacking G (L.A ∪ L.P) :=
  L.valid.A_pack.union L.P_pack_G L.disjoint_packEdges_P_A.symm

theorem LexTriple.disjoint_A_P {G : SimpleGraph V} (L : LexTriple G) :
    Disjoint L.A L.P :=
  L.valid.A_pack.disjoint_of_disjoint_packEdges L.disjoint_packEdges_P_A.symm

theorem LexTriple.A_add_P_card_le_O_card {G : SimpleGraph V} (L : LexTriple G) :
    L.A.card + L.P.card ≤ L.O.card := by
  rw [← Finset.card_union_of_disjoint L.disjoint_A_P]
  exact L.card_le_O_card L.K_pack


theorem LexTriple.no_all_red_tri {G : SimpleGraph V} (L : LexTriple G)
    {T : Finset V} (hT : G.IsNClique 3 T) : 1 ≤ blueCount L.O T := by
  by_contra hlt
  have hzero : blueCount L.O T = 0 := by omega
  have hdisj : Disjoint (triEdges T) (packEdges L.O) := blueCount_eq_zero_iff.mp hzero
  have hO' : IsTrianglePacking G (insert T L.O) := L.valid.O_pack.insert hT hdisj
  have hnotmem : T ∉ L.O := notMem_of_disjoint_packEdges hT.card_eq hdisj
  have hle := L.card_le_O_card hO'
  rw [Finset.card_insert_of_notMem hnotmem] at hle
  omega

theorem LexTriple.H_blueCount_ge_two {G : SimpleGraph V} (L : LexTriple G)
    {T : Finset V} (hT : (G.deleteEdges (packEdges L.A : Set (Sym2 V))).IsNClique 3 T) :
    2 ≤ blueCount L.O T := by
  obtain ⟨hTG, hdisj⟩ := isNClique_deleteEdges_iff.mp hT
  have hge1 := L.no_all_red_tri hTG
  by_contra hlt
  have h1 : blueCount L.O T = 1 := by omega
  have hA' : IsTrianglePacking G (insert T L.A) := L.valid.A_pack.insert hTG hdisj
  have hA'b : ∀ S ∈ insert T L.A, blueCount L.O S = 1 := by
    intro S hS
    rw [Finset.mem_insert] at hS
    rcases hS with rfl | hSA
    · exact h1
    · exact L.valid.A_one_blue S hSA
  have hnotmem : T ∉ L.A := notMem_of_disjoint_packEdges hTG.card_eq hdisj
  have hle := L.max_A L.O (insert T L.A) ∅
    ⟨L.valid.O_pack, hA', hA'b, isTrianglePacking_empty _⟩ rfl
  rw [Finset.card_insert_of_notMem hnotmem] at hle
  omega

theorem LexTriple.H_redCount_le_one {G : SimpleGraph V} (L : LexTriple G)
    {T : Finset V} (hT : (G.deleteEdges (packEdges L.A : Set (Sym2 V))).IsNClique 3 T) :
    redCount L.O T ≤ 1 := by
  have h1 := L.H_blueCount_ge_two hT
  have h2 := blueCount_add_redCount (O := L.O) hT.card_eq
  omega

theorem LexTriple.P_diff_Q_all_blue {G : SimpleGraph V} (L : LexTriple G)
    {T : Finset V} (hT : T ∈ L.P \ Q L.O L.P) : blueCount L.O T = 3 := by
  rw [Finset.mem_sdiff, mem_Q_iff, not_and] at hT
  have hTH := L.valid.P_pack.1 T hT.1
  have hle := L.H_redCount_le_one hTH
  have hne : redCount L.O T ≠ 1 := hT.2 hT.1
  have hsum := blueCount_add_redCount (O := L.O) hTH.card_eq
  omega


end LexOptimal


section IndependentDomains

variable {V : Type*} [DecidableEq V]

/-- A local edge domain in `G` equipped with a nonempty family of equal-size
triangle-packing options contained in its edge set. -/
structure Domain (G : SimpleGraph V) where
  edges : Finset (Sym2 V)
  quota : ℕ
  options : Finset (Finset (Finset V))
  options_nonempty : options.Nonempty
  options_valid : ∀ P ∈ options,
    IsTrianglePacking G P ∧ P.card = quota ∧ packEdges P ⊆ edges


end IndependentDomains


section ColoringCalculus

/-- Whether an unordered edge `e` crosses a vertex two-coloring `c : V → Bool`
(returns `true` iff endpoints receive distinct colors, hence automatically `false`
on diagonal pairs). -/
def isCross {V : Type*} (c : V → Bool) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v => c u != c v, fun u v => by dsimp only; cases c u <;> cases c v <;> rfl⟩ e

@[simp]
theorem isCross_mk {V : Type*} (c : V → Bool) (u v : V) :
    isCross c s(u, v) = (c u != c v) := rfl

theorem isCross_mk_eq_true {V : Type*} (c : V → Bool) (u v : V) :
    isCross c s(u, v) = true ↔ c u ≠ c v := by
  simp [isCross_mk]

theorem isCross_mk_eq_false {V : Type*} (c : V → Bool) (u v : V) :
    isCross c s(u, v) = false ↔ c u = c v := by
  simp [isCross_mk]

@[simp]
theorem isCross_allFalse {V : Type*} (e : Sym2 V) :
    isCross (fun _ => false) e = false :=
  Sym2.ind (fun _ _ => rfl) e

/-- Every triangle has at least one noncrossing edge under any two-coloring. -/
theorem exists_noncross_edge_of_tri {V : Type*} [DecidableEq V]
    {T : Finset V} (hT : T.card = 3) (c : V → Bool) :
    ∃ e ∈ triEdges T, isCross c e = false := by
  obtain ⟨a, b, d, _, _, _, _, hE⟩ := tri_destruct hT
  rw [hE]
  cases ha : c a <;> cases hb : c b <;> cases hd : c d
  · exact ⟨s(a, b), by simp, by simp [ha, hb]⟩
  · exact ⟨s(a, b), by simp, by simp [ha, hb]⟩
  · exact ⟨s(a, d), by simp, by simp [ha, hd]⟩
  · exact ⟨s(b, d), by simp, by simp [hb, hd]⟩
  · exact ⟨s(b, d), by simp, by simp [hb, hd]⟩
  · exact ⟨s(a, d), by simp, by simp [ha, hd]⟩
  · exact ⟨s(a, b), by simp, by simp [ha, hb]⟩
  · exact ⟨s(a, b), by simp, by simp [ha, hb]⟩

/-- If two incident edges `s(a, b)` and `s(a, d)` both cross `c`, then the
opposite edge `s(b, d)` is noncrossing. -/
theorem noncross_of_two_cross {V : Type*} {a b d : V} (c : V → Bool)
    (h1 : isCross c s(a, b) = true) (h2 : isCross c s(a, d) = true) :
    isCross c s(b, d) = false := by
  rw [isCross_mk_eq_true] at h1 h2
  rw [isCross_mk_eq_false]
  cases ha : c a <;> cases hb : c b <;> cases hd : c d <;> simp_all

/-- A two-coloring selection rule specifying an edge and its firing predicate. -/
structure ColorRule (V : Type*) where
  edge : Sym2 V
  fires : (V → Bool) → Bool

/-- Exact number of two-colorings on which rule `r` fires. -/
def ruleCount {V : Type*} [Fintype V] [DecidableEq V] (r : ColorRule V) : ℕ :=
  (Finset.univ.filter (fun c : V → Bool => r.fires c = true)).card

/-- The finset of distinct edges selected by `rules` under coloring `c`. -/
def firedEdges {V : Type*} [DecidableEq V] (rules : List (ColorRule V)) (c : V → Bool) :
    Finset (Sym2 V) :=
  ((rules.filter (fun r => r.fires c = true)).map ColorRule.edge).toFinset

/-- The number of rules in `rules` firing under coloring `c` (counting multiplicity). -/
def firedCount {V : Type*} (rules : List (ColorRule V)) (c : V → Bool) : ℕ :=
  (rules.filter (fun r => r.fires c = true)).length

theorem mem_firedEdges_iff {V : Type*} [DecidableEq V]
    {rules : List (ColorRule V)} {c : V → Bool} {e : Sym2 V} :
    e ∈ firedEdges rules c ↔ ∃ r ∈ rules, r.fires c = true ∧ r.edge = e := by
  simp only [firedEdges, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hr, hf⟩, he⟩
    exact ⟨r, hr, hf, he⟩
  · rintro ⟨r, hr, hf, he⟩
    exact ⟨r, ⟨hr, hf⟩, he⟩

theorem card_firedEdges_le_firedCount {V : Type*} [DecidableEq V]
    (rules : List (ColorRule V)) (c : V → Bool) :
    (firedEdges rules c).card ≤ firedCount rules c := by
  calc
    (firedEdges rules c).card
        ≤ ((rules.filter (fun r => r.fires c = true)).map ColorRule.edge).length :=
      List.toFinset_card_le _
    _ = firedCount rules c := List.length_map _

theorem firedEdges_append {V : Type*} [DecidableEq V]
    (r₁ r₂ : List (ColorRule V)) (c : V → Bool) :
    firedEdges (r₁ ++ r₂) c = firedEdges r₁ c ∪ firedEdges r₂ c := by
  ext e
  simp only [mem_firedEdges_iff, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨r, hr | hr, hf, he⟩
    · exact Or.inl ⟨r, hr, hf, he⟩
    · exact Or.inr ⟨r, hr, hf, he⟩
  · rintro (⟨r, hr, hf, he⟩ | ⟨r, hr, hf, he⟩)
    · exact ⟨r, Or.inl hr, hf, he⟩
    · exact ⟨r, Or.inr hr, hf, he⟩


theorem card_colorings (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (V → Bool) = 2 ^ Fintype.card V := by
  rw [Fintype.card_fun, Fintype.card_bool]


 def emb2 {V : Type*} {u v : V} (huv : u ≠ v) : Fin 2 ↪ V :=
  ⟨fun i => match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => v, by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (huv h).elim
    · exact (huv h.symm).elim
    · rfl⟩

 def emb3 {V : Type*} {w u v : V} (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v) :
    Fin 3 ↪ V :=
  ⟨fun i => match i with | ⟨0, _⟩ => w | ⟨1, _⟩ => u | ⟨2, _⟩ => v, by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hwu h).elim
    · exact (hwv h).elim
    · exact (hwu h.symm).elim
    · rfl
    · exact (huv h).elim
    · exact (hwv h.symm).elim
    · exact (huv h.symm).elim
    · rfl⟩

 def emb4 {V : Type*} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ↪ V :=
  ⟨fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d, by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab h).elim
    · exact (hac h).elim
    · exact (had h).elim
    · exact (hab h.symm).elim
    · rfl
    · exact (hbc h).elim
    · exact (hbd h).elim
    · exact (hac h.symm).elim
    · exact (hbc h.symm).elim
    · rfl
    · exact (hcd h).elim
    · exact (had h.symm).elim
    · exact (hbd h.symm).elim
    · exact (hcd h.symm).elim
    · rfl⟩


end ColoringCalculus


section KonigBipartite

variable {α β : Type*}

/-- A bipartite matching in relation `R : α → β → Prop`. -/
def IsBipMatching (R : α → β → Prop) (M : Finset (α × β)) : Prop :=
  (∀ p ∈ M, R p.1 p.2) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)

/-- A bipartite vertex cover `(CL, CR)` of relation `R : α → β → Prop`. -/
def IsBipCover (R : α → β → Prop) (CL : Finset α) (CR : Finset β) : Prop :=
  ∀ a b, R a b → a ∈ CL ∨ b ∈ CR

instance instDecidablePredIsBipMatching [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] :
    DecidablePred (IsBipMatching R) := fun M => by
  unfold IsBipMatching
  infer_instance

/-- Every finite bipartite relation admits a maximum-cardinality matching. -/
theorem exists_max_bipMatching [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] :
    ∃ M : Finset (α × β), IsBipMatching R M ∧
      ∀ M' : Finset (α × β), IsBipMatching R M' → M'.card ≤ M.card := by
  let Ms : Finset (Finset (α × β)) := Finset.univ.filter (IsBipMatching R)
  have hMs_ne : Ms.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨fun _ h => (Finset.notMem_empty _ h).elim,
     fun _ h => (Finset.notMem_empty _ h).elim,
     fun _ h => (Finset.notMem_empty _ h).elim⟩⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image Ms Finset.card hMs_ne
  exact ⟨M, (Finset.mem_filter.mp hMmem).2,
    fun M' hM' => hMmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)⟩

/-- An alternating walk of length `n` starting from an unmatched left vertex:
`a 0 ∉ ML`, `R (a i) (b i)` and `(a (i+1), b i) ∈ M` for all `i < n`. -/
 def IsAltWalk [DecidableEq α] (R : α → β → Prop) (M : Finset (α × β))
    (n : ℕ) (a : Fin (n + 1) → α) (b : Fin n → β) : Prop :=
  a 0 ∉ M.image Prod.fst ∧
  ∀ i : Fin n, R (a i.castSucc) (b i) ∧ (a i.succ, b i) ∈ M


end KonigBipartite

end TuzaEndToEnd

end TuzaBelowEightThirds


