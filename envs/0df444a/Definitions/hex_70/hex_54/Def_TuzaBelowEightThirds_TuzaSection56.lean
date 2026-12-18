-- Prove2me | Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
-- name    : TuzaBelowEightThirds_TuzaSection56
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T20:45:33.524648+00:00
-- url     : https://prove2.me/theorems/7054c2bc-fb16-5736-bef0-f55f4a73e5ef
-- title:
--   Simultaneous Switch-Cube Encodings, Representative Tetrahedra, and Free-Page Subgraphs
-- statement:
--   Foundational definitions and structural API for Sections 4-6, supporting simultaneous switching on singleton-group sources and the free-page subgraph decomposition of a lexicographically optimal three-packing $(O, A, P)$.
--
--   - **Simultaneous switching on $T = Q_L^{\mathrm{priv}} \cup Q_L^{\mathrm{safe}}$ (`sec56_T`, `sec56_movingEdges`, `sec56_fixedEdges`, `sec56_switchedP`, `sec56_switchedQ`, `sec56_switchedLex`):** defines the toggled source subset $T$, the four blue moving edges (two gates and two free sides) of each single source, the fixed occupied edges $E(K)$ outside the gates of $T$, and the switched packings $P_S$ and $Q_S$ obtained by replacing any subset $S \subseteq Q_L$ with their unique free pages; proves that every switch $S \subseteq Q_L$ preserves packing validity, cardinalities $(|O|, |A|, |Q|, |P|)$, and lexicographic optimality.
--   - **Boolean cube and tetrahedral mark encoding (`sec56_flippedOf`, `sec56_freeMovingEdges`, `sec56_tetOfPriv`, `sec56_IsMovBit`):** maps Boolean switch assignments $w : T \to \{0, 1\}$ to flipped subsets and free moving edge sets, establishes disjointness of fixed and moving edges, constructs the canonical $K_4$ tetrahedral mark `sec56_tetOfPriv` on $q \cup F_q$ with opposite red designated edges (base and hinge) for each $q \in Q_L^{\mathrm{priv}}$, and encodes coordinate polarities connecting moving edges to switch indices.
--   - **Free-page and reduced free-page subgraphs (`sec56_freePageEdges`, `freePageSubgraph`, `sec56_L_sides`, `reducedFreePageGraph`):** defines the subgraph $J$ of $H = G - E(A)$ spanned by all unoccupied blue edges and selected red bases of $Q$, collects the $2\lambda$ blue sides of all singleton-group free pages $L$, and defines the reduced free-page subgraph $J_0 = J - E_{\mathrm{sides}}(L)$ together with its decidable adjacency and subgraph inclusion $J_0 \le J$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Sections 4-6 (TuzaSection56.lean)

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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgesAndOccupancy

variable {V : Type*} [DecidableEq V]

 theorem sec56_pairedRootsB_eq_pairedRoots (O A : Finset (Finset V)) :
    pairedRootsB O A = pairedRoots O A := by
  ext R
  simp only [pairedRootsB, pairedRoots, Finset.mem_filter, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨hRO, e, heR, heA⟩
    obtain ⟨T, hTA, heT⟩ := mem_packEdges_iff.mp heA
    exact ⟨hRO, T, hTA, e, heT, heR⟩
  · rintro ⟨hRO, T, hTA, e, heT, heR⟩
    exact ⟨hRO, e, heR, mem_packEdges_iff.mpr ⟨T, hTA, heT⟩⟩

 theorem sec56_unpairedRootsB_eq_unpairedRoots (O A : Finset (Finset V)) :
    unpairedRootsB O A = unpairedRoots O A := by
  unfold unpairedRootsB unpairedRoots
  rw [sec56_pairedRootsB_eq_pairedRoots]


end BridgesAndOccupancy


section SimultaneousSwitching

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The toggled source subset `T = Q_L_priv lt ∪ Q_L_safe lt`. -/
 noncomputable def sec56_T {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  Q_L_priv lt ∪ Q_L_safe lt

 theorem sec56_T_subset_Q_L {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : sec56_T lt ⊆ Q_L lt :=
  Finset.union_subset (Q_L_priv_subset lt) (Q_L_safe_subset lt)

 theorem sec56_T_subset_single {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : sec56_T lt ⊆ singleSources lt :=
  (sec56_T_subset_Q_L lt).trans (Q_L_subset_singleSources lt)

 theorem sec56_T_subset_Q {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : sec56_T lt ⊆ lt.Q :=
  (sec56_T_subset_Q_L lt).trans (Q_L_subset_Q lt)

 theorem sec56_card_T {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    (sec56_T lt).card = (Q_L_priv lt).card + (Q_L_safe lt).card :=
  Finset.card_union_of_disjoint (disjoint_Q_L_priv_safe lt)

/-- The four blue moving edges of a single source `q`: its two gates plus its
two free sides. -/
 def sec56_movingEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (q : Finset V) : Finset (Sym2 V) :=
  sourceGates lt.O q ∪ singleSides lt q

/-- The fixed occupied edges of `K` outside the gates of `T`. -/
 noncomputable def sec56_fixedEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  packEdges lt.K \ (sec56_T lt).biUnion (sourceGates lt.O)

/-- The switched packing `P_S = (P \ S) ∪ S.image (singlePage lt)` for any `S ⊆ Q_L lt`. -/
 noncomputable def sec56_switchedP {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (S : Finset (Finset V)) : Finset (Finset V) :=
  (lt.P \ S) ∪ S.image (singlePage lt)

/-- The switched source packing `Q_S = (Q \ S) ∪ S.image (singlePage lt)`. -/
 noncomputable def sec56_switchedQ {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (S : Finset (Finset V)) : Finset (Finset V) :=
  (lt.Q \ S) ∪ S.image (singlePage lt)

 theorem sec56_switchedP_pack {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} (hS : S ⊆ Q_L lt) :
    IsTrianglePacking lt.H (sec56_switchedP lt S) := by
  have h1 : IsTrianglePacking lt.H (lt.P \ S) := lt.valid.P_pack.subset Finset.sdiff_subset
  have h2 : IsTrianglePacking lt.H (S.image (singlePage lt)) :=
    (L_pages_packing lt).subset (Finset.image_subset_image hS)
  refine h1.union h2 ?_
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨F, hFI, heF⟩ := mem_packEdges_iff.mp he2
  obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hFI
  exact Finset.disjoint_left.mp
    ((singlePage_isFreePage (Q_L_subset_singleSources lt (hS hqS))).disjoint_packEdges_sdiff
      lt.P_subset_K hqS) heF he1

 theorem sec56_switchedP_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} (hS : S ⊆ Q_L lt) :
    (sec56_switchedP lt S).card = lt.P.card := by
  have hSP : S ⊆ lt.P := (hS.trans (Q_L_subset_Q lt)).trans lt.Q_subset_P
  have hdisj_e : Disjoint (packEdges (lt.P \ S)) (packEdges (S.image (singlePage lt))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨F, hFI, heF⟩ := mem_packEdges_iff.mp he2
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hFI
    exact Finset.disjoint_left.mp
      ((singlePage_isFreePage (Q_L_subset_singleSources lt (hS hqS))).disjoint_packEdges_sdiff
        lt.P_subset_K hqS) heF he1
  have hdisj_s : Disjoint (lt.P \ S) (S.image (singlePage lt)) :=
    (lt.valid.P_pack.subset Finset.sdiff_subset).disjoint_of_disjoint_packEdges hdisj_e
  have hinj : Set.InjOn (singlePage lt) (S : Set (Finset V)) := fun q₁ h1 q₂ h2 hEq =>
    (singlePage_isFreePage (Q_L_subset_singleSources lt (hS h1))).source_unique
      (hEq ▸ singlePage_isFreePage (Q_L_subset_singleSources lt (hS h2)))
  have hle : S.card ≤ lt.P.card := Finset.card_le_card hSP
  rw [sec56_switchedP, Finset.card_union_of_disjoint hdisj_s,
    Finset.card_image_of_injOn hinj, Finset.card_sdiff, Finset.inter_eq_left.mpr hSP]
  omega

 theorem sec56_Q_switchedP_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} (hS : S ⊆ Q_L lt) :
    Q lt.O (sec56_switchedP lt S) = sec56_switchedQ lt S := by
  ext T
  simp only [sec56_switchedP, sec56_switchedQ, mem_Q_iff, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hTP, hTS⟩ | hTI, hred⟩
    · exact Or.inl ⟨⟨hTP, hred⟩, hTS⟩
    · exact Or.inr hTI
  · rintro (⟨⟨hTP, hred⟩, hTS⟩ | hTI)
    · exact ⟨Or.inl ⟨hTP, hTS⟩, hred⟩
    · obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hTI
      exact ⟨Or.inr hTI, (singlePage_isFreePage (Q_L_subset_singleSources lt (hS hqS))).redCount_eq_one⟩

 theorem sec56_switchedQ_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} (hS : S ⊆ Q_L lt) :
    (sec56_switchedQ lt S).card = lt.Q.card := by
  have hSQ : S ⊆ lt.Q := hS.trans (Q_L_subset_Q lt)
  have hdisj_e : Disjoint (packEdges (lt.Q \ S)) (packEdges (S.image (singlePage lt))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨F, hFI, heF⟩ := mem_packEdges_iff.mp he2
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hFI
    exact Finset.disjoint_left.mp
      ((singlePage_isFreePage (Q_L_subset_singleSources lt (hS hqS))).disjoint_packEdges_sdiff
        lt.Q_subset_K hqS) heF he1
  have hdisj_s : Disjoint (lt.Q \ S) (S.image (singlePage lt)) :=
    (lt.Q_pack_G.subset Finset.sdiff_subset).disjoint_of_disjoint_packEdges hdisj_e
  have hinj : Set.InjOn (singlePage lt) (S : Set (Finset V)) := fun q₁ h1 q₂ h2 hEq =>
    (singlePage_isFreePage (Q_L_subset_singleSources lt (hS h1))).source_unique
      (hEq ▸ singlePage_isFreePage (Q_L_subset_singleSources lt (hS h2)))
  have hle : S.card ≤ lt.Q.card := Finset.card_le_card hSQ
  rw [sec56_switchedQ, Finset.card_union_of_disjoint hdisj_s,
    Finset.card_image_of_injOn hinj, Finset.card_sdiff, Finset.inter_eq_left.mpr hSQ]
  omega

/-- Every switch `S ⊆ Q_L lt` preserves lexicographic optimality of `(O, A, P_S)`. -/
 noncomputable def sec56_switchedLex {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {S : Finset (Finset V)} (hS : S ⊆ Q_L lt) : LexTriple G where
  O := lt.O
  A := lt.A
  P := sec56_switchedP lt S
  valid := ⟨lt.valid.O_pack, lt.valid.A_pack, lt.valid.A_one_blue, sec56_switchedP_pack lt hS⟩
  max_O := lt.max_O
  max_A := lt.max_A
  max_Q := fun O' A' P' hv hO hA => by
    rw [sec56_Q_switchedP_eq lt hS, sec56_switchedQ_card lt hS]
    exact lt.max_Q O' A' P' hv hO hA
  max_P := fun O' A' P' hv hO hA hQ => by
    rw [sec56_switchedP_card lt hS]
    rw [sec56_Q_switchedP_eq lt hS, sec56_switchedQ_card lt hS] at hQ
    exact lt.max_P O' A' P' hv hO hA hQ


/-- Flipped sources of `sec56_T lt` under a Boolean assignment `w`. -/
 noncomputable def sec56_flippedOf {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (w : { q // q ∈ sec56_T lt } → Bool) : Finset (Finset V) :=
  (Finset.univ.filter (fun q : { q // q ∈ sec56_T lt } => w q = true)).image Subtype.val

 theorem sec56_mem_flippedOf_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {lt : LexTriple G} {w : { q // q ∈ sec56_T lt } → Bool} {q : Finset V} :
    q ∈ sec56_flippedOf lt w ↔ ∃ hq : q ∈ sec56_T lt, w ⟨q, hq⟩ = true := by
  simp only [sec56_flippedOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨q', hq', hw, rfl⟩; exact ⟨hq', hw⟩
  · rintro ⟨hq, hw⟩; exact ⟨q, hq, hw, rfl⟩

 theorem sec56_flippedOf_subset_T {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (w : { q // q ∈ sec56_T lt } → Bool) :
    sec56_flippedOf lt w ⊆ sec56_T lt := by
  intro q hq
  exact (sec56_mem_flippedOf_iff.mp hq).1

 theorem sec56_flippedOf_subset_Q_L {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (w : { q // q ∈ sec56_T lt } → Bool) :
    sec56_flippedOf lt w ⊆ Q_L lt :=
  (sec56_flippedOf_subset_T lt w).trans (sec56_T_subset_Q_L lt)

/-- The free moving edges of `T` under configuration `w`: gates of flipped
sources and sides of unflipped sources. -/
 noncomputable def sec56_freeMovingEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (w : { q // q ∈ sec56_T lt } → Bool) : Finset (Sym2 V) :=
  (sec56_T lt).biUnion (fun q =>
    if hq : q ∈ sec56_T lt then
      if w ⟨q, hq⟩ = true then sourceGates lt.O q else singleSides lt q
    else ∅)

 theorem sec56_disjoint_gates_sides {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q₁ q₂ : Finset V}
    (hq1 : q₁ ∈ lt.Q) (hq2 : q₂ ∈ singleSources lt) :
    Disjoint (sourceGates lt.O q₁) (singleSides lt q₂) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  have heK : e ∈ packEdges lt.K :=
    mem_packEdges_iff.mpr ⟨q₁, lt.Q_subset_K hq1, sourceGates_subset_triEdges lt.O q₁ h1⟩
  exact (Finset.mem_sdiff.mp (singleSides_subset_freeBlue hq2 h2)).2 heK


 theorem sec56_disjoint_fixed_moving {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    Disjoint (sec56_fixedEdges lt) ((sec56_T lt).biUnion (sec56_movingEdges lt)) := by
  rw [Finset.disjoint_left]
  intro e heFix heMov
  rw [sec56_fixedEdges, Finset.mem_sdiff] at heFix
  obtain ⟨q, hqT, heq⟩ := Finset.mem_biUnion.mp heMov
  rw [sec56_movingEdges, Finset.mem_union] at heq
  rcases heq with heGate | heSide
  · exact heFix.2 (Finset.mem_biUnion.mpr ⟨q, hqT, heGate⟩)
  · exact (Finset.mem_sdiff.mp (singleSides_subset_freeBlue (sec56_T_subset_single lt hqT) heSide)).2
      heFix.1


/-- The canonical tetrahedral mark `TetData V` of a private source `q ∈ Q_L_priv lt`,
with vertices `q ∪ singlePage lt q` and opposite red designated edges
`(sourceBase, hinge)`. -/
 noncomputable def sec56_tetOfPriv {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q : Finset V} (hq : q ∈ Q_L_priv lt) : TetData V :=
  let hqQ : q ∈ lt.Q := Q_L_subset_Q lt (Q_L_priv_subset lt hq)
  let hqS : q ∈ singleSources lt := Q_L_subset_singleSources lt (Q_L_priv_subset lt hq)
  let hqred : redCount lt.O q = 1 := (mem_Q_iff.mp hqQ).2
  let e_base : Sym2 V := sourceBase lt.O q hqred
  let e_hinge : Sym2 V := Classical.choose (Finset.card_eq_one.mp (card_hingeEdgeSet hqS))
  ⟨q ∪ singlePage lt q, e_base, e_hinge⟩


/-- Polarity relation connecting a moving edge `e` to coordinate `i` and bit `a`. -/
 def sec56_IsMovBit {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (eI : Fin (Fintype.card { q // q ∈ sec56_T lt }) ≃ { q // q ∈ sec56_T lt })
    (e : Sym2 V) (i : Fin (Fintype.card { q // q ∈ sec56_T lt })) (a : Bool) : Prop :=
  match a with
  | false => e ∈ sourceGates lt.O (eI i).1
  | true => e ∈ singleSides lt (eI i).1

 theorem sec56_exists_isMovBit {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (eI : Fin (Fintype.card { q // q ∈ sec56_T lt }) ≃ { q // q ∈ sec56_T lt })
    {e : Sym2 V} (he : e ∈ (sec56_T lt).biUnion (sec56_movingEdges lt)) :
    ∃ (i : Fin (Fintype.card { q // q ∈ sec56_T lt })) (a : Bool), sec56_IsMovBit lt eI e i a := by
  obtain ⟨q, hqT, heq⟩ := Finset.mem_biUnion.mp he
  let i := eI.symm ⟨q, hqT⟩
  have hi : (eI i).1 = q := congrArg Subtype.val (eI.apply_symm_apply ⟨q, hqT⟩)
  rw [sec56_movingEdges, Finset.mem_union] at heq
  rcases heq with hG | hS
  · exact ⟨i, false, by dsimp [sec56_IsMovBit]; rw [hi]; exact hG⟩
  · exact ⟨i, true, by dsimp [sec56_IsMovBit]; rw [hi]; exact hS⟩


end SimultaneousSwitching


section FreePageGraph

variable {V : Type*} [DecidableEq V]

/-- Edge set of the free-page subgraph `J`: unoccupied blue edges plus all
selected red bases of `lt.Q`. -/
 def sec56_freePageEdges {G : SimpleGraph V} (lt : LexTriple G) : Finset (Sym2 V) :=
  (packEdges lt.O \ packEdges lt.K) ∪ allSelectedBases lt

/-- The free-page subgraph `J` of `lt.H` spanned by unoccupied blue edges and
selected red bases. -/
def freePageSubgraph {G : SimpleGraph V} (lt : LexTriple G) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (sec56_freePageEdges lt : Set (Sym2 V))

instance instDecidableRelFreePageSubgraph {G : SimpleGraph V} (lt : LexTriple G) :
    DecidableRel (freePageSubgraph lt).Adj := fun u v =>
  decidable_of_iff (s(u, v) ∈ sec56_freePageEdges lt ∧ u ≠ v) (by
    simp [freePageSubgraph, SimpleGraph.fromEdgeSet_adj])

/-- The `2 * lam` blue sides of all singleton-group free pages `L_pages lt`. -/
 noncomputable def sec56_L_sides [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  (Q_L lt).biUnion (singleSides lt)

/-- The reduced free-page subgraph `J_0` obtained from `freePageSubgraph lt` by
deleting both blue sides of every page in `L_pages lt`. -/
noncomputable def reducedFreePageGraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : SimpleGraph V :=
  (freePageSubgraph lt).deleteEdges (sec56_L_sides lt : Set (Sym2 V))

noncomputable instance instDecidableRelReducedFreePageGraph [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (lt : LexTriple G) :
    DecidableRel (reducedFreePageGraph lt).Adj :=
  instDecidableRelDeleteEdgesFinset (G := freePageSubgraph lt) (sec56_L_sides lt)


 theorem sec56_reducedFreePageGraph_le_J [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) : reducedFreePageGraph lt ≤ freePageSubgraph lt :=
  SimpleGraph.deleteEdges_le _


end FreePageGraph

end TuzaEndToEnd

end TuzaBelowEightThirds


