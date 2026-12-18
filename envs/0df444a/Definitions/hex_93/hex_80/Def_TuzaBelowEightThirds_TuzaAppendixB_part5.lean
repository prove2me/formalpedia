-- Prove2me | Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5
-- name    : TuzaBelowEightThirds_TuzaAppendixB_part5
-- status  : Definition
-- author  : @geoboy
-- created : 2026-12-17T20:46:58.47978+00:00
-- url     : https://prove2.me/theorems/93802af5-706b-59df-b080-52609e16434f
-- title:
--   Reciprocal repeated-source pairs, involution half-cover, explicit page cover E_page, and GateData (Appendix B, part 5/5)
-- statement:
--   This module completes the definition of the explicit page triangle cover $E_{\mathrm{page}}$ and introduces the gate-orientation witness structure used to verify its coverage in Appendix B.
--
--   - **Base page cover and restored gate subsets:** `allDelta` takes the union $\bigcup_{q \in Q_L} \Delta_q$, `E0_page` forms $(E(K) \setminus \mathrm{omittedGates}) \cup \mathrm{allDelta}$, and `Q0_page` identifies repeated sources in $Q_{\ge 2}$ having at least one blue gate already present in `E0_page`.
--   - **Reciprocal pairs and involution half-cover:** `IsReciprocal` defines the symmetric, irreflexive, and functional partial involution on $Q_{\ge 2} \setminus Q_0$ pairing distinct sources with the same apex whose 2-element candidate apex sets `candApices` equal each other's base vertex pairs. The abstract lemma `exists_half_cover_of_involution` proves that any finite partial involution on a set $S$ admits a hitting set $C \subseteq S$ with $2|C| \le |S|$; instantiating it defines `Qrep_page` ($Q_{\mathrm{rep}} \subseteq Q_{\ge 2} \setminus Q_0$) and the complete page cover `E_page` $= E_0 \cup \bigcup_{q \in Q_0 \cup Q_{\mathrm{rep}}} \mathrm{gates}(q)$.
--   - **Gate orientation witnesses and available sources:** `GateData` packages an oriented gate $a \to z$ of a source $q = \{a, b, z\}$ meeting a triangle $J$ with off-$J$ base vertex $b \notin J$ (together with basic membership and distinctness lemmas); `pageAvailSources` defines the set $Q_L \cup (Q_{\ge 2} \setminus (Q_0 \cup Q_{\mathrm{rep}}))$ of sources whose gates remain omitted from `E_page`; and `vec3` provides a 3-element vector helper indexed by $\mathrm{Fin}\ 3$.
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
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4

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


end ContactClassification


section GreedyGrouping

variable {V : Type*} [DecidableEq V]


end GreedyGrouping


section PageCovers

variable {V : Type*} [DecidableEq V]


/-- Union of `Delta_q` over `q ∈ Q_L`. -/
noncomputable def allDelta {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  (Q_L lt).biUnion (deltaEdges lt)

/-- Base edge set `E_0 = (E(K) \ omittedGates) ∪ allDelta`. -/
noncomputable def E0_page {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  (packEdges lt.K \ omittedGates lt) ∪ allDelta lt

/-- Repeated sources having at least one gate already in `E_0` (`Q_0`). -/
noncomputable def Q0_page {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  (repeatedSources lt).filter (fun q => ¬ Disjoint (sourceGates lt.O q) (E0_page lt))

/-- Reciprocal relation on `Q_>=2 \ Q_0`: distinct sources with the same apex
whose candidate lists `X_q^0` are each other's base vertex pairs. -/
def IsReciprocal {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) (q₁ q₂ : Finset V) : Prop :=
  q₁ ∈ repeatedSources lt \ Q0_page lt ∧
  q₂ ∈ repeatedSources lt \ Q0_page lt ∧
  q₁ ≠ q₂ ∧
  sourceApexSet lt.O q₁ = sourceApexSet lt.O q₂ ∧
  candApices lt q₁ = sourceBaseVerts lt.O q₂ ∧
  candApices lt q₂ = sourceBaseVerts lt.O q₁

theorem isReciprocal_symm {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q₁ q₂ : Finset V} (h : IsReciprocal lt q₁ q₂) :
    IsReciprocal lt q₂ q₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩

theorem isReciprocal_irrefl {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} (q : Finset V) : ¬ IsReciprocal lt q q :=
  fun h => h.2.2.1 rfl

theorem isReciprocal_unique {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q q₁ q₂ : Finset V}
    (h1 : IsReciprocal lt q q₁) (h2 : IsReciprocal lt q q₂) : q₁ = q₂ := by
  have hverts : sourceBaseVerts lt.O q₁ = sourceBaseVerts lt.O q₂ :=
    h1.2.2.2.2.1.symm.trans h2.2.2.2.2.1
  have hapex : sourceApexSet lt.O q₁ = sourceApexSet lt.O q₂ :=
    h1.2.2.2.1.symm.trans h2.2.2.2.1
  rw [← sourceBaseVerts_union_sourceApexSet lt.O q₁,
    ← sourceBaseVerts_union_sourceApexSet lt.O q₂, hverts, hapex]

/-- Half-cover lemma for any symmetric, irreflexive, functional partial involution
on a finite set `S`: there exists `C ⊆ S` with `2 * C.card ≤ S.card` hitting
every related pair in `S`. -/
 theorem exists_half_cover_of_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (R : α → α → Prop)
    (hsym : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (huniq : ∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂) :
    ∃ C : Finset α, C ⊆ S ∧ 2 * C.card ≤ S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, R x y → x ∈ C ∨ y ∈ C := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hex : ∃ x ∈ S, ∃ y ∈ S, R x y
    · obtain ⟨x, hxS, y, hyS, hRxy⟩ := hex
      have hxy : x ≠ y := fun hEq => hirr x (hEq ▸ hRxy)
      let S' : Finset α := (S.erase x).erase y
      have hy_ex : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩
      have hS'_card : S'.card + 2 = S.card := by
        have h1 : (S.erase x).card + 1 = S.card := by
          rw [Finset.card_erase_of_mem hxS]
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hxS⟩
          omega
        have h2 : S'.card + 1 = (S.erase x).card := by
          dsimp only [S']
          rw [Finset.card_erase_of_mem hy_ex]
          have hpos : 1 ≤ (S.erase x).card := Finset.card_pos.mpr ⟨y, hy_ex⟩
          omega
        omega
      have hlt : S'.card < n := by omega
      obtain ⟨C', hC'_sub, hC'_half, hC'_cov⟩ := ih S'.card hlt S' rfl
      refine ⟨insert x C', ?_, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz'
        · exact hxS
        · exact Finset.erase_subset _ _ (Finset.erase_subset _ _ (hC'_sub hz'))
      · have hx_not_C' : x ∉ C' := fun hxC' =>
          (Finset.mem_erase.mp (Finset.erase_subset _ _ (hC'_sub hxC'))).1 rfl
        rw [Finset.card_insert_of_notMem hx_not_C']
        omega
      · intro u huS v hvS hRuv
        by_cases hux : u = x
        · exact Or.inl (by rw [hux]; simp)
        · by_cases hvx : v = x
          · exact Or.inr (by rw [hvx]; simp)
          · by_cases huy : u = y
            · have hv_eq_x : v = x := huniq y v x (huy ▸ hRuv) (hsym x y hRxy)
              exact (hvx hv_eq_x).elim
            · by_cases hvy : v = y
              · have hu_eq_x : u = x := huniq y u x (hsym u y (hvy ▸ hRuv)) (hsym x y hRxy)
                exact (hux hu_eq_x).elim
              · have huS' : u ∈ S' :=
                  Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, huS⟩⟩
                have hvS' : v ∈ S' :=
                  Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hvS⟩⟩
                rcases hC'_cov u huS' v hvS' hRuv with h1 | h2
                · exact Or.inl (Finset.mem_insert_of_mem h1)
                · exact Or.inr (Finset.mem_insert_of_mem h2)
    · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      intro x hxS y hyS hRxy
      exact (hex ⟨x, hxS, y, hyS, hRxy⟩).elim

/-- Chosen subset `Q_rep ⊆ Q_>=2 \ Q_0` containing one source from every
reciprocal pair, with `2 * |Q_rep| ≤ |Q_>=2 \ Q_0|`. -/
noncomputable def Qrep_page {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  Classical.choose (exists_half_cover_of_involution (repeatedSources lt \ Q0_page lt)
    (IsReciprocal lt) (fun _ _ h => isReciprocal_symm h)
    (fun q => isReciprocal_irrefl q) (fun _ _ _ h1 h2 => isReciprocal_unique h1 h2))

theorem Qrep_page_spec {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    Qrep_page lt ⊆ repeatedSources lt \ Q0_page lt ∧
    2 * (Qrep_page lt).card ≤ (repeatedSources lt \ Q0_page lt).card ∧
    ∀ q₁ q₂, IsReciprocal lt q₁ q₂ → q₁ ∈ Qrep_page lt ∨ q₂ ∈ Qrep_page lt := by
  have h := Classical.choose_spec (exists_half_cover_of_involution
    (repeatedSources lt \ Q0_page lt) (IsReciprocal lt)
    (fun _ _ h => isReciprocal_symm h) (fun q => isReciprocal_irrefl q)
    (fun _ _ _ h1 h2 => isReciprocal_unique h1 h2))
  exact ⟨h.1, h.2.1, fun q₁ q₂ hr => h.2.2 q₁ hr.1 q₂ hr.2.1 hr⟩

/-- Explicit page cover `E_page = E_0 ∪ ⋃_{q ∈ Q_0 ∪ Q_rep} gates(q)`. -/
noncomputable def E_page {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Sym2 V) :=
  E0_page lt ∪ (Q0_page lt).biUnion (sourceGates lt.O) ∪ (Qrep_page lt).biUnion (sourceGates lt.O)


/-- Orientation witness for a source `q ∈ lt.Q` meeting triangle `J` on gate `s(a, z)`. -/
 structure GateData {G : SimpleGraph V} (lt : LexTriple G) (J q : Finset V) where
  a : V
  b : V
  z : V
  hab : a ≠ b
  haz : a ≠ z
  hbz : b ≠ z
  hq_eq : q = {a, b, z}
  hbase : sourceBaseSet lt.O q = {s(a, b)}
  hgates : sourceGates lt.O q = {s(a, z), s(b, z)}
  hverts : sourceBaseVerts lt.O q = {a, b}
  hapex : sourceApexSet lt.O q = {z}
  hgate_J : s(a, z) ∈ triEdges J
  hb_not_J : b ∉ J

 theorem GateData.a_mem {G : SimpleGraph V} {lt : LexTriple G} {J q : Finset V}
    (d : GateData lt J q) : d.a ∈ q := by
  rcases d with ⟨a, b, z, _, _, _, hq_eq, _, _, _, _, _, _⟩
  dsimp only
  rw [hq_eq]; simp

 theorem GateData.z_mem {G : SimpleGraph V} {lt : LexTriple G} {J q : Finset V}
    (d : GateData lt J q) : d.z ∈ q := by
  rcases d with ⟨a, b, z, _, _, _, hq_eq, _, _, _, _, _, _⟩
  dsimp only
  rw [hq_eq]; simp

 theorem GateData.ne_J {G : SimpleGraph V} {lt : LexTriple G} {J q : Finset V}
    (d : GateData lt J q) : q ≠ J := by
  rcases d with ⟨a, b, z, _, _, _, _, hbase, _, _, _, _, hb_not_J⟩
  intro hEq
  have h1 : s(a, b) ∈ triEdges q := sourceBaseSet_subset_triEdges lt.O q (by rw [hbase]; simp)
  rw [hEq] at h1
  exact hb_not_J (mem_triEdges_mk_iff.mp h1).2.1

/-- Available sources for a triangle avoiding `E_page lt`: `Q_L ∪ (Q_>=2 \ (Q_0 ∪ Q_rep))`. -/
 noncomputable def pageAvailSources {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : Finset (Finset V) :=
  Q_L lt ∪ (repeatedSources lt \ (Q0_page lt ∪ Qrep_page lt))

 theorem pageAvailSources_subset_Q {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : pageAvailSources lt ⊆ lt.Q :=
  Finset.union_subset (Q_L_subset_Q lt)
    (Finset.sdiff_subset.trans (repeatedSources_subset_Q lt))


/-- Three-element vector indexed by `Fin 3`. -/
 def vec3 {α : Type*} (x0 x1 x2 : α) : Fin 3 → α
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2


end PageCovers

end TuzaEndToEnd

end TuzaBelowEightThirds


