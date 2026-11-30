-- Prove2me | Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
-- name    : HardSphereForkPackingCoordinates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:47:58.643791+00:00
-- url     : https://prove2.me/theorems/c6df7a0c-15e4-53c6-989d-376b2c0ea65e
-- title:
--   Hard Sphere Fork Packing Coordinates
-- statement:
--   Definitions and structural lemmas for Hard Sphere Fork Packing Coordinates, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_11.hex_d9.Thm_HsVirial_hardSphereTreeParentEdgeFinset_eq
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset


set_option autoImplicit true
namespace HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
noncomputable def hardSphereTreeEdgeIndex {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (e : Sym2 (Fin k)) (he : e ∈ T) : Fin (k - 1) := by
  classical
  have he' : e ∈ hardSphereTreeParentEdgeFinset hT := by
    rw [hardSphereTreeParentEdgeFinset_eq hT]
    exact he
  exact (Finset.mem_image.mp he').choose
lemma hardSphereTreeParentEdge_hardSphereTreeEdgeIndex {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (e : Sym2 (Fin k)) (he : e ∈ T) :
    hardSphereTreeParentEdge hT (hardSphereTreeEdgeIndex hT e he) = e := by
  classical
  unfold hardSphereTreeEdgeIndex
  have he' : e ∈ hardSphereTreeParentEdgeFinset hT := by
    rw [hardSphereTreeParentEdgeFinset_eq hT]
    exact he
  exact (Finset.mem_image.mp he').choose_spec.2
def hardSphereForkMemberVertex {k : Nat}
    (f : HardSphereForkTriple k) (j : Fin 2) : Fin k :=
  if j = 0 then f.2.1 else f.2.2
def hardSphereForkMemberEdge {k : Nat}
    (f : HardSphereForkTriple k) (j : Fin 2) : Sym2 (Fin k) :=
  if j = 0 then s(f.1, f.2.1) else s(f.1, f.2.2)
lemma hardSphereForkMemberEdge_mem {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P)
    {f : HardSphereForkTriple k} (hf : f ∈ P) (j : Fin 2) :
    hardSphereForkMemberEdge f j ∈ T := by
  fin_cases j
  · simpa [hardSphereForkMemberEdge] using (hP.1 f hf).2.2.1
  · simpa [hardSphereForkMemberEdge] using (hP.1 f hf).2.2.2
noncomputable def hardSphereForkMemberIndex {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (f : HardSphereForkTriple k) (j : Fin 2)
    (he : hardSphereForkMemberEdge f j ∈ T) : Fin (k - 1) :=
  hardSphereTreeEdgeIndex hT _ he
lemma hardSphereTreeParentEdge_hardSphereForkMemberIndex {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (f : HardSphereForkTriple k) (j : Fin 2)
    (he : hardSphereForkMemberEdge f j ∈ T) :
    hardSphereTreeParentEdge hT
        (hardSphereForkMemberIndex hT f j he) =
      hardSphereForkMemberEdge f j := by
  exact hardSphereTreeParentEdge_hardSphereTreeEdgeIndex hT _ he
noncomputable def hardSphereForkMemberReversed {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (f : HardSphereForkTriple k) (j : Fin 2)
    (he : hardSphereForkMemberEdge f j ∈ T) : Bool :=
  decide (hardSphereTreeParent hT
      (hardSphereForkMemberIndex hT f j he) ≠ f.1)
noncomputable def hardSphereForkPackingMemberIndex {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    P × Fin 2 → Fin (k - 1) :=
  fun z => hardSphereForkMemberIndex hT z.1.1 z.2
    (hardSphereForkMemberEdge_mem hP z.1.2 z.2)
lemma hardSphereForkPackingMemberIndex_injective {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    {hT : T ∈ treeUniverse (V := Fin k)}
    (hP : hardSphereForkPacking T P) :
    Function.Injective (hardSphereForkPackingMemberIndex hT hP) := by
  classical
  rintro ⟨⟨f, hf⟩, j⟩ ⟨⟨g, hg⟩, l⟩ hidx
  have hedge : hardSphereForkMemberEdge f j =
      hardSphereForkMemberEdge g l := by
    have h := congrArg (hardSphereTreeParentEdge hT) hidx
    dsimp [hardSphereForkPackingMemberIndex] at h
    rw [hardSphereTreeParentEdge_hardSphereForkMemberIndex,
      hardSphereTreeParentEdge_hardSphereForkMemberIndex] at h
    exact h
  by_cases hfg : f = g
  · subst g
    have hfork := hP.1 f hf
    apply Prod.ext
    · rfl
    · fin_cases j <;> fin_cases l
      · rfl
      · exfalso
        rcases (Sym2.eq_iff.mp hedge) with h | h
        · exact (ne_of_lt hfork.2.1) h.2
        · exact (ne_of_gt hfork.1) h.2
      · exfalso
        rcases (Sym2.eq_iff.mp hedge) with h | h
        · exact (ne_of_gt hfork.2.1) h.2
        · exact (ne_of_lt hfork.1) h.1
      · rfl
  · exfalso
    have hnot : f.1 ∉ (hardSphereForkSupport g : Set (Fin k)) := by
      intro hmem
      exact hP.2 f hf g hg hfg f.1
        (by simp [hardSphereForkSupport]) hmem
    fin_cases j <;> fin_cases l
    all_goals
      rcases (Sym2.eq_iff.mp hedge) with h | h
      · exact hnot (by simp [hardSphereForkSupport, h.1])
      · exact hnot (by simp [hardSphereForkSupport, h.1])
noncomputable def hardSphereForkPackingMemberIndexFin {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
  (hP : hardSphereForkPacking T P) :
    (Fin P.card × Fin 2) → Fin (k - 1) :=
  fun z => hardSphereForkPackingMemberIndex hT hP
    (P.equivFin.symm z.1, z.2)
noncomputable def hardSphereForkPackingMemberReversed {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (i : Fin P.card) (j : Fin 2) : Bool :=
  hardSphereForkMemberReversed hT (P.equivFin.symm i) j
    (hardSphereForkMemberEdge_mem hP (P.equivFin.symm i).property j)
lemma hardSphereForkPackingMemberIndexFin_injective {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    {hT : T ∈ treeUniverse (V := Fin k)}
    (hP : hardSphereForkPacking T P) :
    Function.Injective (hardSphereForkPackingMemberIndexFin hT hP) := by
  intro z w h
  change hardSphereForkPackingMemberIndex hT hP
      (P.equivFin.symm z.1, z.2) =
    hardSphereForkPackingMemberIndex hT hP
      (P.equivFin.symm w.1, w.2) at h
  have h' := hardSphereForkPackingMemberIndex_injective (hT := hT) hP h
  apply Prod.ext
  · simpa using congrArg P.equivFin (congrArg Prod.fst h')
  · simpa using congrArg Prod.snd h'
noncomputable def hardSphereForkPackingFlatMemberIndex {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    Fin (P.card * 2) → Fin (k - 1) :=
  fun z => hardSphereForkPackingMemberIndexFin hT hP
    ((@finProdFinEquiv P.card 2).symm z)
lemma hardSphereForkPackingFlatMemberIndex_injective {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    {hT : T ∈ treeUniverse (V := Fin k)}
    (hP : hardSphereForkPacking T P) :
    Function.Injective (hardSphereForkPackingFlatMemberIndex hT hP) := by
  intro z w h
  change hardSphereForkPackingMemberIndexFin hT hP
      ((@finProdFinEquiv P.card 2).symm z) =
    hardSphereForkPackingMemberIndexFin hT hP
      ((@finProdFinEquiv P.card 2).symm w) at h
  have h' := hardSphereForkPackingMemberIndexFin_injective (hT := hT) hP h
  exact (@finProdFinEquiv P.card 2).symm.injective h'
noncomputable def hardSphereForkPackingSelectedIndices {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) : Finset (Fin (k - 1)) :=
  (Finset.univ : Finset (Fin (P.card * 2))).image
    (hardSphereForkPackingFlatMemberIndex hT hP)
noncomputable def hardSphereForkPackingSelectedEquiv {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    Fin (P.card * 2) ≃ hardSphereForkPackingSelectedIndices hT hP := by
  let g := hardSphereForkPackingFlatMemberIndex hT hP
  apply Equiv.ofBijective
    (fun i => ⟨g i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  constructor
  · intro i j hij
    apply hardSphereForkPackingFlatMemberIndex_injective (hT := hT) hP
    exact congrArg Subtype.val hij
  · intro x
    rcases Finset.mem_image.mp x.property with ⟨i, hi, hix⟩
    refine ⟨i, ?_⟩
    exact Subtype.ext hix
noncomputable def hardSphereForkPackingComplementCard {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) : Nat :=
  Fintype.card {i : Fin (k - 1) //
    i ∉ hardSphereForkPackingSelectedIndices hT hP}
noncomputable def hardSphereForkPackingIndexEquiv {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP) ≃
      Fin (k - 1) := by
  let S := hardSphereForkPackingSelectedIndices hT hP
  let C := {i : Fin (k - 1) // i ∉ S}
  let eSelected : Fin (P.card * 2) ≃ S :=
    hardSphereForkPackingSelectedEquiv hT hP
  let eComplement : Fin (hardSphereForkPackingComplementCard hT hP) ≃ C :=
    (Fintype.equivFin C).symm
  let eSum : Fin (P.card * 2) ⊕
      Fin (hardSphereForkPackingComplementCard hT hP) ≃ Fin (k - 1) :=
    (eSelected.sumCongr eComplement).trans
      (Equiv.sumCompl (fun i : Fin (k - 1) => i ∈ S))
  exact (@finSumFinEquiv (P.card * 2)
      (hardSphereForkPackingComplementCard hT hP)).symm.trans eSum
noncomputable def hardSphereForkPackingRawBlockMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    HardSphereConfiguration k 3 →
      ((Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3)) :=
  (hardSphereReindexedBlockCoordinateEquiv
    (hardSphereForkPackingIndexEquiv hT hP)) ∘
    (hardSphereTreeDifferencePositionMap hT)
def hardSphereApplyReversal (reverse : Bool) (x : HSPosition 3) : HSPosition 3 :=
  if reverse then -x else x
noncomputable def hardSphereForkPackingFlatReversed {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
  (i : Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP)) : Bool :=
  if hi : i.val < P.card * 2 then
    let ij := (@finProdFinEquiv P.card 2).symm ⟨i.val, hi⟩
    hardSphereForkPackingMemberReversed hT hP ij.1 ij.2
  else
    false
noncomputable def hardSphereForkPackingFlatSignMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    (Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP) → HSPosition 3) →
      (Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP) → HSPosition 3) :=
  fun x i => hardSphereApplyReversal (hardSphereForkPackingFlatReversed hT hP i) (x i)
noncomputable def hardSphereForkPackingSignedBlockMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    ((Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3)) →
      ((Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3)) :=
  (hardSphereBlockCoordinateEquiv P.card
    (hardSphereForkPackingComplementCard hT hP)) ∘
    (hardSphereForkPackingFlatSignMap hT hP) ∘
    (hardSphereBlockCoordinateEquiv P.card
      (hardSphereForkPackingComplementCard hT hP)).symm
noncomputable def hardSphereForkPackingBlockMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    HardSphereConfiguration k 3 →
      ((Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3)) :=
  (hardSphereForkPackingSignedBlockMap hT hP) ∘
    (hardSphereForkPackingRawBlockMap hT hP)
end
end HsVirial


