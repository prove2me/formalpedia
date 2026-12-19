-- Prove2me | Definitions.hex_6e.hex_60.Def_CVQC_CCZ_4ac5ec77d4
-- name    : CVQC_CCZ_4ac5ec77d4
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:18:52.921692+00:00
-- url     : https://prove2.me/theorems/6e60ec87-081a-5297-a07b-fa92e7a6272d
-- title:
--   CCZ Native Original Frontier Wire Chart
-- statement:
--   - **CCZ Native Original Frontier Wire Chart.** The literal placed wires of any subset of original tree packets.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierWireChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierWireChart.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierWireChart.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_42.hex_17.Def_CVQC_CCZ_b23fb2b775
import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf
import Definitions.hex_c0.hex_75.Def_CVQC_CCZ_14aa5aeb80



set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 8300
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The literal placed wires of any subset of original tree packets. -/
def originalCCZPacketWires (S : Set (CCZTreePacket depth)) : Set (Fin ambient) :=
  { j | ∃ a ∈ S, ∃ u, P.place (a,u) = j }

private theorem originalCCZPacketWires_union (S T : Set (CCZTreePacket depth)) :
    P.originalCCZPacketWires (S ∪ T) = P.originalCCZPacketWires S ∪ P.originalCCZPacketWires T := by
  ext j
  constructor
  · rintro ⟨a,ha,u,h⟩
    exact ha.elim (fun ha => Or.inl ⟨a,ha,u,h⟩) (fun ha => Or.inr ⟨a,ha,u,h⟩)
  · rintro (⟨a,ha,u,h⟩|⟨a,ha,u,h⟩)
    · exact ⟨a,Or.inl ha,u,h⟩
    · exact ⟨a,Or.inr ha,u,h⟩

private theorem originalCCZPacketWires_disjoint {S T : Set (CCZTreePacket depth)} (hST : Disjoint S T) :
    Disjoint (P.originalCCZPacketWires S) (P.originalCCZPacketWires T) := by
  rw [Set.disjoint_left] at hST ⊢
  rintro j ⟨a,ha,u,hj⟩ ⟨b,hb,w,he⟩
  have hab : a = b := congrArg Prod.fst (P.place.injective (hj.trans he.symm))
  rw [← hab] at hb
  exact hST ha hb

/-- Enumerate the exact current packet set and carry every complementary
ambient direction in the actual original physical basis. -/
noncomputable def originalCCZPacketPlace (S : Set (CCZTreePacket depth)) :
    Fin (Fintype.card S) × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets ((Fintype.equivFin S).symm.toEmbedding.trans (Function.Embedding.subtype S)) P.place

theorem originalCCZPacketPlace_range (S : Set (CCZTreePacket depth)) :
    Set.range (P.originalCCZPacketPlace S) = P.originalCCZPacketWires S := by
  ext j
  constructor
  · rintro ⟨⟨a,u⟩,h⟩
    exact ⟨((Fintype.equivFin S).symm a).1,((Fintype.equivFin S).symm a).2,u,h⟩
  · rintro ⟨a,ha,u,he⟩
    let b := Fintype.equivFin S ⟨a,ha⟩
    refine ⟨(b,u),?_⟩
    change P.place (((Fintype.equivFin S).symm b).1,u) = j
    rw [show (Fintype.equivFin S).symm b = ⟨a,ha⟩ from (Fintype.equivFin S).symm_apply_apply _]
    exact he

/-- The actual next frontier chart contains the literal complete node
basis as one disjoint component and the same original outside live wires. -/
theorem originalCCZFrontierWireChart_cut (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    let outside := P.originalCCZPacketWires (originalCCZOutsidePackets member done future node)
    Set.range (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future))) =
      Set.range (P.fullBankPlace node member) ∪ outside ∧
      Disjoint outside (Set.range (P.fullBankPlace node member)) := by
  intro outside
  have hBank : P.originalCCZPacketWires (node.honestNodePackets member) =
      Set.range (P.fullBankPlace node member) := by
    rw [P.fullBankPlace_range]
    ext j
    constructor
    · rintro ⟨a,ha,u,h⟩
      exact ⟨a,u,ha,h⟩
    · rintro ⟨a,u,ha,h⟩
      exact ⟨a,ha,u,h⟩
  refine ⟨?_,?_⟩
  · rw [P.originalCCZPacketPlace_range,originalCCZFrontierPackets_cut member hOrder,
      P.originalCCZPacketWires_union,hBank]
  · rw [← hBank]
    exact P.originalCCZPacketWires_disjoint (originalCCZOutsidePackets_disjoint member hOrder)

/-- The active chart after the original node has exactly its retained
parent wires and the unchanged outside active wires. -/
theorem originalCCZFrontierWireChart_next (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    Set.range (P.originalCCZPacketPlace (originalCCZFrontierPackets member (done ++ [node]) future)) =
      Set.range (P.originalNodeDecoderActivePlace node member) ∪
        P.originalCCZPacketWires (originalCCZOutsidePackets member done future node) := by
  rw [P.originalCCZPacketPlace_range,originalCCZFrontierPackets_next member hOrder,P.originalCCZPacketWires_union]
  congr 1
  ext j
  constructor
  · rintro ⟨a,⟨r,rfl⟩,u,h⟩
    exact ⟨(r,u),(P.originalNodeDecoderActivePlace_at node member r u).trans h⟩
  · rintro ⟨⟨r,u⟩,h⟩
    exact ⟨node.retainedPacket member r,⟨r,rfl⟩,u,(P.originalNodeDecoderActivePlace_at node member r u).symm.trans h⟩

/-- Neither an old syndrome word nor an unused prepared alternative
can be part of the next original live frontier. -/
theorem originalCCZFrontierWireChart_retiredOutside (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    ∀ a ∈ node.retiredNodePackets member, ∀ u,
      P.place (a,u) ∉ Set.range
        (P.originalCCZPacketPlace (originalCCZFrontierPackets member (done ++ [node]) future)) := by
  intro a ha u
  rw [P.originalCCZPacketPlace_range,originalCCZFrontierPackets_next member hOrder]
  rintro ⟨b,hb,w,he⟩
  have e : b = a := congrArg Prod.fst (P.place.injective he)
  subst b
  rcases hb with hb|hb
  · exact ha.2 hb
  · exact (Set.disjoint_left.mp (originalCCZOutsidePackets_disjoint member hOrder)) hb ha.1

/-- The later live coordinates are a literal subset of the prior live
coordinates. The only new source label uses prepared physical wires
already present inside the completed original node. -/
theorem originalCCZFrontierWireChart_nextSubset (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    Set.range (P.originalCCZPacketPlace (originalCCZFrontierPackets member (done ++ [node]) future)) ⊆
      Set.range (P.originalCCZPacketPlace (originalCCZFrontierPackets member done (node :: future))) := by
  refine Set.Subset.trans ?_ (Set.Subset.refl _)
  rw [P.originalCCZPacketPlace_range,P.originalCCZPacketPlace_range,
    originalCCZFrontierPackets_next member hOrder,originalCCZFrontierPackets_cut member hOrder]
  rintro j ⟨a,ha,u,hj⟩
  refine ⟨a,?_,u,hj⟩
  rcases ha with ⟨r,rfl⟩|ha
  · exact Or.inl (Or.inl ⟨_,rfl⟩)
  · exact Or.inr ha

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


