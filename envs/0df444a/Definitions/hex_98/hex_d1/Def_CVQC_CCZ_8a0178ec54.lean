-- Prove2me | Definitions.hex_98.hex_d1.Def_CVQC_CCZ_8a0178ec54
-- name    : CVQC_CCZ_8a0178ec54
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:11:15.001376+00:00
-- url     : https://prove2.me/theorems/98d146f6-efdc-57de-9326-2d7593824765
-- title:
--   CCZ Native Original Bottom Node Input
-- statement:
--   - **CCZ Native Original Bottom Node Input.** The clear child product and one joint outside amplitude in the original node's passive carrier.
--   - **CCZ Native Original Frontier Pads.** The explicit terminal pad changes of a strict node preserve any packet outside the node's honest support.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalBottomNodeInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalBottomNodeInput.lean), [Lem_QSampVerif_CCZNativeOriginalFrontierPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierPads.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalBottomNodeInput.lean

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

import Definitions.hex_68.hex_d4.Def_CVQC_CCZ_66e8dcb723
import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf
import Definitions.hex_bf.hex_10.Def_CVQC_CCZ_7ae02d90e7
import Definitions.hex_62.hex_fc.Def_CVQC_CCZ_dc498d2dcb
import Definitions.hex_7d.hex_20.Def_CVQC_CCZ_d5a2bc74b8


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalBottomNodeInput


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12800

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection PauliBinary
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate1_Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → cvqcPrivate1_Word (jobs[j].resourceRows v) → ℂ

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem cvqcPrivate1_originalNodeLoadedOutside_eq
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    ((nativeUseLayerInitialEquiv v split tr _ (P.originalNodeLoadedInputBasis node member split tr x)).2).2.2 =
      (P.fullNodeBankBasis node member x).2 := by
  unfold originalNodeLoadedInputBasis
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

/-- The clear child product and one joint outside amplitude in the
original node's passive carrier. -/
def originalNodeChildrenClearInput (clear : Fin 14 → RegisterBasis v 3 → ℂ) (external : QState ambient) :
    (Fin 14 → RegisterBasis v 3) → P.OriginalNodePassiveSpectators node member → ℂ :=
  fun u r =>
    (∏ i : Fin 14, clear i (u i)) *
    external ((P.fullNodeBankBasis node member).symm (0,r.2))

/-- The arbitrary input of the first original node uses the fourteen
clear selected leaf columns and the same untouched outside factor.
All original child pads remain in the physical packet encryption. -/
def originalBottomNodeClearInput (hBottom : node.1.val+1 = depth)
    (clear : cvqcPrivate1_Columns v depth (cczGlobalJobs depth before after)) (external : QState ambient) :
    (Fin 14 → RegisterBasis v 3) → P.OriginalNodePassiveSpectators node member → ℂ :=
  P.originalNodeChildrenClearInput node member
    (fun i => P.originalCCZLeafClearColumn clear (node.childLeaf i hBottom)) external

private theorem cvqcPrivate1_originalBottomNodeOutside_at (x : Qubits ambient)
    (a : {w : Fin ambient // w ∉ Set.range (P.fullBankPlace node member)}) :
    (P.fullNodeBankBasis node member x).2 a = x a.1 := rfl

/-- The canonical fill of the current full bank leaves any outside
amplitude on the same original coordinates. -/
theorem originalNodeFullBankOutside_read (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) (x : Qubits ambient) :
    external ((P.fullNodeBankBasis node member).symm (0,(P.fullNodeBankBasis node member x).2)) = external x := by
  let B := P.fullNodeBankBasis node member
  let y := B.symm (0,(B x).2)
  have hOut := congrArg Prod.snd (B.apply_symm_apply (0,(B x).2))
  change (B y).2 = (B x).2 at hOut
  apply hAway
  intro w hw
  let a : {w : Fin ambient // w ∉ Set.range (P.fullBankPlace node member)} := ⟨w,hw⟩
  have hY := P.cvqcPrivate1_originalBottomNodeOutside_at node member y a
  have hX := P.cvqcPrivate1_originalBottomNodeOutside_at node member x a
  exact hY.symm.trans ((congrFun hOut a).trans hX)

/-- The original packet pads on a clear CCZ leaf or retained column. -/
def originalPaddedChildColumn (π : Equiv.Perm (Positions v))
    (K : RegisterKeys v 3) (clear : RegisterBasis v 3 → ℂ) (a : RegisterBasis v 3) : ℂ :=
  (∏ r : Fin 3, sign ((K r).z ⬝ᵥ (a r+(K r).x))) * clear (fun r => rawZIndex π (K r) (a r))

/-- At any original node, the physical enciphered child product and
the prepared Four auxiliaries carry the same outside factor into the
encoder. Child columns may come from either the graph or earlier
original decoder outputs. -/
theorem originalNodeChildrenCipherColumn_ofPad
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (child : Fin 14 → RegisterKeys v 3)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) :
    let η := P.originalNodeChildrenClearInput node member clear external
    let ξ u t := P.originalNodePreparedInactiveColumn node member π K order t * η u t
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
        ((∏ i : Fin 14, originalPaddedChildColumn π (child i) (clear i)
          (fun r => P.decoderPacketReport x (node.childPacket member i r))) *
          P.originalNodePostFourProduct node π K order x) * external x := by
  intro η ξ hMember x
  let E := nativeUseLayerInitialEquiv v split tr (P.OriginalNodeLoadedReference node member)
  let chart := E (P.originalNodeLoadedInputBasis node member split tr x)
  let kid (i : Fin 14) (r : Fin 3) := P.decoderPacketReport x (node.childPacket member i r)
  let phase (i : Fin 14) := ∏ r : Fin 3, sign ((child i r).z ⬝ᵥ (kid i r + (child i r).x))
  let u (i : Fin 14) (r : Fin 3) := rawZIndex π (child i r) (kid i r)
  have hη : η u (chart.2.1,chart.2.2.2) = (∏ i, clear i (u i)) * external x := by
    have hOutside := P.cvqcPrivate1_originalNodeLoadedOutside_eq node member split tr x
    change chart.2.2.2 = _ at hOutside
    change ((∏ i, clear i (u i)) * external ((P.fullNodeBankBasis node member).symm (0,chart.2.2.2))) = _
    rw [hOutside,P.originalNodeFullBankOutside_read node member external hAway x]
  have hInput := P.originalNodePostFour_arbitraryCipherColumn node member π K order split tr child b η hMember x
  change P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
    ((∏ i, phase i) * η u (chart.2.1,chart.2.2.2)) *
      P.originalNodePostFourProduct node π K order x at hInput
  change _ = ((∏ i : Fin 14, phase i * clear i (u i)) *
    P.originalNodePostFourProduct node π K order x) * external x
  rw [hInput,hη,Finset.prod_mul_distrib]
  ac_rfl

/-- On the original recorded keys the prepared auxiliary factor is
exactly the physical product of this node's selected Four roots. -/
theorem originalNodeChildrenCipherColumn_eq
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (child : Fin 14 → RegisterKeys v 3)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) :
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let π := PreparationTreeKind.reportPerm v P.π
    let order (i : Fin 14) (g : Fin 3) := P.auxNodeOriginalOrder gates reports hDigits hSlots node i g
    let η := P.originalNodeChildrenClearInput node member clear external
    let ξ u t := P.originalNodePreparedInactiveColumn node member π K order t * η u t
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
        ((∏ i : Fin 14, originalPaddedChildColumn π (child i) (clear i)
          (fun r => P.decoderPacketReport x (node.childPacket member i r))) *
          ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node j x) * external x := by
  intro K π order η ξ hMember x
  rw [P.auxRootProduct_eq_postFour gates reports hDigits hSlots node x]
  exact P.originalNodeChildrenCipherColumn_ofPad node member π K order split tr b child clear external hAway hMember x

/-- The first original encoder consumes exactly the arbitrary padded
graph leaves on its fourteen original child addresses, with all
prescribed Four supplies and the unchanged outside amplitude. -/
theorem originalBottomNodeCipherColumn_eq
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (hBottom : node.1.val+1 = depth)
    (columns clear : cvqcPrivate1_Columns v depth (cczGlobalJobs depth before after)) (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let leaf (i : Fin 14) := node.childLeaf i hBottom
    let row (i : Fin 14) := originalCCZRosterLeaf (before := before) (after := after) (leaf i)
    let child (i : Fin 14) (r : Fin 3) := P.originalPacketPad (node.childPacket member i r) hDigits
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let π := PreparationTreeKind.reportPerm v P.π
    let order (i : Fin 14) (g : Fin 3) := P.auxNodeOriginalOrder gates reports hDigits hSlots node i g
    let η := P.originalBottomNodeClearInput node member hBottom clear external
    let ξ u t := P.originalNodePreparedInactiveColumn node member π K order t * η u t
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    (∀ i, columns (row i).1 (row i).2 =
      wordPadMatrix (F.originalLeafPads (row i).1 (row i).2.val) *ᵥ clear (row i).1 (row i).2) →
    ∀ x : Qubits ambient,
      P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
        ((∏ i : Fin 14, originalCCZLeafPacketColumn columns (leaf i)
          (fun r => P.decoderPacketReport x (node.childPacket member i r))) *
          ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node j x) * external x := by
  intro F leaf row child K π order η ξ hMember hColumns x
  let kid (i : Fin 14) (r : Fin 3) := P.decoderPacketReport x (node.childPacket member i r)
  let φ (i : Fin 14) := P.originalCCZLeafClearColumn clear (leaf i)
  have hLeaf (i : Fin 14) : originalCCZLeafPacketColumn columns (leaf i) (kid i) =
      originalPaddedChildColumn π (child i) (φ i) (kid i) := by
    have hKey (r : Fin 3) : child i r = P.originalPacketPad (.inl (leaf i,r)) hDigits :=
      congrArg (fun p => P.originalPacketPad p hDigits) (node.childPacket_leaf member i r hBottom)
    have h := P.originalCCZLeafPacketColumn_padded gates reports hDigits hSlots columns clear
      (leaf i) (kid i) (hColumns i)
    dsimp only at h
    simpa only [originalPaddedChildColumn,φ,π,hKey] using h
  have hInput := P.originalNodeChildrenCipherColumn_eq node member gates reports hDigits hSlots
    split tr b child φ external hAway hMember x
  change P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
    ((∏ i : Fin 14, originalPaddedChildColumn π (child i) (φ i) (kid i)) *
      ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node j x) * external x at hInput
  change _ = ((∏ i : Fin 14, originalCCZLeafPacketColumn columns (leaf i) (kid i)) *
    ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node j x) * external x
  simpa only [hLeaf] using hInput

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierPads


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 350000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The explicit terminal pad changes of a strict node preserve any
packet outside the node's honest support. -/
theorem originalNode_liveTreePad_of_outside (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2) (seed finish : NativeCCZKeyState v)
    (hAway : ∀ a, (∀ j, cczEncoderPacket node j ≠ a) →
      (∀ i w, a ≠ originalUseBankPacket node member i w) →
      (∀ j, node.decoderInputPacket member j ≠ a) →
      (∀ g, a ≠ .inr (node,CCZNodeAuxPacket.decoderH g 1)) → P.liveTreePad digits finish a = P.liveTreePad digits seed a)
    (a : CCZTreePacket depth) (ha : a ∉ node.honestNodePackets member) :
    P.liveTreePad digits finish a = P.liveTreePad digits seed a := by
  apply hAway
  · intro j h
    exact ha (h ▸ node.encoder_mem_honestNodePackets member j)
  · intro i p h
    rw [originalUseBankPacket_eq] at h
    exact ha (h.symm ▸ node.useBank_mem_honestNodePackets member i (targetCCZLocalBank.symm p))
  · intro j h
    exact ha (h ▸ node.decoderInput_mem_honestNodePackets member j)
  · intro g h
    exact ha (h.symm ▸ node.owned_mem_honestNodePackets member (CCZNodeAuxPacket.decoderH g 1))

/-- The remaining original preparations and every unconsumed live
source keep their pads as a strict node advances the tree frontier. -/
theorem originalNode_preserves_frontier (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2) (seed finish : NativeCCZKeyState v)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (hOutside : ∀ a, a ∉ node.honestNodePackets member → P.liveTreePad digits finish a = P.liveTreePad digits seed a) :
    (∀ n : CCZTreeNode depth, (cczTreeNodeOrdinal node).val < (cczTreeNodeOrdinal n).val →
      ∀ a : CCZNodeAuxPacket, P.liveTreePad digits finish (.inr (n,a)) = P.liveTreePad digits seed (.inr (n,a))) ∧
    (∀ s ∈ cczLiveSources done, s ∉ node.childSources → ∀ r : Fin 3,
      P.liveTreePad digits finish (s.packet member r) = P.liveTreePad digits seed (s.packet member r)) := by
  refine ⟨?_,?_⟩
  · intro n hLate a
    have hne : node ≠ n := fun h => (Nat.ne_of_lt hLate) (congrArg (fun n => (cczTreeNodeOrdinal n).val) h)
    have hNode := (cczTreeNodeOrdinal node).isLt.trans_eq (cczTreeNodeOrder_length depth).symm
    have hNext := (cczTreeNodeOrdinal n).isLt.trans_eq (cczTreeNodeOrder_length depth).symm
    have hLevels := List.pairwise_iff_getElem.mp (cczTreeNodeOrder_bottomUp depth) _ _ hNode hNext hLate
    rw [cczTreeNodeOrdinal_at node,cczTreeNodeOrdinal_at n] at hLevels
    exact hOutside _ (CCZTreeNode.later_owned_not_mem member hne hLevels a)
  · intro source hLive hUnconsumed r
    have hne : source ≠ Sum.inr node := by
      intro he
      subst source
      have hPast := (mem_cczLiveSources.mp hLive).1
      exact ((List.pairwise_append.mp (hOrder ▸ (cczTreeNodeOrder_pairwise (depth := depth)))).2.2
        node hPast node (by simp)).1 rfl
    exact hOutside _ (CCZTreeNode.magicSource_off_node member hne hUnconsumed r)

/-- Control cells for distinct absolute nodes belong to disjoint ranges. -/
theorem originalNode_controlIndex_ne {old next : ℕ} (h : old ≠ next) (i j : Fin 14) (g h' : Fin 3) :
    NativeCCZVerifierState.controlIndex old i g ≠ NativeCCZVerifierState.controlIndex next j h' := by
  unfold NativeCCZVerifierState.controlIndex
  have hi := ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)).isLt
  have hj := ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (j,h')).isLt
  omega

/-- A strict node's control isolation preserves the complete member
choice of any other absolute node, including nodes in other trees. -/
theorem originalNode_otherMembers_eq (seed finish : NativeCCZKeyState v) (abs first : ℕ)
    (hControl : ∀ a, (∀ i g, a ≠ NativeCCZVerifierState.controlIndex abs i g) → finish.controls[a]? = seed.controls[a]?)
    (node : CCZTreeNode depth) (hNe : first+(cczTreeNodeOrdinal node).val ≠ abs) :
    cczStateMembers first finish.verifierState node = cczStateMembers first seed.verifierState node := by
  funext i g
  exact congrArg (fun word : Option Str => (word.getD []).getD 1 false)
    (hControl _ (fun j h => originalNode_controlIndex_ne hNe i j g h))

/-- Along the actual padded node trajectory, every external pad slot
and every other node's control cell retain their starting value. -/
theorem originalNodePath_preserves_outside {nodes : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (node : CCZTreeNode depth) (first : ℕ) (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (raw : Fin cczDistillationNodeRounds → Str) (state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
    (hValid : (state 0).Valid ambient nodes)
    (hAdvance : ∀ k, P.roundAdvance split tracks node first π orders digits k (raw k) (state k.castSucc) = some (state k.succ))
    (j : Fin (cczDistillationNodeRounds+1)) :
    (state j).Valid ambient nodes ∧
    (∀ w : Fin ambient, w ∉ Set.range P.place → (state j).pads[w.val]? = (state 0).pads[w.val]?) ∧
    (∀ a, (∀ i g, a ≠ NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g) →
      (state j).controls[a]? = (state 0).controls[a]?) := by
  induction j using Fin.induction with
  | zero => exact ⟨hValid,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ k ih =>
    have hNext : (state k.succ).Valid ambient nodes :=
      P.roundAdvance_valid split tracks node first π orders digits k (raw k) ih.1 (by rw [hAdvance k]; simp)
    obtain ⟨hOutside,hOutsideControls⟩ := P.roundAdvance_preserves_otherRoots split tracks node first π orders digits k (raw k)
      (state k.castSucc) (state k.succ) ih.1.1 (hAdvance k)
    exact ⟨hNext,fun w hw => (hOutside w hw).trans (ih.2.1 w hw),
      fun a ha => (hOutsideControls a (fun i g => (ha i g).symm)).trans (ih.2.2 a ha)⟩

/-- External physical pad-slot preservation protects the typed live
pad of every packet on a disjoint accepted CCZ chart. -/
theorem originalNode_otherRoot_liveTreePad {before' after' : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout v depth ambient before' after') (hDisjoint : Disjoint (Set.range P.place) (Set.range Q.place))
    (digits : ∀ w ∈ Q.keys, w.length ≤ 2) (seed finish : NativeCCZKeyState v)
    (hOutside : ∀ w : Fin ambient, w ∉ Set.range P.place → finish.pads[w.val]? = seed.pads[w.val]?)
    (a : CCZTreePacket depth) : Q.liveTreePad digits finish a = Q.liveTreePad digits seed a := by
  let p : Fin (3*7^v) := ⟨0,by positivity⟩
  have hNot : Q.place (a,p) ∉ Set.range P.place := fun h => Set.disjoint_left.mp hDisjoint h ⟨(a,p),rfl⟩
  unfold liveTreePad
  rw [hOutside _ hNot]

/-- Before Section 10 writes the pad table, each live lookup uses the
packet's original authenticated preparation key. -/
theorem originalTree_initialLivePad (digits : ∀ w ∈ P.keys, w.length ≤ 2) (nodes : ℕ) (a : CCZTreePacket depth) :
    P.liveTreePad digits (NativeCCZKeyState.initial ambient nodes) a = P.originalPacketPad a digits := by
  unfold liveTreePad NativeCCZKeyState.initial
  simp only [List.getElem?_replicate,Fin.isLt,if_pos,Option.getD_some,Option.getD_none]

/-- The original controller starts with every in-range private control
cell empty and fills it only at the corresponding native node. -/
theorem originalNode_initialControl (wires nodes abs : ℕ) (hAbs : abs < nodes) (i : Fin 14) (g : Fin 3) :
    (NativeCCZKeyState.initial (v := v) wires nodes).controls[NativeCCZVerifierState.controlIndex abs i g]? = some [] := by
  simp only [NativeCCZKeyState.initial,List.getElem?_replicate,if_pos (NativeCCZVerifierState.controlIndex_lt hAbs i g)]

/-- Each child of the next node has the pad of its current unconsumed
source in the original bottom-up frontier. -/
theorem originalNode_childPads_of_frontier (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2) (seed : NativeCCZKeyState v) (keys : MagicSource depth → RegisterKeys v 3)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (hLive : ∀ s ∈ cczLiveSources done, ∀ r : Fin 3, P.liveTreePad digits seed (s.packet member r) = keys s r)
    (i : Fin 14) (r : Fin 3) : P.liveTreePad digits seed (node.childPacket member i r) = keys (node.childSource i) r := by
  rw [← node.childSource_packet member i r]
  exact hLive _ (cczLiveSources_contains_children hOrder (CCZTreeNode.mem_childSources.mpr ⟨i,rfl⟩)) r

/-- The next live pad table contains the retained output and every
unconsumed former input, all at their original physical addresses. -/
theorem originalNode_updates_live_frontier (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2) (seed finish : NativeCCZKeyState v) (keys : MagicSource depth → RegisterKeys v 3)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (hLive : ∀ s ∈ cczLiveSources done, ∀ r : Fin 3, P.liveTreePad digits seed (s.packet member r) = keys s r)
    (hKept : ∀ r : Fin 3, P.liveTreePad digits finish (node.retainedPacket member r) = keys (.inr node) r)
    (hOutside : ∀ a, a ∉ node.honestNodePackets member → P.liveTreePad digits finish a = P.liveTreePad digits seed a) :
    ∀ s ∈ cczLiveSources (done ++ [node]), ∀ r : Fin 3, P.liveTreePad digits finish (s.packet member r) = keys s r := by
  intro s hs r
  rw [cczLiveSources_next hOrder,Finset.mem_insert,Finset.mem_sdiff] at hs
  rcases hs with rfl | ⟨hEarlier,hUnconsumed⟩
  · exact hKept r
  · exact ((P.originalNode_preserves_frontier node member digits seed finish hOrder hOutside).2 s hEarlier hUnconsumed r).trans
      (hLive s hEarlier r)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


