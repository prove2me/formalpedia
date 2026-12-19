-- Prove2me | Definitions.hex_39.hex_d4.Def_CVQC_CCZ_cffb156991
-- name    : CVQC_CCZ_cffb156991
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:04:42.122562+00:00
-- url     : https://prove2.me/theorems/39d40482-01bb-56ea-b99a-a6ef1a91a8d4
-- title:
--   CCZ Native Original Strict Trajectory
-- statement:
--   - **CCZ Native Original Strict Trajectory.** Run an accepted original raw node record on its strict padded public trajectory. Every literal command sees precisely this carried key state.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalStrictTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalStrictTrajectory.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalStrictTrajectory.lean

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
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab
import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf



set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeEvalProgram TrapCode CCZInjection Distillation

attribute [local irreducible] originalNodeDecodedCandidates originalUseDecodedCandidate

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem serializedPaddedNodeReport {reports : ℕ} (raw : OriginalNodeRecords v)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (k : Fin cczDistillationNodeRounds) :
    List.ofFn (originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell k) =
      match cczDistillationRoundAt k with
      | .outerEncoder => List.ofFn (0 : Qubits reports)
      | .use i s => List.ofFn (paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (raw.1 i s)))
      | .syndrome => List.ofFn (paddedOutcome hSyndrome ((nativeSyndromeRawEquiv v).symm raw.2.1))
      | .outerDecoder => List.ofFn (0 : Qubits reports)
      | .decoderH g => List.ofFn (paddedOutcome hBell ((nativeSingleBellRawEquiv v).symm (raw.2.2 g))) := by
  unfold originalNodePaddedReply
  cases cczDistillationRoundAt k <;> rfl

structure OriginalNodeLiteralInputs (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (scalar : ℂ)
    (decoded : Fin 14 → UseDecodedRecord) where
  use : ∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i)
  members : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i)
  syndrome : zeroSyndromeAccepted v π
    (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tracks π K child decoded))) raw.2.1
  decoder : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
    (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
      (originalNodeSyndromeKeys node member split tracks π K child decoded)))) 11 = some (final,scalar)

private theorem originalNodeReplay_padded {reports nodes : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 14 → Fin 3 → Bool)
    (hOrder : ∀ i g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order i g)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (child : Fin 14 → RegisterKeys v 3) (seed : NativeCCZKeyState v)
    (hValid : seed.Valid ambient nodes)
    (hChild : ∀ i r, P.liveTreePad digits seed (node.childPacket member i r) = child i r)
    (hFresh : ∀ p, P.liveTreePad digits seed (.inr (node,p)) = P.originalPacketPad (.inr (node,p)) digits)
    (hCells : ∀ (i : Fin 14) (g : Fin 3),
      seed.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some [])
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first seed.verifierState u = member u)
    (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (scalar : ℂ) :
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) digits
    let replies := originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell
    ∀ (decoded : Fin 14 → UseDecodedRecord),
      let syndrome := originalNodeSyndromeKeys node member split tracks π K child decoded
      (∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i)) →
      (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i)) →
      zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys syndrome)) raw.2.1 →
      decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
        (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndrome))) 11 = some (final,scalar) →
    Nonempty (P.HonestCCZNodeLiteralPath node member first digits (P.roundAdvance split tracks node first π orders digits)
      (fun k => List.ofFn (replies k)) seed final) := by
  intro K replies decoded syndrome hUseDecode hOrders hSyn hDecode
  let rawEncoder := List.ofFn (0 : Qubits reports)
  let rawSyn := List.ofFn (paddedOutcome hSyndrome ((nativeSyndromeRawEquiv v).symm raw.2.1))
  let rawH (g : Fin 11) := List.ofFn (paddedOutcome hBell ((nativeSingleBellRawEquiv v).symm (raw.2.2 g)))
  have hRawSyn : 36*(3*7^v) ≤ rawSyn.length := by rw [List.length_ofFn]; exact hSyndrome
  have hSynWord : syndromeRawPackets (fun i => rawSyn.getD i.val false) = raw.2.1 := by
    rw [originalPaddedReply_prefix]
    exact (nativeSyndromeRawEquiv v).apply_symm_apply raw.2.1
  have hRawH (g : Fin 11) : 2*(3*7^v) ≤ (rawH g).length := by rw [List.length_ofFn]; exact hBell
  have hHWord (g : Fin 11) : nativeBellRawPair (pairs := 1) (fun i => (rawH g).getD i.val false) 0 = raw.2.2 g := by
    rw [originalPaddedReply_prefix]
    exact (nativeSingleBellRawEquiv v).apply_symm_apply (raw.2.2 g)
  have hReplay := P.literalNodeReplay_honest node member first hNode digits split tracks π orders order hOrder raw.1 hUse child decoded seed
      hValid hChild hFresh hCells hEarlier hOrders rawEncoder rawSyn rawEncoder rawH raw.2.1 hRawSyn hSynWord
      raw.2.2 hRawH hHWord final scalar hUseDecode hSyn hDecode
  let nativeReplies (k : Fin cczDistillationNodeRounds) := match cczDistillationRoundAt k with
    | .outerEncoder => rawEncoder
    | .use i s => List.ofFn (paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (raw.1 i s)))
    | .syndrome => rawSyn
    | .outerDecoder => rawEncoder
    | .decoderH g => rawH g
  have hWords : (fun k => List.ofFn (replies k)) = nativeReplies :=
    funext (serializedPaddedNodeReport raw hUse hSyndrome hBell)
  have hNative : Nonempty (P.HonestCCZNodeLiteralPath node member first digits (P.roundAdvance split tracks node first π orders digits)
      nativeReplies seed final) := hReplay
  exact hWords.symm ▸ hNative

/-- Run an accepted original raw node record on its strict padded public
trajectory. Every literal command sees precisely this carried key state. -/
theorem originalStrictNode_keyPath {reports nodes : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 14 → Fin 3 → Bool)
    (hOrder : ∀ i g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order i g)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (child : Fin 14 → RegisterKeys v 3) (seed : NativeCCZKeyState v)
    (hValid : seed.Valid ambient nodes)
    (hChild : ∀ i r, P.liveTreePad digits seed (node.childPacket member i r) = child i r)
    (hFresh : ∀ p, P.liveTreePad digits seed (.inr (node,p)) = P.originalPacketPad (.inr (node,p)) digits)
    (hCells : ∀ (i : Fin 14) (g : Fin 3),
      seed.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some [])
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first seed.verifierState u = member u)
    (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (scalar : ℂ) :
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) digits
    let replies := originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    Nonempty (OriginalNodeLiteralInputs node member split tracks π order K child raw final scalar decoded) →
    Nonempty (P.HonestCCZNodeLiteralPath node member first digits (P.roundAdvance split tracks node first π orders digits)
      (fun k => List.ofFn (replies k)) seed final) := by
  intro K replies decoded hData
  let data := Classical.choice hData
  exact P.originalNodeReplay_padded node member first hNode digits split tracks π orders order hOrder hUse hSyndrome hBell
    child seed hValid hChild hFresh hCells hEarlier raw final scalar decoded data.use data.members data.syndrome data.decoder

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


