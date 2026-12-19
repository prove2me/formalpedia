-- Prove2me | Definitions.hex_b2.hex_8c.Def_CVQC_CCZ_6ecc493346
-- name    : CVQC_CCZ_6ecc493346
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:59:13.496685+00:00
-- url     : https://prove2.me/theorems/b28c46bd-209d-56a1-b9dd-cdd650c36413
-- title:
--   CCZ Native Original Use Reverse
-- statement:
--   - **CCZ Native Original Use Reverse.** Each completed original invocation recovers the exact strict decoded native record on its actual clipped replies. The corresponding relative boundary has precisely its physical live keys and selections.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalUseReverse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseReverse.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseReverse.lean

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

import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf
import Definitions.hex_a5.hex_7e.Def_CVQC_TargetCircuit_2b92a64753
import Definitions.hex_be.hex_63.Def_CVQC_TargetCircuit_3e7c6d6bbd



set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9300
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}

/-- Each completed original invocation recovers the exact strict
decoded native record on its actual clipped replies. The corresponding
relative boundary has precisely its physical live keys and selections. -/
theorem literalUseReplay_recoverDecoded (P : CCZGlobalPreparationLayout v depth ambient before after)
    {base height nodes : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (origin : Fin 6 → NativeRosterKeyOrigin v roster)
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (i : Fin 14) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (hG : G.place = P.relativeUseGeometryPlace node fixed i)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hOriginal : ∀ p : Fin 6 ⊕ TargetCCZAuxPacket, nativeCCZFallbackPad (Sum.elim origin R.keyOrigin p) =
      P.originalPacketPad (node.resolveUseAddress fixed i (nodeUseRelativeRole i p)) hDigits)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 3 → Bool)
    (hOrder : ∀ g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order g)
    (reply : Fin 10 → Str) (keys : RegisterKeys v 6)
    (S : Fin 11 → NativeCCZKeyState v) (hValid : ∀ j, (S j).Valid ambient nodes)
    (hSeed : RelativeNativeUsePads G origin (S 0) (targetCCZInitialKeyState G.incomingPlace keys))
    (hCells : ∀ g : Fin 3, (S 0).controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? =
      (targetCCZInitialKeyState G.incomingPlace keys).controls[g.val]?)
    (hInputs : ∀ (s : Fin 10) r, node.useInputPacket (cczStateMembers first (S s.castSucc).verifierState) i r =
      node.useInputPacket fixed i r)
    (hSteps : ∀ s : Fin 10, P.roundAdvance split tracks node first π orders hDigits (useNodeRound i s) (reply s)
      (S s.castSucc) = some (S s.succ)) :
    let raw := targetCCZClippedBankReports v reply
    (∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (reply s).length) ∧
      ∃ (decoded : UseDecodedRecord) (last : NativeCCZKeyState v),
        let chosen := orderedNativeUseMembers (useDecodedBit decoded.2.2) order
        let pads := targetCCZSelectedOriginalPads G origin tracks chosen keys
        decodeNativeUse split tracks π (originalNativeUseAux pads) (originalNativeUseKeys pads) (useBankRawRecord raw) = some decoded ∧
          RelativeNativeUsePads G origin (S 10) last ∧
          cczStateMembers first (S 10).verifierState node i = chosen ∧
          (targetCCZNativeWorkingKeys G origin last chosen 10 =
            nativeUseBoundaryWorkingKeys split tracks π pads decoded 10) ∧
          (∀ j < ambient, j ∉ Set.range (relativeSlot G) → (S 10).pads[j]? = (S 0).pads[j]?) ∧
          ∀ j, (∀ g, j ≠ NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g) →
            (S 10).controls[j]? = (S 0).controls[j]? := by
  intro raw
  let t := targetCCZInitialKeyState G.incomingPlace keys
  let actual (j : ℕ) := if h : j < 10 then reply ⟨j,h⟩ else []
  let advance (s : Option (NativeCCZKeyState v)) (j : ℕ) :=
    s.bind (targetCCZNativeAdvance G origin split tracks π order j (actual j))
  let replay (j : ℕ) := (List.range j).foldl advance (some t)
  let cell (g : Fin 3) := NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g
  have hStart : t.Valid ambient 1 := NativeCCZKeyState.writePads_valid (NativeCCZKeyState.initial_valid ambient 1) _ keys
  have hAt (j : Fin 11) : ∃ z, replay j = some z ∧ z.Valid ambient 1 ∧ RelativeNativeUsePads G origin (S j) z ∧
      (∀ g : Fin 3, (S j).controls[cell g]? = z.controls[g.val]?) ∧
      (∀ k < ambient, k ∉ Set.range (relativeSlot G) → (S j).pads[k]? = (S 0).pads[k]?) ∧
      ∀ k, (∀ g, k ≠ cell g) → (S j).controls[k]? = (S 0).controls[k]? := by
    induction j using Fin.induction with
    | zero => exact ⟨t,rfl,hStart,hSeed,hCells,fun _ _ _ => rfl,fun _ _ => rfl⟩
    | succ s ih =>
      obtain ⟨z,hz,hzValid,hzPad,hzCell,hzAway,hzOther⟩ := ih
      have hCapacity (g : Fin 3) : cell g < (S s.castSucc).controls.length := by
        rw [(hValid s.castSucc).2.1]
        exact NativeCCZVerifierState.controlIndex_lt hNode i g
      have hzCapacity : 3 ≤ z.controls.length := by rw [hzValid.2.1]; decide
      obtain ⟨next,hNext,hPad,hCell,hAway,hOther⟩ := P.roundAdvance_use_to_relative G origin node fixed i first hG hDigits hOriginal
        split tracks π orders order hOrder s (reply s) (S s.castSucc) z (S s.succ) hzPad
        ((hValid s.castSucc).1.trans hzValid.1.symm) (hValid s.castSucc).1 (hInputs s) hzCell hCapacity hzCapacity (hSteps s)
      have hNextValid := targetCCZNativeAdvance_valid G origin split tracks π order s (reply s)
        (next := next) hzValid
        (by simp only [hNext,Option.mem_some])
      refine ⟨next,?_,hNextValid,hPad,hCell,fun k hk h => (hAway k hk h).trans (hzAway k hk h),
        fun k h => (hOther k h).trans (hzOther k h)⟩
      change (List.range (s.val+1)).foldl advance (some t) = _
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      change advance (replay s) s = _
      rw [show replay s.val = some z from hz]
      change targetCCZNativeAdvance G origin split tracks π order s (actual s) z = _
      rw [show actual s = reply s from dif_pos s.isLt]
      exact hNext
  have hReports (s : Fin 10) : (cczUseReadWord s).length*(3*7^v) ≤ 16*(3*7^v) := by
    apply Nat.mul_le_mul_right
    fin_cases s <;> decide
  obtain ⟨last,hLast,_,hPad,hCell,hAway,hOther⟩ := hAt (Fin.last 10)
  obtain ⟨hWidth,decoded,hDecode,hMember,hWorking⟩ :=
    targetCCZReplay_nativeDecode_of_clipped_working G origin split tracks π order keys actual hReports last hLast
  have hActual : (fun s : Fin 10 => actual s) = reply := funext fun s => dif_pos s.isLt
  rw [hActual] at hDecode
  refine ⟨fun s => by simpa only [show actual s = reply s from dif_pos s.isLt] using hWidth s,
    decoded,last,hDecode,hPad,?_,hWorking,hAway,hOther⟩
  rw [← hMember]
  funext g
  have hZero : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
  change (( (S 10).controls[cell g]?).getD []).getD 1 false = last.verifierState.member 0 0 g
  rw [NativeCCZVerifierState.member,hZero]
  exact congrArg (fun x : Option Str => (x.getD []).getD 1 false) (hCell g)

/-- Recover the strict decoded record and its three actual survivor
keys from a successful original invocation with literal replies. -/
theorem literalUseReplay_recoverOriginal (P : CCZGlobalPreparationLayout v depth ambient before after)
    {nodes : ℕ} (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (i : Fin 14) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 3 → Bool)
    (hOrder : ∀ g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order g)
    (reply : Fin 10 → Str) (keys : RegisterKeys v 6)
    (S : Fin 11 → NativeCCZKeyState v) (hValid : ∀ j, (S j).Valid ambient nodes)
    (hInput : ∀ r, P.liveTreePad hDigits (S 0) (node.useInputPacket fixed i r) = keys r)
    (hFresh : ∀ p : TargetCCZAuxPacket, P.liveTreePad hDigits (S 0) (.inr (node,nodeUseAuxAddress i p)) =
      P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) hDigits)
    (hCells : ∀ g : Fin 3, (S 0).controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? =
      some [])
    (hInputs : ∀ (s : Fin 10) r, node.useInputPacket (cczStateMembers first (S s.castSucc).verifierState) i r =
      node.useInputPacket fixed i r)
    (hFinal : cczStateMembers first (S 10).verifierState node i = fixed node i)
    (hSteps : ∀ s : Fin 10, P.roundAdvance split tracks node first π orders hDigits (useNodeRound i s) (reply s)
      (S s.castSucc) = some (S s.succ)) :
    let raw := targetCCZClippedBankReports v reply
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) hDigits
    (∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (reply s).length) ∧
      ∃ decoded : UseDecodedRecord,
        let selected := fixed node i
        let pack := nodeUseOriginalPads tracks selected i K keys
        OriginalUseDecoded split tracks π i order K keys raw decoded ∧
          selected = orderedNativeUseMembers (useDecodedBit decoded.2.2) order ∧
          (∀ r : Fin 3, P.liveTreePad hDigits (S 10) (.inr (node,CCZNodeAuxPacket.useOutput selected i r)) =
            nativeUseBoundaryWorkingKeys split tracks π pack decoded 10 r) ∧
          (∀ p, (∀ w, p ≠ originalUseBankPacket node fixed i w) → P.liveTreePad hDigits (S 10) p = P.liveTreePad hDigits (S 0) p) ∧
          ∀ j, (∀ g, j ≠ NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g) →
            (S 10).controls[j]? = (S 0).controls[j]? := by
  intro raw K
  obtain ⟨R,G,origin,hG,hOriginal⟩ := P.relativeUseGeometry_exists node fixed i hDigits keys
  let init := targetCCZInitialKeyState G.incomingPlace keys
  have hSource : targetCCZBankKey G origin init = Sum.elim keys (K ∘ nodeUseAuxAddress i) := by
    funext p
    rw [targetCCZBankKey_initial]
    rcases p with r | p
    · rfl
    · exact hOriginal (.inr p)
  have hSeed : RelativeNativeUsePads G origin (S 0) init := by
    rw [P.relativeNativeUsePads_iff G origin node fixed i hDigits hG hOriginal,hSource]
    rintro (r | p)
    · exact hInput r
    · exact hFresh p
  have hSeedCells (g : Fin 3) : (S 0).controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? =
      init.controls[g.val]? := by
    rw [hCells]
    change some [] = (List.replicate (42*1) ([] : Str))[g.val]?
    simp only [List.getElem?_replicate,if_pos (g.isLt.trans (by decide : 3 < 42*1))]
  obtain ⟨hWidth,b,last,hDecode,hPad,hMember,hWork,hAway,hOther⟩ := P.literalUseReplay_recoverDecoded G origin node fixed i first hNode hG
    hDigits hOriginal split tracks π orders order hOrder reply keys S hValid hSeed hSeedCells hInputs hSteps
  let chosen := orderedNativeUseMembers (useDecodedBit b.2.2) order
  let selected := fixed node i
  have hPack : targetCCZSelectedOriginalPads G origin tracks chosen keys = nodeUseOriginalPads tracks chosen i K keys := by
    unfold targetCCZSelectedOriginalPads
    rw [hSource]
    apply Prod.ext
    · funext p
      rcases p with r | (g | ⟨g,j⟩) <;> rfl
    · rfl
  have hSelect : selected = chosen := hFinal.symm.trans hMember
  refine ⟨hWidth,b,?_,hSelect,?_,?_,hOther⟩
  · change decodeNativeUse split tracks π (originalNativeUseAux (nodeUseOriginalPads tracks chosen i K keys))
      (originalNativeUseKeys (nodeUseOriginalPads tracks chosen i K keys)) (useBankRawRecord raw) = some b
    rw [← hPack]
    exact hDecode
  · intro r
    let p := targetCCZLocalBank (useBankWorkingRole selected 10 r)
    have hAt := (P.relativeNativeUsePads_iff G origin node fixed i hDigits hG hOriginal _ _).mp hPad p
    change P.liveTreePad hDigits (S 10) (originalUseBankPacket node fixed i p) = _ at hAt
    rw [show p = targetCCZLocalBank (useBankWorkingRole (fixed node i) 10 r) from rfl,originalUseBankPacket_terminal] at hAt
    change P.liveTreePad hDigits (S 10) (.inr (node,CCZNodeAuxPacket.useOutput selected i r)) =
      targetCCZNativeWorkingKeys G origin last selected 10 r at hAt
    rw [hAt,hSelect,congrFun hWork r,hPack]
    rw [show fixed node i = chosen from hSelect]
  · intro p hOutside
    let slot : Fin ambient := P.place (p,⟨0,by positivity⟩)
    have hSlot : slot.val ∉ Set.range (relativeSlot G) := by
      rintro ⟨w,hw⟩
      apply hOutside w
      change (G.place (w,⟨0,by positivity⟩)).val = slot.val at hw
      rw [hG,P.relativeUseGeometryPlace_apply] at hw
      exact (congrArg Prod.fst (P.place.injective (Fin.ext hw))).symm
    unfold liveTreePad
    rw [hAway slot.val slot.isLt hSlot]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


