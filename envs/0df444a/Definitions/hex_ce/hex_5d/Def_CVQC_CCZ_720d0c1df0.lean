-- Prove2me | Definitions.hex_ce.hex_5d.Def_CVQC_CCZ_720d0c1df0
-- name    : CVQC_CCZ_720d0c1df0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:59:41.24049+00:00
-- url     : https://prove2.me/theorems/ce5d385e-f437-5539-80fd-8c820bfd76cc
-- title:
--   CCZ Native Original Layer Reverse
-- statement:
--   - **CCZ Native Original Layer Reverse.** Invert the fourteen completed original invocations along their actual clipped replies. Each invocation uses the untouched incoming keys of its own bank, and its three survivor keys persist to the syndrome cut.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalLayerReverse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLayerReverse.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLayerReverse.lean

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

import Definitions.hex_b2.hex_8c.Def_CVQC_CCZ_6ecc493346



set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open scoped Classical

private theorem useControlIndex_inj (node : ℕ) : Function.Injective (fun a : Fin 14 × Fin 3 =>
    NativeCCZVerifierState.controlIndex node a.1 a.2) := by
  intro a b h
  let E : Fin 14 × Fin 3 ≃ Fin 42 := finProdFinEquiv
  change 42*node+(E a).val = 42*node+(E b).val at h
  exact E.injective (Fin.ext (Nat.add_left_cancel h))

/-- Invert the fourteen completed original invocations along their
actual clipped replies. Each invocation uses the untouched incoming
keys of its own bank, and its three survivor keys persist to the
syndrome cut. Every other physical key and control cell is preserved. -/
theorem literalUseLayer_recoverOriginal {v depth ambient nodes : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes) (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (orders : List Bool) (order : Fin 14 → Fin 3 → Bool)
    (hOrder : ∀ i g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order i g)
    (reply : Fin 14 → Fin 10 → Str) (keys : Fin 14 → RegisterKeys v 6)
    (B : Fin 15 → NativeCCZKeyState v) (S : Fin 14 → Fin 11 → NativeCCZKeyState v)
    (hGlue : ∀ i, S i 0 = B i.castSucc ∧ S i 10 = B i.succ)
    (hValid : ∀ i j, (S i j).Valid ambient nodes)
    (hInput : ∀ i r, P.liveTreePad digits (B 0) (node.useInputPacket fixed i r) = keys i r)
    (hFresh : ∀ i (p : TargetCCZAuxPacket), P.liveTreePad digits (B 0) (.inr (node,nodeUseAuxAddress i p)) =
      P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) digits)
    (hCells : ∀ (i : Fin 14) (g : Fin 3),
      (B 0).controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some [])
    (hInputs : ∀ (i : Fin 14) (s : Fin 10) r,
      node.useInputPacket (cczStateMembers first (S i s.castSucc).verifierState) i r = node.useInputPacket fixed i r)
    (hFinal : ∀ i, cczStateMembers first (S i 10).verifierState node i = fixed node i)
    (hStep : ∀ (i : Fin 14) (s : Fin 10), P.roundAdvance split tracks node first π orders digits (useNodeRound i s)
      (reply i s) (S i s.castSucc) = some (S i s.succ)) :
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) digits
    let raw (i : Fin 14) := targetCCZClippedBankReports v (reply i)
    let cell (i : Fin 14) (g : Fin 3) := NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g
    (∀ (i : Fin 14) (s : Fin 10), (cczUseReadWord s).length*(3*7^v) ≤ (reply i s).length) ∧
    ∃ decoded : Fin 14 → UseDecodedRecord,
      (∀ i, OriginalUseDecoded split tracks π i (order i) K (keys i) (raw i) (decoded i)) ∧
      (∀ i, fixed node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i)) ∧
      (∀ (i : Fin 14) (r : Fin 3), P.liveTreePad digits (B 14) (.inr (node,CCZNodeAuxPacket.useOutput (fixed node i) i r)) =
        nativeUseBoundaryWorkingKeys split tracks π (nodeUseOriginalPads tracks (fixed node i) i K (keys i)) (decoded i) 10 r) ∧
      (∀ p, (∀ i w, p ≠ originalUseBankPacket node fixed i w) → P.liveTreePad digits (B 14) p = P.liveTreePad digits (B 0) p) ∧
      ∀ j, (∀ i g, j ≠ cell i g) → (B 14).controls[j]? = (B 0).controls[j]? := by
  intro K raw cell
  let off (j : Fin 15) (p : CCZTreePacket depth) :=
    ∀ (i : Fin 14), i.val < j.val → ∀ w, p ≠ originalUseBankPacket node fixed i w
  let inactive (j : Fin 15) (k : ℕ) := ∀ (i : Fin 14), i.val < j.val → ∀ g, k ≠ cell i g
  let width (i : Fin 14) := ∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (reply i s).length
  let valid (i : Fin 14) (d : UseDecodedRecord) :=
    OriginalUseDecoded split tracks π i (order i) K (keys i) (raw i) d ∧
      fixed node i = orderedNativeUseMembers (useDecodedBit d.2.2) (order i)
  let out (i : Fin 14) (r : Fin 3) := (Sum.inr (node,CCZNodeAuxPacket.useOutput (fixed node i) i r) : CCZTreePacket depth)
  let retained (i : Fin 14) (d : UseDecodedRecord) :=
    nativeUseBoundaryWorkingKeys split tracks π (nodeUseOriginalPads tracks (fixed node i) i K (keys i)) d 10
  have cells (i j : Fin 14) (h : i ≠ j) (g b : Fin 3) : cell i g ≠ cell j b := by
    intro he
    exact h (congrArg Prod.fst (useControlIndex_inj (first+(cczTreeNodeOrdinal node).val)
      (a₁ := (i,g)) (a₂ := (j,b)) he))
  have hAt (j : Fin 15) :
      (∀ p, off j p → P.liveTreePad digits (B j) p = P.liveTreePad digits (B 0) p) ∧
      (∀ k, inactive j k → (B j).controls[k]? = (B 0).controls[k]?) ∧
      ∀ i : Fin 14, i.val < j.val → width i ∧ ∃ d, valid i d ∧
        ∀ r : Fin 3, P.liveTreePad digits (B j) (out i r) = retained i d r := by
    induction j using Fin.induction with
    | zero => exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun i h => (Nat.not_lt_zero i.val h).elim⟩
    | succ i ih =>
      have hBank (p : Fin 6 ⊕ TargetCCZAuxPacket) : off i.castSucc (originalUseBankPacket node fixed i p) := by
        intro j hj w
        exact originalUseBankPacket_ne node fixed (Fin.ne_of_val_ne (Nat.ne_of_gt hj)) p w
      have hCompatible (g : Fin 3) : inactive i.castSucc (cell i g) := fun j hj b =>
        cells i j (Fin.ne_of_val_ne (Nat.ne_of_gt hj)) g b
      have hStart (r : Fin 6) : P.liveTreePad digits (S i 0) (node.useInputPacket fixed i r) = keys i r := by
        rw [(hGlue i).1]
        exact (ih.1 _ (hBank (.inl r))).trans (hInput i r)
      have hAux (p : TargetCCZAuxPacket) : P.liveTreePad digits (S i 0) (.inr (node,nodeUseAuxAddress i p)) =
          P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) digits := by
        rw [(hGlue i).1]
        exact (ih.1 _ (hBank (.inr p))).trans (hFresh i p)
      have hControl (g : Fin 3) : (S i 0).controls[cell i g]? = some [] := by
        rw [(hGlue i).1,ih.2.1 _ (hCompatible g)]
        exact hCells i g
      obtain ⟨hw,d,hd,hm,hr,hKeep,hCtrl⟩ := P.literalUseReplay_recoverOriginal node fixed i first hNode digits
        split tracks π orders (order i) (hOrder i) (reply i) (keys i) (S i) (hValid i) hStart hAux hControl
        (hInputs i) (hFinal i) (hStep i)
      rw [(hGlue i).1,(hGlue i).2] at hKeep hCtrl
      rw [(hGlue i).2] at hr
      have hNow : i.val < i.succ.val := Nat.lt_succ_self _
      refine ⟨?_,?_,?_⟩
      · intro p hp
        exact (hKeep _ (hp i hNow)).trans (ih.1 _ (fun j hj => hp j (hj.trans hNow)))
      · intro k hk
        exact (hCtrl _ (hk i hNow)).trans (ih.2.1 _ (fun j hj => hk j (hj.trans hNow)))
      · intro j hj
        by_cases he : j = i
        · subst j
          exact ⟨hw,d,⟨hd,hm⟩,hr⟩
        · have hBefore : j.val < i.val := by
            have hn := Fin.val_ne_iff.mpr he
            change j.val < i.val+1 at hj
            omega
          obtain ⟨hw',d',hd',hr'⟩ := ih.2.2 j hBefore
          refine ⟨hw',d',hd',fun r => (hKeep _ ?_).trans (hr' r)⟩
          intro w
          change Sum.inr (node,CCZNodeAuxPacket.useOutput (fixed node j) j r) ≠ originalUseBankPacket node fixed i w
          rw [← originalUseBankPacket_terminal node fixed j r]
          exact originalUseBankPacket_ne node fixed he _ w
  obtain ⟨hp,hc,hd⟩ := hAt 14
  have h (i : Fin 14) := hd i i.isLt
  choose d hd using fun i => (h i).2
  exact ⟨fun i => (h i).1,d,fun i => (hd i).1.1,fun i => (hd i).1.2,
    fun i => (hd i).2,fun p hp' => hp p (fun i _ => hp' i),fun j hj => hc j (fun i _ => hj i)⟩

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


