-- Prove2me | Definitions.hex_7d.hex_45.Def_CVQC_CCZ_8e7c75bceb
-- name    : CVQC_CCZ_8e7c75bceb
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:14:59.7348+00:00
-- url     : https://prove2.me/theorems/7d459ce2-d4f4-52ae-bf45-e81e69f2410b
-- title:
--   CCZ Original Control Clock
-- statement:
--   - **CCZ Original Control Clock.** The sole original phase round that writes the masked selector for this node and controlled invocation.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalControlClock](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalControlClock.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalControlClock.lean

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

import Definitions.hex_05.hex_d6.Def_CVQC_CCZ_e029e75e6c
import Definitions.hex_8d.hex_fc.Def_CVQC_CCZ_320db217f8
import Definitions.hex_53.hex_e8.Def_CVQC_CCZ_f40e83122b



set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection NativeFixedTranscript
open scoped Classical

/-- The sole original phase round that writes the masked selector for
this node and controlled invocation. -/
def cczControlSignalAt (node : ℕ) (i : Fin 14) (g : Fin 3) : ℕ :=
  node*cczDistillationNodeRounds+cczMemberSignalRound i g

private theorem controlIndex_inj : Function.Injective (fun a : ℕ × Fin 14 × Fin 3 =>
    NativeCCZVerifierState.controlIndex a.1 a.2.1 a.2.2) := by
  rintro ⟨n,i,g⟩ ⟨m,j,h⟩ he
  let e : Fin 14 × Fin 3 ≃ Fin 42 := finProdFinEquiv
  change 42*n+(e (i,g)).val = 42*m+(e (j,h)).val at he
  have hNode : n = m := by
    have := (e (i,g)).isLt
    have := (e (j,h)).isLt
    omega
  subst m
  exact congrArg (Prod.mk n) (e.injective (Fin.ext (Nat.add_left_cancel he)))

private theorem roundAt_use_address (k : Fin cczDistillationNodeRounds) (i : Fin 14) (s : Fin 10)
    (h : cczDistillationRoundAt k = .use i s) :
    k.val = 1+10*i.val+s.val := by
  unfold cczDistillationRoundAt at h
  split at h
  · cases h
  split at h
  next hk0 hk =>
    let e : Fin 14 × Fin 10 ≃ Fin (14*10) := finProdFinEquiv
    let j : Fin (14*10) := ⟨k.val-1,by omega⟩
    have hAddr : (e.symm j).1 = i ∧ (e.symm j).2 = s := CCZDistillationRound.use.inj h
    have hAt := congrArg Fin.val (e.apply_symm_apply j)
    change (e.symm j).2.val+10*(e.symm j).1.val = k.val-1 at hAt
    rw [hAddr.1,hAddr.2] at hAt
    omega
  next =>
    split at h
    · cases h
    split at h <;> cases h

/-- An original typed local round alters only its scheduled private
control cell, through the exact original direct-read command. -/
theorem CCZGlobalPreparationLayout.roundAdvance_control_away {v depth ambient : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (digits : ∀ d ∈ P.keys, d.length ≤ 2) (localRound : Fin cczDistillationNodeRounds)
    (raw : Str) (s t : NativeCCZKeyState v) (n : ℕ) (i : Fin 14) (g : Fin 3)
    (hAway : ¬ (first+(cczTreeNodeOrdinal node).val = n ∧ localRound.val = cczMemberSignalRound i g))
    (h : P.roundAdvance split tracks node first π orders digits localRound raw s = some t) :
    t.controls[NativeCCZVerifierState.controlIndex n i g]? = s.controls[NativeCCZVerifierState.controlIndex n i g]? := by
  let slot := NativeCCZVerifierState.controlIndex n i g
  let abs := first+(cczTreeNodeOrdinal node).val
  let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
  unfold CCZGlobalPreparationLayout.roundAdvance at h
  have hPatch {roster : List Str} {reads writes : ℕ}
      (C : NativeCCZPlacedUse v reads writes ambient roster) (data : Option (RegisterKeys v writes))
      (he : C.applyPatch s data = some t) : t.controls[slot]? = s.controls[slot]? := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp he
    rfl
  cases hRound : cczDistillationRoundAt localRound with
  | use j stage =>
    rw [hRound] at h
    let group := cczUseControlGroup stage
    let cell := NativeCCZVerifierState.controlIndex abs j group
    apply nativeCCZUseAdvance_control_at split tracks π stage
      (P.typedUseContext split tracks node member j stage digits) s t raw
      (s.verifierState.privateControl abs j group)
      (orders.getD (cczUseControlJob (CCZGlobalPreparationLayout.firstNodeJob before node) j group) false)
      cell slot _ h
    intro hDirect same
    have he : (abs,j,group) = (n,i,g) := controlIndex_inj same
    have hn : abs = n := congrArg Prod.fst he
    have hji : j = i := congrArg (fun z : ℕ × Fin 14 × Fin 3 => z.2.1) he
    have hg : group = g := congrArg (fun z : ℕ × Fin 14 × Fin 3 => z.2.2) he
    have hStage : stage = nativeCCZControlReportIndex g := by
      rw [← hg]
      change stage = nativeCCZControlReportIndex (cczUseControlGroup stage)
      rcases hDirect with h | h | h
      · rw [show stage = 1 from Fin.ext h]
        rfl
      · rw [show stage = 5 from Fin.ext h]
        rfl
      · rw [show stage = 7 from Fin.ext h]
        rfl
    apply hAway ⟨hn,?_⟩
    have hAt := roundAt_use_address localRound j stage hRound
    rw [hji,hStage] at hAt
    exact hAt
  | outerEncoder => rw [hRound] at h; exact hPatch _ _ h
  | syndrome => rw [hRound] at h; exact hPatch _ _ h
  | outerDecoder => rw [hRound] at h; exact hPatch _ _ h
  | decoderH j => rw [hRound] at h; exact hPatch _ _ h

namespace NativeCCZRun

/-- Every passing original native CCZ command preserves this exact
private control cell away from its unique direct-read arrival round. -/
theorem advance_control_away {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (k : ℕ) (raw : Str) (s t : NativeCCZKeyState v) (n : ℕ) (i : Fin 14) (g : Fin 3)
    (hAway : k ≠ cczControlSignalAt n i g)
    (h : R.advance split tracks k raw s = some t) :
    t.controls[NativeCCZVerifierState.controlIndex n i g]? = s.controls[NativeCCZVerifierState.controlIndex n i g]? := by
  unfold NativeCCZRun.advance at h
  split at h
  next hk =>
    let a := cczDistillationRoundAddress depth k
    let root := R.rootAt ⟨a.1,(R.address_bounds k hk).1⟩
    let node := R.nodeAt k hk
    let first := a.1*cczDistillationNodes depth
    let localRound := R.localRound k hk
    let abs := first+(cczTreeNodeOrdinal node).val
    have hLive : abs = k/cczDistillationNodeRounds := by
      have he := R.nodeAt_ordinal k hk
      change (cczTreeNodeOrdinal node).val = (k/cczDistillationNodeRounds)%cczDistillationNodes depth at he
      change (k/cczDistillationNodeRounds)/cczDistillationNodes depth*cczDistillationNodes depth+
        (cczTreeNodeOrdinal node).val = _
      rw [he,Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have hLocal : ¬ (abs = n ∧ localRound.val = cczMemberSignalRound i g) := by
      rintro ⟨hn,ht⟩
      apply hAway
      calc
        k = cczDistillationNodeRounds*(k/cczDistillationNodeRounds)+k%cczDistillationNodeRounds :=
          (Nat.div_add_mod _ _).symm
        _ = cczControlSignalAt n i g := by
          rw [← hLive,hn,show k%cczDistillationNodeRounds = localRound.val from rfl,ht,cczControlSignalAt]
          ac_rfl
    exact root.layout.roundAdvance_control_away split tracks node first R.π R.orders root.keyDigits localRound
      raw s t n i g hLocal h
  · contradiction

/-- Each original control cell retains its initial value until its sole
scheduled update, then keeps the complete final selected record. -/
theorem stateAt_control_of_final {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap count k : ℕ) (tr : Transcript) (hTime : start+count ≤ tr.length)
    (hCount : count ≤ R.horizon) (hk : k ≤ count)
    (s t : NativeCCZKeyState v)
    (hCurrent : R.stateAt split tracks start cap (tr.take (start+k)) = some s)
    (hFinal : R.stateAt split tracks start cap (tr.take (start+count)) = some t)
    (n : ℕ) (i : Fin 14) (g : Fin 3) :
    s.controls[NativeCCZVerifierState.controlIndex n i g]? =
      if cczControlSignalAt n i g < k then t.controls[NativeCCZVerifierState.controlIndex n i g]?
      else (NativeCCZKeyState.initial (v := v) ambient R.nodes).controls[NativeCCZVerifierState.controlIndex n i g]? := by
  obtain ⟨trace,hInit,hEnd,hState,hSteps⟩ :=
    R.stateAt_literal_acceptedTrajectory split tracks start cap count tr hTime hCount t hFinal
  have hs : trace k = s := Option.some.inj ((hState k hk).symm.trans hCurrent)
  let clock := cczControlSignalAt n i g
  let slot := NativeCCZVerifierState.controlIndex n i g
  let cell (j : ℕ) := (trace j).controls[slot]?
  have keep (j : ℕ) (hj : j < count) (hNe : j ≠ clock) : cell (j+1) = cell j :=
    R.advance_control_away split tracks j _ _ _ n i g hNe (hSteps j hj).1
  change s.controls[slot]? = if clock < k then t.controls[slot]?
    else (NativeCCZKeyState.initial (v := v) ambient R.nodes).controls[slot]?
  by_cases hAfter : clock < k
  · rw [if_pos hAfter,← hs,← hEnd]
    have hMove (m : ℕ) (hm : k+m ≤ count) : cell (k+m) = cell k := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have hStep := keep (k+m) (by omega) (by omega)
        exact hStep.trans (ih (by omega))
    have he := hMove (count-k) (by omega)
    rw [Nat.add_sub_of_le hk] at he
    exact he.symm
  · rw [if_neg hAfter,← hs]
    have hMove (m : ℕ) (hm : m ≤ k) : cell m = cell 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        exact (keep m (by omega) (by omega)).trans (ih (by omega))
    exact (hMove k le_rfl).trans (congrArg (fun a : NativeCCZKeyState v => a.controls[slot]?) hInit)

/-- A literal accepted prefix exposes exactly the final selected bits
whose original direct read has arrived. -/
theorem stateAt_member_of_final {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap count k : ℕ) (tr : Transcript) (hTime : start+count ≤ tr.length)
    (hCount : count ≤ R.horizon) (hk : k ≤ count)
    (s t : NativeCCZKeyState v)
    (hCurrent : R.stateAt split tracks start cap (tr.take (start+k)) = some s)
    (hFinal : R.stateAt split tracks start cap (tr.take (start+count)) = some t)
    (n : ℕ) (i : Fin 14) (g : Fin 3) :
    s.verifierState.member n i g =
      if cczControlSignalAt n i g < k then t.verifierState.member n i g else false := by
  let cell := NativeCCZVerifierState.controlIndex n i g
  have he := R.stateAt_control_of_final split tracks start cap count k tr hTime hCount hk s t hCurrent hFinal n i g
  change (s.controls[cell]?.getD []).getD 1 false =
    if cczControlSignalAt n i g < k then (t.controls[cell]?.getD []).getD 1 false else false
  rw [he]
  split
  · rfl
  · change ((List.replicate (42*R.nodes) ([] : Str))[cell]?.getD []).getD 1 false = false
    rw [List.getElem?_replicate]
    split <;> rfl

end NativeCCZRun

end QSampVerif.TriorthogonalCCZ

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ

/-- Pair the literal announcements on fully realized original CCZ
branches using their disclosed preparation geometry and their final
selected physical members. Future bits never influence this comparison. -/
theorem protocolCCZLiteralNext_eq_of_finalSelection {v depth ambient : ℕ}
    (R S : NativeCCZRun v depth ambient) (hJobs : R.jobs = S.jobs)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V : ClassicalVerifier) (x leftTape rightTape : Str) (left right : Transcript)
    (start j finish gates reports : ℕ) (hR : j < R.horizon) (hS : j < S.horizon)
    (hTimeR : start+finish ≤ left.length) (hTimeS : start+finish ≤ right.length)
    (hCompleteR : finish ≤ R.horizon) (hCompleteS : finish ≤ S.horizon) (hj : j ≤ finish)
    (s t finalR finalS : NativeCCZKeyState v) :
    let cap := V.msgBound x
    let a := cczDistillationRoundAddress depth j
    let A := R.rootAt ⟨a.1,(R.address_bounds j hR).1⟩
    let B := S.rootAt ⟨a.1,(S.address_bounds j hS).1⟩
    let L := left.take (start+j)
    let U := right.take (start+j)
    A.layout.base = B.layout.base →
    (∀ k : Fin R.jobs.length, (A.layout.reveals.getD k.val ([],[])).2 = (B.layout.reveals.getD k.val ([],[])).2) →
    cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) finalR.verifierState =
      cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) finalS.verifierState →
    R.stateAt split tracks start cap L = some s → S.stateAt split tracks start cap U = some t →
    R.stateAt split tracks start cap (left.take (start+finish)) = some finalR →
    S.stateAt split tracks start cap (right.take (start+finish)) = some finalS →
    (∀ h : L.length-start < R.horizon, V.next (V.view x leftTape L) =
      ((R.stateAt split tracks start cap L).map (R.command split tracks (L.length-start) gates reports h)).getD []) →
    (∀ h : U.length-start < S.horizon, V.next (V.view x rightTape U) =
      ((S.stateAt split tracks start cap U).map (S.command split tracks (U.length-start) gates reports h)).getD []) →
    (V.next (V.view x leftTape L)).take cap = (V.next (V.view x rightTape U)).take cap := by
  intro cap a A B L U hBase hSelect hFinalMember hStateR hStateS hFinalR hFinalS hRouteR hRouteS
  have hLenR : L.length = start+j := List.length_take_of_le (by omega)
  have hLenS : U.length = start+j := List.length_take_of_le (by omega)
  have hMember : cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) s.verifierState =
      cczStateMembers (depth := depth) (a.1*cczDistillationNodes depth) t.verifierState := by
    funext node i g
    let n := a.1*cczDistillationNodes depth+(cczTreeNodeOrdinal node).val
    change s.verifierState.member n i g = t.verifierState.member n i g
    have hL := R.stateAt_member_of_final split tracks start cap finish j left hTimeR hCompleteR hj s finalR
      hStateR hFinalR n i g
    have hU := S.stateAt_member_of_final split tracks start cap finish j right hTimeS hCompleteS hj t finalS
      hStateS hFinalS n i g
    have hEnd : finalR.verifierState.member n i g = finalS.verifierState.member n i g :=
      congrFun (congrFun (congrFun hFinalMember node) i) g
    rw [hL,hU,hEnd]
  exact protocolCCZLiteralNext_eq_of_publicSelection R S hJobs split tracks V x leftTape rightTape L U
    start j gates reports hR hS s t hBase hSelect hMember hLenR hLenS hStateR hStateS hRouteR hRouteS

end QSampVerif


