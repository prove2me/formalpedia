-- Prove2me | Definitions.hex_24.hex_e0.Def_CVQC_CCZ_82667fa513
-- name    : CVQC_CCZ_82667fa513
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:17:34.84959+00:00
-- url     : https://prove2.me/theorems/24e016a9-4d26-5cef-9565-70c611c16fba
-- title:
--   CCZ Original Suffix Geometry
-- statement:
--   - **CCZ Original Suffix Geometry.** The two continuations use the same original public resource placement and the same order bits read by Section 10. The original key records may vary on spent packets independently of this geometry.
--   - **CCZ Original Suffix State.** Replay the exact original options along a common raw suffix using any locally preserved relation on their actual continuing controller states.
--   - **CCZ Native Original Adaptive Bell Operator.** The original complete Bell response fields at their own clock, keeping all prover response bits and corresponding public messages.
--   - **CCZ Retained Suffix.** Compare the two original controllers on extensions of their accepted Four histories. Equal retained pads and clipped CCZ replies give the same output guard, retained state and active command.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalSuffixGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalSuffixGeometry.lean), [Lem_QSampVerif_ProtocolCCZOriginalSuffixState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalSuffixState.lean), [Lem_QSampVerif_CCZNativeOriginalAdaptiveBellOperator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveBellOperator.lean), [Lem_QSampVerif_ProtocolCCZRetainedSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZRetainedSuffix.lean), [Lem_QSampVerif_CCZNativeOriginalAdaptiveTailFields](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveTailFields.lean), [Lem_QSampVerif_CCZNativeOriginalReconstructedUseRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalReconstructedUseRecord.lean), [Lem_QSampVerif_CCZNativeOriginalCleanBellMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCleanBellMass.lean), [Lem_QSampVerif_CCZNativeOriginalTailParentHistories](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalTailParentHistories.lean), [Lem_QSampVerif_ProtocolCCZOriginalNodeOrderMean](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodeOrderMean.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalSuffixGeometry.lean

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

import Definitions.hex_81.hex_b5.Def_CVQC_CCZ_d3085255b0
import Definitions.hex_8d.hex_fc.Def_CVQC_CCZ_320db217f8
import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496
import Definitions.hex_cb.hex_fd.Def_CVQC_Authentication_f32d006b1a
import Definitions.hex_5a.hex_4b.Def_CVQC_CCZ_42fd6b5395
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab
import Definitions.hex_d4.hex_38.Def_CVQC_CCZ_47baa1a343
import Definitions.hex_fb.hex_50.Def_CVQC_CCZ_c5ab5b71e9
import Definitions.hex_19.hex_ad.Def_CVQC_CCZ_017667deef
import Definitions.hex_29.hex_d4.Def_CVQC_CCZ_1b746fc26d
import Definitions.hex_05.hex_d6.Def_CVQC_CCZ_e029e75e6c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalSuffixGeometry


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode NativeProgramEncoding NativeFixedTranscript
open CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ}

/-- The two continuations use the same original public resource placement and the same order bits read by Section 10.
The original key records may vary on spent packets independently of this geometry. -/
structure SuffixGeometryEq (R T : NativeCCZRun v depth ambient) : Prop where
  jobs : R.jobs = T.jobs
  perm : R.π = T.π
  orders : ∀ (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) (i : Fin 14) (g : Fin 3),
    R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false =
      T.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false
  place : ∀ (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length),
    (R.rootAt ⟨i,hi⟩).layout.place = (T.rootAt ⟨i,hj⟩).layout.place

/-- Two admitted original boundaries can use different already consumed
order coins. Only orders read by remaining node rounds are compared. -/
structure SuffixGeometryOn (R T : NativeCCZRun v depth ambient) (start : ℕ) : Prop where
  jobs : R.jobs = T.jobs
  perm : R.π = T.π
  orders : ∀ k (hk : k < R.horizon), start ≤ k → ∀ (i : Fin 14) (g : Fin 3),
    let j := R.roundRoot k hk
    let n := R.nodeAt k hk
    R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false =
      T.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false
  place : ∀ (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length),
    (R.rootAt ⟨i,hi⟩).layout.place = (T.rootAt ⟨i,hj⟩).layout.place

namespace SuffixGeometryEq

/-- Agreement of the full order table is sufficient for agreement on the original node control cells. -/
theorem of_fullOrder {R T : NativeCCZRun v depth ambient} (hJobs : R.jobs = T.jobs) (hPerm : R.π = T.π)
    (hOrder : R.orders = T.orders)
    (hPlace : ∀ (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length),
      (R.rootAt ⟨i,hi⟩).layout.place = (T.rootAt ⟨i,hj⟩).layout.place) : R.SuffixGeometryEq T :=
  ⟨hJobs,hPerm,fun _ _ _ _ => congrArg (fun l : List Bool => l.getD _ false) hOrder,hPlace⟩

theorem on {R T : NativeCCZRun v depth ambient} (h : R.SuffixGeometryEq T) (start : ℕ) :
    R.SuffixGeometryOn T start :=
  ⟨h.jobs,h.perm,fun k hk _ i g => h.orders (R.roundRoot k hk) (R.nodeAt k hk) i g,h.place⟩

end SuffixGeometryEq

namespace SuffixGeometryOn

variable {R T : NativeCCZRun v depth ambient} {start : ℕ} (h : R.SuffixGeometryOn T start)

include h in
theorem mono {later : ℕ} (hle : start ≤ later) : R.SuffixGeometryOn T later :=
  ⟨h.jobs,h.perm,fun k hk hf => h.orders k hk (hle.trans hf),h.place⟩

include h in
theorem horizon : R.horizon = T.horizon := by
  unfold NativeCCZRun.horizon nodes
  rw [h.jobs]

include h in
private theorem cvqcPrivate1_sameRootBefore (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length) :
    (R.rootAt ⟨i,hi⟩).before.length = (T.rootAt ⟨i,hj⟩).before.length := by
  rw [(R.rootAt ⟨i,hi⟩).prefixLength,(T.rootAt ⟨i,hj⟩).prefixLength]
  exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
    ((congrArg (fun jobs => (cczRootJobIndices jobs)[i]?) h.jobs).trans (List.getElem?_eq_getElem hj)))

private theorem cvqcPrivate1_roundAgreement {before after before' after' : List PreparationTreeKind}
    {slots : Set ℕ} {fallbackL fallbackR : ℕ → Pad (Positions v)}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient before' after')
    (hJob : cczGlobalJobs depth before after = cczGlobalJobs depth before' after') (hPos : before.length = before'.length)
    (hPlace : P.place = Q.place) (hP : ∀ d ∈ P.keys,d.length ≤ 2) (hQ : ∀ d ∈ Q.keys,d.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth)
    (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool) (k : Fin cczDistillationNodeRounds)
    (raw : Str) (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots fallbackL fallbackR s t) :
    let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
    (∀ a ∈ node.honestNodePackets member, P.packetPadSlot a ∈ slots) →
    (∀ a ∈ node.honestNodePackets member, P.originalPacketPad a hP = fallbackL (P.packetPadSlot a)) →
    (∀ a ∈ node.honestNodePackets member, Q.originalPacketPad a hQ = fallbackR (P.packetPadSlot a)) →
    Option.Rel (CCZEffectivePadAgreement slots fallbackL fallbackR)
      (P.roundAdvance split tracks node first π orders hP k raw s) (Q.roundAdvance split tracks node first π orders hQ k raw t) := by
  obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq hJob hPos
  exact P.roundAdvance_effectiveAgreement Q hPlace hP hQ split tracks node first π orders k raw s t hp

include h in
/-- Both actual continuations make the same acceptance decision, and every surviving
original operation preserves the live and future effective pad agreement. -/
theorem advance_on_scope {slots : Set ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (hk : start ≤ k)
    (raw : Str) (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t)
    (hSlots : R.coversRoundPadSlots slots k s) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.advance split tracks k raw s) (T.advance split tracks k raw t) := by
  by_cases hr : k < R.horizon
  · have ht : k < T.horizon := h.horizon ▸ hr
    let a := cczDistillationRoundAddress depth k
    let i := R.roundRoot k hr
    let j := T.roundRoot k ht
    let P := R.rootAt i
    let Q := T.rootAt j
    let node := R.nodeAt k hr
    let first := i.val*cczDistillationNodes depth
    have hPlace : P.layout.place = Q.layout.place := h.place a.1 i.isLt j.isLt
    have hAddress (p : CCZTreePacket depth) : P.layout.packetPadSlot p = Q.layout.packetPadSlot p :=
      congrArg (fun e : CCZTreePacket depth × Fin (3*7^v) ↪ Fin ambient => (e (p,⟨0,by positivity⟩)).val) hPlace
    unfold NativeCCZRun.advance
    rw [dif_pos hr,dif_pos ht]
    change Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (P.layout.roundAdvance split tracks node first R.π R.orders P.keyDigits (R.localRound k hr) raw s)
      (Q.layout.roundAdvance split tracks node first T.π T.orders Q.keyDigits (R.localRound k hr) raw t)
    have hBefore : P.before.length = Q.before.length := h.cvqcPrivate1_sameRootBefore a.1 i.isLt j.isLt
    have hOrder (c : Fin 14) (g : Fin 3) :
        T.orders.getD (cczUseControlJob (firstNodeJob Q.before node) c g) false =
          R.orders.getD (cczUseControlJob (firstNodeJob Q.before node) c g) false := by
      have he := (h.orders k hr hk c g).symm
      unfold firstNodeJob at he ⊢
      exact (congrArg (fun q => T.orders.getD (cczUseControlJob (cczNodeRosterBase (q+cczEvaluationJobs.length)
        (cczTreeNodeOrdinal node).val) c g) false) hBefore.symm).trans
        (he.trans (congrArg (fun q => R.orders.getD (cczUseControlJob (cczNodeRosterBase (q+cczEvaluationJobs.length)
          (cczTreeNodeOrdinal node).val) c g) false) hBefore))
    rw [Q.layout.roundAdvance_eq_of_controlOrders split tracks node first T.π T.orders R.orders Q.keyDigits
      (R.localRound k hr) raw t hOrder,← h.perm]
    exact cvqcPrivate1_roundAgreement P.layout Q.layout (P.jobsEq.symm.trans (h.jobs.trans Q.jobsEq))
      hBefore hPlace P.keyDigits Q.keyDigits split tracks node first R.π R.orders
      (R.localRound k hr) raw s t hp
      (fun p hIn => hSlots hr p hIn)
      (fun p _ => (R.ledgerFallback_packet i p).symm)
      (fun p _ => ((T.ledgerFallback_packet j p).symm).trans
        (congrArg T.ledgerFallback (hAddress p).symm))
  · have ht : ¬k < T.horizon := h.horizon ▸ hr
    simp only [NativeCCZRun.advance,dif_neg hr,dif_neg ht]
    exact Option.Rel.none

include h in
/-- The remaining original round slots support a common continuation. -/
theorem advance {slots : Set ℕ} (hSlots : R.suffixPadSlots start ⊆ slots)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (hk : start ≤ k)
    (raw : Str) (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.advance split tracks k raw s) (T.advance split tracks k raw t) :=
  h.advance_on_scope split tracks k hk raw s t hp (R.suffixPadSlots_coversRound slots start k hk hSlots s)

include h in
/-- The actual command for each continuing round is independent of the fallback pads and
spent quantum storage once the public placement and original selected control cells agree. -/
theorem command {slots : Set ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (clock gates reports : ℕ) (hr : clock < R.horizon) (ht : clock < T.horizon)
    (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t) :
    R.command split tracks clock gates reports hr s = T.command split tracks clock gates reports ht t := by
  let addr := cczDistillationRoundAddress depth clock
  let i := R.roundRoot clock hr
  let j := T.roundRoot clock ht
  let P := R.rootAt i
  let Q := T.rootAt j
  let first := addr.1*cczDistillationNodes depth
  let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
  let node := R.nodeAt clock hr
  let k := R.localRound clock hr
  let E := P.layout.roundEval split tracks node member k
  let F := Q.layout.roundEval split tracks node (cczStateMembers first t.verifierState) k
  have compare {before after before' after' : List PreparationTreeKind}
      (L : CCZGlobalPreparationLayout v depth ambient before after) (M : CCZGlobalPreparationLayout v depth ambient before' after')
      (hJob : cczGlobalJobs depth before after = cczGlobalJobs depth before' after')
      (hPos : before.length = before'.length) (hPlace : L.place = M.place) :
      L.roundEval split tracks node member k = M.roundEval split tracks node member k := by
    obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq hJob hPos
    exact L.roundEval_eq_of_place M hPlace split tracks node member k
  have hE : E = Q.layout.roundEval split tracks node member k := compare P.layout Q.layout
    (P.jobsEq.symm.trans (h.jobs.trans Q.jobsEq)) (h.cvqcPrivate1_sameRootBefore addr.1 i.isLt j.isLt) (h.place addr.1 i.isLt j.isLt)
  have hF : E = F := hE.trans (congrArg (fun m => Q.layout.roundEval split tracks node m k) (hp.members depth first))
  have hEncode {G H : EvalCircuit} (he : G = H) (ha : G.N ≤ ambient) (hb : H.N ≤ ambient) :
      evalProgram ambient gates reports G ha = evalProgram ambient gates reports H hb := by cases he; rfl
  exact hEncode hF _ _

end SuffixGeometryOn

namespace SuffixGeometryEq

variable {R T : NativeCCZRun v depth ambient} (h : R.SuffixGeometryEq T)

include h in
theorem horizon : R.horizon = T.horizon := (h.on 0).horizon

include h in
theorem advance_on_scope {slots : Set ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k : ℕ)
    (raw : Str) (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t)
    (hSlots : R.coversRoundPadSlots slots k s) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.advance split tracks k raw s) (T.advance split tracks k raw t) :=
  (h.on 0).advance_on_scope split tracks k (Nat.zero_le k) raw s t hp hSlots

include h in
theorem advance {slots : Set ℕ} (start : ℕ) (hSlots : R.suffixPadSlots start ⊆ slots)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (hk : start ≤ k)
    (raw : Str) (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.advance split tracks k raw s) (T.advance split tracks k raw t) :=
  (h.on start).advance hSlots split tracks k hk raw s t hp

include h in
theorem command {slots : Set ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (clock gates reports : ℕ) (hr : clock < R.horizon) (ht : clock < T.horizon)
    (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t) :
    R.command split tracks clock gates reports hr s = T.command split tracks clock gates reports ht t :=
  (h.on 0).command split tracks clock gates reports hr ht s t hp

end SuffixGeometryEq
end
end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalSuffixState


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode NativeFixedTranscript

variable {v depth ambient : ℕ} {R T : NativeCCZRun v depth ambient}

private theorem cvqcPrivate2_optionRel_bind {α β : Type} {g : α → β → Prop} {l : Option α} {r : Option β}
    (hlr : Option.Rel g l r) (f : α → Option α) (q : β → Option β)
    (hStep : ∀ a b, l = some a → g a b → Option.Rel g (f a) (q b)) : Option.Rel g (l.bind f) (r.bind q) := by
  cases hlr with
  | none => exact Option.Rel.none
  | some hab => exact hStep _ _ rfl hab

/-- Replay the exact original options along a common raw suffix using any
locally preserved relation on their actual continuing controller states. -/
theorem stateAt_related (rel : NativeCCZKeyState v → NativeCCZKeyState v → Prop)
    (hHorizonPair : R.horizon = T.horizon) (offset cap start count : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (left right : Transcript) (hLeft : offset+(start+count) ≤ left.length)
    (hRight : offset+(start+count) ≤ right.length) (hHorizon : start+count ≤ R.horizon)
    (s t : NativeCCZKeyState v)
    (hs : R.stateAt split tracks offset cap (left.take (offset+start)) = some s)
    (ht : T.stateAt split tracks offset cap (right.take (offset+start)) = some t)
    (hp : rel s t)
    (hRaw : ∀ k, start ≤ k → k < start+count →
      ((((left[offset+k]?).map Prod.snd).getD []).take cap) = ((((right[offset+k]?).map Prod.snd).getD []).take cap))
    (hStep : ∀ k, start ≤ k → k < start+count → ∀ a b,
      R.stateAt split tracks offset cap (left.take (offset+k)) = some a → rel a b →
      ∀ raw, Option.Rel rel (R.advance split tracks k raw a) (T.advance split tracks k raw b)) :
    Option.Rel rel
      (R.stateAt split tracks offset cap (left.take (offset+(start+count))))
      (T.stateAt split tracks offset cap (right.take (offset+(start+count)))) := by
  induction count with
  | zero =>
    rw [Nat.add_zero,hs,ht]
    exact Option.Rel.some hp
  | succ n ih =>
    let k := start+n
    have hBound : k+1 ≤ R.horizon := by change start+n+1 ≤ _; omega
    have hl : offset+k+1 ≤ left.length := by unfold k; omega
    have hr : offset+k+1 ≤ right.length := by unfold k; omega
    have hPrev := ih (by omega) (by omega) (by omega) (fun j hj hj' => hRaw j hj (by omega))
      (fun j hj hj' a b ha hab => hStep j hj (by omega) a b ha hab)
    change Option.Rel _ (R.stateAt split tracks offset cap (left.take (offset+(k+1))))
      (T.stateAt split tracks offset cap (right.take (offset+(k+1))))
    rw [← Nat.add_assoc,R.stateAt_literal_next split tracks offset cap k left hl hBound,
      T.stateAt_literal_next split tracks offset cap k right hr (hHorizonPair ▸ hBound)]
    have he := hRaw k (by unfold k; omega) (by unfold k; omega)
    rw [← he]
    exact cvqcPrivate2_optionRel_bind hPrev _ _ fun a b ha hab =>
      hStep k (by unfold k; omega) (by unfold k; omega) a b ha hab _

namespace SuffixGeometryEq

variable (h : R.SuffixGeometryEq T)

include h in
/-- Starting from paired admitted original prefixes, any fixed original suffix replay
keeps the same guards and agrees on all subsequent effective pads. Additional target pad
slots may be included and are carried by the same relation. -/
theorem stateAt_on_scope {slots : Set ℕ} (offset cap start count : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (left right : Transcript) (hLeft : offset+(start+count) ≤ left.length)
    (hRight : offset+(start+count) ≤ right.length) (hHorizon : start+count ≤ R.horizon)
    (s t : NativeCCZKeyState v)
    (hs : R.stateAt split tracks offset cap (left.take (offset+start)) = some s)
    (ht : T.stateAt split tracks offset cap (right.take (offset+start)) = some t)
    (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t)
    (hRaw : ∀ k, start ≤ k → k < start+count →
      ((((left[offset+k]?).map Prod.snd).getD []).take cap) = ((((right[offset+k]?).map Prod.snd).getD []).take cap))
    (hScope : ∀ k, start ≤ k → k < start+count → ∀ a,
      R.stateAt split tracks offset cap (left.take (offset+k)) = some a → R.coversRoundPadSlots slots k a) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.stateAt split tracks offset cap (left.take (offset+(start+count))))
      (T.stateAt split tracks offset cap (right.take (offset+(start+count)))) :=
  stateAt_related _ h.horizon offset cap start count split tracks left right hLeft hRight hHorizon
    s t hs ht hp hRaw (fun k hk hEnd a b ha hab raw =>
      h.advance_on_scope split tracks k raw a b hab (hScope k hk hEnd a ha))

include h in
/-- Every remaining original packet slot suffices for paired suffix replay. -/
theorem stateAt {slots : Set ℕ} (offset cap start count : ℕ) (hSlots : R.suffixPadSlots start ⊆ slots)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (left right : Transcript) (hLeft : offset+(start+count) ≤ left.length)
    (hRight : offset+(start+count) ≤ right.length) (hHorizon : start+count ≤ R.horizon)
    (s t : NativeCCZKeyState v)
    (hs : R.stateAt split tracks offset cap (left.take (offset+start)) = some s)
    (ht : T.stateAt split tracks offset cap (right.take (offset+start)) = some t)
    (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t)
    (hRaw : ∀ k, start ≤ k → k < start+count →
      ((((left[offset+k]?).map Prod.snd).getD []).take cap) = ((((right[offset+k]?).map Prod.snd).getD []).take cap)) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.stateAt split tracks offset cap (left.take (offset+(start+count))))
      (T.stateAt split tracks offset cap (right.take (offset+(start+count)))) :=
  h.stateAt_on_scope offset cap start count split tracks left right hLeft hRight hHorizon s t hs ht hp hRaw
    (fun k hk _ a _ => R.suffixPadSlots_coversRound slots start k hk hSlots a)

end SuffixGeometryEq
end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveBellOperator


set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate3_Width (v : ℕ) := 1*(3*7^v+3*7^v)

/-- The original complete Bell response fields at their own clock,
keeping all prover response bits and corresponding public messages. -/
noncomputable def originalDecoderAdaptiveFields (v : ℕ) {n : ℕ}
    (cap : ℕ) (bell : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (h : NativePacketPauliHistory (fun _ => cvqcPrivate3_Width v) bell 11) : NativePacketPathFields n :=
  let path := nativePacketHistoryReadPath (fun _ => cvqcPrivate3_Width v) bell next initial h
    (fun _ _ => originalDecoderBellSelector v cap) (fun _ => ∅)
  ⟨path.step,path.msg,path.raw⟩

/-- The Fourier labels in the same original adaptive Bell replies. -/
noncomputable def originalDecoderAdaptivePauliTape (v : ℕ) {n : ℕ} (bell : ℕ → RoundStep n)
    (h : NativePacketPauliHistory (fun _ => cvqcPrivate3_Width v) bell 11) : OriginalDecoderPauliTape v :=
  futureUseMasksEquiv (fun _ => cvqcPrivate3_Width v) 0 11 (fun j => (nativePacketHistoryCut (fun _ => cvqcPrivate3_Width v) bell h (0+j.val)).2)

/-- The fixed ciphertext operator of a strict original Bell refinement
is the adaptive direct operator at the same fixed complete history. -/
theorem originalDecoderDirectOuter_adaptive {v n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (cap : ℕ) (bell : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (h : NativePacketPauliHistory (fun _ => cvqcPrivate3_Width v) bell 11)
    (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel)
    (G : Matrix (Qubits n) (OriginalDecoderBasis v R 0) ℂ) :
    let m : ℕ → ℕ := fun _ => cvqcPrivate3_Width v
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (bell j).outW.length => originalDecoderBellSelector v cap raw
    let W := originalDecoderPrepareAt v R (Equiv.refl _)
    let A := originalDecoderFinalBasis v R
    originalDecoderDirectOuter cap (originalDecoderAdaptiveFields v cap bell next initial h) π b
      (originalDecoderAdaptivePauliTape v bell h) G =
      (nativePreparedPacketDirectHistoryOperator m bell select next initial (fun j _ => W j) G 11 h).submatrix id A.symm := by
  intro m select W A
  let path := nativePacketHistoryReadPath m bell next initial h select (fun _ => ∅)
  let fields := originalDecoderAdaptiveFields v cap bell next initial h
  let tape := originalDecoderAdaptivePauliTape v bell h
  let actual := originalDecoderLiteralReadPath cap fields π b
  let prepared := nativePreparedPacketDirectHistoryOperator m bell select next initial (fun j _ => W j) G 11 h
  have hPath : actual.fixedDirectPauliOperator W 0 11 tape G = path.fixedDirectPauliOperator W 0 11 tape G := by
    unfold actual originalDecoderLiteralReadPath
    exact fixedDirectReadPath_guard_irrel (m := m) fields (fun _ => originalDecoderBellSelector v cap) _ _ W 0 11 tape G
  have hHistory := nativePacketHistoryReadPath_directOperator m bell next initial select (fun _ => ∅)
    (fun j _ => W j) G 11 h
  dsimp only at hHistory
  have hEnd : path.fixedDirectPauliOperator W 0 11 tape G = prepared := by
    change path.fixedDirectPauliOperator W 0 11 tape G = prepared.submatrix id (Equiv.refl _)
    exact hHistory
  change (actual.fixedDirectPauliOperator W 0 11 tape G).submatrix id A.symm = prepared.submatrix id A.symm
  rw [hPath,hEnd]
  rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZRetainedSuffix


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ

/-- Compare the two original controllers on extensions of their
accepted Four histories. Equal retained pads and clipped CCZ replies
give the same output guard, retained state and active command. -/
theorem protocolOriginalCCZController_retainedSuffix
    {v depth ambient : ℕ} (R T : NativeCCZRun v depth ambient) (hRetained : R.RetainedKeysEq T)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V prior : ClassicalVerifier) (retained : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (start : ℕ) (leftTape rightTape : Str) (left right : Transcript) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let L := R.stateAt split tracks start cap left
    let M := T.stateAt split tracks start cap right
    let state (z : Option (NativeCCZKeyState v)) := encOpt (z.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))
    let sendL (h : left.length-start < R.horizon) := (L.map (R.command split tracks (left.length-start)
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD []
    let sendR (h : right.length-start < T.horizon) := (M.map (T.command split tracks (right.length-start)
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD []
    left.length = right.length →
    (∀ j, start ≤ j → (left.getD j ([],[])).2.take cap = (right.getD j ([],[])).2.take cap) →
    retained (V.view x leftTape left) = state L →
    retained (V.view x rightTape right) = state M →
    prior.output (prior.view x leftTape left) = L.map (fun _ => []) →
    prior.output (prior.view x rightTape right) = M.map (fun _ => []) →
    (∀ h, V.next (V.view x leftTape left) = sendL h) →
    (∀ h, V.next (V.view x rightTape right) = sendR h) →
    L = M ∧ retained (V.view x leftTape left) = retained (V.view x rightTape right) ∧
      prior.output (prior.view x leftTape left) = prior.output (prior.view x rightTape right) ∧
      (left.length-start < R.horizon → V.next (V.view x leftTape left) = V.next (V.view x rightTape right)) := by
  intro x cap L M state sendL sendR hLen hRaw hL hR hOutL hOutR hNextL hNextR
  have hState : L = M := hRetained.stateAt split tracks start cap left right hLen hRaw
  have hOutput : prior.output (prior.view x leftTape left) = prior.output (prior.view x rightTape right) := by
    rw [hOutL,hOutR,hState]
  refine ⟨hState,hL.trans ((congrArg state hState).trans hR.symm),hOutput,?_⟩
  intro hr
  have ht : right.length-start < T.horizon := by rw [← hLen,← hRetained.horizon]; exact hr
  rw [hNextL hr,hNextR ht]
  unfold sendL sendR
  rw [hState]
  have hAt {j k : ℕ} (he : j = k) (hj : j < T.horizon) (hk : k < T.horizon) :
      T.command split tracks j (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hj =
        T.command split tracks k (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hk := by
    subst k
    rfl
  have ht' : left.length-start < T.horizon := hRetained.horizon ▸ hr
  have hSend : R.command split tracks (left.length-start) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hr =
      T.command split tracks (right.length-start) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) ht :=
    (funext (hRetained.command split tracks (left.length-start) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) hr ht')).trans
      (hAt (congrArg (fun j => j-start) hLen) ht' ht)
  rw [hSend]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveTailFields


set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate5_BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)

private def cvqcPrivate5_afterSyndrome {n : ℕ} (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (syn : Qubits (step 141).outW.length) : Transcript := prior ++ [(next prior,List.ofFn syn)]

private def cvqcPrivate5_afterInverse {n : ℕ} (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (syn : Qubits (step 141).outW.length) (inv : Qubits (step 142).outW.length) : Transcript :=
  let t := cvqcPrivate5_afterSyndrome step next prior syn
  t ++ [(next t,List.ofFn inv)]

private theorem cvqcPrivate5_tailRaw_offset {R : ℕ → Type} (f : ∀ j, R (143+j)) {a b : ℕ} (h : a = b) :
    cast (congrArg (fun j => R (143+j)) h) (f a) = f b := by
  cases h
  rfl

/-- The original syndrome, inverse program and eleven Bell replies share
one native continuation from the exact completed fourteen-use prior. -/
noncomputable def originalNodeAdaptiveTailFields (v : ℕ) {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (syn : Qubits (step 141).outW.length) (inv : Qubits (step 142).outW.length)
    (h : NativePacketPauliHistory (fun _ => cvqcPrivate5_BellWidth v) (fun j => step (143+j)) 11) : NativePacketPathFields n :=
  let B := originalDecoderAdaptiveFields v cap (fun j => step (143+j)) next (cvqcPrivate5_afterInverse step next prior syn inv) h
  let msg (k : ℕ) := if k = 141 then next prior else if k = 142 then next (cvqcPrivate5_afterSyndrome step next prior syn)
    else B.msg (k-143)
  let raw (k : ℕ) : Qubits (step k).outW.length :=
    if h₁ : k = 141 then cast (congrArg (fun a => Qubits (step a).outW.length) h₁.symm) syn
    else if h₂ : k = 142 then cast (congrArg (fun a => Qubits (step a).outW.length) h₂.symm) inv
    else if h₃ : 143 ≤ k then
      cast (congrArg (fun a => Qubits (step a).outW.length) (Nat.add_sub_of_le h₃)) (B.raw (k-143))
    else 0
  ⟨step,msg,raw⟩

/-- The first two original tail replies retain their exact fields. -/
theorem originalNodeAdaptiveTailFields_syndrome_inverse (v : ℕ) {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (syn : Qubits (step 141).outW.length) (inv : Qubits (step 142).outW.length)
    (h : NativePacketPauliHistory (fun _ => cvqcPrivate5_BellWidth v) (fun j => step (143+j)) 11) :
    let F := originalNodeAdaptiveTailFields v cap step next prior syn inv h
    F.msg 141 = next prior ∧ F.raw 141 = syn ∧
      F.msg 142 = next (prior ++ [(next prior,List.ofFn syn)]) ∧ F.raw 142 = inv := by
  simp [originalNodeAdaptiveTailFields,cvqcPrivate5_afterSyndrome]

/-- The original decoder suffix is the same Bell history, with adaptive
messages seeded by the literal syndrome and inverse replies. -/
theorem originalNodeAdaptiveTailFields_bell (v : ℕ) {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (syn : Qubits (step 141).outW.length) (inv : Qubits (step 142).outW.length)
    (h : NativePacketPauliHistory (fun _ => cvqcPrivate5_BellWidth v) (fun j => step (143+j)) 11) :
    let t := prior ++ [(next prior,List.ofFn syn)]
    let u := t ++ [(next t,List.ofFn inv)]
    originalNodeFieldSuffix (originalNodeAdaptiveTailFields v cap step next prior syn inv h) 143 =
      originalDecoderAdaptiveFields v cap (fun j => step (143+j)) next u h := by
  intro t u
  have hMsg (j : ℕ) : 143+j ≠ 141 ∧ 143+j ≠ 142 ∧ 143 ≤ 143+j ∧ 143+j-143 = j := by omega
  unfold originalNodeFieldSuffix originalNodeAdaptiveTailFields originalDecoderAdaptiveFields
  dsimp only
  congr 1
  · funext j
    have h := hMsg j
    simp only [h.1,h.2.1,if_false,h.2.2.2,t,u,cvqcPrivate5_afterInverse,cvqcPrivate5_afterSyndrome]
  · funext j
    have hj := hMsg j
    simp only [hj.1,hj.2.1,dif_neg not_false,hj.2.2.1,dif_pos,t,u,cvqcPrivate5_afterInverse,cvqcPrivate5_afterSyndrome]
    exact cvqcPrivate5_tailRaw_offset (R := fun k => Qubits (step k).outW.length)
      (originalDecoderAdaptiveFields v cap (fun j => step (143+j)) next u h).raw hj.2.2.2

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedUseRecord


set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev cvqcPrivate6_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate6_Ret := P.OriginalDecoderRetainedBasis node member

@[instance_reducible] private noncomputable def cvqcPrivate6_retainedFintype {v : ℕ} {R : Type*} [Fintype R] :
    Fintype (OriginalDecoderPadReference v R) := inferInstance

private theorem cvqcPrivate6_reconstructed_mul_fixed {v : ℕ} {R B : Type*} [Fintype R] [DecidableEq R]
    (I : Fintype (OriginalDecoderPadReference v R))
    (p : OriginalDecoderOutsideData → Pad (Positions v)) (Ω : Matrix R R ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    let U : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ Ω)
    let T := originalDecoderRetainedPauli (Ref := R) p
    letI := I
    G * U = G → (G*T)*U = G*T := by
  cases Subsingleton.elim I (cvqcPrivate6_retainedFintype : Fintype (OriginalDecoderPadReference v R))
  dsimp only
  intro hG
  have hTU := originalDecoderRetainedPauli_commuteExternal p Ω
  dsimp only at hTU
  rw [Matrix.mul_assoc,hTU,← Matrix.mul_assoc,hG]

/-- Absorbing the one-bad decoder correction leaves the original
literal use-report support unchanged before either retirement. -/
theorem originalNodeReconstructedCiphertext_fixedUseRecord {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (Q : Matrix (Qubits n) (P.cvqcPrivate6_Ret node member) ℂ) :
    let D := P.originalNodeDecoderFixedUseRecord node member split tr raw
    let U := (1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ D)
    let T := originalDecoderRetainedPauli (Ref := P.cvqcPrivate6_Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    Q * U = Q → (Q*T)*U = Q*T :=
  cvqcPrivate6_reconstructed_mul_fixed (P.originalDecoderRetainedBasis_fintype node member)
    (originalDecoderReconstructedOutsidePauli bad syn) _ Q

/-- Absorbing the exact one-bad outside decoder Pauli leaves the same
fixed original use report on the residual after both retirements. -/
theorem originalNodeReconstructedRetiredOuter_fixedUseRecord {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (Q : Matrix (Qubits n) (P.cvqcPrivate6_Ret node member) ℂ)
    (hQ : Q * ((1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ
        P.originalNodeDecoderFixedUseRecord node member split tr raw)) = Q)
    (i : OriginalDecoderInactiveSlot → Report v) (l : SyndromeRetiredBank v) :
    let D := originalDecoderActiveBasis v (P.cvqcPrivate6_Ext node member)
    let E := P.originalDecoderActiveLowerBasis node member
    let T := originalDecoderRetainedPauli (Ref := P.cvqcPrivate6_Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let H := discardedResourceResidual ((Q*T).submatrix id D.symm) i
    let K := discardedResourceResidual (H.submatrix id E.symm) l
    K * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = K := by
  intro D E T H K
  let M : Matrix (Qubits n) (P.cvqcPrivate6_Ret node member) ℂ := Q*T
  have hM := cvqcPrivate6_reconstructed_mul_fixed (P.originalDecoderRetainedBasis_fintype node member)
    (originalDecoderReconstructedOutsidePauli bad syn)
    (P.originalNodeDecoderFixedUseRecord node member split tr raw) Q hQ
  exact P.originalNodeRetiredOuter_fixedUseRecord node member split tr raw M hM i l

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalCleanBellMass


set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate7_Word (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev cvqcPrivate7_Basis (v : ℕ) := OriginalDecoderPadReference v Unit

private theorem cvqcPrivate7_decoderRow_trace {B : Type*} [Fintype B] (ψ : B → ℂ) :
    (amplitudeDensity ψ).trace.re = nativePlainMass ψ := by
  simp only [nativePlainMass,amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem cvqcPrivate7_originalDecoderRetainedPad_adjoint {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) :
    let M := originalDecoderRetainedPad π o (1 : Matrix Unit Unit ℂ)
    M * Mᴴ = 1 := by
  intro M
  let E := originalDecoderRetainedReportEquiv v Unit
  let K := packetBankPadMatrix π (originalDecoderRetainedKeyEquiv v o)
  have hM : M = (K ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix E E := originalDecoderRetainedPad_packetBank π o 1
  have hK : K * Kᴴ = 1 := packetBankPadMatrix_mul_conjTranspose _ _
  rw [hM,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hK,Matrix.one_mul,Matrix.one_kronecker_one]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]

private theorem cvqcPrivate7_traceExtracted_reindex_re {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    (E : A ≃ B × R) (ρ : Matrix A A ℂ) :
    (traceExtracted (ρ.submatrix E.symm E.symm)).trace.re = ρ.trace.re := by
  rw [traceExtracted_trace]
  exact congrArg Complex.re (Equiv.sum_comp E.symm (fun a => ρ a a))

/-- The ideal complete parent and decoder residue form a unit column
on the exact physical original retained decoder carrier. -/
theorem originalDecoderMagicColumn_weight {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) :
    nativePlainMass (originalDecoderMagicColumn π o b (fun _ : Unit => 1)) = 1 := by
  let η := fun _ : Unit => (1 : ℂ)
  let E := originalDecoderActiveBasis v Unit
  let k := originalDecoderFinalKeys π o b
  let φ := originalDecoderMagicColumn π o b η
  let ψ := originalDecoderLiveMagicColumn π (k ∘ firstCandidateAddress) η
  have hDensity : traceExtracted ((amplitudeDensity φ).submatrix E.symm E.symm) = amplitudeDensity ψ :=
    originalDecoderDecodedColumn_traceInactive π k η
  have hTrace : nativePlainMass φ = nativePlainMass ψ := by
    have h := congrArg (fun M => M.trace.re) hDensity
    rwa [cvqcPrivate7_traceExtracted_reindex_re,cvqcPrivate7_decoderRow_trace,cvqcPrivate7_decoderRow_trace] at h
  rw [hTrace]
  unfold nativePlainMass ψ originalDecoderLiveMagicColumn
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,η,mul_one]
  exact authenticatedMagicColumn_weight _ _

private noncomputable def cvqcPrivate7_originalDecoderUnitClearBellInput (v : ℕ) :
    (Fin 11 → BellRecord v) → cvqcPrivate7_Basis v → ℂ :=
  encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput (fun _ : Unit => 1)))

/-- The scalar of one clean decoded Bell label is exactly the measured
word dimension times its original compatible clear-row probability. -/
theorem originalDecoderCleanWeight_rowMass {v n : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields n) (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    (Fintype.card (Fin 11 → cvqcPrivate7_Word v) : ℝ) * (∑ y : OriginalDecoderLabelOutcomes π cap F b,
      nativePlainMass (originalDecoderLiteralClearRow π cap F b (fun _ => (0,0)) (cvqcPrivate7_originalDecoderUnitClearBellInput v) y)) =
      originalDecoderCleanWeight π o b raw := by
  intro raw
  let η := fun _ : Unit => (1 : ℂ)
  let P := originalDecoderRetainedPad π o (1 : Matrix Unit Unit ℂ)
  let φ := cvqcPrivate7_originalDecoderUnitClearBellInput v
  let w (b : Fin 11 → BellLabel) := (originalDecoderLiteralClearDensity π cap F b (fun _ => (0,0)) φ (1 : Matrix (cvqcPrivate7_Basis v) _ ℂ)).trace.re
  let c := (Fintype.card (Fin 11 → cvqcPrivate7_Word v) : ℝ)
  have hP : P*Pᴴ = 1 := cvqcPrivate7_originalDecoderRetainedPad_adjoint π o
  have hP' : Pᴴ*P = 1 := mul_eq_one_comm.mp hP
  have hInv : (Pᴴ)ᴴ*Pᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,hP]
  have hWeight (b : Fin 11 → BellLabel) : c * w b = originalDecoderCleanWeight π o b raw := by
    have h := originalDecoderLiteralClearDensity_magic π cap F b o η (Pᴴ : Matrix (cvqcPrivate7_Basis v) (cvqcPrivate7_Basis v) ℂ) hWidth
    dsimp only at h
    have h' := congrArg (fun M => M.trace.re) h
    change ((Fintype.card (Fin 11 → cvqcPrivate7_Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F b
      (fun _ => (0,0)) φ (Pᴴ*P)).trace.re =
        ((↑(originalDecoderCleanWeight π o b raw) : ℂ) • amplitudeDensity (Pᴴ *ᵥ originalDecoderMagicColumn π o b η)).trace.re at h'
    rw [hP'] at h'
    simp only [Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_natCast,Complex.re_ofReal_mul,cvqcPrivate7_decoderRow_trace] at h'
    rw [nativePlainMass_isometry Pᴴ hInv,originalDecoderMagicColumn_weight π o b,mul_one] at h'
    exact h'
  have hRows (b : Fin 11 → BellLabel) : w b =
      ∑ y : OriginalDecoderLabelOutcomes π cap F b,
        nativePlainMass (originalDecoderLiteralClearRow π cap F b (fun _ => (0,0)) φ y) := by
    unfold w
    rw [originalDecoderLiteralClearDensity_rows]
    simp only [Matrix.one_mulVec,Matrix.trace_sum,Complex.re_sum,cvqcPrivate7_decoderRow_trace]
  rw [← hRows b]
  exact hWeight b

private theorem cvqcPrivate7_normalizedSum_le {B : Type*} [Fintype B] (c : ℝ) (f w : B → ℝ)
    (hc : c ≠ 0) (hWeight : ∀ b, c * f b = w b) (hSum : (∑ b, f b) ≤ 1) :
    c⁻¹ * (∑ b, w b) ≤ 1 := by
  simp only [← hWeight,← Finset.mul_sum,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  exact hSum

private theorem cvqcPrivate7_originalDecoderUnitClearBellInput_weight (v : ℕ) :
    (∑ x : (Fin 11 → BellRecord v) × cvqcPrivate7_Basis v, ‖cvqcPrivate7_originalDecoderUnitClearBellInput v x.1 x.2‖ ^ 2) = 1 := by
  have h := originalDecoderCleanBellInput_weight (v := v) (fun _ : Unit => 1)
  simpa only [cvqcPrivate7_originalDecoderUnitClearBellInput,originalDecoderCleanBellInput,Fintype.sum_unique,norm_one,one_pow] using h

attribute [local irreducible] cvqcPrivate7_originalDecoderUnitClearBellInput originalDecoderCleanWeight originalDecoderLiteralClearRow

private noncomputable def cvqcPrivate7_originalDecoderUnitRowMass {v n : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields n) (b : Fin 11 → BellLabel) : ℝ :=
  ∑ y : OriginalDecoderLabelOutcomes π cap F b,
    nativePlainMass (originalDecoderLiteralClearRow π cap F b (fun _ => (0,0)) (cvqcPrivate7_originalDecoderUnitClearBellInput v) y)

private theorem cvqcPrivate7_originalDecoderUnitRowMass_sum_le {v n : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields n) : (∑ b, cvqcPrivate7_originalDecoderUnitRowMass π cap F b) ≤ 1 := by
  unfold cvqcPrivate7_originalDecoderUnitRowMass
  exact (originalDecoderLiteralClearRows_totalMass_le (R := Unit) π cap F (fun _ => (0,0))
    (cvqcPrivate7_originalDecoderUnitClearBellInput v)).trans_eq (cvqcPrivate7_originalDecoderUnitClearBellInput_weight v)

private theorem cvqcPrivate7_originalDecoderBellWordCard_ne_zero (v : ℕ) :
    (Fintype.card (Fin 11 → cvqcPrivate7_Word v) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- The original low clean decoder's scalar after division by the
complete measured-word dimension is a subprobability across all
strict decoded Bell labels. -/
theorem originalDecoderCleanWeight_normalized_sum_le {v n : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields n) (o : OriginalDecoderOutsidePads v)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    (Fintype.card (Fin 11 → cvqcPrivate7_Word v) : ℝ)⁻¹ * (∑ b : Fin 11 → BellLabel, originalDecoderCleanWeight π o b raw) ≤ 1 := by
  intro raw
  have hEach (b : Fin 11 → BellLabel) : (Fintype.card (Fin 11 → cvqcPrivate7_Word v) : ℝ) *
      cvqcPrivate7_originalDecoderUnitRowMass π cap F b =
      originalDecoderCleanWeight π o b raw := originalDecoderCleanWeight_rowMass π cap F o b hWidth
  exact cvqcPrivate7_normalizedSum_le (B := Fin 11 → BellLabel) _ (cvqcPrivate7_originalDecoderUnitRowMass π cap F)
    (fun b => originalDecoderCleanWeight π o b raw) (cvqcPrivate7_originalDecoderBellWordCard_ne_zero v) hEach
    (cvqcPrivate7_originalDecoderUnitRowMass_sum_le π cap F)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalTailParentHistories


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev cvqcPrivate8_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate8_Load := P.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate8_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate8_BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate8_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The literal accepted original syndrome and eleven decoder replies
at a completed original use cut split into pure parent and passive
amplitudes. Every absorbed basis report is at its original address. -/
theorem originalNodeArbitraryTailRetiredDensity_parentHistories {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (records : Fin 14 → UseBankReports v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.cvqcPrivate8_Load node member)) ℂ)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (D : RegisterBasis v 42 → P.cvqcPrivate8_Ext node member → ℂ) :
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let BF := originalNodeFieldSuffix F 143
    let m : ℕ → ℕ := fun _ => cvqcPrivate8_BellWidth v
    let path := originalDecoderLiteralReadPath cap BF π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : NativeMeasuredWord (cvqcPrivate8_BellWidth v)) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let E := originalDecoderActiveBasis v (P.cvqcPrivate8_Ext node member)
    let L := P.originalDecoderActiveLowerBasis node member
    let A := P.originalNodeRetiredParentChart node member split tr
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G' * Sᴴ) (F.raw 141)
    P.originalNodeArbitraryTailRetiredDensity node member π cap F decoded k D G' =
      if 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length then
        ∑ s : cvqcPrivate8_Syn v × cvqcPrivate8_Syn v, ∑ z ∈ nativeOriginalSyndromeAccept v π,
          let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
          let B := (J * K s) * Wᴴ
          ∑ d : OriginalDecoderPauliTape v,
            let Q := originalDecoderDirectOuter cap BF π decoded d B
            let H (i : cvqcPrivate8_Inactive v) := discardedResourceResidual (Q.submatrix id E.symm) i
            let H' (i : cvqcPrivate8_Inactive v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((H i).submatrix id L.symm) l
            let K' (i : cvqcPrivate8_Inactive v) (l : SyndromeRetiredBank v) :=
              P.originalNodeRetiredParentOperator node member split tr records (H' i l)
            ∑ y : Y,
              let a := originalDecoderLiteralClearRow π cap BF decoded (originalDecoderAbsolutePauliTape d) φ y
              let x (i : cvqcPrivate8_Inactive v) (l : SyndromeRetiredBank v) t :=
                P.originalNodeDoubleRetiredClearColumn node member π decoded k a i l (A.symm (t,records))
              ∑ i : cvqcPrivate8_Inactive v, ∑ l : SyndromeRetiredBank v, ∑ j : cvqcPrivate8_Inactive v, ∑ t : SyndromeRetiredBank v,
                amplitudeDensity (K' i l *ᵥ x j t)
      else 0 := by
  intro G' S W J BF m path w test Y E L A K
  by_cases h : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
  · simp only [originalNodeArbitraryTailRetiredDensity,if_pos h]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro y _
    let Q := originalDecoderDirectOuter cap BF π decoded d ((J * K s) * Wᴴ)
    let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
    let a := originalDecoderLiteralClearRow π cap BF decoded (originalDecoderAbsolutePauliTape d) φ y
    have hQ := P.originalNodeCiphertextTail_fixedUseRecord node member split tr records G π cap F decoded s d
    dsimp only at hQ
    exact P.originalNodeArbitraryRetiredParent_density node member split tr records Q hQ π decoded k a
  · simp only [originalNodeArbitraryTailRetiredDensity,if_neg h]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeOrderMean


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

private abbrev cvqcPrivate9_Order := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate9_UseLabels := Fin 14 → UseDecodedRecord

/-- For fixed original decoded use reports, the actual ordered member
choices are a permutation of the independent original control bits. -/
def originalNodeSelectedOrderEquiv (b : cvqcPrivate9_UseLabels) : Equiv.Perm cvqcPrivate9_Order where
  toFun o i := orderedNativeUseMembers (useDecodedBit (b i).2.2) (o i)
  invFun u i := orderedNativeUseMembers (useDecodedBit (b i).2.2) (u i)
  left_inv o := by
    funext i g
    change xor (useDecodedBit (b i).2.2 g) (xor (useDecodedBit (b i).2.2 g) (o i g)) = o i g
    cases useDecodedBit (b i).2.2 g <;> cases o i g <;> rfl
  right_inv u := by
    funext i g
    change xor (useDecodedBit (b i).2.2 g) (xor (useDecodedBit (b i).2.2 g) (u i g)) = u i g
    cases useDecodedBit (b i).2.2 g <;> cases u i g <;> rfl

theorem originalNodeSelectedOrderEquiv_match (b : cvqcPrivate9_UseLabels) (u : cvqcPrivate9_Order) :
    ∀ i, u i = orderedNativeUseMembers (useDecodedBit (b i).2.2) ((originalNodeSelectedOrderEquiv b).symm u i) := by
  intro i
  exact congrFun ((originalNodeSelectedOrderEquiv b).apply_symm_apply u).symm i

theorem originalNodeSelectedOrderEquiv_iff (b : cvqcPrivate9_UseLabels) (u o : cvqcPrivate9_Order) :
    (∀ i, u i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (o i)) ↔
      o = (originalNodeSelectedOrderEquiv b).symm u := by
  constructor
  · intro h
    exact (originalNodeSelectedOrderEquiv b).eq_symm_apply.mpr (funext h).symm
  · rintro rfl
    exact originalNodeSelectedOrderEquiv_match b u

private theorem cvqcPrivate9_originalNodeSelectedOrder_sum {B Y : Type*} [Fintype B] [AddCommMonoid Y]
    (labels : B → cvqcPrivate9_UseLabels) (read : cvqcPrivate9_Order → B → cvqcPrivate9_Order → Y) :
    (∑ o : cvqcPrivate9_Order, ∑ u : cvqcPrivate9_Order, ∑ b : B,
      (if ∀ i, u i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i) then read u b o else 0)) =
      ∑ u : cvqcPrivate9_Order, ∑ b : B, read u b ((originalNodeSelectedOrderEquiv (labels b)).symm u) := by
  let E (b : B) := originalNodeSelectedOrderEquiv (labels b)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [originalNodeSelectedOrderEquiv_iff]
  exact (Finset.sum_eq_single_of_mem ((E b).symm u) (Finset.mem_univ _)
    (f := fun o => if o = (E b).symm u then read u b o else 0)
    (fun o _ ho => if_neg ho)).trans (if_pos rfl)

/-- Keep the physical selection in the outer index and substitute the
unique compatible original order in every decoded refinement. Any
inherited weights may depend on that original private order. -/
theorem originalNodeSelectedOrder_average {B Y : Type*} [Fintype B] [AddCommMonoid Y] [Module ℂ Y]
    (labels : B → cvqcPrivate9_UseLabels) (read : cvqcPrivate9_Order → B → cvqcPrivate9_Order → Y) :
    (Fintype.card cvqcPrivate9_Order : ℂ)⁻¹ • ∑ o : cvqcPrivate9_Order, ∑ u : cvqcPrivate9_Order, ∑ b : B,
      (if ∀ i, u i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i) then read u b o else 0) =
      (Fintype.card cvqcPrivate9_Order : ℂ)⁻¹ • ∑ u : cvqcPrivate9_Order, ∑ b : B, read u b ((originalNodeSelectedOrderEquiv (labels b)).symm u) :=
  congrArg ((_ : ℂ) • ·) (cvqcPrivate9_originalNodeSelectedOrder_sum labels read)

/-- A bound independent of the current private order is charged at the
uniform rate for each actual public member choice. -/
theorem originalNodeSelectedOrder_mean_le {B : Type*} [Fintype B] (labels : B → cvqcPrivate9_UseLabels)
    (read : cvqcPrivate9_Order → B → cvqcPrivate9_Order → ℝ) (charge : cvqcPrivate9_Order → B → ℝ)
    (hCharge : ∀ u b o, read u b o ≤ charge u b) :
    (Fintype.card cvqcPrivate9_Order : ℝ)⁻¹ * (∑ o : cvqcPrivate9_Order, ∑ u : cvqcPrivate9_Order, ∑ b : B,
      if ∀ i, u i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i) then read u b o else 0) ≤
      (Fintype.card cvqcPrivate9_Order : ℝ)⁻¹ * ∑ u : cvqcPrivate9_Order, ∑ b : B, charge u b := by
  rw [cvqcPrivate9_originalNodeSelectedOrder_sum labels read]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun b _ => hCharge u b _

/-- At a fixed disclosed member, each strict decoded term contributes
on exactly one current order sample. -/
theorem originalNodeFixedMember_orderMean_le {B : Type*} [Fintype B] (labels : B → cvqcPrivate9_UseLabels)
    (member : cvqcPrivate9_Order) (read : B → cvqcPrivate9_Order → ℝ) (charge : B → ℝ)
    (hCharge : ∀ b o, read b o ≤ charge b) :
    (Fintype.card cvqcPrivate9_Order : ℝ)⁻¹ * (∑ o : cvqcPrivate9_Order, ∑ b : B,
      if ∀ i, member i = orderedNativeUseMembers (useDecodedBit (labels b i).2.2) (o i) then read b o else 0) ≤
      (Fintype.card cvqcPrivate9_Order : ℝ)⁻¹ * ∑ b : B, charge b := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [originalNodeSelectedOrderEquiv_iff]
  let o := (originalNodeSelectedOrderEquiv (labels b)).symm member
  rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _) (fun t _ ht => if_neg ht),if_pos rfl]
  exact hCharge b o

/-- A complete strict clear refinement fixes exactly one original
private order per executed node. The uniform cost of a fixed disclosed
member history is the product of those independent probabilities. -/
theorem originalForestSelectedOrder_mean {K Y : Type*} [Fintype K] [DecidableEq K] [AddCommMonoid Y] [Module ℂ Y]
    (labels : K → cvqcPrivate9_UseLabels) (member : K → cvqcPrivate9_Order) (read : (K → cvqcPrivate9_Order) → Y) :
    let selected (i : K) := (originalNodeSelectedOrderEquiv (labels i)).symm (member i)
    ((Fintype.card cvqcPrivate9_Order : ℂ)⁻¹)^(Fintype.card K) • read selected =
      (Fintype.card (K → cvqcPrivate9_Order) : ℂ)⁻¹ • ∑ order : K → cvqcPrivate9_Order,
        if ∀ i j, member i j = orderedNativeUseMembers (useDecodedBit (labels i j).2.2) (order i j)
          then read order else 0 := by
  intro selected
  have hOrder (o : K → cvqcPrivate9_Order) :
      (∀ i j, member i j = orderedNativeUseMembers (useDecodedBit (labels i j).2.2) (o i j)) ↔ o = selected := by
    constructor
    · intro h
      exact funext fun i => (originalNodeSelectedOrderEquiv (labels i)).eq_symm_apply.mpr (funext (h i)).symm
    · rintro rfl i
      exact originalNodeSelectedOrderEquiv_match (labels i) (member i)
  have hsum : (∑ o : K → cvqcPrivate9_Order, if o = selected then read o else 0) = read selected :=
    (Finset.sum_eq_single_of_mem selected (Finset.mem_univ _)
      (f := fun o => if o = selected then read o else 0) (fun o _ ho => if_neg ho)).trans (if_pos rfl)
  have hcard : (Fintype.card (K → cvqcPrivate9_Order) : ℂ)⁻¹ =
      ((Fintype.card cvqcPrivate9_Order : ℂ)⁻¹)^(Fintype.card K) := by
    rw [show Fintype.card (K → cvqcPrivate9_Order) = (Fintype.card cvqcPrivate9_Order)^(Fintype.card K) from Fintype.card_fun]
    rw [Nat.cast_pow,inv_pow]
  have hselect : (∑ o : K → cvqcPrivate9_Order,
      if ∀ i j, member i j = orderedNativeUseMembers (useDecodedBit (labels i j).2.2) (o i j)
        then read o else 0) = read selected := by
    refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) hsum
    exact if_congr (hOrder o) rfl rfl
  rw [hselect,hcard]

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end


