-- Prove2me | Definitions.hex_52.hex_13.Def_CVQC_CCZ_44c0afe4f6
-- name    : CVQC_CCZ_44c0afe4f6
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T07:32:28.221473+00:00
-- url     : https://prove2.me/theorems/5213c7d1-2949-547f-bb3b-760d23cd5ef7
-- title:
--   CCZ Original Continuation Readout
-- statement:
--   - **CCZ Original Continuation Readout.** On the original admitted live frontier, equal public placement, future orders and effective keys give the same entire accepted native readout for every incoming matrix. The continuing target is read only on buffers admitted by their own original controllers.
--   - **CCZ Original Boundary Continuation.** Admitted original pad witnesses with the same effective live boundary have the identical actual native continuation. Their sender equalities come directly from their own original verifier transcripts.
--   - **CCZ Original Forest Family Readout.** On the same surviving physical pads, the actual original chronological native reader is independent of the private refinement used to realize the boundary.
--   - **CCZ Original Forest Actual Readout.** The actual branch uses the recorded physical pad on every currently occupied original resource packet.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalContinuationReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalContinuationReadout.lean), [Lem_QSampVerif_ProtocolCCZOriginalBoundaryContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalBoundaryContinuation.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestFamilyReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestFamilyReadout.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestActualReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestActualReadout.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestActualSuccessor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestActualSuccessor.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestStartGroups](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestStartGroups.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestAdmission](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestAdmission.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestStartProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestStartProduct.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestObserver](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestObserver.lean), [Lem_QSampVerif_ProtocolCCZOriginalBoundaryNodeFold](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalBoundaryNodeFold.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestPublicChoice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestPublicChoice.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalContinuationReadout.lean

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

import Definitions.hex_8b.hex_e0.Def_CVQC_Protocol_b3b7efe3e3


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalContinuationReadout


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9400

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryOn

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode NativeFixedTranscript
open scoped Matrix

variable {v depth ambient : ℕ} {R T : NativeCCZRun v depth ambient}

private abbrev cvqcPrivate1_Rounds := cczDistillationNodeRounds

/-- On the original admitted live frontier, equal public placement,
future orders and effective keys give the same entire accepted native
readout for every incoming matrix. The continuing target is read only
on buffers admitted by their own original controllers. -/
theorem nativeAcceptedOutput_eq_of_boundary {O : Type*} [DecidableEq O] {past : ℕ}
    (h : R.SuffixGeometryOn T (past*cvqcPrivate1_Rounds)) (P : Prover) (next other : Transcript → Str)
    (output answer : Transcript → Option O)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (count remaining cap offset gates reports : ℕ) (left right : Transcript) (s t : NativeCCZKeyState v) :
    let begin := past*cvqcPrivate1_Rounds
    let start := offset+begin
    let old (j : Fin (cczRootJobIndices R.jobs).length) : CCZPublicMembers depth :=
      cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
    let scope := R.boundaryPadSlots past old
    let L := R.stateAt split tracks offset cap
    let U := T.stateAt split tracks offset cap
    left.length = start → right.length = start → begin+count ≤ R.horizon →
    L left = some s → U right = some t → R.OriginalBoundaryAgreement T past scope s t →
    (∀ a : Path P start count,
      let τ := adaptiveResourceHistory P next start count a left
      ∀ j < count, ∀ fit : begin+j < R.horizon,
        let q := τ.take (start+j)
        next q = (((L q).map (R.command split tracks (begin+j) gates reports fit)).getD []).take cap) →
    (∀ a : Path P start count,
      let τ := adaptiveResourceHistory P other start count a right
      ∀ j < count, ∀ fit : begin+j < T.horizon,
        let q := τ.take (start+j)
        other q = (((U q).map (T.command split tracks (begin+j) gates reports fit)).getD []).take cap) →
    (∀ a : Path P start count,
      let τ := adaptiveResourceHistory P next start count a left
      L τ = none → ∀ q, τ <+: q → output q = none) →
    (∀ a : Path P start count,
      let τ := adaptiveResourceHistory P other start count a right
      U τ = none → ∀ q, τ <+: q → answer q = none) →
    (∀ a : Path P start count,
      let τ := adaptiveResourceHistory P next start count a left
      let σ := adaptiveResourceHistory P other start count a right
      ∀ x y, L τ = some x → U σ = some y → R.OriginalBoundaryAgreement T past scope x y →
      nativeAcceptedOutputLinear P next output (start+count) remaining τ =
        nativeAcceptedOutputLinear P other answer (start+count) remaining σ) →
    nativeAcceptedOutputLinear P next output start (count+remaining) left =
      nativeAcceptedOutputLinear P other answer start (count+remaining) right := by
  intro begin start old scope L U hLeft hRight hCount hs ht hp hNext hOther hReject hReject' hTerminal
  apply LinearMap.ext
  intro ρ
  funext z
  change nativeAcceptedOutput P next output start (count+remaining) left ρ z =
    nativeAcceptedOutput P other answer start (count+remaining) right ρ z
  have hStop (a : Path P start count) :
      let q := adaptiveResourceHistory P next start count a left
      (L q).isSome = false → ∀ r, q <+: r → output r = none := by
    intro q hx
    apply hReject a
    cases he : L q <;> simp [he] at hx ⊢
  have hStop' (a : Path P start count) :
      let q := adaptiveResourceHistory P other start count a right
      (U q).isSome = false → ∀ r, q <+: r → answer r = none := by
    intro q hx
    apply hReject' a
    cases he : U q <;> simp [he] at hx ⊢
  rw [nativeAcceptedOutput_resourceCut P next output (fun q => (L q).isSome) start count remaining left hStop,
    nativeAcceptedOutput_resourceCut P other answer (fun q => (U q).isSome) start count remaining right hStop']
  apply Finset.sum_congr rfl
  intro a _
  let τ := adaptiveResourceHistory P next start count a left
  let σ := adaptiveResourceHistory P other start count a right
  let K := adaptivePathKraus P next start count a left
  let F := adaptivePathKraus P other start count a right
  obtain ⟨hPath,hK⟩ := h.adaptiveSuffix_agree_forgetPrivate P next other split tracks count cap offset gates reports left right s t
    hLeft hRight hCount hs ht hp a (hNext a) (hOther a)
  have hτ : τ.take (start+count) = τ := by rw [← (adaptiveResourceHistory_length P next start count a left).trans (congrArg (·+count) hLeft),List.take_length]
  have hσ : σ.take (start+count) = σ := by rw [← (adaptiveResourceHistory_length P other start count a right).trans (congrArg (·+count) hRight),List.take_length]
  have hEnd : Option.Rel (R.OriginalBoundaryAgreement T past scope) (L τ) (U σ) := by
    have hh := hPath count le_rfl
    change Option.Rel (R.OriginalBoundaryAgreement T past scope) (L (τ.take (start+count))) (U (σ.take (start+count))) at hh
    rwa [hτ,hσ] at hh
  change (if (L τ).isSome then nativeAcceptedOutput P next output (start+count) remaining τ (K * ρ * Kᴴ) z else 0) =
    (if (U σ).isSome then nativeAcceptedOutput P other answer (start+count) remaining σ (F * ρ * Fᴴ) z else 0)
  rw [show F = K from hK.symm]
  cases hx : L τ with
  | none =>
    rw [hx] at hEnd
    cases hy : U σ <;> rw [hy] at hEnd <;> cases hEnd
    rfl
  | some x =>
    rw [hx] at hEnd
    cases hy : U σ with
    | none => rw [hy] at hEnd; cases hEnd
    | some y =>
      rw [hy] at hEnd
      cases hEnd with
      | some hxy =>
        exact congrArg (fun E : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) => E (K * ρ * Kᴴ) z)
          (hTerminal a x y hx hy hxy)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryOn

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryContinuation


set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 10300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

open QAlgorithms QAlgorithms.Complexity TrapCode NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate2_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate2_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (w : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks)

def next (t : Transcript) : Str := (V.next (V.view x w.tape t)).take (V.msgBound x)

theorem next_on_suffix (P : Prover) (count : ℕ) (a : Path P (start+past*cvqcPrivate2_Rounds) count)
    (k : ℕ) (hk : k < count) (fit : past*cvqcPrivate2_Rounds+k < w.run.horizon) :
    let τ := adaptiveResourceHistory P w.next (start+past*cvqcPrivate2_Rounds) count a w.prior
    let q := τ.take (start+past*cvqcPrivate2_Rounds+k)
    w.next q =
      (((w.run.stateAt split tracks start (V.msgBound x) q).map
        (w.run.command split tracks (past*cvqcPrivate2_Rounds+k) gates reports fit)).getD []).take (V.msgBound x) := by
  intro τ q
  have hLen : τ.length = start+past*cvqcPrivate2_Rounds+count :=
    (adaptiveResourceHistory_length P w.next _ count a w.prior).trans (congrArg (·+count) w.length)
  have hTake : τ.take w.prior.length = w.prior := List.take_append_length
  have hPrefix : w.prior <+: q := by
    rw [← hTake]
    have hle : w.prior.length ≤ start+past*cvqcPrivate2_Rounds+k := w.length.le.trans (Nat.le_add_right _ _)
    exact List.take_prefix_take_left hle
  have hClock : q.length-start = past*cvqcPrivate2_Rounds+k := by
    change (τ.take (start+past*cvqcPrivate2_Rounds+k)).length-start = _
    rw [List.length_take_of_le (by omega)]
    omega
  have hFit : q.length-start < w.run.horizon := hClock.symm ▸ fit
  have hSend := w.sender q hPrefix hFit
  have hCommand {i j : ℕ} (h : i = j) (hi : i < w.run.horizon) (hj : j < w.run.horizon) :
      w.run.command split tracks i gates reports hi = w.run.command split tracks j gates reports hj := by
    cases h
    rfl
  exact (congrArg (List.take (V.msgBound x)) hSend).trans
    (congrArg (fun f => (((w.run.stateAt split tracks start (V.msgBound x) q).map f).getD []).take (V.msgBound x))
      (hCommand hClock hFit fit))

/-- Admitted original pad witnesses with the same effective live
boundary have the identical actual native continuation. Their sender
equalities come directly from their own original verifier transcripts. -/
theorem nativeContinuation_eq {O : Type*} [DecidableEq O]
    (t : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks)
    (h : w.run.SuffixGeometryOn t.run (past*cvqcPrivate2_Rounds))
    (P : Prover) (output answer : Transcript → Option O) (count remain : ℕ) :
    let clock := start+past*cvqcPrivate2_Rounds
    let scope := w.run.boundaryPadSlots past (fun j : cvqcPrivate2_Roots w.run =>
      cczStateMembers (j.val*cczDistillationNodes depth) w.seed.verifierState)
    let A := w.run.stateAt split tracks start (V.msgBound x)
    let B := t.run.stateAt split tracks start (V.msgBound x)
    past*cvqcPrivate2_Rounds+count ≤ w.run.horizon →
    w.run.OriginalBoundaryAgreement t.run past scope w.seed t.seed →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P w.next clock count a w.prior
      A τ = none → ∀ q, τ <+: q → output q = none) →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P t.next clock count a t.prior
      B τ = none → ∀ q, τ <+: q → answer q = none) →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P w.next clock count a w.prior
      let σ := adaptiveResourceHistory P t.next clock count a t.prior
      ∀ a' b', A τ = some a' → B σ = some b' → w.run.OriginalBoundaryAgreement t.run past scope a' b' →
      nativeAcceptedOutputLinear P w.next output (clock+count) remain τ =
        nativeAcceptedOutputLinear P t.next answer (clock+count) remain σ) →
    nativeAcceptedOutputLinear P w.next output clock (count+remain) w.prior =
      nativeAcceptedOutputLinear P t.next answer clock (count+remain) t.prior := by
  intro clock scope A B hLength hAgree hReject hReject' hTerminal
  exact h.nativeAcceptedOutput_eq_of_boundary P w.next t.next output answer split tracks count remain (V.msgBound x)
    start gates reports w.prior t.prior w.seed t.seed w.length t.length hLength w.state t.state hAgree
    (w.next_on_suffix P count) (t.next_on_suffix P count) hReject hReject' hTerminal

end QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestFamilyReadout


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate3_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate3_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate3_Roots R → CCZPublicMembers depth)
variable (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)

/-- On the same surviving physical pads, the actual original
chronological native reader is independent of the private refinement
used to realize the boundary. -/
theorem nativeContinuation_eq {O : Type*} [DecidableEq O]
    (M : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions v)) (hPast : past ≤ R.nodes)
    (geom : (L.witness p).run.SuffixGeometryOn (M.witness p).run (past*cvqcPrivate3_Rounds))
    (P : Prover) (out answer : Transcript → Option O) (count remain : ℕ) :
    let A := L.witness p
    let B := M.witness p
    let clock := start+past*cvqcPrivate3_Rounds
    let stateL := A.run.stateAt split tracks start (V.msgBound x)
    let stateR := B.run.stateAt split tracks start (V.msgBound x)
    let scope := A.run.boundaryPadSlots past (fun j : cvqcPrivate3_Roots A.run =>
      cczStateMembers (j.val*cczDistillationNodes depth) A.seed.verifierState)
    past*cvqcPrivate3_Rounds+count ≤ A.run.horizon →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P A.next clock count a A.prior
      stateL τ = none → ∀ q, τ <+: q → out q = none) →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P B.next clock count a B.prior
      stateR τ = none → ∀ q, τ <+: q → answer q = none) →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P A.next clock count a A.prior
      let σ := adaptiveResourceHistory P B.next clock count a B.prior
      ∀ s t, stateL τ = some s → stateR σ = some t → A.run.OriginalBoundaryAgreement B.run past scope s t →
      nativeAcceptedOutputLinear P A.next out (clock+count) remain τ =
        nativeAcceptedOutputLinear P B.next answer (clock+count) remain σ) →
    nativeAcceptedOutputLinear P A.next out clock (count+remain) A.prior =
      nativeAcceptedOutputLinear P B.next answer clock (count+remain) B.prior := by
  intro A B clock stateL stateR scope hLen hNone hNone' hEnd
  exact A.nativeContinuation_eq B geom P out answer count remain hLen
    (L.boundaryAgreement R member M p hPast geom) hNone hNone' hEnd

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestActualReadout


set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 11200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate4_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate4_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}

/-- The actual branch uses the recorded physical pad on every
currently occupied original resource packet. -/
structure OriginalCCZBoundaryOnPad
    (R : NativeCCZRun v depth ambient) (member : cvqcPrivate4_Roots R → CCZPublicMembers depth)
    (W : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks)
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions v))
    (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)) : Prop where
  jobs : R.jobs = W.run.jobs
  selected : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past →
    W.member (R.originalCCZRootIndexEquiv W.run jobs j) n = member j n
  pad : ∀ a : R.originalCCZForestSlots lam C past member,
    W.physicalPad fresh (R.originalCCZForestSlotTransport W.run jobs a.val) = p a

namespace OriginalCCZBoundaryOnPad

variable {R : NativeCCZRun v depth ambient} {member : cvqcPrivate4_Roots R → CCZPublicMembers depth}
variable {W : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks}
variable {p : R.originalCCZForestSlots lam C past member → Pad (Positions v)}
variable {fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)}

theorem liveKey (h : OriginalCCZBoundaryOnPad R member W p fresh)
    (j : cvqcPrivate4_Roots R) (a : MagicSource depth) (ha : a ∈ cczLiveSources (R.originalCCZTreePrefix past j)) (r : Fin 3) :
    W.keys (R.originalCCZRootIndexEquiv W.run h.jobs j) a r =
      p ⟨.inl (j,a.packet (member j) r),Or.inl ⟨a,ha,r,rfl⟩⟩ := by
  let e := R.originalCCZRootIndexEquiv W.run h.jobs
  let slot : R.originalCCZForestSlots lam C past member := ⟨.inl (j,a.packet (member j) r),Or.inl ⟨a,ha,r,rfl⟩⟩
  have hPad : W.physicalPad fresh (.inl (e j,a.packet (member j) r)) = p slot := h.pad slot
  have hLoc : a.packet (W.member (e j)) r = a.packet (member j) r := by
    cases a with
    | inl l => rfl
    | inr n =>
      have hn := (R.mem_originalCCZTreePrefix past j n).1 (mem_cczLiveSources.mp ha).1
      exact congrArg (fun m => Sum.inr (n,CCZNodeAuxPacket.retained m r)) (h.selected j n hn)
  have hHere : a ∈ cczLiveSources (W.run.originalCCZTreePrefix past (e j)) := ha
  have hLive := W.physicalPad_live fresh (e j) a hHere r
  exact hLive.symm.trans ((congrArg (fun s => W.physicalPad fresh (.inl (e j,s))) hLoc).trans hPad)

theorem suppliedKey (h : OriginalCCZBoundaryOnPad R member W p fresh)
    (j : cvqcPrivate4_Roots R) (n : CCZTreeNode depth) (hn : past ≤ (R.literalForestNodeEquiv (j,n)).val) (a : CCZNodeAuxPacket) :
    (W.run.originalCCZReplayBlock W.layout W.jobs (R.originalCCZRootIndexEquiv W.run h.jobs j)).originalPacketPad
      (.inr (n,a)) W.layout.keyDigits =
      p ⟨.inl (j,.inr (n,a)),Or.inr ⟨n,(R.mem_originalCCZTreeRest_iff past j n).2 hn,a,rfl⟩⟩ := by
  let e := R.originalCCZRootIndexEquiv W.run h.jobs
  let slot : R.originalCCZForestSlots lam C past member :=
    ⟨.inl (j,.inr (n,a)),Or.inr ⟨n,(R.mem_originalCCZTreeRest_iff past j n).2 hn,a,rfl⟩⟩
  have hPad : W.physicalPad fresh (.inl (e j,.inr (n,a))) = p slot := h.pad slot
  have hRank := R.literalForestNodeEquiv_of_jobs W.run h.jobs j n
  exact (W.physicalPad_aux fresh (e j) n (hRank.symm ▸ hn) a).symm.trans hPad

theorem freshKey (h : OriginalCCZBoundaryOnPad R member W p fresh) (a : TargetOriginalFreshPacket lam C) :
    fresh a = p ⟨.inr a,trivial⟩ := h.pad ⟨.inr a,trivial⟩

end OriginalCCZBoundaryOnPad

namespace OriginalCCZPhysicalBoundaryFamily

variable {R : NativeCCZRun v depth ambient} {member : cvqcPrivate4_Roots R → CCZPublicMembers depth}
variable (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)

theorem onPad (p : R.originalCCZForestSlots lam C past member → Pad (Positions v)) :
    OriginalCCZBoundaryOnPad R member (L.witness p) p (L.fresh p) :=
  ⟨L.originalJobs.trans (L.witness p).jobs.symm,L.selected p,L.pad p⟩

/-- The original continuation of any single admitted branch agrees
with the family representative for its exact retained pad table. -/
theorem agreement_with_actual
    {p : R.originalCCZForestSlots lam C past member → Pad (Positions v)} (hPast : past ≤ R.nodes)
    {B : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks}
    {fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)}
    (hB : OriginalCCZBoundaryOnPad R member B p fresh) (geom : (L.witness p).run.SuffixGeometryOn B.run (past*cvqcPrivate4_Rounds)) :
    let A := L.witness p
    let old (j : cvqcPrivate4_Roots A.run) := cczStateMembers (j.val*cczDistillationNodes depth) A.seed.verifierState
    A.run.OriginalBoundaryAgreement B.run past (A.run.boundaryPadSlots past old) A.seed B.seed := by
  intro A old
  let e := R.originalCCZRootIndexEquiv A.run (L.originalJobs.trans A.jobs.symm)
  let f := R.originalCCZRootIndexEquiv B.run hB.jobs
  have hn : R.nodes = A.run.nodes :=
    congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes depth) (L.originalJobs.trans A.jobs.symm)
  have hRoot (j : cvqcPrivate4_Roots R) : geom.otherRoot (e j) = f j := Fin.ext rfl
  refine geom.boundaryAgreement_of_frontiers A.layout B.layout A.jobs B.jobs A.roster B.roster
    A.member B.member A.keys B.keys A.seed B.seed (hn ▸ hPast) A.frontier B.frontier ?_ ?_ ?_
  · intro j n hj
    obtain ⟨i,rfl⟩ := e.surjective j
    have hRank := R.literalForestNodeEquiv_of_jobs A.run (L.originalJobs.trans A.jobs.symm) i n
    exact (L.selected p i n (hRank ▸ hj)).trans
      ((hB.selected i n (hRank ▸ hj)).symm.trans (congrArg (fun j => B.member j n) (hRoot i).symm))
  · intro j a ha
    obtain ⟨i,rfl⟩ := e.surjective j
    have hLive : a ∈ cczLiveSources (R.originalCCZTreePrefix past i) := ha
    funext r
    exact (L.liveKey_of_pad R member p i a hLive r).trans ((hB.liveKey i a hLive r).symm.trans
      (congrArg (fun j => B.keys j a r) (hRoot i).symm))
  · intro j n hj a
    obtain ⟨i,rfl⟩ := e.surjective j
    have hRank := R.literalForestNodeEquiv_of_jobs A.run (L.originalJobs.trans A.jobs.symm) i n
    exact (L.suppliedKey_of_pad R member p i n (hRank ▸ hj) a).trans
      ((hB.suppliedKey i n (hRank ▸ hj) a).symm.trans
        (congrArg (fun j => (B.run.originalCCZReplayBlock B.layout B.jobs j).originalPacketPad (.inr (n,a)) B.layout.keyDigits)
          (hRoot i).symm))

end OriginalCCZPhysicalBoundaryFamily

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestActualSuccessor


set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev cvqcPrivate5_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate5_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate5_Roots R → CCZPublicMembers depth) (j : cvqcPrivate5_Roots R) (node : CCZTreeNode depth)

noncomputable section

private abbrev cvqcPrivate5_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate5_Pads (S : Set (R.OriginalCCZForestSlot lam C)) := S → Pad (Positions v)

/-- Starting from one actual admitted native node, its next observed
physical pad table is the retained key together with exactly the
previous outside part of the physical uniform tape. -/
theorem admitted_onNextPad
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate5_rank R j node) V x start gates reports split tracks lam C)
    (p : cvqcPrivate5_Pads R (R.originalCCZForestSlots lam C (cvqcPrivate5_rank R j node) member))
    (raw : Path P (start+cvqcPrivate5_rank R j node*cvqcPrivate5_Rounds) cvqcPrivate5_Rounds) (s : NativeCCZKeyState v) :
    let w := onNode R member j node L p raw
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let live := w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member j)
    w.run.stateAt split tracks start (V.msgBound x) w.nextTranscript = some s →
    cczStateMembers (w.root.val*cczDistillationNodes depth) s.verifierState node = member j node →
    ∃ W : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports (cvqcPrivate5_rank R j node+1) split tracks,
      W.run = w.run ∧ W.layout = w.layout ∧ W.tape = w.tape ∧ W.prior = w.nextTranscript ∧ W.seed = s ∧
      OriginalCCZBoundaryOnPad R member W (D.symm (live,(E p).2)) (L.fresh p) := by
  intro w E D live hFinal hMember
  let prev := L.witness p
  let hJobs : R.jobs = prev.run.jobs := L.originalJobs.trans prev.jobs.symm
  let e := R.originalCCZRootIndexEquiv prev.run hJobs
  let t := R.originalCCZForestSlotTransport (lam := lam) (C := C) prev.run hJobs
  have hm : w.member w.root = member j := witnessMember_root R member j node L p
  have hk : (w.run.literalForestNodeEquiv (w.root,w.node)).val = cvqcPrivate5_rank R j node :=
    R.literalForestNodeEquiv_of_jobs prev.run hJobs j node
  have hPick : cczStateMembers (w.root.val*cczDistillationNodes depth) s.verifierState w.node = w.member w.root w.node :=
    hMember.trans (congrArg (fun m => m w.node) hm.symm)
  have hKept : w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ w.node.retainedPacket (w.member w.root) = live := by
    change w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ w.node.retainedPacket (w.member w.root) =
      w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ w.node.retainedPacket (member j)
    exact congrArg (fun m => w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ w.node.retainedPacket m) hm
  have hS : w.run.stateAt split tracks start (V.msgBound x) (w.nextTranscript.take w.clock) = some w.seed := by
    rw [w.nextTranscript_prefix]
    exact w.state
  have hS' : w.run.stateAt split tracks start (V.msgBound x)
      (w.nextTranscript.take (start+((w.run.literalForestNodeEquiv (w.root,w.node)).val+1)*cvqcPrivate5_Rounds)) = some s := by
    rw [← w.nextTranscript_length,List.take_length]
    exact hFinal
  have hStep := w.run.originalNodeAcceptedFrontier_next w.layout w.jobs w.roster split tracks start (V.msgBound x)
    w.nextTranscript w.root w.node w.member w.keys w.seed s w.nextTranscript_length.ge hS hS' w.frontier hPick
  have hNext : w.run.OriginalCCZForestFrontier w.layout w.jobs w.member
      (Function.update w.keys w.root (Function.update (w.keys w.root) (.inr w.node) live))
      ((w.run.literalForestNodeEquiv (w.root,w.node)).val+1) s := by
    change (w.run.originalCCZReplayBlock w.layout w.jobs w.root).liveTreePad w.layout.keyDigits s ∘
      w.node.retainedPacket (w.member w.root) = live at hKept
    rw [hKept] at hStep
    exact hStep
  let z := w.toNextBoundary s live hFinal hNext
  let Z : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports (cvqcPrivate5_rank R j node+1) split tracks :=
    congrArg (·+1) hk ▸ z
  have hSame : Z.run = z.run ∧ Z.layout = z.layout ∧ Z.tape = z.tape ∧ Z.prior = z.prior ∧ Z.seed = z.seed ∧
      HEq Z.member z.member ∧ HEq Z.physicalPad z.physicalPad := by
    generalize congrArg (·+1) hk = η
    cases η
    exact ⟨rfl,rfl,rfl,rfl,rfl,HEq.rfl,HEq.rfl⟩
  obtain ⟨hRun,hLayout,hTape,hPrior,hSeed,hMem,hPhysical⟩ := hSame
  have hj : prev.run.jobs = Z.run.jobs := congrArg NativeCCZRun.jobs hRun.symm
  refine ⟨Z,hRun,hLayout,hTape,hPrior,hSeed,⟨hJobs.trans hj,?_,?_⟩⟩
  · intro i n _
    have he : Z.member (R.originalCCZRootIndexEquiv Z.run (hJobs.trans hj) i) n = z.member (e i) n := by
      cases hRun
      exact congrArg (fun f => f (e i) n) (eq_of_heq hMem)
    exact he.trans (congrArg (fun q => member q n) (e.symm_apply_apply i))
  · intro a
    have he : Z.physicalPad (L.fresh p)
        (R.originalCCZForestSlotTransport Z.run (hJobs.trans hj) a.val) =
        z.physicalPad (L.fresh p) (t a.val) := by
      cases hRun
      exact congrArg (fun f => f (L.fresh p) (t a.val)) (eq_of_heq hPhysical)
    refine he.trans ?_
    let next := D.symm (live,(E p).2)
    have hD : D next = (live,(E p).2) := D.apply_symm_apply _
    obtain ⟨hOut,hLive⟩ := w.nextBoundary_physicalPad s live hFinal hNext (L.fresh p)
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    have hScope : a.val ∈ R.originalCCZForestParentSlots lam C j node (member j) ∪ J := by
      rw [← R.originalCCZForestSlots_next lam C member j node]
      exact a.property
    rcases hScope with ⟨u,hu⟩|ha
    · have hSlot : a.val = .inl (j,node.retainedPacket (member j) u) := hu.symm
      have he' : t a.val = .inl (w.root,w.node.retainedPacket (w.member w.root) u) :=
        (congrArg t hSlot).trans (congrArg (fun m => Sum.inl (w.root,w.node.retainedPacket m u)) hm.symm)
      have hParent := (congrArg (z.physicalPad (L.fresh p)) he').trans (hLive u)
      have hKey := R.originalCCZForestNextPadEquiv_parent (lam := lam) (C := C) member j node u next
      change (D next).1 u = _ at hKey
      rw [hD] at hKey
      exact hParent.trans (hKey.trans (congrArg next (Subtype.ext hSlot.symm)))
    · let ao : J := ⟨a.val,ha⟩
      have hOutMem := (R.originalCCZForestSlotTransport_outsideMem prev.run hJobs member j node a.val).2 ha
      have hOutMem' : t a.val ∈ w.run.OriginalCCZForestOutside (lam := lam) (C := C) w.member w.root w.node := by
        refine ⟨hOutMem.1,?_⟩
        intro hh
        exact hOutMem.2 ((congrArg (w.run.originalCCZForestNodeSlots lam C w.root w.node) hm) ▸ hh)
      let a' : R.originalCCZForestSlots lam C (cvqcPrivate5_rank R j node) member := ⟨a.val,ha.1⟩
      have hOld : prev.physicalPad (L.fresh p) (t a.val) = p a' := L.pad p a'
      have hView : (fun a : w.run.OriginalCCZForestSlot lam C =>
          match a with
          | .inl (j,r) => (w.run.originalCCZReplayBlock w.layout w.jobs j).liveTreePad w.layout.keyDigits w.seed r
          | .inr r => L.fresh p r) = prev.physicalPad (L.fresh p) := by
        funext a
        rcases a with ⟨j,r⟩|r <;> rfl
      have hRead := (R.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tracks p).2.2 ao
      have hAfter := R.originalCCZForestNextPadEquiv_outside (lam := lam) (C := C) member j node next ao
      change (D next).2 ao = _ at hAfter
      rw [hD] at hAfter
      exact (hOut ⟨t a.val,hOutMem'⟩).trans ((congrFun hView (t a.val)).trans
        (hOld.trans (hRead.symm.trans (hAfter.trans (congrArg next (Subtype.ext rfl))))))

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartGroups


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection NativeFixedTranscript
open CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun v depth ambient)

private abbrev cvqcPrivate6_Roots := Fin (cczRootJobIndices R.jobs).length

/-- The unopened CCZ leaves, every actual node's prepared supplies, and the fresh target groups at the original entry. -/
abbrev OriginalCCZForestStartGroup (lam : ℕ) (C : TargetCircuit) :=
  ((R.cvqcPrivate6_Roots × Fin (14^depth)) ⊕ (R.cvqcPrivate6_Roots × CCZTreeNode depth × CCZPreparedAuxJob)) ⊕ OriginalTargetFreshGroup lam C

def originalCCZForestStartRole : R.OriginalCCZForestStartGroup lam C → Type
  | .inl (.inl _) => Fin 3
  | .inl (.inr (_,_,a)) => Fin a.kind.logicalWires
  | .inr a => originalTargetFreshRole a

instance (g : R.OriginalCCZForestStartGroup lam C) : Fintype (R.originalCCZForestStartRole g) := by
  rcases g with (p|⟨j,n,a⟩)|a
  · exact inferInstanceAs (Fintype (Fin 3))
  · exact inferInstanceAs (Fintype (Fin a.kind.logicalWires))
  · exact inferInstanceAs (Fintype (originalTargetFreshRole a))

instance (g : R.OriginalCCZForestStartGroup lam C) : DecidableEq (R.originalCCZForestStartRole g) := by
  rcases g with (p|⟨j,n,a⟩)|a
  · exact inferInstanceAs (DecidableEq (Fin 3))
  · exact inferInstanceAs (DecidableEq (Fin a.kind.logicalWires))
  · exact inferInstanceAs (DecidableEq (originalTargetFreshRole a))

/-- The grouped original start register uses exactly the physical forest packet indices. -/
def originalCCZForestStartGroupEquiv :
    (Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g) ≃ R.OriginalCCZForestSlot lam C where
  toFun
    | ⟨.inl (.inl (j,l)),r⟩ => .inl (j,.inl (l,r))
    | ⟨.inl (.inr (j,n,a)),r⟩ => .inl (j,.inr (n,a.nodePacket r))
    | ⟨.inr a,r⟩ => .inr (originalTargetFreshGroupEquiv lam C ⟨a,r⟩)
  invFun
    | .inl (j,.inl (l,r)) => ⟨.inl (.inl (j,l)),r⟩
    | .inl (j,.inr (n,p)) =>
        let a := cczPreparedAuxJobEquiv.symm (cczPreparedAuxPacketEquiv p)
        ⟨.inl (.inr (j,n,a.1)),a.2⟩
    | .inr p =>
        let a := (originalTargetFreshGroupEquiv lam C).symm p
        ⟨.inr a.1,a.2⟩
  left_inv := by
    rintro ⟨(⟨j,l⟩|⟨j,n,a⟩)|a,r⟩
    · rfl
    · let f (u : Σ a : CCZPreparedAuxJob, Fin a.kind.logicalWires) :
          Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g :=
        ⟨.inl (.inr (j,n,u.1)),u.2⟩
      change f (cczPreparedAuxJobEquiv.symm (cczPreparedAuxPacketEquiv (a.nodePacket r))) = f ⟨a,r⟩
      have he : cczPreparedAuxPacketEquiv (a.nodePacket (r : Fin a.kind.logicalWires)) =
          cczPreparedAuxJobEquiv ⟨a,r⟩ := a.nodePacket_chart r
      exact congrArg f ((congrArg cczPreparedAuxJobEquiv.symm he).trans (cczPreparedAuxJobEquiv.symm_apply_apply _))
    · let f (u : Σ a : OriginalTargetFreshGroup lam C, originalTargetFreshRole a) :
          Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g :=
        ⟨.inr u.1,u.2⟩
      exact congrArg f ((originalTargetFreshGroupEquiv lam C).symm_apply_apply ⟨a,r⟩)
  right_inv := by
    rintro (⟨j,⟨l,r⟩|⟨n,p⟩⟩|p)
    · rfl
    · let u := cczPreparedAuxJobEquiv.symm (cczPreparedAuxPacketEquiv p)
      change Sum.inl (j,Sum.inr (n,u.1.nodePacket u.2)) = Sum.inl (j,Sum.inr (n,p))
      have he : u.1.nodePacket u.2 = p := by
        apply cczPreparedAuxPacketEquiv.injective
        exact (u.1.nodePacket_chart u.2).trans (cczPreparedAuxJobEquiv.apply_symm_apply _)
      rw [he]
    · exact congrArg Sum.inr ((originalTargetFreshGroupEquiv lam C).apply_symm_apply p)

variable (member : R.cvqcPrivate6_Roots → CCZPublicMembers depth)

private def cvqcPrivate6_originalCCZForestFullStartEquiv :
    R.OriginalCCZForestSlot lam C ≃ R.originalCCZForestSlots lam C 0 member :=
  ⟨fun a => ⟨a,by rw [R.originalCCZForestSlots_zero]; trivial⟩,Subtype.val,fun _ => rfl,fun a => Subtype.ext rfl⟩

abbrev originalCCZForestStartCount :=
  let S := R.originalCCZForestSlots lam C 0 member
  @Fintype.card S (R.originalCCZForestSlotsFintype S)

def originalCCZForestStartIndex :
    (Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g) ≃
      Fin (R.originalCCZForestStartCount (lam := lam) (C := C) member) :=
  (R.originalCCZForestStartGroupEquiv.trans (R.cvqcPrivate6_originalCCZForestFullStartEquiv member)).trans
    (R.originalCCZForestSlotsIndex (R.originalCCZForestSlots lam C 0 member))

theorem originalCCZForestStartIndex_wire
    (geom : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (a : Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g) (u : Fin (3*7^v)) :
    R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 member)
      (R.originalCCZForestStartIndex member a,u) = geom (R.originalCCZForestStartGroupEquiv a,u) := by
  let S := R.originalCCZForestSlots lam C 0 member
  let x := R.cvqcPrivate6_originalCCZForestFullStartEquiv member (R.originalCCZForestStartGroupEquiv a)
  exact congrArg (fun b : S => geom (b.val,u)) ((R.originalCCZForestSlotsIndex S).symm_apply_apply x)

/-- The start forest under-pad clear column, with one independent factor for each original actual resource group. -/
def originalCCZForestStartClearProduct
    (ψ : (g : R.OriginalCCZForestStartGroup lam C) → (R.originalCCZForestStartRole g → Report v) → ℂ) :
    RegisterBasis v (R.originalCCZForestStartCount (lam := lam) (C := C) member) → ℂ :=
  fun x => ∏ g, ψ g (fun r => x (R.originalCCZForestStartIndex member ⟨g,r⟩))

theorem originalCCZForestStartClearProduct_weight
    (ψ : (g : R.OriginalCCZForestStartGroup lam C) → (R.originalCCZForestStartRole g → Report v) → ℂ)
    (hNorm : ∀ g, nativePlainMass (ψ g) = 1) :
    nativePlainMass (R.originalCCZForestStartClearProduct member ψ) = 1 := by
  let E := (R.originalCCZForestStartIndex (lam := lam) (C := C) member).symm.arrowCongr (Equiv.refl (Report v))
  let f (x : (Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g) → Report v) :=
    ∏ g, ψ g (fun r => x ⟨g,r⟩)
  calc
    _ = nativePlainMass f := E.sum_comp (fun x => ‖f x‖^2)
    _ = ∏ g, nativePlainMass (ψ g) := originalCCZPacketProduct_weight ψ
    _ = 1 := Finset.prod_eq_one (fun g _ => hNorm g)

theorem originalCCZForestStartClearProduct_pad (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v (R.originalCCZForestStartCount (lam := lam) (C := C) member))
    (ψ : (g : R.OriginalCCZForestStartGroup lam C) → (R.originalCCZForestStartRole g → Report v) → ℂ)
    (x : RegisterBasis v (R.originalCCZForestStartCount (lam := lam) (C := C) member)) :
    let E := R.originalCCZForestStartIndex (lam := lam) (C := C) member
    (packetBankPadMatrix π k *ᵥ R.originalCCZForestStartClearProduct member ψ) x =
      ∏ g, (packetBankPadMatrix π (fun r => k (E ⟨g,r⟩)) *ᵥ ψ g) (fun r => x (E ⟨g,r⟩)) := by
  intro E
  let f := R.originalCCZForestStartClearProduct member ψ
  have hf : (fun z => f (z ∘ E.symm)) = fun z => ∏ g, ψ g (fun r => z ⟨g,r⟩) := by
    funext z
    unfold f originalCCZForestStartClearProduct
    apply Finset.prod_congr rfl
    intro g _
    apply congrArg (ψ g)
    funext r
    exact congrArg z (E.symm_apply_apply ⟨g,r⟩)
  change (packetBankPadMatrix π k *ᵥ f) x = _
  rw [packetBankPadMatrix_at_equiv E π k f x,hf,originalCCZPacketProduct_pad]
  rfl

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestAdmission


set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 11000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev cvqcPrivate7_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate7_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate7_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)

attribute [local irreducible] originalNodeRetainedTapeEquiv

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate7_Roots R → CCZPublicMembers depth) (j : cvqcPrivate7_Roots R) (node : CCZTreeNode depth)

private noncomputable abbrev cvqcPrivate7_rank := (R.literalForestNodeEquiv (j,node)).val

/-- One genuine admitted native path with the disclosed selection
realizes every next-boundary key on the same original raw path. -/
theorem next_of_admitted
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate7_rank R j node) V x start gates reports split tracks lam C)
    (raw : Path P (start+cvqcPrivate7_rank R j node*cvqcPrivate7_Rounds) cvqcPrivate7_Rounds)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields P.n) (pick : cvqcPrivate7_Labels → Prop)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (onNode R member j node L p raw).run.π = π)
    (hFields : ∀ p, (onNode R member j node L p raw).publicFields = F)
    (hPick : ∀ p b, (onNode R member j node L p raw).selected b ↔ pick b)
    (old : R.originalCCZForestSlots lam C (cvqcPrivate7_rank R j node) member → Pad (Positions v)) (s : NativeCCZKeyState v) :
    let w := onNode R member j node L old raw
    w.run.stateAt split tracks start (V.msgBound x) w.nextTranscript = some s →
    cczStateMembers (w.root.val*cczDistillationNodes depth) s.verifierState w.node = w.member w.root w.node →
    ∃ after : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate7_rank R j node+1) V x start gates reports split tracks lam C,
      ReplaysNode R member j node L after raw := by
  intro w hState hMember
  have hBegin : w.run.stateAt split tracks start (V.msgBound x) (w.nextTranscript.take w.clock) = some w.seed := by
    rw [w.nextTranscript_prefix]
    exact w.state
  have hEnd : w.run.stateAt split tracks start (V.msgBound x)
      (w.nextTranscript.take (start+((w.run.literalForestNodeEquiv (w.root,w.node)).val+1)*cvqcPrivate7_Rounds)) = some s := by
    rw [← w.nextTranscript_length,List.take_length]
    exact hState
  obtain ⟨b,bell,hSelected,hGuard,_⟩ := w.run.stateAt_literalPreparedNode_guards w.layout w.jobs w.roster
    split tracks start (V.msgBound x) w.nextTranscript w.root w.node w.member w.keys w.seed s w.publicFields
    w.nextTranscript_length.ge hBegin hEnd w.frontier w.nextTranscript_clipped hMember
  have hChosen : ∀ p, (onNode R member j node L p raw).selected (b,bell) :=
    fun p => (hPick p (b,bell)).2 ((hPick old (b,bell)).1 hSelected)
  let psi := originalNodeRetainedTapeEquiv π split tracks b bell
  let actual := psi w.oldKeys
  let u : OriginalNodeUnopenedKeys v := fun _ _ _ => ⟨0,0⟩
  have hF : originalNodeTapeGuards π split tracks (V.msgBound x) F w.oldKeys.1 w.oldKeys.2.1 w.oldKeys.2.2 (b,bell) := by
    have h := hGuard
    change originalNodeTapeGuards w.run.π split tracks (V.msgBound x) w.publicFields w.oldKeys.1 w.oldKeys.2.1
      w.oldKeys.2.2 (b,bell) at h
    exact (congrArg₂ (fun π F => originalNodeTapeGuards π split tracks (V.msgBound x)
      F w.oldKeys.1 w.oldKeys.2.1 w.oldKeys.2.2 (b,bell)) (hCode old) (hFields old)) ▸ h
  have hK := psi.symm_apply_apply w.oldKeys
  have hCond := (originalNodeTapeGuards_retainedTape π split tracks (V.msgBound x) F (b,bell)
    actual.1 actual.2.1 actual.2.2.1 actual.2.2.2.1 actual.2.2.2.2.1 actual.2.2.2.2.2).1
  have hF' : originalNodeTapeGuards π split tracks (V.msgBound x) F
      (psi.symm actual).1 (psi.symm actual).2.1 (psi.symm actual).2.2 (b,bell) := by
    rw [hK]
    exact hF
  refine next R member j node L raw π F (b,bell) actual.1 actual.2.1 actual.2.2.1 actual.2.2.2.1 actual.2.2.2.2.1
    u hUse hSyn hBell hCode hFields hChosen ?_
  intro l'
  exact (originalNodeTapeGuards_retainedTape π split tracks (V.msgBound x) F (b,bell)
    actual.1 actual.2.1 actual.2.2.1 actual.2.2.2.1 actual.2.2.2.2.1 l').2 (hCond hF')

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartProduct


set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
  (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
  (hJobs : R.jobs = protocolPreparationJobs lam C)

private abbrev cvqcPrivate8_Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate8_LeafColumns := R.cvqcPrivate8_Roots → Fin (14^depth) → RegisterBasis v 3 → ℂ

/-- The original initial clear factors, including every unopened leaf,
the actual Section 10 preparation orders, and every fresh target supply. -/
def originalCCZForestStartPreparedGroup (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : R.cvqcPrivate8_LeafColumns) (order : TargetCCZIndex lam C → Fin 3 → Bool) :
    (g : R.OriginalCCZForestStartGroup lam C) → (R.originalCCZForestStartRole g → Report v) → ℂ
  | .inl (.inl (j,l)) => leaf j l
  | .inl (.inr (j,n,a)) =>
      originalAuxRootBareColumn v ((R.originalCCZReplayBlock B hJobs j).auxOriginalOrder gates reports B.keyDigits hSlots n a) a
  | .inr a => originalTargetFreshClear order a

theorem originalCCZForestStartPreparedProduct_weight (member : R.cvqcPrivate8_Roots → CCZPublicMembers depth)
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : R.cvqcPrivate8_LeafColumns) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (hLeaf : ∀ j l, nativePlainMass (leaf j l) = 1) :
    nativePlainMass (R.originalCCZForestStartClearProduct member
      (R.originalCCZForestStartPreparedGroup B hJobs gates reports hSlots leaf order)) = 1 := by
  apply R.originalCCZForestStartClearProduct_weight
  rintro ((⟨j,l⟩|⟨j,n,a⟩)|a)
  · exact hLeaf j l
  · exact originalAuxRootBareColumn_weight v _ a
  · exact originalTargetFreshClear_weight order a

/-- Each ciphertext factor occupies its physical original start wire chart. -/
def originalCCZForestStartCipherGroup
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : R.cvqcPrivate8_LeafColumns) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v)) (x : Qubits ambient) :
    R.OriginalCCZForestStartGroup lam C → ℂ
  | .inl (.inl (j,l)) =>
      originalPaddedChildColumn R.π (fun r => pad (.inl (j,.inl (l,r)))) (leaf j l)
        (fun r => (R.originalCCZReplayBlock B hJobs j).decoderPacketReport x (.inl (l,r)))
  | .inl (.inr (j,n,a)) => (R.originalCCZReplayBlock B hJobs j).auxRootColumn gates reports B.keyDigits hSlots n a x
  | .inr a => originalTargetFreshCipher R.π order a
      (fun r => pad (.inr (originalTargetFreshGroupEquiv lam C ⟨a,r⟩)))
      (fun r p => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,r⟩,finProdFinEquiv p))))

/-- Reading the canonical original start chart under its live pad
gives exactly the product of the separately prepared original groups. -/
theorem originalCCZForestStartPreparedProduct_cipher
    (hRoster : B.roster = R.roster) (hPerm : B.perm = flatTrapPermutation R.π)
    (member : R.cvqcPrivate8_Roots → CCZPublicMembers depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : R.cvqcPrivate8_LeafColumns) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (hFresh : ∀ j : R.cvqcPrivate8_Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place))
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (hAux : ∀ (j : R.cvqcPrivate8_Roots) n (p : CCZNodeAuxPacket), pad (.inl (j,.inr (n,p))) =
      (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inr (n,p)) B.keyDigits)
    (x : Qubits ambient) :
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let q := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 member)
    let E := R.originalCCZForestStartIndex (lam := lam) (C := C) member
    let k r := pad (R.originalCCZForestStartGroupEquiv (E.symm r))
    let φ := R.originalCCZForestStartClearProduct member
      (R.originalCCZForestStartPreparedGroup B hJobs gates reports hSlots leaf order)
    (packetBankPadMatrix R.π k *ᵥ φ) (ambientPacketBasis q x).1 =
      ∏ a, R.originalCCZForestStartCipherGroup B hJobs gates reports hSlots leaf order fresh pad x a := by
  intro geom q E k φ
  let Group := R.OriginalCCZForestStartGroup lam C
  let A := R.originalCCZForestStartRole (lam := lam) (C := C)
  let ψ := R.originalCCZForestStartPreparedGroup B hJobs gates reports hSlots leaf order
  have hKey (a : Σ g : Group, A g) : k (E a) = pad (R.originalCCZForestStartGroupEquiv a) :=
    congrArg (fun y => pad (R.originalCCZForestStartGroupEquiv y)) (E.symm_apply_apply a)
  have hWord (a : Σ g : Group, A g) :
      (ambientPacketBasis q x).1 (E a) = fun p =>
        packetBit (x (geom (R.originalCCZForestStartGroupEquiv a,finProdFinEquiv p))) := by
    funext p
    rw [ambientPacketBasis_used,R.originalCCZForestStartIndex_wire member]
  have hCode (j : R.cvqcPrivate8_Roots) : PreparationTreeKind.reportPerm v (R.originalCCZReplayBlock B hJobs j).π = R.π := by
    change PreparationTreeKind.reportPerm v B.perm = R.π
    rw [hPerm]
    apply Equiv.ext
    intro p
    simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (packetBankPadMatrix R.π k *ᵥ R.originalCCZForestStartClearProduct member ψ)
      (ambientPacketBasis q x).1 = _
  rw [R.originalCCZForestStartClearProduct_pad member]
  apply Finset.prod_congr rfl
  intro g _
  change ((packetBankPadMatrix R.π (fun r => k (E ⟨g,r⟩))) *ᵥ ψ g) (fun r => (ambientPacketBasis q x).1 (E ⟨g,r⟩)) = _
  simp only [hKey,hWord]
  rcases g with (⟨j,l⟩|⟨j,n,a⟩)|a
  · rw [packetBankPadMatrix_mulVec]
    rfl
  · let P := R.originalCCZReplayBlock B hJobs j
    let p (r : Fin a.kind.logicalWires) := P.originalPacketPad (.inr (n,a.nodePacket r)) B.keyDigits
    let word (r : Fin a.kind.logicalWires) := P.auxPacketBasis n x (a.nodePacket r)
    let clear := originalAuxRootBareColumn v (P.auxOriginalOrder gates reports B.keyDigits hSlots n a) a
    have hk : (fun r : Fin a.kind.logicalWires => pad (.inl (j,.inr (n,a.nodePacket r)))) = p :=
      funext fun r => hAux j n (a.nodePacket r)
    change (packetBankPadMatrix R.π (fun r => pad (.inl (j,.inr (n,a.nodePacket r)))) *ᵥ clear) word =
      P.auxRootColumn gates reports B.keyDigits hSlots n a x
    rw [hk,← hCode j]
    exact (P.originalAuxRootColumn_packetPad gates reports B.keyDigits hSlots n a x).symm
  · exact originalTargetFreshClear_pad R.π order a _ _

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestObserver


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate9_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate9_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate9_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {prover : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate9_Roots R → CCZPublicMembers depth) (j : cvqcPrivate9_Roots R) (node : CCZTreeNode depth)

noncomputable section

private abbrev cvqcPrivate9_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate9_Boundary (k : ℕ) := OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports k split tracks
private abbrev cvqcPrivate9_Params (S : Set (R.OriginalCCZForestSlot lam C)) := S → Pad (Positions v)
private abbrev cvqcPrivate9_Old (lam : ℕ) (C : TargetCircuit) := R.originalCCZForestSlots lam C (cvqcPrivate9_rank R j node) member
private abbrev cvqcPrivate9_New (lam : ℕ) (C : TargetCircuit) := R.originalCCZForestSlots lam C (cvqcPrivate9_rank R j node+1) member

/-- Realize the outgoing original native reader on one common genuine
boundary family. Individual actual raw paths have exactly this reader
at their surviving physical pad assignment. -/
theorem selectedObserver_exists {O : Type*} [DecidableEq O]
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate9_rank R j node) V x start gates reports split tracks lam C)
    (raw : Path prover (start+cvqcPrivate9_rank R j node*cvqcPrivate9_Rounds) cvqcPrivate9_Rounds)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields prover.n) (pick : cvqcPrivate9_Labels → Prop)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (onNode R member j node L p raw).run.π = π)
    (hFields : ∀ p, (onNode R member j node L p raw).publicFields = F)
    (hPick : ∀ p b, (onNode R member j node L p raw).selected b ↔ pick b)
    (count remain : ℕ)
    (output : cvqcPrivate9_Boundary (v := v) (depth := depth) (ambient := ambient) (lam := lam) (C := C) (V := V) (x := x)
      (start := start) (gates := gates) (reports := reports) (split := split) (tracks := tracks)
      (cvqcPrivate9_rank R j node+1) → Transcript → Option O) :
    let k := cvqcPrivate9_rank R j node+1
    let clock := start+k*cvqcPrivate9_Rounds
    let S := cvqcPrivate9_Old R member j node lam C
    let T := cvqcPrivate9_New R member j node lam C
    let AType := OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports k split tracks
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let W (p : cvqcPrivate9_Params R S) := onNode R member j node L p raw
    let Admit (p : cvqcPrivate9_Params R S) (s : NativeCCZKeyState v) :=
      let w := W p
      w.run.stateAt split tracks start (V.msgBound x) w.nextTranscript = some s ∧
        cczStateMembers (w.root.val*cczDistillationNodes depth) s.verifierState w.node = w.member w.root w.node
    let OnPath (A : AType) (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)) :=
      ∃ p, A.run = (W p).run ∧ A.layout = (W p).layout ∧ A.tape = (W p).tape ∧
        A.prior = (W p).nextTranscript ∧ fresh = L.fresh p
    (∀ (A : AType) fresh, OnPath A fresh → k*cvqcPrivate9_Rounds+count ≤ A.run.horizon) →
    (∀ (A B : AType) freshA freshB, OnPath A freshA → OnPath B freshB → A.run.SuffixGeometryOn B.run (k*cvqcPrivate9_Rounds)) →
    (∀ (A : AType) fresh, OnPath A fresh → ∀ a : Path prover clock count,
      let τ := adaptiveResourceHistory prover A.next clock count a A.prior
      A.run.stateAt split tracks start (V.msgBound x) τ = none → ∀ q, τ <+: q → output A q = none) →
    (∀ (A B : AType) (p : cvqcPrivate9_Params R T) (freshA freshB : TargetOriginalFreshPacket lam C → Pad (Positions v)),
      OnPath A freshA → OnPath B freshB →
      OriginalCCZBoundaryOnPad R member A p freshA → OriginalCCZBoundaryOnPad R member B p freshB →
      ∀ a : Path prover clock count,
      let τ := adaptiveResourceHistory prover A.next clock count a A.prior
      let σ := adaptiveResourceHistory prover B.next clock count a B.prior
      let scope := A.run.boundaryPadSlots k (fun j : cvqcPrivate9_Roots A.run =>
        cczStateMembers (j.val*cczDistillationNodes depth) A.seed.verifierState)
      ∀ s t, A.run.stateAt split tracks start (V.msgBound x) τ = some s →
        B.run.stateAt split tracks start (V.msgBound x) σ = some t →
        A.run.OriginalBoundaryAgreement B.run k scope s t →
        nativeAcceptedOutputLinear prover A.next (output A) (clock+count) remain τ =
          nativeAcceptedOutputLinear prover B.next (output B) (clock+count) remain σ) →
    ∃ read : cvqcPrivate9_Params R T → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] (O → ℂ),
      (∀ p s, Admit p s →
        let w := W p
        let live := w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member j)
        ∃ A : AType, OnPath A (L.fresh p) ∧ A.run = w.run ∧ A.layout = w.layout ∧ A.tape = w.tape ∧
          A.prior = w.nextTranscript ∧ A.seed = s ∧
          read (D.symm (live,(E p).2)) =
            nativeAcceptedOutputLinear prover A.next (output A) clock (count+remain) A.prior) ∧
      ((∃ p s, Admit p s) →
        ∃ T : OriginalCCZPhysicalBoundaryFamily R member k V x start gates reports split tracks lam C,
          ReplaysNode R member j node L T raw ∧ ∀ p, let A := T.witness p
            read p = nativeAcceptedOutputLinear prover A.next (output A) clock (count+remain) A.prior) := by
  intro k clock S T AType E D W Admit OnPath hLen hGeom hReject hEnd
  by_cases h : ∃ p s, Admit p s
  · obtain ⟨p₀,s₀,h₀,hm₀⟩ := h
    obtain ⟨Q,hQ⟩ := next_of_admitted R member j node L raw π F pick hUse hSyn hBell hCode hFields hPick p₀ s₀ h₀ hm₀
    let read (p : cvqcPrivate9_Params R T) := let A := Q.witness p
      nativeAcceptedOutputLinear prover A.next (output A) clock (count+remain) A.prior
    refine ⟨read,?_,fun _ => ⟨Q,hQ,fun _ => rfl⟩⟩
    intro p s hs
    have hm : (W p).member (W p).root = member j := witnessMember_root R member j node L p
    have hc : cczStateMembers ((W p).root.val*cczDistillationNodes depth) s.verifierState node = member j node :=
      hs.2.trans (congrArg (fun m => m node) hm)
    obtain ⟨A,hRun,hLayout,hTape,hPrior,hSeed,hPad⟩ := admitted_onNextPad R member j node L p raw s hs.1 hc
    let q := D.symm ((W p).nativeLayout.liveTreePad (W p).layout.keyDigits s ∘ node.retainedPacket (member j),(E p).2)
    let B := Q.witness q
    have hPathA : OnPath A (L.fresh p) := ⟨p,hRun,hLayout,hTape,hPrior,rfl⟩
    have hPathB : OnPath B (Q.fresh q) := hQ q
    have hGT := hGeom B A (Q.fresh q) (L.fresh p) hPathB hPathA
    have hPast : k ≤ R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
    have hAgree := Q.agreement_with_actual hPast hPad hGT
    refine ⟨A,hPathA,hRun,hLayout,hTape,hPrior,hSeed,?_⟩
    exact B.nativeContinuation_eq A hGT prover (output B) (output A) count remain (hLen B (Q.fresh q) hPathB) hAgree
      (hReject B (Q.fresh q) hPathB) (hReject A (L.fresh p) hPathA)
      (hEnd B A q (Q.fresh q) (L.fresh p) hPathB hPathA (Q.onPad q) hPad)
  · refine ⟨fun _ => 0,?_,fun hh => (h hh).elim⟩
    intro p s hs
    exact (h ⟨p,s,hs⟩).elim

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryNodeFold


set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 9700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate10_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate10_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate10_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (w : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks)

private theorem cvqcPrivate10_recordedNode_cast_rank (P : Prover) (next : Transcript → Str) (start p q : ℕ) (h : p = q)
    (a : Path P (start+p*cvqcPrivate10_Rounds) cvqcPrivate10_Rounds) (prior : Transcript) :
    adaptiveRecords P next (start+q*cvqcPrivate10_Rounds) cvqcPrivate10_Rounds (h ▸ a) prior =
      adaptiveRecords P next (start+p*cvqcPrivate10_Rounds) cvqcPrivate10_Rounds a prior := by
  cases h
  rfl

/-- Advance the actual native accepted output through one original
node and partition its original raw reply by the one disclosed physical
selection. The supplied linear observer agrees on every admitted branch. -/
theorem nativeAcceptedOutput_node {O : Type*} [DecidableEq O]
    (P : Prover) (out : Transcript → Option O) (remain : ℕ) (ψ : QState P.n)
    (j : cvqcPrivate10_Roots w.run) (node : CCZTreeNode depth)
    (hPast : (w.run.literalForestNodeEquiv (j,node)).val = past)
    (member : cvqcPrivate10_Pick → cvqcPrivate10_Roots w.run → CCZPublicMembers depth)
    (hMembers : ∀ a i n, (w.run.literalForestNodeEquiv (i,n)).val < past → w.member i n = member a i n)
    (hSelected : ∀ a, member a j node = a)
    (read : Path P (start+past*cvqcPrivate10_Rounds) cvqcPrivate10_Rounds → cvqcPrivate10_Pick → RegisterKeys v 3 →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)) :
    let clock := start+past*cvqcPrivate10_Rounds
    let next (t : Transcript) := (V.next (V.view x w.tape t)).take (V.msgBound x)
    let first := j.val*cczDistillationNodes depth
    let L := w.run.originalCCZReplayBlock w.layout w.jobs j
    let state := w.run.stateAt split tracks start (V.msgBound x)
    (∀ a : Path P clock cvqcPrivate10_Rounds,
      let τ := adaptiveResourceHistory P next clock cvqcPrivate10_Rounds a w.prior
      state τ = none → ∀ s, τ <+: s → out s = none) →
    (∀ a : Path P clock cvqcPrivate10_Rounds,
      let τ := adaptiveResourceHistory P next clock cvqcPrivate10_Rounds a w.prior
      ∀ s, state τ = some s →
        let chosen := cczStateMembers first s.verifierState node
        let live := L.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member chosen j)
        read a chosen live = nativeAcceptedOutputLinear P next out (clock+cvqcPrivate10_Rounds) remain τ) →
    nativeAcceptedOutputLinear P next out clock (cvqcPrivate10_Rounds+remain) w.prior (amplitudeDensity ψ) =
      ∑ a : Path P clock cvqcPrivate10_Rounds, ∑ m : cvqcPrivate10_Pick, (w.onNode P j node hPast (member m) (hMembers m) a).readout ψ (read a m) := by
  intro clock next first L state hReject hRead
  funext o
  have hStop (a : Path P clock cvqcPrivate10_Rounds) :
      let τ := adaptiveResourceHistory P next clock cvqcPrivate10_Rounds a w.prior
      (state τ).isSome = false → ∀ s, τ <+: s → out s = none := by
    intro τ h
    apply hReject a
    cases hs : state τ <;> simp [hs] at h ⊢
  simp only [Finset.sum_apply]
  rw [show nativeAcceptedOutputLinear P next out clock (cvqcPrivate10_Rounds+remain) w.prior (amplitudeDensity ψ) o =
    nativeAcceptedOutput P next out clock (cvqcPrivate10_Rounds+remain) w.prior (amplitudeDensity ψ) o from rfl]
  rw [nativeAcceptedOutput_resourceCut P next out (fun t => (state t).isSome) clock cvqcPrivate10_Rounds remain w.prior hStop]
  apply Finset.sum_congr rfl
  intro a _
  let τ := adaptiveResourceHistory P next clock cvqcPrivate10_Rounds a w.prior
  let K := adaptivePathKraus P next clock cvqcPrivate10_Rounds a w.prior
  let D := amplitudeDensity ((adaptiveRecords P next clock cvqcPrivate10_Rounds a w.prior).foldl replayRecord ψ)
  have hDensity : K * amplitudeDensity ψ * Kᴴ = D := by
    rw [← syndromeDecoderDensity_mulVec,adaptivePathKraus_apply,adaptivePath_eq_replay]
  let front (m : cvqcPrivate10_Pick) := w.onNode P j node hPast (member m) (hMembers m) a
  have hCell (m : cvqcPrivate10_Pick) : (front m).readout ψ (read a m) =
      (state τ).elim 0 (fun s =>
        if cczStateMembers first s.verifierState node = m then
          read a m (L.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member m j)) D else 0) := by
    unfold OriginalCCZNodeRealization.readout
    let rank := (w.run.literalForestNodeEquiv (j,node)).val
    let raw : Path P (start+rank*cvqcPrivate10_Rounds) cvqcPrivate10_Rounds := (show past = rank from hPast.symm) ▸ a
    let records := adaptiveRecords P next (start+rank*cvqcPrivate10_Rounds) cvqcPrivate10_Rounds raw w.prior
    let hist := adaptiveResourceHistory P next (start+rank*cvqcPrivate10_Rounds) cvqcPrivate10_Rounds raw w.prior
    change (state hist).elim 0 (fun s => if cczStateMembers first s.verifierState node = member m j node
      then read a m (L.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member m j))
        (amplitudeDensity (records.foldl replayRecord ψ)) else 0) = _
    have hRecords : records = adaptiveRecords P next clock cvqcPrivate10_Rounds a w.prior :=
      cvqcPrivate10_recordedNode_cast_rank P next start past rank hPast.symm a w.prior
    have hHistory : hist = τ := by
      change w.prior ++ records.map Prod.snd = w.prior ++ (adaptiveRecords P next clock cvqcPrivate10_Rounds a w.prior).map Prod.snd
      rw [hRecords]
    rw [hRecords,hHistory]
    rw [hSelected]
  change (if (state τ).isSome then nativeAcceptedOutput P next out (clock+cvqcPrivate10_Rounds) remain τ (K * amplitudeDensity ψ * Kᴴ) o else 0) =
    ∑ m : cvqcPrivate10_Pick, ((front m).readout ψ (read a m)) o
  simp only [hDensity,hCell]
  cases hs : state τ with
  | none => simp only [Option.isSome_none,Bool.false_eq_true,if_false,Option.elim_none,Pi.zero_apply,Finset.sum_const_zero]
  | some s =>
    let z := cczStateMembers first s.verifierState node
    simp only [Option.isSome_some,if_true,Option.elim_some]
    rw [Finset.sum_eq_single z]
    · simp only [z]
      exact congrArg (fun L : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) => L D o) (hRead a s hs).symm
    · intro m _ hm
      change (if z = m then _ else (0 : O → ℂ)) o = 0
      rw [if_neg hm.symm]
      rfl
    · simp

end QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPublicChoice


set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 10600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate11_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate11_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate11_Pick := Fin 14 → Fin 3 → Bool

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate11_Roots R → CCZPublicMembers depth)
variable (B : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)

/-- Only the packet-domain proof changes when the current public
selection is filled in. -/
def memberPadEquiv (chosen : cvqcPrivate11_Roots R → CCZPublicMembers depth)
    (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → member j n = chosen j n) :
    (R.originalCCZForestSlots lam C past member → Pad (Positions v)) ≃
      (R.originalCCZForestSlots lam C past chosen → Pad (Positions v)) :=
  Equiv.arrowCongr (Equiv.setCongr (R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) past member chosen h))
    (Equiv.refl _)

/-- A new original public member choice reuses every existing native
verifier prefix and the original uniform occupied-pad tape. -/
noncomputable def withMember (chosen : cvqcPrivate11_Roots R → CCZPublicMembers depth)
    (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → member j n = chosen j n) :
    OriginalCCZPhysicalBoundaryFamily R chosen past V x start gates reports split tracks lam C := by
  let e : R.originalCCZForestSlots lam C past member ≃ R.originalCCZForestSlots lam C past chosen :=
    Equiv.setCongr (R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) past member chosen h)
  let old (p : R.originalCCZForestSlots lam C past chosen → Pad (Positions v)) := p ∘ e
  refine ⟨B.originalJobs,fun p => B.witness (old p),fun p => B.fresh (old p),?_,?_⟩
  · exact fun p j n hn => (B.selected (old p) j n hn).trans (h j n hn)
  · intro p a
    have hK := B.pad (old p) (e.symm a)
    change _ = p (e (e.symm a)) at hK
    rw [e.apply_symm_apply] at hK
    exact hK

/-- Assign the disclosed order at the current node, keeping all
previously disclosed original controls. -/
noncomputable def currentMember (j : cvqcPrivate11_Roots R) (node : CCZTreeNode depth) (m : cvqcPrivate11_Pick) :
    cvqcPrivate11_Roots R → CCZPublicMembers depth :=
  Function.update member j (Function.update (member j) node m)

theorem currentMember_at (j : cvqcPrivate11_Roots R) (node : CCZTreeNode depth) (m : cvqcPrivate11_Pick) :
    currentMember R member j node m j node = m := by
  simp only [currentMember,Function.update_self]

theorem currentMember_past (j : cvqcPrivate11_Roots R) (node : CCZTreeNode depth) (m : cvqcPrivate11_Pick)
    (i : cvqcPrivate11_Roots R) (n : CCZTreeNode depth)
    (h : (R.literalForestNodeEquiv (i,n)).val < (R.literalForestNodeEquiv (j,node)).val) :
    member i n = currentMember R member j node m i n := by
  by_cases hi : i = j
  · subst i
    have hn : n ≠ node := by
      rintro rfl
      exact (Nat.lt_irrefl _) h
    simp only [currentMember,Function.update_self,Function.update_of_ne hn]
  · simp only [currentMember,Function.update_of_ne hi]

theorem withMember_witness (chosen : cvqcPrivate11_Roots R → CCZPublicMembers depth)
    (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → member j n = chosen j n)
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions v)) :
    (B.withMember R member chosen h).witness (memberPadEquiv (lam := lam) (C := C) R member chosen h p) =
      B.witness p := by
  let e := Equiv.setCongr (R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) past member chosen h)
  change B.witness (fun a => p (e.symm (e a))) = B.witness p
  exact congrArg B.witness (funext fun a => congrArg p (e.symm_apply_apply a))

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end


