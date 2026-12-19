-- Prove2me | Definitions.hex_46.hex_a6.Def_CVQC_Protocol_a3b1d4b908
-- name    : CVQC_Protocol_a3b1d4b908
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:39:55.770692+00:00
-- url     : https://prove2.me/theorems/46a69e5a-d050-55d6-bf69-27f2a7e3c276
-- title:
--   Canonical Finish Path
-- statement:
--   - **Canonical Finish Path.** The original preparation clock equals one real Bell reply followed by exactly the scheduled compact copy rounds. The abstract Bell readout fits the original native message cap at that same clock.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCanonicalFinishPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCanonicalFinishPath.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCanonicalFinishPath.lean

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

import Definitions.hex_76.hex_f5.Def_CVQC_Protocol_104d6cff90
import Definitions.hex_37.hex_da.Def_CVQC_StatePreparation_4f8cf0744f
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9



set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay
open scoped Classical
attribute [local irreducible] protocolScale

/-- The original preparation clock equals one real Bell reply followed
by exactly the scheduled compact copy rounds. The abstract Bell
readout fits the original native message cap at that same clock. -/
theorem protocolCanonicalFinishClocks {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit) (tape : Str) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let copies := dimensions plans
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    letI : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    p.modes.length = p.side*p.side ∧
    (CanonicalMBQC.tag p.side copies).outW.length ≤ V.msgBound x ∧
    ((∀ i : Fin copies.length, 0 < copies[i].2) →
      2*N+1+(compactMBQCProver copies).steps.length = front.rounds x) := by
  intro x plans copies p N
  let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  have hArea : p.modes.length = p.side*p.side := rspPaddedModes_length _ _
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hMessageCap : V.msgBound x = p.messageCap := by
    rw [hCap]
    exact (hFront lam C tape).2.2.2.2.2.2.2.2.1
  have hNativeCap : p.messageCap = rspHonestMessageCap p.side N (family lam C).packetSize
      (family lam C).reports + (suffix x).length :=
    protocolPreparationFrontSetup_cap _ _ _ _ _ _ hGeo
  have hBell : (CanonicalMBQC.tag p.side copies).outW.length ≤ V.msgBound x := by
    rw [CanonicalMBQC.tag_reportLength,hMessageCap,hNativeCap]
    unfold rspHonestMessageCap
    omega
  refine ⟨hArea,hBell,fun hCols => ?_⟩
  have hTerm : (copies.map MBQCDimensions.terminalRounds).sum = (copies.map Prod.fst).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hd
    rw [← he]
    exact if_pos (hCols ⟨i,hi⟩)
  have hRound := (hFront lam C tape).2.2.2.2.2.2.1
  change front.rounds x = 2*N+1+mbqcPlanEdgeRounds plans+
    ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hRound
  rw [← hGeo] at hRound
  change front.rounds x = 2*N+1+mbqcPlanEdgeRounds plans+(copies.map MBQCDimensions.terminalRounds).sum at hRound
  rw [retainedNext_compact_clock plans V x hCols,hRound,hTerm,Nat.add_assoc (2*N+1)]

private theorem modeAxis_getElem_of_getD {r : ℕ} (modes : List RSPComputationMode)
    (hArea : modes.length = r*r) (axes : Fin (r*r) → Fin 9 → Axis)
    (hModes : ∀ i : Fin (r*r), ∃ θ : Fin 4, axes i 0 = (modes.getD i.val .computational).axis θ)
    (i : Fin modes.length) : ∃ θ : Fin 4, modes[i].axis θ = axes (Fin.cast hArea i) 0 := by
  obtain ⟨θ,hθ⟩ := hModes (Fin.cast hArea i)
  change axes (Fin.cast hArea i) 0 = (modes.getD i.val .computational).axis θ at hθ
  rw [List.getD_eq_getElem _ _ i.isLt] at hθ
  exact ⟨θ,hθ.symm⟩

/-- Every accepting canonical copy path, including its original Bell
report, realizes a literal accepted original verifier history whose
finish callback uses the same later private coins. -/
theorem protocolCanonicalFinishHistory_of_copyTrace {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε : ε < (1/512 : ℝ)) (hSmall : protocolPreparationError lam C ε ≤ 1)
    (hCorrect : S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length referenceTape
    let copies := dimensions plans
    let P := compactMBQCProver copies
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let m := mbqcPlanVertices plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let later := referenceTape.drop sourceBits
    let keyTape := mbqcKeyTape referenceTape sourceBits m
    let maskTape := mbqcMaskTape referenceTape sourceBits m
    letI : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ∀ (hM : m ≤ r*r) (axes : Fin (r*r) → Fin 9 → Axis) (bits : Fin (r*r) → Qubits 9)
      (raw : Str) (post : Transcript)
      (hCols : ∀ i : Fin copies.length, 0 < copies[i].2),
      (∀ i : Fin (r*r), ∃ θ : Fin 4, axes i 0 = (p.modes.getD i.val .computational).axis θ) →
      raw.length = (CanonicalMBQC.tag r copies).outW.length →
      post.length = P.steps.length →
      let log := rspTagLabelLog r axes (fun i => List.ofFn (bits i))
      let keys := rspMBQCKeyList log m keyTape
      rspTagReplyAccepted r log raw = true →
      validateCopies plans 0 keys maskTape V x post = true →
      ∃ tape history, ProtocolPreparedFinishHistory S p front V x later (List.ofFn (fun i => (axes i,bits i)))
        (post.map (fun row => row.2.take (V.msgBound x)) ++ [[]]) (tape,history) := by
  intro x plans copies P p r m N sourceBits later keyTape maskTape
    hM axes bits raw post hCols hModes hLen hPost log keys hTag hAccept
  let start := 2*N+1
  let _ : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  obtain ⟨hArea,hBell,hClock⟩ := protocolCanonicalFinishClocks hFront hCap lam C referenceTape
  have hEnd : start+P.steps.length = front.rounds x := hClock hCols
  have hAt := modeAxis_getElem_of_getD p.modes hArea axes hModes
  have hCheck : (mbqcRetainedContinuation plans hM V x keyTape maskTape).accept axes bits (([],raw)::post) = true := by
    let hKeep := tagLabelLog_keep axes (fun i => List.ofFn (bits i))
    have ⟨hAxes,hBits⟩ := retainedTagLog_banks axes bits
    have hReplay := retainedAccept_afterBell plans hM V x keyTape maskTape log hKeep raw post
    rw [hAxes,hBits] at hReplay
    exact hReplay.trans (by rw [hTag,hAccept]; rfl)
  have hRawFits : raw.length ≤ V.msgBound x := hLen.symm ▸ hBell
  have hFull : start+post.length = front.rounds x := congrArg (start + ·) hPost |>.trans hEnd
  exact protocolCanonicalFinishHistory hFront hCap lam C referenceTape ε hε₀ hε hSmall hCorrect
    hArea hM axes bits [] raw post hAt hRawFits hFull hCheck

end QSampVerif.HNTest.NativeMeasurement


