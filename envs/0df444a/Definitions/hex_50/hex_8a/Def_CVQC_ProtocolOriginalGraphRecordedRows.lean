-- Prove2me | Definitions.hex_50.hex_8a.Def_CVQC_ProtocolOriginalGraphRecordedRows
-- name    : CVQC_ProtocolOriginalGraphRecordedRows
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T02:55:33.417706+00:00
-- url     : https://prove2.me/theorems/508ad691-a2b1-5a24-b469-f4908e058331
-- title:
--   Original graph recorded terminal rows
-- statement:
--   The original terminal wire log records the two binary pads produced by replaying the completed original graph on each selected or unselected row.
--
--   Formal sources
--
--   - [Lem_QSampVerif_ProtocolOriginalGraphRecordedRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphRecordedRows.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphRecordedRows.lean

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

import Definitions.hex_6e.hex_91.Def_CVQC_GraphState_5ef79d6287


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphRecordedRows


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open RSPMBQCSharedReplay MBQCPadWord

attribute [local irreducible] protocolRosterPlansFromTape

/-- The literal terminal wire log serializes the binary pads obtained
from the completed original graph on every selected or unselected row. -/
theorem protocolCCZRecordedKeys_originalGraphRow (S : QFHEScheme) (front V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (tape : Str) (p : RSPPublicSetup)
    (before tail : Transcript) (log : RSPAttemptLog) (hCap : V.msgBound = front.msgBound) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let initial := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
    let mask := mbqcMaskTape tape bits m
    before.length = start →
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (before.map fun row => row.2.take (V.msgBound x)) = log →
    ∀ (j : Fin plans.length) (r : Fin plans[j].shape.rows), 0 < plans[j].shape.columns →
      let slot := mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 start plans) j.val r.val
      let key := mbqcOriginalTerminalReplayKey plans initial mask front x tail ⟨j,r⟩
      (protocolCCZRecordedKeys S V lam C boundary tape (before++tail) p).getD slot [] =
        [decide (key.1 = 1),decide (downgradePhase key.1 key.2 = 1)] := by
  intro x plans N start bits m initial mask hStart hLog j r hCols slot key
  let i : Fin (dimensions plans).length := ⟨j.val,by simpa only [dimensions,List.length_map] using j.isLt⟩
  have hShape : (dimensions plans)[i] = (plans[j].shape.rows,plans[j].shape.columns) := by
    change (plans.map MBQCCopyPlan.dimensions)[j.val] = _
    rw [List.getElem_map]
    rfl
  have hCol : 0 < (dimensions plans)[i].2 := by rwa [hShape]
  let row : Fin (dimensions plans)[i].1 := ⟨r.val,by rw [hShape]; exact r.isLt⟩
  let copies := mbqcVerifierCopies 0 0 start plans
  let raw := ((before++tail).take start).map (fun row => row.2.take (V.msgBound x))
  have hRaw : raw = before.map (fun row => row.2.take (V.msgBound x)) := by
    simp only [raw,← hStart,List.take_append_length]
  have hRecorded : protocolCCZRecordedKeys S V lam C boundary tape (before++tail) p =
      (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map
        (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies initial mask V x (before++tail)) := by
    unfold protocolCCZRecordedKeys
    dsimp only
    change List.map (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies
      (rspMBQCKeyList (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape raw) m (mbqcKeyTape tape bits m)) mask V x (before++tail))
      (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum) = _
    rw [hRaw,hLog]
  have hBound : slot < (copies.map MBQCVerifierCopy.terminalRounds).sum :=
    terminalReplayKeyIndex_lt plans start i hCol row
  rw [hRecorded,List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_range] using hBound),
    List.getElem_map,List.getElem_range]
  let B := (replay plans start initial mask V x (before++tail) i).outputKey (dimensions plans)[i].2 row.val
  have hAt : mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies initial mask V x (before++tail) slot =
      [decide (B.1 = 1),decide (downgradePhase B.1 B.2 = 1)] :=
    terminalKeyAt_replay plans start initial mask V x (before++tail) i hCol row
  rw [hAt]
  have hShift : replay plans start initial mask V x (before++tail) i = replay plans 0 initial mask V x tail i := by
    rw [← hStart,replay_append]
  have hCapReplay : replay plans 0 initial mask V x tail i = replay plans 0 initial mask front x tail i := by
    unfold replay MBQCCopyLayout.replay
    simp only [hCap]
  let copies0 := mbqcVerifierCopies 0 0 0 plans
  have hI : i.val < copies0.length := by simpa only [copies0,mbqcVerifierCopies_length] using j.isLt
  let fallback : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩
  have hCopy : copies0.getD i.val fallback = copy plans 0 i := List.getD_eq_getElem _ _ hI
  have hB : B = key := by
    unfold B key mbqcOriginalTerminalReplayKey
    rw [hShift,hCapReplay]
    change (replay plans 0 initial mask front x tail i).outputKey (dimensions plans)[i].2 row.val =
      ((copies0.getD i.val fallback).layout.replay (copies0.getD i.val fallback).choice initial mask front x tail).outputKey
        (copies0.getD i.val fallback).layout.columns row.val
    rw [hCopy,copy_cols]
    rfl
  rw [hB]

end QSampVerif.HNTest.NativeMeasurement

end


