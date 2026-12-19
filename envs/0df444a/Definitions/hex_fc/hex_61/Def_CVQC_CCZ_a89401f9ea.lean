-- Prove2me | Definitions.hex_fc.hex_61.Def_CVQC_CCZ_a89401f9ea
-- name    : CVQC_CCZ_a89401f9ea
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:46:10.536641+00:00
-- url     : https://prove2.me/theorems/fc611fc6-28eb-51cd-9dec-5c91db246b65
-- title:
--   CCZ Native Original Adaptive Node Records
-- statement:
--   - **CCZ Native Original Adaptive Node Records.** The complete actual record word splits at the original encoder, 140 use replies, syndrome and inverse-CNOT replies, and eleven Bell replies. The two paths retain precisely the same uninspected bits.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeRecords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeRecords.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeRecords.lean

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

import Definitions.hex_d5.hex_1d.Def_CVQC_CCZ_b99507a70f



set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Cuts := 14*10
private abbrev UseTape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts

private def readRecords {n : ℕ} (F : NativePacketPathFields n) : NativePacketReadPath n (fun _ => 0) :=
  F.readPath (fun _ _ => 0) (fun _ => ∅)

private theorem records_append {n : ℕ} {m : ℕ → ℕ} (p : NativePacketReadPath n m)
    (k a b : ℕ) : p.records k (a+b) = p.records k a ++ p.records (k+a) b := by
  induction a generalizing k with
  | zero => simp only [Nat.zero_add,NativePacketReadPath.records,List.nil_append,Nat.add_zero]
  | succ a ih =>
    rw [Nat.succ_add,NativePacketReadPath.records,NativePacketReadPath.records,List.cons_append,ih (k+1)]
    rw [show k+1+a = k+(a+1) by omega]

private theorem records_fromFieldSuffix {n : ℕ} {m : ℕ → ℕ} (F : NativePacketPathFields n) (k h : ℕ)
    (select : ∀ j, Qubits (((originalNodeFieldSuffix F k).step j).outW.length) → NativeMeasuredWord (m j))
    (accept : ∀ j, Finset (NativeMeasuredWord (m j))) :
    ((originalNodeFieldSuffix F k).readPath select accept).records 0 h = (readRecords F).records k h := by
  simp only [NativePacketReadPath.records_ofFn]
  congr 1
  funext i
  let record (j : ℕ) : RoundRecord n := (some (F.step j),F.msg j,List.ofFn (F.raw j))
  exact congrArg record (congrArg (k+·) (Nat.zero_add i.val))

/-- The complete actual record word splits at the original encoder,
140 use replies, syndrome and inverse-CNOT replies, and eleven Bell
replies. The two paths retain precisely the same uninspected bits. -/
theorem originalNodeNativeRecords_split {v n : ℕ} (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel) (F : NativePacketPathFields n) :
    let use := nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b
    let decode := originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π bell
    let record (k : ℕ) : RoundRecord n := (some (F.step k),F.msg k,List.ofFn (F.raw k))
    (readRecords F).records 0 Rounds = [record 0] ++ use.records 0 Cuts ++ [record 141,record 142] ++ decode.records 0 11 := by
  intro use decode record
  let R := readRecords F
  have hu : use.records 0 Cuts = R.records 1 Cuts := records_fromFieldSuffix F 1 Cuts _ _
  have hd : decode.records 0 11 = R.records 143 11 := records_fromFieldSuffix F 143 11 _ _
  rw [hu,hd]
  have h := records_append R 0 ((1+Cuts)+2) 11
  change R.records 0 Rounds = R.records 0 ((1+Cuts)+2) ++ R.records 143 11 at h
  rw [h,records_append R 0 (1+Cuts) 2,records_append R 0 1 Cuts]
  rfl

/-- The guarded physical node is a contiguous window of the same
complete original adaptive raw path. The actor's full reply always
remains attached to the step and the actual verifier message. -/
theorem originalNodeNativeAdaptive_eq_window (P : Prover) (next : Transcript → Str)
    (start h k : ℕ) (a : Path P start h) (initial : Transcript)
    (hAll : start+h ≤ P.steps.length) (hWin : k+Rounds ≤ h) :
    let F := NativePacketPathFields.adaptive P next start h a initial
    (readRecords (originalNodeFieldSuffix F k)).records 0 Rounds =
      ((adaptiveRecords P next start h a initial).drop k).take Rounds := by
  intro F
  have hRecords : (readRecords F).records 0 h = adaptiveRecords P next start h a initial :=
    NativePacketPathFields.adaptive_readPath_records P next start h a initial hAll (fun _ _ => 0) (fun _ => ∅)
  have hSuffix : (readRecords (originalNodeFieldSuffix F k)).records 0 Rounds =
      (readRecords F).records k Rounds := records_fromFieldSuffix F k Rounds _ _
  rw [hSuffix,← hRecords]
  simp only [NativePacketReadPath.records_ofFn]
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_take,List.length_drop,min_eq_left (by omega : Rounds ≤ h-k)]
  · intro i hi hi'
    simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
    let record (j : ℕ) : RoundRecord P.n := (some (F.step j),F.msg j,List.ofFn (F.raw j))
    exact congrArg record (Nat.zero_add (k+i)).symm

/-- The full physical chronological Pauli guard on a single original
node, evaluated on a dyad, gives the true original adaptive replay of
that physical node on the same raw word. -/
theorem originalNodeNativeAdaptive_density {v : ℕ}
    (P : Prover) (next : Transcript → Str) (start h k : ℕ) (a : Path P start h) (initial : Transcript)
    (hAll : start+h ≤ P.steps.length) (hWin : k+Rounds ≤ h)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (cap : ℕ)
    (p : UseTape v) (keys : RegisterKeys v 78) (bell : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (ψ : QState P.n) :
    let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive P next start h a initial) k
    let m := nativeUseLayerGroupWidth v
    let use := nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b
    let decode := originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π bell
    let K := answerOperator (F.step 0) (F.msg 0) (F.raw 0)
    let L := ((adaptiveRecords P next start h a initial).drop k).take Rounds
    originalNodePhysicalAfterUse π cap F keys bell d
      (nativePacketPhysicalSuffix m use.step use.msg use.raw use.select use.accept 0 Cuts p
        (amplitudeDensity (K *ᵥ ψ))) =
      if use.passes 0 Cuts p ∧ originalNodeSyndromePasses π cap F keys ∧ decode.passes 0 11 d then
        amplitudeDensity (L.foldl replayRecord ψ) else 0 := by
  intro F m use decode K L
  have hReplay := originalNodeCompletePhysical_eq_replay π split tr b cap F p keys bell d ψ
  dsimp only at hReplay
  have hSplit := originalNodeNativeRecords_split π cap split tr b bell F
  dsimp only at hSplit
  rw [← hSplit,originalNodeNativeAdaptive_eq_window P next start h k a initial hAll hWin] at hReplay
  exact hReplay

end QSampVerif.TriorthogonalCCZ


