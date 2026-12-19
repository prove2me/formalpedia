-- Prove2me | Definitions.hex_d5.hex_1d.Def_CVQC_CCZ_b99507a70f
-- name    : CVQC_CCZ_b99507a70f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:41:51.43043+00:00
-- url     : https://prove2.me/theorems/d51d4a35-7bf4-5bcf-a75f-252b868e31a4
-- title:
--   CCZ Native Original Node Physical Tail
-- statement:
--   - **CCZ Native Original Node Physical Tail.** The original native syndrome reply fits the verified read width and passes the original authenticated zero-syndrome decoder.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodePhysicalTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodePhysicalTail.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodePhysicalTail.lean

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

import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496
import Definitions.hex_aa.hex_13.Def_CVQC_CCZ_bcb907fed1



set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeOriginalSyndromePadTape nativeOriginalSyndromePrepare
  nativeOriginalSyndromeRetainedInput

private abbrev Cuts := 14*10
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev TerminalPad (v : ℕ) :=
  (Fin 14 → Fin 3 → Report v × Report v) × (Fin 14 → UseDiscardedPads (Report v × Report v))
private abbrev Density (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev SynKey (v : ℕ) := SyndromeRegisters (Pad (Positions v))

/-- The original native syndrome reply fits the verified read width
and passes the original authenticated zero-syndrome decoder. -/
def originalNodeSyndromePasses {v n : ℕ} (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (F : NativePacketPathFields n) (keys : RegisterKeys v 78) : Prop :=
  36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length ∧
    zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
      (nativeOriginalSyndromeWord v (nativeOriginalSyndromeSelector v cap (F.raw 141)))

/-- The original eleven Bell responses, with the actual native
inverse-CNOT reply still included immediately before them. -/
noncomputable def originalNodePhysicalAfterSyndrome {v n : ℕ} (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (F : NativePacketPathFields n) (bell : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v) :
    Density n →ₗ[ℂ] Density n :=
  let path := originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π bell
  let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
  (nativePacketPhysicalSuffix (fun _ => 1*(3*7^v+3*7^v)) path.step path.msg path.raw path.select path.accept 0 11 d).comp
    (physicalConjugation J)

/-- The complete actual post-use original node continuation. It uses
the literal syndrome reply, the inverse-CNOT reply, and all eleven
complete native Bell replies on the same arbitrary prover workspace. -/
noncomputable def originalNodePhysicalAfterUse {v n : ℕ} (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (F : NativePacketPathFields n) (keys : RegisterKeys v 78)
    (bell : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v) : Density n →ₗ[ℂ] Density n :=
  let K := answerOperator (F.step 141) (F.msg 141) (F.raw 141)
  if originalNodeSyndromePasses π cap F keys then
    (originalNodePhysicalAfterSyndrome π cap F bell d).comp (physicalConjugation K)
  else 0

/-- The physical continuation on a pure input is the actual original
guarded raw replay of the last thirteen native rounds. -/
theorem originalNodePhysicalAfterUse_eq_replay {v n : ℕ} (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (F : NativePacketPathFields n) (keys : RegisterKeys v 78)
    (bell : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v) (ψ : QState n) :
    let path := originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π bell
    let record (i : ℕ) : RoundRecord n := (some (F.step i),F.msg i,List.ofFn (F.raw i))
    let A := ([record 141,record 142] ++ path.records 0 11).foldl replayRecord ψ
    originalNodePhysicalAfterUse π cap F keys bell d (amplitudeDensity ψ) =
      if originalNodeSyndromePasses π cap F keys ∧ path.passes 0 11 d then amplitudeDensity A else 0 := by
  intro path record A
  let K (i : ℕ) := answerOperator (F.step i) (F.msg i) (F.raw i)
  have hStep (i : ℕ) (u : QState n) : K i *ᵥ u = replayRecord u (record i) :=
    (answerOperator_apply _ _ _ _).trans (rawResponse_reply (some (F.step i)) _ _ _).symm
  have hA : A = (path.records 0 11).foldl replayRecord (K 142 *ᵥ (K 141 *ᵥ ψ)) := by
    change (path.records 0 11).foldl replayRecord (replayRecord (replayRecord ψ (record 141)) (record 142)) = _
    rw [hStep,hStep]
  by_cases h : originalNodeSyndromePasses π cap F keys
  · simp only [originalNodePhysicalAfterUse,originalNodePhysicalAfterSyndrome,h,if_pos,LinearMap.comp_apply,true_and]
    rw [hA,amplitudeDensity,physicalConjugation_dyad,physicalConjugation_dyad]
    exact path.physicalSuffix_eq_replay 0 11 d _
  · simp only [originalNodePhysicalAfterUse,h,if_false,LinearMap.zero_apply,false_and]

/-- The original encoder, fourteen use invocations, syndrome and
decoder form one guarded replay of all 154 literal native replies.
Each reply preserves its complete original classical record. -/
theorem originalNodeCompletePhysical_eq_replay {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (cap : ℕ) (F : NativePacketPathFields n)
    (p : Masks v) (keys : RegisterKeys v 78) (bell : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (ψ : QState n) :
    let m := nativeUseLayerGroupWidth v
    let use := nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b
    let decode := originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) π bell
    let record (i : ℕ) : RoundRecord n := (some (F.step i),F.msg i,List.ofFn (F.raw i))
    let records := [record 0] ++ use.records 0 Cuts ++ [record 141,record 142] ++ decode.records 0 11
    let K := answerOperator (F.step 0) (F.msg 0) (F.raw 0)
    originalNodePhysicalAfterUse π cap F keys bell d
      (nativePacketPhysicalSuffix m use.step use.msg use.raw use.select use.accept 0 Cuts p
        (amplitudeDensity (K *ᵥ ψ))) =
      if use.passes 0 Cuts p ∧ originalNodeSyndromePasses π cap F keys ∧ decode.passes 0 11 d then
        amplitudeDensity (records.foldl replayRecord ψ) else 0 := by
  intro m use decode record records K
  let Y := (use.records 0 Cuts).foldl replayRecord (K *ᵥ ψ)
  have hUse : nativePacketPhysicalSuffix m use.step use.msg use.raw use.select use.accept 0 Cuts p
      (amplitudeDensity (K *ᵥ ψ)) = if use.passes 0 Cuts p then amplitudeDensity Y else 0 :=
    use.physicalSuffix_eq_replay 0 Cuts p (K *ᵥ ψ)
  have hZero : replayRecord ψ (record 0) = K *ᵥ ψ :=
    (rawResponse_reply (some (F.step 0)) _ _ _).trans (answerOperator_apply _ _ _ _).symm
  have hRecords : records.foldl replayRecord ψ = ([record 141,record 142] ++ decode.records 0 11).foldl replayRecord Y := by
    unfold records Y
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,hZero]
  rw [hUse]
  by_cases h : use.passes 0 Cuts p
  · simp only [h,if_true,true_and,hRecords]
    exact originalNodePhysicalAfterUse_eq_replay π cap F keys bell d Y
  · simp only [h,if_false,false_and,map_zero]

/-- Separate the original consumed syndrome keys while keeping the
original inverse CNOT and all decoder replies attached to their
literal chronological continuation. -/
theorem originalNodePhysicalAfterUse_syndromeAverage {v ambient n : ℕ}
    (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (φ : RegisterBasis v 78 → AmbientPacketReference place → ℂ) (retained : RegisterKeys v 42)
    (bell : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v) :
    let E := nativeOriginalSyndromePadTape v
    let e := nativeOriginalSyndromeMaskEquiv v
    let keys (q : SynKey v) := E.symm (e q,retained)
    let select := nativeOriginalSyndromeSelector v cap
    let K := G * (nativeOriginalSyndromePrepare place)ᴴ
    let ξ (q : SynKey v) := G *ᵥ ambientPacketState place (applyRegisterPads π (keys q) φ)
    let η := nativeOriginalSyndromeRetainedInput place π retained φ
    let Tail := originalNodePhysicalAfterSyndrome π cap F bell d
    (Fintype.card (SynKey v) : ℂ)⁻¹ • (∑ q : SynKey v,
      originalNodePhysicalAfterUse π cap F (keys q) bell d (amplitudeDensity (ξ q))) =
      if 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length then
        ∑ q : SynWord v × SynWord v, ∑ y ∈ nativeOriginalSyndromeAccept v π,
          Tail (amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli (F.step 141) select
            (F.msg 141) K (F.raw 141)) y q *ᵥ η))
      else 0 := by
  intro E e keys select K ξ η Tail
  let J := answerOperator (F.step 141) (F.msg 141) (F.raw 141)
  let row (q : SynKey v) := if originalNodeSyndromePasses π cap F (keys q) then amplitudeDensity (J *ᵥ ξ q) else 0
  have hTail (q : SynKey v) : originalNodePhysicalAfterUse π cap F (keys q) bell d (amplitudeDensity (ξ q)) = Tail (row q) := by
    unfold originalNodePhysicalAfterUse row
    split
    · simp_all only [LinearMap.comp_apply,amplitudeDensity,physicalConjugation_dyad]
      rfl
    · simp_all only [LinearMap.zero_apply,map_zero]
  let wide := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
  let out (q : SynWord v × SynWord v) (y : SynWord v) :=
    amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli (F.step 141) select
      (F.msg 141) K (F.raw 141)) y q *ᵥ η)
  let nrm : ℂ := (Fintype.card (SynKey v) : ℂ)⁻¹
  let physical (q : SynKey v) :=
    if 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length ∧
      zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (keys q)))
        (nativeOriginalSyndromeWord v (select (F.raw 141))) then amplitudeDensity (J *ᵥ ξ q) else 0
  have hRows (q : SynKey v) : row q = physical q := by
    by_cases hq : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length ∧
      zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (keys q)))
        (nativeOriginalSyndromeWord v (select (F.raw 141)))
    · have hp : originalNodeSyndromePasses π cap F (keys q) := hq
      simp only [row,physical,if_pos hp,if_pos hq]
    · have hp : ¬originalNodeSyndromePasses π cap F (keys q) := hq
      simp only [row,physical,if_neg hp,if_neg hq]
  have h : nrm • (∑ q : SynKey v, physical q) =
      if wide then ∑ q : SynWord v × SynWord v, ∑ y ∈ nativeOriginalSyndromeAccept v π, out q y else 0 := by
    have hLaw := nativeOriginalSyndromeBorn_conditioned place π cap (F.step 141) (F.msg 141) (F.raw 141) G φ retained
    dsimp only at hLaw
    exact hLaw
  simp only [hTail]
  change nrm • (∑ q : SynKey v, Tail (row q)) = _
  calc
    _ = Tail (nrm • ∑ q : SynKey v, row q) :=
      (congrArg (nrm • ·) (map_sum Tail row Finset.univ).symm).trans (map_smul Tail nrm _).symm
    _ = Tail (nrm • ∑ q : SynKey v, physical q) :=
      congrArg (fun ρ : Density n => Tail (nrm • ρ)) (Finset.sum_congr rfl fun q _ => hRows q)
    _ = Tail (if wide then ∑ q : SynWord v × SynWord v, ∑ y ∈ nativeOriginalSyndromeAccept v π, out q y else 0) :=
      congrArg (fun ρ : Density n => Tail ρ) h
    _ = _ := by
      by_cases hw : wide
      · have hw' : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length := hw
        rw [if_pos hw,if_pos hw']
        let body (q : SynWord v × SynWord v) := ∑ y ∈ nativeOriginalSyndromeAccept v π, out q y
        exact (map_sum Tail body Finset.univ).trans
          (Finset.sum_congr rfl fun q _ => map_sum Tail (out q) (nativeOriginalSyndromeAccept v π))
      · have hw' : ¬36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length := hw
        rw [if_neg hw,if_neg hw',map_zero]

end QSampVerif.TriorthogonalCCZ


