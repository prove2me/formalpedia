-- Prove2me | Definitions.hex_b3.hex_42.Def_CVQC_CCZ_c17d5a9439
-- name    : CVQC_CCZ_c17d5a9439
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:03:32.644491+00:00
-- url     : https://prove2.me/theorems/b342e55c-7369-5a87-9d74-9d02acfca9d3
-- title:
--   CCZ Native Round Semantics
-- statement:
--   - **CCZ Native Round Semantics.** A typed view of the emitted Bell word, in chronological order.
--   - **CCZ Native Physical Read Split.** The first two groups combine a ciphertext prelude and a measurement. The first group has two extra disjoint CNOTs and the second uses the first measured packet as a control.
--   - **CCZ Native Decoder Live Placement.** The actual live decoder packet after exactly `completed` H reports.
--   - **CCZ Native Honest Decoder Step.** The working register read from the actual original physical packet bank.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeRoundSemantics](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeRoundSemantics.lean), [Lem_QSampVerif_CCZNativePhysicalReadSplit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePhysicalReadSplit.lean), [Lem_QSampVerif_CCZNativeDecoderLivePlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeDecoderLivePlacement.lean), [Lem_QSampVerif_CCZNativeHonestDecoderStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestDecoderStep.lean), [Lem_QSampVerif_CCZNativeDecoderResourceSeparation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeDecoderResourceSeparation.lean), [Lem_QSampVerif_CCZNativeHonestDecoderProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestDecoderProduct.lean), [Lem_QSampVerif_CCZNativeHonestDecoderOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestDecoderOutput.lean), [Lem_QSampVerif_CCZNativeDecoderCommands](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeDecoderCommands.lean), [Lem_QSampVerif_CCZNativeHonestFinalDecoder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestFinalDecoder.lean), [Lem_QSampVerif_CCZNativeHonestSyndrome](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestSyndrome.lean), [Lem_QSampVerif_CCZNativeSyndromeDecoderSeparation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeSyndromeDecoderSeparation.lean), [Lem_QSampVerif_CCZNativeHonestSyndromeDecoder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHonestSyndromeDecoder.lean), [Lem_QSampVerif_CCZNativePreludePlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePreludePlacement.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderChart.lean), [Lem_QSampVerif_CCZNativeTreeDecoderMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeDecoderMass.lean), [Lem_QSampVerif_CCZNativeDecoderTerminalChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeDecoderTerminalChart.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeRoundSemantics.lean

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

import Definitions.hex_53.hex_e8.Def_CVQC_CCZ_f40e83122b
import Definitions.hex_4d.hex_9c.Def_CVQC_QuantumCircuits_5d1316e4bb
import Definitions.hex_ce.hex_33.Def_CVQC_CCZ_826aa7c2f6
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_39.hex_f6.Def_CVQC_Authentication_631afe3e63


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeRoundSemantics


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

/-- A typed view of the emitted Bell word, in chronological order. -/
def nativeBellCipherWord (pairs : ℕ) : List (CipherPacketGate (pairs*2)) :=
  (List.finRange pairs).map (CipherPacketGate.cnot ∘ bellReadAddressPair) ++
    (List.finRange pairs).map (fun i => CipherPacketGate.hadamard (bellReadPacketRole i 0))

theorem nativeBellCipherWord_placed (pairs : ℕ) :
    (nativeBellCipherWord pairs).map CipherPacketGate.placed = nativeBellReadGateWord pairs := by
  simp only [nativeBellCipherWord,nativeBellReadGateWord,List.map_append,List.map_map]
  rfl

theorem nativeBellReadEval_run {v pairs ambient : ℕ} (place : Fin (pairs*2) × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v (pairs*2) → AmbientPacketReference place → ℂ) :
    runLayered (nativeBellReadEval place).circ (ambientPacketState place φ) =
      ambientPacketState place (runPacketCipher (nativeBellCipherWord pairs) φ) := by
  have h := packetCliffordEval_run place (nativeBellCipherWord pairs) (List.finRange (pairs*2)) φ
  rw [nativeBellCipherWord_placed] at h
  exact h

private def cvqcPrivate1_useCipherCases {P : Fin 10 → Type} (z₀ : P 0) (z₁ : P 1) (z₂ : P 2) (z₃ : P 3) (z₄ : P 4)
    (z₅ : P 5) (z₆ : P 6) (z₇ : P 7) (z₈ : P 8) (z₉ : P 9) (i : Fin 10) : P i := by
  refine Fin.cases z₀ (fun a => ?_) i
  refine Fin.cases z₁ (fun a => ?_) a
  refine Fin.cases z₂ (fun a => ?_) a
  refine Fin.cases z₃ (fun a => ?_) a
  refine Fin.cases z₄ (fun a => ?_) a
  refine Fin.cases z₅ (fun a => ?_) a
  refine Fin.cases z₆ (fun a => ?_) a
  refine Fin.cases z₇ (fun a => ?_) a
  refine Fin.cases z₈ (fun a => ?_) a
  exact Fin.cases z₉ (fun a => a.elim0) a

/-- The physical primitives of each injection cut, with the original
transversal prelude CNOTs at the first two cuts. -/
def cczUseCipherWord (s : Fin 10) : List (CipherPacketGate (cczUseReadRoleCount s)) :=
  cvqcPrivate1_useCipherCases (P := fun t => List (CipherPacketGate (cczUseReadRoleCount t)))
    ([.cnot (useAddressPair (2 : Fin 6) 3 (by decide)),.cnot (useAddressPair (4 : Fin 6) 5 (by decide)),
      .cnot (useAddressPair (0 : Fin 6) 1 (by decide)),.hadamard (0 : Fin 6)] : List (CipherPacketGate 6))
    ([.cnot (useAddressPair (0 : Fin 2) 1 (by decide)),.hadamard (0 : Fin 2)] : List (CipherPacketGate 2))
    (nativeBellCipherWord 1) (nativeBellCipherWord 8) (nativeBellCipherWord 1) []
    (nativeBellCipherWord 8) [] (nativeBellCipherWord 8) (nativeBellCipherWord 1) s

theorem cczUseCipherWord_placed (s : Fin 10) :
    (cczUseCipherWord s).map CipherPacketGate.placed = cczUseReadGateWord s := by
  fin_cases s <;> rfl

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
variable (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The packet-basis equation for the command sent at the literal encoder round. -/
theorem CCZGlobalPreparationLayout.roundEval_outerEncoder_run
    (k : Fin cczDistillationNodeRounds) (hk : cczDistillationRoundAt k = .outerEncoder)
    (φ : RegisterBasis v 42 → AmbientPacketReference (CCZTreeNode.placePackets (cczEncoderPacket node) P.place) → ℂ) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    P.roundEval split tracks node member k = nativeOuterEncoderEval place ∧
      runLayered (nativeOuterEncoderEval place).circ (ambientPacketState place φ) =
        ambientPacketState place (runThreeBlockCnot outerEncoderGates φ) := by
  intro place
  exact ⟨by rw [CCZGlobalPreparationLayout.roundEval,hk]; rfl,nativeOuterEncoderEval_run place φ⟩

/-- The same correspondence for the decoder, using the actual live child packets. -/
theorem CCZGlobalPreparationLayout.roundEval_outerDecoder_run
    (k : Fin cczDistillationNodeRounds) (hk : cczDistillationRoundAt k = .outerDecoder)
    (φ : RegisterBasis v 42 → AmbientPacketReference (CCZTreeNode.placePackets (node.decoderInputPacket member) P.place) → ℂ) :
    let place := CCZTreeNode.placePackets (node.decoderInputPacket member) P.place
    P.roundEval split tracks node member k = nativeOuterDecoderEval place ∧
      runLayered (nativeOuterDecoderEval place).circ (ambientPacketState place φ) =
        ambientPacketState place (runThreeBlockCnot outerDecoderGates φ) := by
  intro place
  exact ⟨by rw [CCZGlobalPreparationLayout.roundEval,hk]; rfl,nativeOuterDecoderEval_run place φ⟩

/-- The interpreter's syndrome command gives the exact native physical
branch, including the selected coherent 42-packet output and arbitrary reference. -/
theorem CCZGlobalPreparationLayout.roundEval_syndrome_run
    (k : Fin cczDistillationNodeRounds) (hk : cczDistillationRoundAt k = .syndrome)
    (φ : RegisterBasis v 78 → AmbientPacketReference (CCZTreeNode.placePackets (node.syndromePacket member) P.place) → ℂ)
    (x : Qubits ambient) :
    let place := CCZTreeNode.placePackets (node.syndromePacket member) P.place
    let b := ambientPacketBasis place x
    let a := syndromeRegisterBasis (Report v) b.1
    P.roundEval split tracks node member k = nativeSyndromeEval place ∧
      runLayered (nativeSyndromeEval place).circ (ambientPacketState place φ) x =
        physicalSyndromeRead (runSyndromeCipher φ) (a.2.2,a.2.1) a.1 b.2 := by
  intro place b a
  exact ⟨by rw [CCZGlobalPreparationLayout.roundEval,hk]; rfl,nativeSyndromeEval_run place φ x⟩

/-- Each of the 140 issued group commands applies its actual addressed
native packet gates and measures its original ordered read list. -/
theorem CCZGlobalPreparationLayout.roundEval_use_run
    (k : Fin cczDistillationNodeRounds) (i : Fin 14) (s : Fin 10) (hk : cczDistillationRoundAt k = .use i s)
    (φ : RegisterBasis v (cczUseReadRoleCount s) → AmbientPacketReference (P.useReadPlace node member split tracks i s) → ℂ) :
    let place := P.useReadPlace node member split tracks i s
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place
    P.roundEval split tracks node member k = E ∧
      runLayered E.circ (ambientPacketState place φ) =
        ambientPacketState place (runPacketCipher (cczUseCipherWord s) φ) := by
  intro place E
  refine ⟨by rw [CCZGlobalPreparationLayout.roundEval,hk]; rfl,?_⟩
  have h := packetCliffordEval_run place (cczUseCipherWord s) (cczUseReadWord s) φ
  rw [cczUseCipherWord_placed] at h
  exact h

/-- The terminal decoder reads two Bell packets and preserves all other
wires, including the chosen fresh recipient. -/
theorem CCZGlobalPreparationLayout.roundEval_decoderH_run
    (k : Fin cczDistillationNodeRounds) (g : Fin 11) (hk : cczDistillationRoundAt k = .decoderH g)
    (φ : RegisterBasis v 2 → AmbientPacketReference (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place) → ℂ) :
    let place := CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place
    P.roundEval split tracks node member k = nativeBellReadEval (pairs := 1) place ∧
      runLayered (nativeBellReadEval (pairs := 1) place).circ (ambientPacketState place φ) =
        ambientPacketState place (runPacketCipher (nativeBellCipherWord 1) φ) := by
  intro place
  constructor
  · rw [CCZGlobalPreparationLayout.roundEval,hk]
    rfl
  · exact nativeBellReadEval_run (v := v) (pairs := 1) (ambient := ambient) place φ

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePhysicalReadSplit


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Matrix

/-- The terminal physical measurement of one injection group. -/
inductive CCZUsePhysicalRead where
  | bell (pairs : ℕ)
  | direct (basis : MeasurementBasis)

abbrev CCZUsePhysicalRead.packetCount : CCZUsePhysicalRead → ℕ
  | .bell pairs => pairs*2
  | .direct _ => 1

def CCZUsePhysicalRead.eval {width ambient : ℕ} (read : CCZUsePhysicalRead)
    (place : Fin read.packetCount × Fin width ↪ Fin ambient) : EvalCircuit :=
  match read with
  | .bell _ => nativeBellReadEval place
  | .direct basis => nativePacketReadEval basis place

set_option linter.defProp false in
def CCZUsePhysicalRead.eval_wires {width ambient : ℕ} (read : CCZUsePhysicalRead)
    (place : Fin read.packetCount × Fin width ↪ Fin ambient) : (read.eval place).N = ambient := by
  cases read <;> rfl

/-- The first two groups combine a ciphertext prelude and a measurement.
The first group has two extra disjoint CNOTs and the second uses the first
measured packet as a control. Every other group is a read by itself. -/
structure CCZUseReadSplit (s : Fin 10) where
  read : CCZUsePhysicalRead
  rows : Fin read.packetCount ↪ Fin (cczUseReadRoleCount s)
  openingCNOTs : List (Fin 2 ↪ Fin (cczUseReadRoleCount s))

def cczUseReadSplit (s : Fin 10) : CCZUseReadSplit s := by
  refine Fin.cases ?_ (fun a => ?_) s
  · exact ⟨.bell 1,Fin.castLEEmb (by decide),
      ([useAddressPair (2 : Fin 6) 3 (by decide),useAddressPair (4 : Fin 6) 5 (by decide)] : List (Fin 2 ↪ Fin 6))⟩
  refine Fin.cases ?_ (fun a => ?_) a
  · exact ⟨.direct .x,Fin.castLEEmb (by decide),([useAddressPair (0 : Fin 2) 1 (by decide)] : List (Fin 2 ↪ Fin 2))⟩
  refine Fin.cases ⟨.bell 1,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.bell 8,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.bell 1,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.direct .z,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.bell 8,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.direct .z,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  refine Fin.cases ⟨.bell 8,Function.Embedding.refl _,[]⟩ (fun a => ?_) a
  exact Fin.cases ⟨.bell 1,Function.Embedding.refl _,[]⟩ (fun a => a.elim0) a

def CCZUseReadSplit.selected {s : Fin 10} {width ambient : ℕ} (c : CCZUseReadSplit s)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) : Fin c.read.packetCount × Fin width ↪ Fin ambient :=
  (c.rows.prodMap (Function.Embedding.refl _)).trans place

def CCZUseReadSplit.beforeCircuit {s : Fin 10} {width ambient : ℕ} (c : CCZUseReadSplit s)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) : Layered ambient :=
  (packetCliffordEval (c.openingCNOTs.map PacketGate.cnot) [] place).circ

def CCZUseReadSplit.finalEval {s : Fin 10} {width ambient : ℕ} (c : CCZUseReadSplit s)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) : EvalCircuit :=
  c.read.eval (c.selected place)

def EvalCircuit.restrictWires {ambient : ℕ} (E : EvalCircuit) (h : E.N = ambient) :
    Layered ambient × List (Fin ambient) := h ▸ (E.circ,E.outW)

theorem EvalCircuit.restrictWires_congr {ambient : ℕ} {E F : EvalCircuit}
    (hE : E.N = ambient) (hF : F.N = ambient) (h : E = F) :
    EvalCircuit.restrictWires E hE = EvalCircuit.restrictWires F hF := by
  cases h
  rfl

/-- Equal placed commands give equal literal reports on the same physical
basis assignment, with both dependent wire counts interpreted at ambient. -/
theorem EvalCircuit.evalReport_congr {ambient : ℕ} {E F : EvalCircuit}
    (hE : E.N = ambient) (hF : F.N = ambient) (h : E = F) (reports : ℕ) (x : Qubits ambient) :
    HonestSourceEval.evalReport E reports (hE.symm ▸ x) = HonestSourceEval.evalReport F reports (hF.symm ▸ x) := by
  cases h
  rfl

private theorem cvqcPrivate2_splitCircuit_zero {width ambient : ℕ} (place : Fin 6 × Fin width ↪ Fin ambient) :
    let c := cczUseReadSplit 0
    let ⟨after,raw⟩ := EvalCircuit.restrictWires (c.finalEval place) (c.read.eval_wires (c.selected place))
    packetCliffordEval (cczUseReadGateWord 0) (cczUseReadWord 0) place =
      ⟨ambient,c.beforeCircuit place ++ after,raw⟩ := by
  intro c
  let sel : Fin 2 × Fin width ↪ Fin ambient := c.selected place
  let L := packetCliffordEval (cczUseReadGateWord 0) (cczUseReadWord 0) place
  let H := nativeBellReadEval (pairs := 1) sel
  change EvalCircuit.mk ambient L.circ L.outW =
    ⟨ambient,c.beforeCircuit place ++ (show Layered ambient from H.circ),H.outW⟩
  congr 1
  let ops : List (PacketGate 6) := cczUseReadGateWord 0
  let reads : List (Fin 6) := cczUseReadWord 0
  let before : List (PacketGate 6) := c.openingCNOTs.map PacketGate.cnot
  let endOps : List (PacketGate 6) := [.cnot (useAddressPair (0 : Fin 6) 1 (by decide)),.hadamard (0 : Fin 6)]
  change (packetCliffordEval ops reads place).circ =
    (show Layered ambient from (packetCliffordEval before [] place).circ) ++
      (show Layered ambient from (packetCliffordEval (nativeBellReadGateWord 1) (List.finRange 2) sel).circ)
  simp only [packetCliffordEval_circuit]
  have hw : ops = before ++ endOps := rfl
  rw [hw,List.flatMap_append]
  rfl

private theorem cvqcPrivate2_splitCircuit_one {width ambient : ℕ} (place : Fin 2 × Fin width ↪ Fin ambient) :
    let c := cczUseReadSplit 1
    let ⟨after,raw⟩ := EvalCircuit.restrictWires (c.finalEval place) (c.read.eval_wires (c.selected place))
    packetCliffordEval (cczUseReadGateWord 1) (cczUseReadWord 1) place =
      ⟨ambient,c.beforeCircuit place ++ after,raw⟩ := by
  intro c
  let sel : Fin 1 × Fin width ↪ Fin ambient := c.selected place
  let L := packetCliffordEval (cczUseReadGateWord 1) (cczUseReadWord 1) place
  let H := nativePacketReadEval .x sel
  change EvalCircuit.mk ambient L.circ L.outW =
    ⟨ambient,c.beforeCircuit place ++ (show Layered ambient from H.circ),H.outW⟩
  congr 1
  let ops : List (PacketGate 2) := cczUseReadGateWord 1
  let reads : List (Fin 2) := cczUseReadWord 1
  let before : List (PacketGate 2) := c.openingCNOTs.map PacketGate.cnot
  let endOps : List (PacketGate 2) := [.hadamard (0 : Fin 2)]
  change (packetCliffordEval ops reads place).circ =
    (show Layered ambient from (packetCliffordEval before [] place).circ) ++
      (show Layered ambient from (packetCliffordEval (nativeReadPacketGateWord .x) [0] sel).circ)
  simp only [packetCliffordEval_circuit]
  have hw : ops = before ++ endOps := rfl
  rw [hw,List.flatMap_append]
  rfl

/-- Every original injection group is its stated ciphertext prelude followed
by the exact local read, with the actual readout list unchanged. -/
theorem cczUseEval_eq_split {width ambient : ℕ} (s : Fin 10)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) :
    let c := cczUseReadSplit s
    let ⟨after,raw⟩ := EvalCircuit.restrictWires (c.finalEval place) (c.read.eval_wires (c.selected place))
    packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place =
      ⟨ambient,c.beforeCircuit place ++ after,raw⟩ := by
  fin_cases s
  · exact cvqcPrivate2_splitCircuit_zero place
  · exact cvqcPrivate2_splitCircuit_one place
  all_goals rfl

/-- Execute the prelude on the same ambient ciphertext, and apply the
remaining read without touching any excluded coordinates. -/
theorem cczUseEval_run_before_after {width ambient : ℕ} (s : Fin 10)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) (ψ : QState ambient) :
    let c := cczUseReadSplit s
    let after := (EvalCircuit.restrictWires (c.finalEval place) (c.read.eval_wires (c.selected place))).1
    runLayered (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place).circ ψ =
      runLayered after (runLayered (c.beforeCircuit place) ψ) := by
  intro c after
  have h := cczUseEval_eq_split s place
  change packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place = ⟨ambient,c.beforeCircuit place ++ after,_⟩ at h
  have hc := congrArg Prod.fst (EvalCircuit.restrictWires_congr (ambient := ambient) rfl rfl h)
  change (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place).circ = c.beforeCircuit place ++ after at hc
  rw [hc]
  change runLayered (c.beforeCircuit place ++ after) ψ = _
  exact List.foldl_append ..

/-- The prelude in the split is itself the placed physical CNOT word. -/
theorem cczUseEval_before_run {v ambient : ℕ} (s : Fin 10)
    (place : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v (cczUseReadRoleCount s) → AmbientPacketReference place → ℂ) :
    let c := cczUseReadSplit s
    runLayered (c.beforeCircuit place) (ambientPacketState place φ) =
      ambientPacketState place (runAddressedCnotCipher id c.openingCNOTs φ) := by
  intro c
  exact packetCnotWordEval_run place c.openingCNOTs [] φ

/-- The placed physical measurement in its original report basis, with the
entangled state expressed in the complete ambient chart of the selected rows. -/
noncomputable def CCZUsePhysicalRead.amplitude {v ambient : ℕ} (read : CCZUsePhysicalRead)
    (place : Fin read.packetCount × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) (x : Qubits ambient) : ℂ :=
  match read with
  | .bell p =>
    let a := ambientPacketBasis place x
    let φ (w : Fin p → BellRecord v) (r : AmbientPacketReference place) :=
      ψ ((ambientPacketBasis place).symm ((bellPacketBasis v p).symm w,r))
    (bellReadMatrix v p (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) *ᵥ (φ · a.2)) (bellPacketBasis v p a.1)
  | .direct b =>
    let a := ambientPacketBasis place x
    let φ (w : Report v) (r : AmbientPacketReference place) := ψ ((ambientPacketBasis place).symm (fun _ => w,r))
    (physicalPacketBasisMatrix v b *ᵥ (φ · a.2)) (a.1 0)

theorem CCZUsePhysicalRead.run_eq_amplitude {v ambient : ℕ} (read : CCZUsePhysicalRead)
    (place : Fin read.packetCount × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) (x : Qubits ambient) :
    runLayered (EvalCircuit.restrictWires (read.eval place) (read.eval_wires place)).1 ψ x = read.amplitude place ψ x := by
  cases read with
  | bell p =>
    change Fin (p*2) × Fin (3*7^v) ↪ Fin ambient at place
    let φ (w : Fin p → BellRecord v) (r : AmbientPacketReference place) :=
      ψ ((ambientPacketBasis place).symm ((bellPacketBasis v p).symm w,r))
    have h : ambientPacketState place (fun a => φ (bellPacketBasis v p a)) = ψ := by
      unfold φ
      simp only [Equiv.symm_apply_apply]
      exact ambientPacketState_complete place ψ
    exact (congrArg (fun z : QState ambient => runLayered (nativeBellReadEval (pairs := p) place).circ z x) h.symm).trans
      (nativeBellReadEval_matrix place φ x)
  | direct basis =>
    change Fin 1 × Fin (3*7^v) ↪ Fin ambient at place
    let φ (w : Report v) (r : AmbientPacketReference place) := ψ ((ambientPacketBasis place).symm (fun _ => w,r))
    have h : ambientPacketState place (fun a => φ (a 0)) = ψ := by
      have hOne (a : RegisterBasis v 1) : (fun _ => a 0) = a := funext fun j => congrArg a (Subsingleton.elim 0 j)
      unfold φ
      simp only [hOne]
      exact ambientPacketState_complete place ψ
    exact (congrArg (fun z : QState ambient => runLayered (nativePacketReadEval basis place).circ z x) h.symm).trans
      ((nativePacketReadEval_amplitude basis place φ x).trans
      (physicalPacketBasisMatrix_apply v basis φ ((ambientPacketBasis place x).1 0) (ambientPacketBasis place x).2).symm)

/-- The actual injection command is the appropriate Bell or direct physical
matrix on the cipher state after the actual prelude. This holds at all ten
cuts and at all 14 placements of each cut. -/
theorem cczUseEval_amplitude {v ambient : ℕ} (s : Fin 10)
    (place : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) (x : Qubits ambient) :
    let c := cczUseReadSplit s
    runLayered (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place).circ ψ x =
      c.read.amplitude (c.selected place) (runLayered (c.beforeCircuit place) ψ) x := by
  intro c
  exact (congrFun (cczUseEval_run_before_after s place ψ) x).trans
    (c.read.run_eq_amplitude (c.selected place) (runLayered (c.beforeCircuit place) ψ) x)

/-- The measured family at each compiler cut agrees with the family in the
native chronological analysis. -/
def cczUseGroupPhysicalRead : NativeUseGroup → CCZUsePhysicalRead
  | .hadamard _ => .bell 1
  | .controlled _ => .bell 8
  | .direct call => .direct (nativeDirectBasis call)

theorem cczUseReadSplit_group (s : Fin 10) :
    (cczUseReadSplit s).read = cczUseGroupPhysicalRead (nativeUseLayerGroup s) := by
  fin_cases s <;> rfl

/-- On the accepted original physical placement, each issued use command is
the actual prelude followed by the physical branch matrix on the working
packet and its jointly retained reference. -/
theorem CCZGlobalPreparationLayout.roundEval_use_physical {v depth ambient : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (k : Fin cczDistillationNodeRounds) (i : Fin 14) (s : Fin 10) (hk : cczDistillationRoundAt k = .use i s)
    (ψ : QState ambient) (x : Qubits ambient) :
    let place := P.useReadPlace node member split tracks i s
    let c := cczUseReadSplit s
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place
    P.roundEval split tracks node member k = E ∧
      runLayered E.circ ψ x = c.read.amplitude (c.selected place) (runLayered (c.beforeCircuit place) ψ) x := by
  intro place c E
  exact ⟨by rw [CCZGlobalPreparationLayout.roundEval,hk]; rfl,cczUseEval_amplitude s place ψ x⟩

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeDecoderLivePlacement


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection

namespace CCZNodeAuxPacket

private theorem cvqcPrivate3_decoderH_address_inj {g h : Fin 11} {s t : Fin 2} (e : decoderH g s = decoderH h t) : g = h ∧ s = t := by
  change hadamard (hadamardRoster (.inr g)) s = hadamard (hadamardRoster (.inr h)) t at e
  have he := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))
  exact ⟨Sum.inr.inj (hadamardRoster.injective (congrArg Prod.fst he)),congrArg Prod.snd he⟩

private theorem cvqcPrivate3_decoderH_new (member : Fin 3 → Bool) (i : Fin 14) (r : Fin 3) (g : Fin 11) (s : Fin 2) :
    useOutput member i r ≠ decoderH g s := by
  fin_cases r
  · intro h; cases h
  · intro h; cases h
  · exact useH_ne_decoderH i 3 g 1 s

/-- The actual live decoder packet after exactly `completed` H reports. -/
def decoderPacketAfter (member : Fin 14 → Fin 3 → Bool) (completed : Fin 12) (p : Fin 3 × Fin 14) : CCZNodeAuxPacket :=
  if h : decoderHadamards.idxOf p < completed.val then
    decoderH ⟨decoderHadamards.idxOf p,h.trans_le (Nat.le_of_lt_succ completed.isLt)⟩ 1
  else useOutput (member p.2) p.2 p.1

theorem decoderPacketAfter_injective (member : Fin 14 → Fin 3 → Bool) (completed : Fin 12) :
    Function.Injective (decoderPacketAfter member completed) := by
  intro p q h
  unfold decoderPacketAfter at h
  split at h <;> split at h
  · rename_i hp hq
    have e := congrArg Fin.val (cvqcPrivate3_decoderH_address_inj h).1
    have hp' : decoderHadamards.idxOf p < decoderHadamards.length := hp.trans_le (Nat.le_of_lt_succ completed.isLt)
    have hq' : decoderHadamards.idxOf q < decoderHadamards.length := hq.trans_le (Nat.le_of_lt_succ completed.isLt)
    exact (List.getElem_idxOf hp').symm.trans ((congrArg decoderHadamardWire (Fin.ext e)).trans (List.getElem_idxOf hq'))
  · exact (cvqcPrivate3_decoderH_new (member q.2) q.2 q.1 _ 1 h.symm).elim
  · exact (cvqcPrivate3_decoderH_new (member p.2) p.2 p.1 _ 1 h).elim
  · exact useOutput_injective member h

theorem decoderPacketAfter_zero (member : Fin 14 → Fin 3 → Bool) (p : Fin 3 × Fin 14) :
    decoderPacketAfter member 0 p = useOutput (member p.2) p.2 p.1 := by
  unfold decoderPacketAfter
  exact dif_neg (show ¬decoderHadamards.idxOf p < (0 : ℕ) from Nat.not_lt_zero _)

theorem decoderPacketAfter_full (member : Fin 14 → Fin 3 → Bool) (p : Fin 3 × Fin 14) :
    decoderPacketAfter member 11 p = decoderPacket member p := rfl

private theorem cvqcPrivate3_decoderWire_idxOf (g : Fin 11) : decoderHadamards.idxOf (decoderHadamardWire g) = g.val :=
  decoderHadamards_nodup.idxOf_getElem g.val g.isLt

theorem decoderPacketAfter_at (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    let p := decoderHadamardWire g
    decoderPacketAfter member (g.castAdd 1) p = useOutput (member p.2) p.2 p.1 := by
  intro p
  have h : ¬decoderHadamards.idxOf p < g.val := by rw [cvqcPrivate3_decoderWire_idxOf]; exact Nat.lt_irrefl _
  exact dif_neg h

theorem decoderPacketAfter_next (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    decoderPacketAfter member g.succ =
      Function.update (decoderPacketAfter member (g.castAdd 1)) (decoderHadamardWire g) (decoderH g 1) := by
  funext p
  by_cases h : p = decoderHadamardWire g
  · subst p
    rw [Function.update_self]
    unfold decoderPacketAfter
    have ht : decoderHadamards.idxOf (decoderHadamardWire g) < g.succ.val := by
      rw [cvqcPrivate3_decoderWire_idxOf]
      exact Nat.lt_succ_self _
    rw [dif_pos ht]
    exact congrArg (fun j => decoderH j 1) (Fin.ext (cvqcPrivate3_decoderWire_idxOf g))
  · rw [Function.update_of_ne h]
    unfold decoderPacketAfter
    by_cases hl : decoderHadamards.idxOf p < g.val
    · rw [dif_pos (hl.trans (Nat.lt_succ_self _) : _ < g.succ.val),dif_pos (show _ < (g.castAdd 1).val from hl)]
    · have he : decoderHadamards.idxOf p ≠ g.val := by
        intro he
        have hb : decoderHadamards.idxOf p < decoderHadamards.length := he ▸ g.isLt
        apply h
        exact (List.getElem_idxOf hb).symm.trans (congrArg decoderHadamardWire (Fin.ext he))
      have hn : ¬decoderHadamards.idxOf p < g.succ.val := by
        change ¬decoderHadamards.idxOf p < g.val+1
        omega
      rw [dif_neg hn,dif_neg (show ¬_ < (g.castAdd 1).val from hl)]

/-- No fresh decoder right or left endpoint has been installed in a live
slot before its own cut. -/
theorem decoderPacketAfter_ne_fresh_before (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) (completed : Fin 12)
    (hCompleted : completed.val ≤ g.val) (p : Fin 3 × Fin 14) (s : Fin 2) :
    decoderPacketAfter member completed p ≠ decoderH g s := by
  unfold decoderPacketAfter
  split
  · rename_i h
    intro he
    have hh := congrArg Fin.val (cvqcPrivate3_decoderH_address_inj he).1
    change decoderHadamards.idxOf p = g.val at hh
    exact Nat.not_lt_of_ge hCompleted (hh ▸ h)
  · exact cvqcPrivate3_decoderH_new (member p.2) p.2 p.1 g s

theorem decoderPacketAfter_ne_fresh (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) (p : Fin 3 × Fin 14) (s : Fin 2) :
    decoderPacketAfter member (g.castAdd 1) p ≠ decoderH g s :=
  decoderPacketAfter_ne_fresh_before member g (g.castAdd 1) le_rfl p s

end CCZNodeAuxPacket

namespace CCZTreeNode

/-- All 42 working packets at a literal decoder boundary. -/
def decoderWorkingPackets {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (completed : Fin 12) : Fin 42 ↪ CCZTreePacket depth where
  toFun j := .inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) completed (finProdFinEquiv.symm j))
  inj' := fun _ _ h => finProdFinEquiv.symm.injective (CCZNodeAuxPacket.decoderPacketAfter_injective (member node) completed
    (congrArg Prod.snd (Sum.inr.inj h)))

theorem decoderWorkingPackets_zero {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    node.decoderWorkingPackets member 0 = node.decoderInputPacket member := by
  apply Function.Embedding.ext
  intro i
  let p : Fin 3 × Fin 14 := finProdFinEquiv.symm i
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 0 p) =
    node.syndromePacket member (syndromeDataSite p.1 p.2)
  rw [CCZNodeAuxPacket.decoderPacketAfter_zero]
  change Sum.inr (node,CCZNodeAuxPacket.useOutput (member node p.2) p.2 p.1) =
    Sum.inr (node,match syndromeSites.symm (syndromeSites (.inl (p.1,p.2))) with
    | .inl (r,j) => CCZNodeAuxPacket.useOutput (member node j) j r
    | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
    | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c)
  rw [Equiv.symm_apply_apply]

theorem decoderWorkingPackets_Bell_data {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (g : Fin 11) :
    node.decoderWorkingPackets member (g.castAdd 1) (finProdFinEquiv (decoderHadamardWire g)) =
      cczDecoderBellPacket node member g 0 := by
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) (g.castAdd 1)
    (finProdFinEquiv.symm (finProdFinEquiv (decoderHadamardWire g)))) =
    Sum.inr (node,(cczDecoderBellPacketChoice g 0).selected (member node))
  rw [Equiv.symm_apply_apply,CCZNodeAuxPacket.decoderPacketAfter_at,cczDecoderBellPacketChoice_data]

theorem decoderWorkingPackets_next {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (g : Fin 11) :
    (node.decoderWorkingPackets member g.succ : Fin 42 → CCZTreePacket depth) =
      Function.update (node.decoderWorkingPackets member (g.castAdd 1) : Fin 42 → CCZTreePacket depth)
        (finProdFinEquiv (decoderHadamardWire g)) (.inr (node,CCZNodeAuxPacket.decoderH g 1)) := by
  funext j
  let p : Fin 3 × Fin 14 := finProdFinEquiv.symm j
  by_cases h : j = finProdFinEquiv (decoderHadamardWire g)
  · subst j
    rw [Function.update_self]
    change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) g.succ
      (finProdFinEquiv.symm (finProdFinEquiv (decoderHadamardWire g)))) = _
    rw [Equiv.symm_apply_apply,CCZNodeAuxPacket.decoderPacketAfter_next,Function.update_self]
  · rw [Function.update_of_ne h]
    change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) g.succ p) =
      Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) (g.castAdd 1) p)
    rw [CCZNodeAuxPacket.decoderPacketAfter_next,Function.update_of_ne]
    intro h'
    let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
    exact h ((E.apply_symm_apply j).symm.trans (congrArg E h'))

theorem decoderWorkingPackets_ne_fresh {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (g : Fin 11) (j : Fin 42) (s : Fin 2) :
    node.decoderWorkingPackets member (g.castAdd 1) j ≠ .inr (node,CCZNodeAuxPacket.decoderH g s) :=
  fun h => CCZNodeAuxPacket.decoderPacketAfter_ne_fresh (member node) g (finProdFinEquiv.symm j) s
    (congrArg Prod.snd (Sum.inr.inj h))

theorem decoderWorkingPackets_terminal {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (r : Fin 3) : node.decoderWorkingPackets member 11 (firstCandidateAddress r) = node.retainedPacket member r := by
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 11
    (finProdFinEquiv.symm (firstCandidateAddress r))) = Sum.inr (node,CCZNodeAuxPacket.retained (member node) r)
  rw [CCZNodeAuxPacket.decoderPacketAfter_full,CCZNodeAuxPacket.retained_atFirstCandidate]

end CCZTreeNode

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestDecoderStep


set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (g : Fin 11)

def decoderHData : Fin 42 := finProdFinEquiv (decoderHadamardWire g)

noncomputable def decoderBellPlace : Fin 2 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place

noncomputable def decoderPacketReport (x : Qubits ambient) (j : CCZTreePacket depth) : Report v :=
  fun p => packetBit (x (P.place (j,finProdFinEquiv p)))

/-- The working register read from the actual original physical packet bank. -/
noncomputable def decoderWorkingReport (completed : Fin 12) (x : Qubits ambient) : RegisterBasis v 42 :=
  fun j => P.decoderPacketReport x (node.decoderWorkingPackets member completed j)

private theorem cvqcPrivate4_bellRole_first : cczDecoderBellPacket node member g 1 = .inr (node,CCZNodeAuxPacket.decoderH g 0) := by
  change Sum.inr (node,(cczDecoderBellPacketChoice g 1).selected (member node)) = _
  rw [cczDecoderBellPacketChoice_first]

private theorem cvqcPrivate4_decoderRecipient_offBell : ∀ j : Fin (3*7^v),
    P.place (.inr (node,CCZNodeAuxPacket.decoderH g 1),j) ∉ Set.range (P.decoderBellPlace node member g) := by
  intro j
  rintro ⟨⟨r,t⟩,h⟩
  have hp := congrArg Prod.fst (P.place.injective h)
  change cczDecoderBellPacket node member g r = _ at hp
  fin_cases r
  · change cczDecoderBellPacket node member g 0 = _ at hp
    rw [← node.decoderWorkingPackets_Bell_data member g] at hp
    exact node.decoderWorkingPackets_ne_fresh member g _ 1 hp
  · change cczDecoderBellPacket node member g 1 = _ at hp
    rw [cvqcPrivate4_bellRole_first node member g] at hp
    have hh := congrArg Prod.snd (Sum.inr.inj hp)
    change CCZNodeAuxPacket.decoderH g 0 = CCZNodeAuxPacket.decoderH g 1 at hh
    cases hh

private theorem cvqcPrivate4_decoderOther_offBell (a : Off (decoderHData g)) : ∀ j : Fin (3*7^v),
    P.place (node.decoderWorkingPackets member (g.castAdd 1) a.1,j) ∉ Set.range (P.decoderBellPlace node member g) := by
  intro j
  rintro ⟨⟨r,t⟩,h⟩
  have hp := congrArg Prod.fst (P.place.injective h)
  change cczDecoderBellPacket node member g r = _ at hp
  fin_cases r
  · change cczDecoderBellPacket node member g 0 = _ at hp
    rw [← node.decoderWorkingPackets_Bell_data member g] at hp
    exact a.2 ((node.decoderWorkingPackets member (g.castAdd 1)).injective hp).symm
  · change cczDecoderBellPacket node member g 1 = _ at hp
    rw [cvqcPrivate4_bellRole_first node member g] at hp
    exact node.decoderWorkingPackets_ne_fresh member g a.1 0 hp.symm

/-- The actual recipient and all still-live working packets are unmeasured
spectators of the Bell command at this stage. -/
noncomputable def decoderHSpectators {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (r : AmbientPacketReference (P.decoderBellPlace node member g)) : Report v × (Off (decoderHData g) → Report v) × Ref :=
  (fun p => packetBit (r ⟨P.place (.inr (node,CCZNodeAuxPacket.decoderH g 1),finProdFinEquiv p),
      P.cvqcPrivate4_decoderRecipient_offBell node member g _⟩),
    fun a p => packetBit (r ⟨P.place (node.decoderWorkingPackets member (g.castAdd 1) a.1,finProdFinEquiv p),
      P.cvqcPrivate4_decoderOther_offBell node member g a _⟩),memory r)

/-- The honest ciphertext supplied before this decoder command: a coherent
working register, and the single fresh authenticated H pair on its two
original physical endpoints. -/
noncomputable def decoderHInput {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (φ : RegisterBasis v 42 → Ref → ℂ) : QState ambient :=
  ambientHonestHadamardState (P.decoderBellPlace node member g) (decoderHData g)
    (P.decoderHSpectators node member g memory) π first second φ

/-- This is the literal factor from the original physical working register
and the two fresh physical resource endpoints at that report cut. -/
theorem decoderHInput_at {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (φ : RegisterBasis v 42 → Ref → ℂ)
    (x : Qubits ambient) :
    let b := ambientPacketBasis (P.decoderBellPlace node member g) x
    P.decoderHInput node member g memory π first second φ x =
      φ (P.decoderWorkingReport node member (g.castAdd 1) x) (memory b.2) * encryptedHadamardResource v π first second
        (P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g 0)))
        (P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g 1))) := by
  intro b
  let s := P.decoderHSpectators node member g memory b.2
  have hWork : (splitAt (decoderHData g) (Report v)).symm (b.1 0,s.2.1) =
      P.decoderWorkingReport node member (g.castAdd 1) x := by
    funext j
    by_cases h : j = decoderHData g
    · subst j
      rw [splitAt_symm_same]
      funext p
      rw [show b.1 0 p = _ from ambientPacketBasis_used (P.decoderBellPlace node member g) x 0 p]
      unfold decoderWorkingReport decoderHData
      rw [node.decoderWorkingPackets_Bell_data]
      rfl
    · exact splitAt_symm_off (decoderHData g) (b.1 0) s.2.1 ⟨j,h⟩
  have hFirst : b.1 1 = P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g 0)) := by
    funext p
    rw [show b.1 1 p = _ from ambientPacketBasis_used (P.decoderBellPlace node member g) x 1 p]
    change packetBit (x (P.place (cczDecoderBellPacket node member g 1,finProdFinEquiv p))) = _
    rw [cvqcPrivate4_bellRole_first]
    rfl
  change φ ((splitAt (decoderHData g) (Report v)).symm (b.1 0,s.2.1)) s.2.2 *
    encryptedHadamardResource v π first second (b.1 1) s.1 = _
  rw [hWork,hFirst]
  rfl

private theorem cvqcPrivate4_decoderH_postWorking {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (x : Qubits ambient) :
    let b := ambientPacketBasis (P.decoderBellPlace node member g) x
    let s := P.decoderHSpectators node member g memory b.2
    (splitAt (decoderHData g) (Report v)).symm (s.1,s.2.1) = P.decoderWorkingReport node member g.succ x := by
  intro b s
  funext j
  by_cases h : j = decoderHData g
  · subst j
    rw [splitAt_symm_same]
    unfold decoderWorkingReport
    rw [node.decoderWorkingPackets_next]
    unfold decoderHData
    rw [Function.update_self]
    rfl
  · have he := splitAt_symm_off (decoderHData g) s.1 s.2.1 ⟨j,h⟩
    change (splitAt (decoderHData g) (Report v)).symm (s.1,s.2.1) j = _ at he
    rw [he]
    unfold decoderWorkingReport
    rw [node.decoderWorkingPackets_next]
    rw [Function.update_of_ne (show j ≠ finProdFinEquiv (decoderHadamardWire g) from h)]
    rfl

/-- At the original scheduled decoder Bell command, the output of the
physical read is the honest addressed H branch on the next live register. -/
theorem decoderH_run_physical {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (φ : RegisterBasis v 42 → Ref → ℂ) (x : Qubits ambient) :
    let b := ambientPacketBasis (P.decoderBellPlace node member g) x
    let raw := (b.1 0,b.1 1)
    runLayered (nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g)).circ
      (P.decoderHInput node member g memory π first second φ) x =
      physicalHadamardAt v 42 π (decoderHData g) first second raw φ
        (P.decoderWorkingReport node member g.succ x) (memory b.2) := by
  intro b raw
  have h := nativeBellReadEval_honestHadamardAt (P.decoderBellPlace node member g) (decoderHData g)
    (P.decoderHSpectators node member g memory) π first second φ x
  dsimp only at h
  rw [P.cvqcPrivate4_decoderH_postWorking node member g memory x] at h
  exact h

/-- The same result for the exact command emitted by `roundEval`, with its
strict report outcome and authenticated next working register. -/
theorem roundEval_decoderH_honestFactor {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (round : Fin cczDistillationNodeRounds)
    (hRound : cczDistillationRoundAt round = .decoderH g)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (keys : RegisterKeys v 42)
    (ψ : Qubits 42 → Ref → ℂ) (x : Qubits ambient) :
    let b := ambientPacketBasis (P.decoderBellPlace node member g) x
    let raw := (b.1 0,b.1 1)
    let next := P.decoderWorkingReport node member g.succ x
    P.roundEval split tracks node member round = nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g) ∧
      runLayered (nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g)).circ
        (P.decoderHInput node member g memory π first second (encodeRegister v 42 π keys ψ)) x =
        match decodeBell v π (keys (decoderHData g)) first raw with
        | none => 0
        | some b' => authenticatedHadamardCoeff v π (keys (decoderHData g)) first second raw b' *
            encodeRegister v 42 π (Function.update keys (decoderHData g) (absorbLogicalFrame π second b'.1 b'.2))
              (logicalHadamardAt (decoderHData g) ψ) next (memory b.2) := by
  intro b raw next
  refine ⟨by rw [CCZGlobalPreparationLayout.roundEval,hRound]; rfl,?_⟩
  exact (P.decoderH_run_physical node member g memory π first second (encodeRegister v 42 π keys ψ) x).trans
    (physicalHadamardAt_factor v 42 π keys (decoderHData g) first second raw ψ next (memory b.2))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeDecoderResourceSeparation


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZNodeAuxPacket

private theorem cvqcPrivate5_decoderH_both_inj {g h : Fin 11} {s t : Fin 2} (e : decoderH g s = decoderH h t) : g = h ∧ s = t := by
  change hadamard (hadamardRoster (.inr g)) s = hadamard (hadamardRoster (.inr h)) t at e
  have he := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))
  exact ⟨Sum.inr.inj (hadamardRoster.injective (congrArg Prod.fst he)),congrArg Prod.snd he⟩

private theorem cvqcPrivate5_originalPacket_ne_decoderH (member : Fin 3 → Bool) (i : Fin 14) (r : Fin 3) (g : Fin 11) (s : Fin 2) :
    useOutput member i r ≠ decoderH g s := by
  fin_cases r
  · intro h; cases h
  · intro h; cases h
  · exact useH_ne_decoderH i 3 g 1 s

end CCZNodeAuxPacket

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem cvqcPrivate5_bellPacket_role₀ (g : Fin 11) :
    let a := decoderHadamardWire g
    cczDecoderBellPacket node member g 0 = .inr (node,CCZNodeAuxPacket.useOutput (member node a.2) a.2 a.1) := by
  intro a
  change Sum.inr (node,(cczDecoderBellPacketChoice g 0).selected (member node)) = _
  rw [cczDecoderBellPacketChoice_data]

private theorem cvqcPrivate5_bellPacket_role₁ (g : Fin 11) :
    cczDecoderBellPacket node member g 1 = .inr (node,CCZNodeAuxPacket.decoderH g 0) := by
  change Sum.inr (node,(cczDecoderBellPacketChoice g 1).selected (member node)) = _
  rw [cczDecoderBellPacketChoice_first]

/-- The decoder's eleven measurements use disjoint original data packets
and their own resources. They never read another report's physical wires. -/
theorem decoderBellPlace_disjoint {g h : Fin 11} (ne : g ≠ h) :
    Disjoint (Set.range (P.decoderBellPlace node member g)) (Set.range (P.decoderBellPlace node member h)) := by
  rw [Set.disjoint_left]
  rintro w ⟨⟨r,i⟩,hr⟩ ⟨⟨s,j⟩,hs⟩
  have e := congrArg Prod.fst (P.place.injective (hr.trans hs.symm))
  change cczDecoderBellPacket node member g r = cczDecoderBellPacket node member h s at e
  fin_cases r <;> fin_cases s
  · change cczDecoderBellPacket node member g 0 = cczDecoderBellPacket node member h 0 at e
    rw [cvqcPrivate5_bellPacket_role₀,cvqcPrivate5_bellPacket_role₀] at e
    exact ne (decoderHadamardWire.injective (CCZNodeAuxPacket.useOutput_injective (member node) (congrArg Prod.snd (Sum.inr.inj e))))
  · change cczDecoderBellPacket node member g 0 = cczDecoderBellPacket node member h 1 at e
    rw [cvqcPrivate5_bellPacket_role₀,cvqcPrivate5_bellPacket_role₁] at e
    exact CCZNodeAuxPacket.cvqcPrivate5_originalPacket_ne_decoderH _ _ _ _ _ (congrArg Prod.snd (Sum.inr.inj e))
  · change cczDecoderBellPacket node member g 1 = cczDecoderBellPacket node member h 0 at e
    rw [cvqcPrivate5_bellPacket_role₁,cvqcPrivate5_bellPacket_role₀] at e
    exact CCZNodeAuxPacket.cvqcPrivate5_originalPacket_ne_decoderH _ _ _ _ _ (congrArg Prod.snd (Sum.inr.inj e.symm))
  · change cczDecoderBellPacket node member g 1 = cczDecoderBellPacket node member h 1 at e
    rw [cvqcPrivate5_bellPacket_role₁,cvqcPrivate5_bellPacket_role₁] at e
    exact ne (CCZNodeAuxPacket.cvqcPrivate5_decoderH_both_inj (congrArg Prod.snd (Sum.inr.inj e))).1

/-- A fresh pair for a later decoder command is entirely outside the wires
of the current Bell read. -/
theorem decoderResource_outsideBell {g h : Fin 11} (ne : g ≠ h) (s : Fin 2) (j : Fin (3*7^v)) :
    P.place (.inr (node,CCZNodeAuxPacket.decoderH h s),j) ∉ Set.range (P.decoderBellPlace node member g) := by
  rintro ⟨⟨r,i⟩,hr⟩
  have e := congrArg Prod.fst (P.place.injective hr)
  change cczDecoderBellPacket node member g r = Sum.inr (node,CCZNodeAuxPacket.decoderH h s) at e
  fin_cases r
  · change cczDecoderBellPacket node member g 0 = _ at e
    rw [cvqcPrivate5_bellPacket_role₀] at e
    exact CCZNodeAuxPacket.cvqcPrivate5_originalPacket_ne_decoderH _ _ _ _ _ (congrArg Prod.snd (Sum.inr.inj e))
  · change cczDecoderBellPacket node member g 1 = _ at e
    rw [cvqcPrivate5_bellPacket_role₁] at e
    exact ne (CCZNodeAuxPacket.cvqcPrivate5_decoderH_both_inj (congrArg Prod.snd (Sum.inr.inj e))).1

/-- The representative of the same unmeasured basis fiber obtained by
setting the two currently measured packets to zero. -/
noncomputable def decoderFiberBase (g : Fin 11) (r : AmbientPacketReference (P.decoderBellPlace node member g)) : Qubits ambient :=
  (ambientPacketBasis (P.decoderBellPlace node member g)).symm (0,r)

theorem decoderFiberBase_agrees (g : Fin 11) (x : Qubits ambient)
    (j : Fin ambient) (hj : j ∉ Set.range (P.decoderBellPlace node member g)) :
    P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2 j = x j := by
  let q := P.decoderBellPlace node member g
  let z := P.decoderFiberBase node member g (ambientPacketBasis q x).2
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  have h := ambientPacketBasis_unused q z ⟨j,hj⟩
  rw [hz] at h
  exact h.symm

noncomputable def decoderBasisBellReport (g : Fin 11) (x : Qubits ambient) : BellRecord v :=
  let a := ambientPacketBasis (P.decoderBellPlace node member g) x
  (a.1 0,a.1 1)

theorem decoderFiberBase_otherRaw {g h : Fin 11} (ne : g ≠ h) (x : Qubits ambient) :
    P.decoderBasisBellReport node member h
      (P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2) =
      P.decoderBasisBellReport node member h x := by
  have hh (r : Fin 2) (p : Positions v) :
      (P.decoderBellPlace node member h) (r,finProdFinEquiv p) ∉ Set.range (P.decoderBellPlace node member g) :=
    fun hg => (Set.disjoint_left.mp (P.decoderBellPlace_disjoint node member ne)) hg ⟨_,rfl⟩
  let p := P.decoderBellPlace node member h
  let z := P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2
  have hAt (r : Fin 2) (j : Positions v) : (ambientPacketBasis p z).1 r j = (ambientPacketBasis p x).1 r j := by
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    exact congrArg packetBit (P.decoderFiberBase_agrees node member g x _ (hh r j))
  exact Prod.ext (funext (hAt 0)) (funext (hAt 1))

theorem decoderFiberBase_otherResource {g h : Fin 11} (ne : g ≠ h) (s : Fin 2) (x : Qubits ambient) :
    P.decoderPacketReport
      (P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2)
      (.inr (node,CCZNodeAuxPacket.decoderH h s)) = P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH h s)) := by
  funext p
  unfold decoderPacketReport
  rw [P.decoderFiberBase_agrees node member g x _ (P.decoderResource_outsideBell node member ne s (finProdFinEquiv p))]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestDecoderProduct


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

abbrev DecoderPairKeys (v : ℕ) := Fin 11 → Pad (Positions v) × Pad (Positions v)

noncomputable def decoderReadBranch (raw : Fin 11 → BellRecord v) (g : Fin 11) (ψ : QState ambient) : QState ambient :=
  fun x => if P.decoderBasisBellReport node member g x = raw g then
    runLayered (nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g)).circ ψ x else 0

noncomputable def decoderFreshAmplitude (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (g : Fin 11) (x : Qubits ambient) : ℂ :=
  encryptedHadamardResource v π (keys g).1 (keys g).2
    (P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g 0)))
    (P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g 1)))

noncomputable def decoderFutureAmplitude (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (completed : Fin 12) (x : Qubits ambient) : ℂ :=
  ∏ g ∈ Finset.univ.filter (fun h : Fin 11 => completed.val ≤ h.val), P.decoderFreshAmplitude node π keys g x

def decoderReportsMatch (raw : Fin 11 → BellRecord v) (completed : Fin 12) (x : Qubits ambient) : Prop :=
  ∀ g : Fin 11, g.val < completed.val → P.decoderBasisBellReport node member g x = raw g

private theorem cvqcPrivate6_decoderFutureAmplitude_step (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (g : Fin 11) (x : Qubits ambient) :
    P.decoderFutureAmplitude node π keys (g.castAdd 1) x =
      P.decoderFreshAmplitude node π keys g x * P.decoderFutureAmplitude node π keys g.succ x := by
  unfold decoderFutureAmplitude
  let tail := Finset.univ.filter (fun h : Fin 11 => g.succ.val ≤ h.val)
  have he : Finset.univ.filter (fun h : Fin 11 => (g.castAdd 1).val ≤ h.val) = insert g tail := by
    ext h
    simp only [tail,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.val_castAdd,Fin.val_succ]
    constructor
    · intro hp
      by_cases hh : h = g
      · exact Or.inl hh
      · have hgt : g.val < h.val := by
          have hn : h.val ≠ g.val := fun e => hh (Fin.ext e)
          omega
        exact Or.inr hgt
    · rintro (rfl | h)
      · exact le_rfl
      · omega
  rw [he,Finset.prod_insert (by simp [tail] : g ∉ tail)]

private theorem cvqcPrivate6_decoderReportsMatch_step (raw : Fin 11 → BellRecord v) (g : Fin 11) (x : Qubits ambient) :
    P.decoderReportsMatch node member raw g.succ x ↔
      P.decoderReportsMatch node member raw (g.castAdd 1) x ∧ P.decoderBasisBellReport node member g x = raw g := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (hj.trans (Nat.lt_succ_self _)),h g (Nat.lt_succ_self _)⟩
  · rintro ⟨h,hm⟩ j hj
    by_cases he : j = g
    · subst j
      exact hm
    · apply h j
      have hn : j.val ≠ g.val := fun e => he (Fin.ext e)
      change j.val < g.val+1 at hj
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hn

private theorem cvqcPrivate6_decoderReportsMatch_fiber (raw : Fin 11 → BellRecord v) (g : Fin 11) (x : Qubits ambient) :
    P.decoderReportsMatch node member raw (g.castAdd 1)
      (P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2) ↔
      P.decoderReportsMatch node member raw (g.castAdd 1) x := by
  unfold decoderReportsMatch
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have hn : g ≠ j := fun e => Nat.lt_irrefl g.val (e.symm ▸ hj)
  rw [P.decoderFiberBase_otherRaw node member hn x]

private theorem cvqcPrivate6_decoderFutureAmplitude_fiber (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (g : Fin 11) (x : Qubits ambient) :
    P.decoderFutureAmplitude node π keys g.succ
      (P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2) =
      P.decoderFutureAmplitude node π keys g.succ x := by
  unfold decoderFutureAmplitude
  apply Finset.prod_congr rfl
  intro j hj
  have hh : g.val+1 ≤ j.val := (Finset.mem_filter.mp hj).2
  have hn : g ≠ j := fun e => Nat.not_succ_le_self g.val (e.symm ▸ hh)
  unfold decoderFreshAmplitude
  rw [P.decoderFiberBase_otherResource node member hn,P.decoderFiberBase_otherResource node member hn]

/-- At a decoder boundary, the physical working state is multiplied by
all unopened resource amplitudes. Previously selected raw reports remain
in the original ambient basis. -/
noncomputable def decoderBoundaryAmplitude {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (completed : Fin 12)
    (φ : RegisterBasis v 42 → Ref → ℂ) : QState ambient :=
  fun x => if P.decoderReportsMatch node member raw completed x then
    φ (P.decoderWorkingReport node member completed x) (memory x) * P.decoderFutureAmplitude node π keys completed x else 0

private theorem cvqcPrivate6_physicalHadamardAt_reference_mul {Ref : Type*} (π : Equiv.Perm (Positions v)) (g : Fin 11)
    (first second : Pad (Positions v)) (raw : BellRecord v) (φ : RegisterBasis v 42 → Ref → ℂ)
    (a : RegisterBasis v 42) (r : Ref) (c : ℂ) :
    physicalHadamardAt v 42 π (decoderHData g) first second raw (fun a (s : Ref × ℂ) => φ a s.1 * s.2) a (r,c) =
      physicalHadamardAt v 42 π (decoderHData g) first second raw φ a r * c := by
  unfold physicalHadamardAt TrapCode.fourier
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- The next literal ambient cut commutes with all previous report slots and
future resource factors, leaving precisely the next honest live amplitude. -/
theorem decoderReadBranch_boundary {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (g : Fin 11) (φ : RegisterBasis v 42 → Ref → ℂ)
    (hMemory : ∀ x, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) x).2) = memory x) :
    P.decoderReadBranch node member raw g (P.decoderBoundaryAmplitude node member memory π keys raw (g.castAdd 1) φ) =
      P.decoderBoundaryAmplitude node member memory π keys raw g.succ
        (physicalHadamardAt v 42 π (decoderHData g) (keys g).1 (keys g).2 (raw g) φ) := by
  let q := P.decoderBellPlace node member g
  let pending (r : AmbientPacketReference q) :=
    let z := P.decoderFiberBase node member g r
    if P.decoderReportsMatch node member raw (g.castAdd 1) z then P.decoderFutureAmplitude node π keys g.succ z else 0
  let ctx (r : AmbientPacketReference q) := (memory (P.decoderFiberBase node member g r),pending r)
  let loaded (a : RegisterBasis v 42) (r : Ref × ℂ) := φ a r.1 * r.2
  have hMemoryAt (x : Qubits ambient) : memory (P.decoderFiberBase node member g (ambientPacketBasis q x).2) = memory x :=
    hMemory x
  have hPending (x : Qubits ambient) : pending (ambientPacketBasis q x).2 =
      if P.decoderReportsMatch node member raw (g.castAdd 1) x then P.decoderFutureAmplitude node π keys g.succ x else 0 := by
    dsimp only [pending,q]
    rw [P.cvqcPrivate6_decoderReportsMatch_fiber node member raw g x,P.cvqcPrivate6_decoderFutureAmplitude_fiber node member π keys g x]
  have hInput : P.decoderBoundaryAmplitude node member memory π keys raw (g.castAdd 1) φ =
      P.decoderHInput node member g ctx π (keys g).1 (keys g).2 loaded := by
    funext x
    have h := P.decoderHInput_at node member g ctx π (keys g).1 (keys g).2 loaded x
    change _ = P.decoderHInput node member g ctx π (keys g).1 (keys g).2 loaded x
    rw [h]
    change (if P.decoderReportsMatch node member raw (g.castAdd 1) x then
      φ (P.decoderWorkingReport node member (g.castAdd 1) x) (memory x) *
        P.decoderFutureAmplitude node π keys (g.castAdd 1) x else 0) =
      (φ (P.decoderWorkingReport node member (g.castAdd 1) x)
        (memory (P.decoderFiberBase node member g (ambientPacketBasis q x).2)) * pending (ambientPacketBasis q x).2) *
        P.decoderFreshAmplitude node π keys g x
    rw [hMemoryAt x,hPending,P.cvqcPrivate6_decoderFutureAmplitude_step node π keys g x]
    split <;> ring
  rw [hInput]
  funext x
  unfold decoderReadBranch decoderBoundaryAmplitude
  rw [P.decoderH_run_physical node member g ctx π (keys g).1 (keys g).2 loaded x,
    P.cvqcPrivate6_decoderReportsMatch_step node member raw g x]
  let b := ambientPacketBasis q x
  let a := P.decoderWorkingReport node member g.succ x
  change (if P.decoderBasisBellReport node member g x = raw g then
    physicalHadamardAt v 42 π (decoderHData g) (keys g).1 (keys g).2 (P.decoderBasisBellReport node member g x) loaded a
      (memory (P.decoderFiberBase node member g b.2),pending b.2) else 0) = _
  rw [cvqcPrivate6_physicalHadamardAt_reference_mul π g,hPending,hMemoryAt x]
  by_cases ho : P.decoderReportsMatch node member raw (g.castAdd 1) x <;>
    by_cases hg : P.decoderBasisBellReport node member g x = raw g <;> simp [ho,hg,a]

/-- Execute the reported literal decoder branches in the public
chronological order. -/
noncomputable def decoderProjectedPrefix (raw : Fin 11 → BellRecord v) (ψ : QState ambient) (endAt : Fin 12) : QState ambient :=
  Fin.induction ψ (fun g z => P.decoderReadBranch node member raw g z) endAt

/-- The same prefix on the addressed physical working register. -/
noncomputable def decoderWorkingPrefix {Ref : Type*} (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (raw : Fin 11 → BellRecord v) (φ : RegisterBasis v 42 → Ref → ℂ) (endAt : Fin 12) : RegisterBasis v 42 → Ref → ℂ :=
  Fin.induction φ (fun g f => physicalHadamardAt v 42 π (decoderHData g) (keys g).1 (keys g).2 (raw g) f) endAt

/-- The complete physically reported command prefix agrees with the
authenticated decoder's working-register chronology. -/
theorem decoderProjectedPrefix_eq_working {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (φ : RegisterBasis v 42 → Ref → ℂ) (endAt : Fin 12)
    (hMemory : ∀ (g : Fin 11) x, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) x).2) = memory x) :
    P.decoderProjectedPrefix node member raw (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ) endAt =
      P.decoderBoundaryAmplitude node member memory π keys raw endAt (decoderWorkingPrefix π keys raw φ endAt) := by
  induction endAt using Fin.induction with
  | zero => rfl
  | succ g ih =>
    simp only [decoderProjectedPrefix,decoderWorkingPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    exact P.decoderReadBranch_boundary node member memory π keys raw g _ (hMemory g)

/-- After all eleven reports, the emitted decoder words leave exactly the
computed live register. All fresh resources have been consumed. -/
theorem decoderProjectedPrefix_full {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (φ : RegisterBasis v 42 → Ref → ℂ) (x : Qubits ambient)
    (hMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (hRaw : ∀ g, P.decoderBasisBellReport node member g x = raw g) :
    P.decoderProjectedPrefix node member raw (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ) 11 x =
      decoderWorkingPrefix π keys raw φ 11 (P.decoderWorkingReport node member 11 x) (memory x) := by
  rw [P.decoderProjectedPrefix_eq_working node member memory π keys raw φ 11 hMemory]
  unfold decoderBoundaryAmplitude
  have h : P.decoderReportsMatch node member raw 11 x := fun g _ => hRaw g
  rw [if_pos h]
  have hTail : P.decoderFutureAmplitude node π keys 11 x = 1 := by
    unfold decoderFutureAmplitude
    apply Finset.prod_eq_one
    intro g hg
    exact False.elim (Nat.not_le_of_gt g.isLt (Finset.mem_filter.mp hg).2)
  rw [hTail,mul_one]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestDecoderOutput


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Classical

noncomputable def decoderFrameStep {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : CCZGlobalPreparationLayout.DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (g : Fin 11)
    (p : RegisterKeys v 42 × ℂ) : Option (RegisterKeys v 42 × ℂ) := do
  let i := CCZGlobalPreparationLayout.decoderHData g
  let b ← decodeBell v π (p.1 i) (keys g).1 (raw g)
  pure (Function.update p.1 i (absorbLogicalFrame π (keys g).2 b.1 b.2),
    p.2 * authenticatedHadamardCoeff v π (p.1 i) (keys g).1 (keys g).2 (raw g) b)

/-- The honest decoder's strict Bell checks and branch coefficients in the
original order, on the authenticated 42-wire working register. -/
noncomputable def decoderFramePrefix {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : CCZGlobalPreparationLayout.DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (k : RegisterKeys v 42)
    (endAt : Fin 12) : Option (RegisterKeys v 42 × ℂ) :=
  Fin.induction (some (k,1)) (fun g b => b.bind (decoderFrameStep π keys raw g)) endAt

private noncomputable def cvqcPrivate7_decoderLogicalPrefix {Ref : Type*} (ψ : Qubits 42 → Ref → ℂ) (endAt : Fin 12) : Qubits 42 → Ref → ℂ :=
  Fin.induction ψ (fun g f => logicalHadamardAt (CCZGlobalPreparationLayout.decoderHData g) f) endAt

private theorem cvqcPrivate7_decoderLogicalPrefix_fold {Ref : Type*} (ψ : Qubits 42 → Ref → ℂ) (endAt : Fin 12) :
    cvqcPrivate7_decoderLogicalPrefix ψ endAt = ((List.finRange 11).take endAt.val).foldl
      (fun f g => logicalHadamardAt (CCZGlobalPreparationLayout.decoderHData g) f) ψ := by
  induction endAt using Fin.induction with
  | zero => rfl
  | succ g ih =>
    have hg : g.val < (List.finRange 11).length := by simpa only [List.length_finRange] using g.isLt
    rw [cvqcPrivate7_decoderLogicalPrefix,Fin.induction_succ]
    change logicalHadamardAt (CCZGlobalPreparationLayout.decoderHData g) (cvqcPrivate7_decoderLogicalPrefix ψ g.castSucc) =
      ((List.finRange 11).take (g.val+1)).foldl _ ψ
    rw [ih,List.take_succ_eq_append_getElem hg,List.foldl_append]
    have he : (List.finRange 11)[g.val]'hg = g := by apply Fin.ext; simp
    rw [he]
    rfl

theorem decoderLogicalPrefix_complete {Ref : Type*} (η : Ref → ℂ) :
    cvqcPrivate7_decoderLogicalPrefix (decodedPhaseInput η) 11 = decodedColumns
      (fun b => (magicState (b 0,b 1,b 2) : ℂ)) (fun b => (magicState (b 0,b 1,b 2) : ℂ)) η := by
  rw [cvqcPrivate7_decoderLogicalPrefix_fold]
  have hl : ((List.finRange 11).take ((11 : Fin 12).val)) = List.finRange 11 := by
    exact List.take_of_length_le (by decide)
  rw [hl]
  have hw : decoderHWord = (List.finRange 11).map (fun g => RealInstr.h (CCZGlobalPreparationLayout.decoderHData g)) := by
    unfold decoderHWord
    conv_lhs => rw [← List.ofFn_get decoderHadamards,List.ofFn_eq_map,List.map_map]
    rfl
  have h := decoderHWord_logical η
  rw [hw,List.foldl_map] at h
  exact h

private theorem cvqcPrivate7_physicalHadamardAt_scale {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v)) (i : Fin 42)
    (first second : Pad (Positions v)) (raw : BellRecord v) (f : RegisterBasis v 42 → Ref → ℂ) (c : ℂ) :
    physicalHadamardAt v 42 π i first second raw (fun a r => c * f a r) =
      fun a r => c * physicalHadamardAt v 42 π i first second raw f a r := by
  funext a r
  unfold physicalHadamardAt TrapCode.fourier
  rw [← mul_assoc,Finset.mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- Simultaneously track the complete coherent output, scalar and updated
pad table of every fixed literal decoder report history. -/
theorem decoderWorkingPrefix_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : CCZGlobalPreparationLayout.DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (k : RegisterKeys v 42) (ψ : Qubits 42 → Ref → ℂ) (n : Fin 12) :
    CCZGlobalPreparationLayout.decoderWorkingPrefix π keys raw (encodeRegister v 42 π k ψ) n =
      (decoderFramePrefix π keys raw k n).elim 0 (fun b a r =>
        b.2 * encodeRegister v 42 π b.1 (cvqcPrivate7_decoderLogicalPrefix ψ n) a r) := by
  induction n using Fin.induction with
  | zero =>
    funext a r
    change encodeRegister v 42 π k ψ a r = 1 * encodeRegister v 42 π k ψ a r
    rw [one_mul]
  | succ g ih =>
    simp only [CCZGlobalPreparationLayout.decoderWorkingPrefix,decoderFramePrefix,Fin.induction_succ]
    change physicalHadamardAt v 42 π (CCZGlobalPreparationLayout.decoderHData g) (keys g).1 (keys g).2 (raw g)
      (CCZGlobalPreparationLayout.decoderWorkingPrefix π keys raw (encodeRegister v 42 π k ψ) g.castSucc) = _
    rw [ih]
    change _ = ((decoderFramePrefix π keys raw k g.castSucc).bind (decoderFrameStep π keys raw g)).elim 0 _
    cases hb : decoderFramePrefix π keys raw k g.castSucc with
    | none =>
      funext a r
      simp [physicalHadamardAt,TrapCode.fourier]
    | some p =>
      let i := CCZGlobalPreparationLayout.decoderHData g
      let src := cvqcPrivate7_decoderLogicalPrefix ψ g.castSucc
      simp only [Option.elim_some,Option.bind_some]
      change physicalHadamardAt v 42 π i (keys g).1 (keys g).2 (raw g)
        (fun a r => p.2 * encodeRegister v 42 π p.1 src a r) = _
      rw [cvqcPrivate7_physicalHadamardAt_scale]
      funext a r
      rw [physicalHadamardAt_factor]
      cases hd : decodeBell v π (p.1 i) (keys g).1 (raw g) with
      | none => simp [decoderFrameStep,hd,i]
      | some b =>
        simp [decoderFrameStep,hd,i,cvqcPrivate7_decoderLogicalPrefix,Fin.induction_succ,src,mul_assoc]

namespace CCZGlobalPreparationLayout

/-- On a complete original decoder history, the literal physical commands
produce the two keyed magic-state triples with the exact branch coefficient. -/
theorem decoderProjectedFull_magic {Ref : Type*} {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (raw : Fin 11 → BellRecord v) (k : RegisterKeys v 42) (η : Ref → ℂ) (x : Qubits ambient)
    (hMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (hRaw : ∀ g, P.decoderBasisBellReport node member g x = raw g) :
    P.decoderProjectedPrefix node member raw (P.decoderBoundaryAmplitude node member memory π keys raw 0
      (encodeRegister v 42 π k (decodedPhaseInput η))) 11 x =
      (decoderFramePrefix π keys raw k 11).elim 0 (fun b => b.2 * encodeRegister v 42 π b.1
        (decodedColumns (fun q => (magicState (q 0,q 1,q 2) : ℂ)) (fun q => (magicState (q 0,q 1,q 2) : ℂ)) η)
        (P.decoderWorkingReport node member 11 x) (memory x)) := by
  rw [P.decoderProjectedPrefix_full node member memory π keys raw _ x hMemory hRaw,decoderWorkingPrefix_factor,
    decoderLogicalPrefix_complete]
  cases decoderFramePrefix π keys raw k 11 <;> rfl

/-- A complete accepted decoder history puts the keyed ideal CCZ state on
exactly the packets the parent retains, with a normalized independent factor
on the other 39 working packets. -/
theorem decoderProjectedFull_retained_factor {Ref : Type*} {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (raw : Fin 11 → BellRecord v) (k final : RegisterKeys v 42) (c : ℂ) (η : Ref → ℂ)
    (hMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (hAccepted : decoderFramePrefix π keys raw k 11 = some (final,c)) :
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∀ x : Qubits ambient, (∀ g, P.decoderBasisBellReport node member g x = raw g) →
        let kept := fun j : Fin 3 => P.decoderPacketReport x (node.retainedPacket member j)
        let rest := (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
        P.decoderProjectedPrefix node member raw (P.decoderBoundaryAmplitude node member memory π keys raw 0
          (encodeRegister v 42 π k (decodedPhaseInput η))) 11 x =
          c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept * η (memory x)) * outside rest) := by
  obtain ⟨outside,hWeight,hOutside⟩ := decodedCipher_selected_factor π final η
  refine ⟨outside,hWeight,?_⟩
  intro x hRaw kept rest
  rw [P.decoderProjectedFull_magic node member memory π keys raw k η x hMemory hRaw,hAccepted]
  simp only [Option.elim_some]
  let a := P.decoderWorkingReport node member 11 x
  let chart := selectedRegister firstCandidateAddress (Report v)
  have hKept : (chart a).1 = kept := by
    funext j
    change a (firstCandidateAddress j) = _
    change P.decoderPacketReport x (node.decoderWorkingPackets member 11 (firstCandidateAddress j)) = _
    rw [node.decoderWorkingPackets_terminal]
  have hBasis : chart.symm (kept,rest) = a := by
    change chart.symm (kept,(chart a).2) = a
    rw [← hKept,Prod.eta,Equiv.symm_apply_apply]
  have he := hOutside kept rest (memory x)
  change encodeRegister v 42 π final _ (chart.symm (kept,rest)) (memory x) = _ at he
  rw [hBasis] at he
  exact congrArg (fun z : ℂ => c*z) he

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeDecoderCommands


set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2050000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Classical

private def cvqcPrivate8_decoderNativeRound (g : Fin 11) : Fin cczDistillationNodeRounds :=
  ⟨143+g.val,by have := g.isLt; unfold cczDistillationNodeRounds; omega⟩

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

/-- The exact public decoder command, cast to the ambient wire count. -/
noncomputable def decoderCommandEval (g : Fin 11) : EvalCircuit :=
  let k := cvqcPrivate8_decoderNativeRound g
  let E := P.roundEval split tracks node member k
  let payload := EvalCircuit.restrictWires E (P.roundEval_wires split tracks node member k)
  ⟨ambient,payload.1,payload.2⟩

theorem decoderCommandEval_eq (g : Fin 11) : P.decoderCommandEval node member split tracks g =
    nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g) := by
  let k := cvqcPrivate8_decoderNativeRound g
  let F := nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g)
  have hK : cczDistillationRoundAt k = .decoderH g := cczDistillationRoundAt_hadamard g
  have he : P.roundEval split tracks node member k = F := by
    rw [CCZGlobalPreparationLayout.roundEval,hK]
    rfl
  have hChart := EvalCircuit.restrictWires_congr (P.roundEval_wires split tracks node member k) (show F.N = ambient from rfl) he
  unfold decoderCommandEval
  change EvalCircuit.mk ambient (EvalCircuit.restrictWires (P.roundEval split tracks node member k) _).1
    (EvalCircuit.restrictWires (P.roundEval split tracks node member k) _).2 = F
  rw [hChart]
  rfl

/-- Apply the public command and resolve its original raw report, on the
unchanged ambient wire layout used by the verifier. -/
noncomputable def decoderCommandBranch (raw : Fin 11 → BellRecord v) (g : Fin 11) (ψ : QState ambient) : QState ambient :=
  let E := P.decoderCommandEval node member split tracks g
  fun x =>
    if nativeBellRawPair (pairs := 1) (HonestSourceEval.evalReport E (2*(3*7^v)) x) 0 = raw g then
      runLayered E.circ ψ x else 0

theorem decoderCommandBranch_eq (raw : Fin 11 → BellRecord v) (g : Fin 11) (ψ : QState ambient) :
    P.decoderCommandBranch node member split tracks raw g ψ = P.decoderReadBranch node member raw g ψ := by
  funext x
  let E := P.decoderCommandEval node member split tracks g
  let F := nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g)
  have he := P.decoderCommandEval_eq node member split tracks g
  have hPayload := EvalCircuit.restrictWires_congr (show E.N = ambient from rfl) (show F.N = ambient from rfl) he
  have hc : (show Layered ambient from E.circ) = (show Layered ambient from F.circ) := congrArg Prod.fst hPayload
  have hw : (show List (Fin ambient) from E.outW) = (show List (Fin ambient) from F.outW) := congrArg Prod.snd hPayload
  have hr : HonestSourceEval.evalReport E (2*(3*7^v)) x = HonestSourceEval.evalReport F (2*(3*7^v)) x := by
    funext j
    let a : List (Fin ambient) := E.outW
    let b : List (Fin ambient) := F.outW
    change (a[j.val]?.map x).getD false = (b[j.val]?.map x).getD false
    have h : a = b := hw
    rw [h]
  have hRaw : nativeBellRawPair (pairs := 1) (HonestSourceEval.evalReport E (2*(3*7^v)) x) 0 =
      P.decoderBasisBellReport node member g x := by
    rw [hr]
    have h := congrFun (nativeBellReadEval_rawPairs (pairs := 1) (P.decoderBellPlace node member g) x) 0
    exact h
  let left : Layered ambient := E.circ
  let right : Layered ambient := F.circ
  have hCirc : left = right := hc
  change (if nativeBellRawPair (pairs := 1) (HonestSourceEval.evalReport E (2*(3*7^v)) x) 0 = raw g then
    runLayered left ψ x else 0) = (if P.decoderBasisBellReport node member g x = raw g then runLayered right ψ x else 0)
  rw [hRaw,hCirc]

/-- The product in the honest retained-output theorem consists exactly of
rounds 143 through 153 and uses their original readout words. -/
noncomputable def decoderCommandPrefix (raw : Fin 11 → BellRecord v) (ψ : QState ambient) (endAt : Fin 12) : QState ambient :=
  Fin.induction ψ (fun g z => P.decoderCommandBranch node member split tracks raw g z) endAt

theorem decoderCommandPrefix_eq (raw : Fin 11 → BellRecord v) (ψ : QState ambient) (endAt : Fin 12) :
    P.decoderCommandPrefix node member split tracks raw ψ endAt = P.decoderProjectedPrefix node member raw ψ endAt := by
  induction endAt using Fin.induction with
  | zero => rfl
  | succ g ih =>
    simp only [decoderCommandPrefix,decoderProjectedPrefix,Fin.induction_succ] at ih ⊢
    rw [P.decoderCommandBranch_eq node member split tracks raw g,ih]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestFinalDecoder


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2150000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

noncomputable def outerDecoderPlace : Fin 42 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (node.decoderInputPacket member) P.place

private theorem cvqcPrivate9_decoderFresh_outsideOuterDecoder (g : Fin 11) (s : Fin 2) (j : Fin (3*7^v)) :
    P.place (.inr (node,CCZNodeAuxPacket.decoderH g s),j) ∉ Set.range (P.outerDecoderPlace node member) := by
  rintro ⟨⟨r,q⟩,h⟩
  have hp := congrArg Prod.fst (P.place.injective h)
  change node.decoderInputPacket member r = _ at hp
  rw [← node.decoderWorkingPackets_zero member] at hp
  exact CCZNodeAuxPacket.decoderPacketAfter_ne_fresh_before (member node) g 0 (Nat.zero_le _) (finProdFinEquiv.symm r) s
    (congrArg Prod.snd (Sum.inr.inj hp))

/-- One representative of an inverse-decoder spectator fiber. -/
noncomputable def outerDecoderFiberBase (r : AmbientPacketReference (P.outerDecoderPlace node member)) : Qubits ambient :=
  (ambientPacketBasis (P.outerDecoderPlace node member)).symm (0,r)

private theorem cvqcPrivate9_outerDecoderFiberBase_agrees (x : Qubits ambient) (j : Fin ambient)
    (hj : j ∉ Set.range (P.outerDecoderPlace node member)) :
    P.outerDecoderFiberBase node member (ambientPacketBasis (P.outerDecoderPlace node member) x).2 j = x j := by
  let q := P.outerDecoderPlace node member
  let z := P.outerDecoderFiberBase node member (ambientPacketBasis q x).2
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  have h := ambientPacketBasis_unused q z ⟨j,hj⟩
  rw [hz] at h
  exact h.symm

private theorem cvqcPrivate9_outerDecoderFiberBase_future (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (x : Qubits ambient) :
    P.decoderFutureAmplitude node π keys 0 (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = P.decoderFutureAmplitude node π keys 0 x := by
  unfold decoderFutureAmplitude
  apply Finset.prod_congr rfl
  intro g _
  have h (s : Fin 2) : P.decoderPacketReport (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) (.inr (node,CCZNodeAuxPacket.decoderH g s)) =
      P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g s)) := by
    funext p
    unfold decoderPacketReport
    exact congrArg packetBit (P.cvqcPrivate9_outerDecoderFiberBase_agrees node member x _
      (P.cvqcPrivate9_decoderFresh_outsideOuterDecoder node member g s (finProdFinEquiv p)))
  unfold decoderFreshAmplitude
  rw [h 0,h 1]

private theorem cvqcPrivate9_outerDecoderWorkingReport (x : Qubits ambient) :
    P.decoderWorkingReport node member 0 x = (ambientPacketBasis (P.outerDecoderPlace node member) x).1 := by
  funext r p
  rw [ambientPacketBasis_used]
  unfold decoderWorkingReport decoderPacketReport
  rw [node.decoderWorkingPackets_zero member]
  rfl

/-- The actual outer inverse-CNOT command rotates the authenticated live
register and leaves the whole unused decoder bank coherent. -/
theorem outerDecoderEval_boundary {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (φ : RegisterBasis v 42 → Ref → ℂ)
    (hMemory : ∀ x, memory (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = memory x) :
    runLayered (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ
      (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ) =
      P.decoderBoundaryAmplitude node member memory π keys raw 0 (runThreeBlockCnot outerDecoderGates φ) := by
  let q := P.outerDecoderPlace node member
  let κ (r : AmbientPacketReference q) :=
    let z := P.outerDecoderFiberBase node member r
    (memory z,P.decoderFutureAmplitude node π keys 0 z)
  have hκ (x : Qubits ambient) : κ (ambientPacketBasis q x).2 = (memory x,P.decoderFutureAmplitude node π keys 0 x) :=
    Prod.ext (hMemory x) (P.cvqcPrivate9_outerDecoderFiberBase_future node member π keys x)
  have hEmb (f : RegisterBasis v 42 → Ref → ℂ) :
      P.decoderBoundaryAmplitude node member memory π keys raw 0 f =
        ambientPacketState q (fun a r => f a (κ r).1 * (κ r).2) := by
    funext x
    unfold decoderBoundaryAmplitude ambientPacketState
    have h : P.decoderReportsMatch node member raw 0 x := fun g hg => False.elim (Nat.not_lt_zero g.val hg)
    dsimp only
    rw [if_pos h,hκ,P.cvqcPrivate9_outerDecoderWorkingReport node member]
  let layers : Layered ambient := (nativeOuterDecoderEval q).circ
  change runLayered layers (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ) = _
  have hRun : runLayered layers (ambientPacketState q (fun a r => φ a (κ r).1 * (κ r).2)) =
      ambientPacketState q (runThreeBlockCnot outerDecoderGates (fun a r => φ a (κ r).1 * (κ r).2)) :=
    nativeOuterDecoderEval_run q _
  rw [hEmb φ,hRun,hEmb (runThreeBlockCnot outerDecoderGates φ)]
  funext x
  change runThreeBlockCnot outerDecoderGates (fun a r => φ a (κ r).1 * (κ r).2)
      (ambientPacketBasis q x).1 (ambientPacketBasis q x).2 =
    runThreeBlockCnot outerDecoderGates φ (ambientPacketBasis q x).1 (κ (ambientPacketBasis q x).2).1 *
      (κ (ambientPacketBasis q x).2).2
  rw [runThreeBlockCnot_eq_word,runThreeBlockCnot_eq_word]
  have h (L : List (Fin 2 ↪ Fin 42)) (f : RegisterBasis v 42 → Ref → ℂ) :
      runAddressedCnotCipher id L (fun a r => f a (κ r).1 * (κ r).2) =
        fun a r => runAddressedCnotCipher id L f a (κ r).1 * (κ r).2 := by
    induction L generalizing f with
    | nil => rfl
    | cons l ls ih => exact ih (physicalCNOTAt l f)
  rw [h]

/-- The literal inverse decoder and its eleven literal H commands produce
an accepted keyed magic triple on the exact packets retained for the parent. -/
theorem honestFinalDecoder_retained {Ref : Type*} (memory : Qubits ambient → Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (k final : RegisterKeys v 42) (c : ℂ) (η : Ref → ℂ)
    (hOuterMemory : ∀ x, memory (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = memory x)
    (hBellMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (hAccepted : decoderFramePrefix π keys raw (runThreeBlockCnotKeys outerDecoderGates k) 11 = some (final,c)) :
    let φ := encodeRegister v 42 π k (fun a r =>
      let p := transversalBasis a
      PauliBinary.sign (parity p.1 p.2.1 p.2.2) * encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r)
    let out := P.decoderCommandPrefix node member split tracks raw
      (runLayered (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ
        (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ)) 11
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∀ x : Qubits ambient, (∀ g, P.decoderBasisBellReport node member g x = raw g) →
        let kept := fun j : Fin 3 => P.decoderPacketReport x (node.retainedPacket member j)
        let rest := (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
        out x = c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept * η (memory x)) * outside rest) := by
  intro φ out
  have h := P.outerDecoderEval_boundary node member memory π keys raw φ hOuterMemory
  let layers : Layered ambient := (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ
  have hState : runThreeBlockCnot outerDecoderGates φ =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k) (decodedPhaseInput η) :=
    decodeThreeBlockPhaseCipher_decodedPhaseInput π k η
  change runLayered layers (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ) =
    P.decoderBoundaryAmplitude node member memory π keys raw 0 (runThreeBlockCnot outerDecoderGates φ) at h
  have hOut : out = P.decoderProjectedPrefix node member raw
      (P.decoderBoundaryAmplitude node member memory π keys raw 0
        (encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k) (decodedPhaseInput η))) 11 := by
    change P.decoderCommandPrefix node member split tracks raw
      (runLayered layers (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ)) 11 = _
    rw [h,hState,P.decoderCommandPrefix_eq node member split tracks]
  rw [hOut]
  exact P.decoderProjectedFull_retained_factor node member memory π keys raw _ final c η hBellMemory hAccepted

/-- Wires untouched by the complete literal inverse decoder and its
eleven Bell commands. -/
abbrev NativeDecoderMemory :=
  {j : Fin ambient // j ∉ Set.range (P.outerDecoderPlace node member) ∧
    ∀ g, j ∉ Set.range (P.decoderBellPlace node member g)} → Bool

def decoderMemoryWord (x : Qubits ambient) : P.NativeDecoderMemory node member := fun i => x i.1

theorem decoderMemoryWord_outer (x : Qubits ambient) :
    P.decoderMemoryWord node member (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = P.decoderMemoryWord node member x := by
  funext i
  exact P.cvqcPrivate9_outerDecoderFiberBase_agrees node member x i.1 i.2.1

theorem decoderMemoryWord_bell (g : Fin 11) (x : Qubits ambient) :
    P.decoderMemoryWord node member (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) x).2) = P.decoderMemoryWord node member x := by
  funext i
  exact P.decoderFiberBase_agrees node member g x i.1 (i.2.2 g)

/-- The native clock's outer inverse command is exactly the coherent CNOT
operation at the start of `honestFinalDecoder_retained`. -/
theorem roundEval_outerDecoder_eq
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    P.roundEval split tracks node member ⟨142,by decide⟩ = nativeOuterDecoderEval (P.outerDecoderPlace node member) := rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestSyndrome


set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The original data-and-ancilla placement for the actual syndrome command. -/
noncomputable def syndromePlace : Fin 78 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (node.syndromePacket member) P.place

noncomputable def syndromeBasisReport (x : Qubits ambient) : SyndromeRegisters (Report v) :=
  syndromeRawPackets (HonestSourceEval.evalReport (nativeSyndromeEval (P.syndromePlace node member)) (36*(3*7^v)) x)

/-- The syndrome command's actual original readout gives its Z/X report in
exactly the analysis's register chart. -/
theorem syndromeBasisReport_eq (x : Qubits ambient) :
    let b := ambientPacketBasis (P.syndromePlace node member) x
    let a := syndromeRegisterBasis (Report v) b.1
    P.syndromeBasisReport node member x = (a.2.2,a.2.1) := by
  exact nativeSyndromeEval_rawPackets (P.syndromePlace node member) x

/-- The 42 unmeasured syndrome rows are literally the inverse decoder's
starting wires, in the same packet order. -/
theorem syndromeData_eq_decoderWorking (x : Qubits ambient) :
    (syndromeRegisterBasis (Report v) (ambientPacketBasis (P.syndromePlace node member) x).1).1 =
      P.decoderWorkingReport node member 0 x := by
  funext j p
  let t : Fin 3 × Fin 14 := finProdFinEquiv.symm j
  change (ambientPacketBasis (P.syndromePlace node member) x).1 (syndromeDataSite t.1 t.2) p =
    P.decoderPacketReport x (node.decoderWorkingPackets member 0 j) p
  rw [ambientPacketBasis_used,node.decoderWorkingPackets_zero member]
  change packetBit (x (P.place (node.syndromePacket member (syndromeDataSite t.1 t.2),finProdFinEquiv p))) = _
  rfl

/-- Physical syndrome extraction with arbitrary joint reference, expressed
in the original public report and the next literal working register. -/
theorem syndromeEval_honest_factor {Ref : Type*} (memory : AmbientPacketReference (P.syndromePlace node member) → Ref)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (ψ : Blocks Logical → Ref → ℂ)
    (x : Qubits ambient) :
    let b := ambientPacketBasis (P.syndromePlace node member) x
    let raw := P.syndromeBasisReport node member x
    let next := runSyndromeKeys keys
    let φ := fun a t => encodeThree ψ (transversalBasis a) t
    runLayered (nativeSyndromeEval (P.syndromePlace node member)).circ
      (ambientPacketState (P.syndromePlace node member)
        (fun a r => encodeRegister v 78 π keys (initializedSyndromeState φ) a (memory r))) x =
      referenceSyndromeAmplitude v π (syndromeReportKeys next) (zeroSyndromePads v) raw *
        encodeRegister v 42 π (syndromeDataKeys next) φ (P.decoderWorkingReport node member 0 x) (memory b.2) := by
  intro b raw next φ
  let q := P.syndromePlace node member
  let φ' := fun a (r : AmbientPacketReference q) => φ a (memory r)
  let state := encodeRegister v 78 π keys (initializedSyndromeState φ')
  have he : state = fun a r => encodeRegister v 78 π keys (initializedSyndromeState φ) a (memory r) := by
    funext a r
    rfl
  have h := nativeSyndromeEval_run q state x
  rw [he] at h
  have hR : raw = ((syndromeRegisterBasis (Report v) b.1).2.2,(syndromeRegisterBasis (Report v) b.1).2.1) :=
    P.syndromeBasisReport_eq node member x
  have hD : (syndromeRegisterBasis (Report v) b.1).1 = P.decoderWorkingReport node member 0 x :=
    P.syndromeData_eq_decoderWorking node member x
  change _ = _
  refine h.trans ?_
  have hs := runHonestSyndromeRead_factor π keys (fun a r => ψ a (memory r)) raw
    (P.decoderWorkingReport node member 0 x) b.2
  dsimp only at hs
  change physicalSyndromeRead (runSyndromeCipher state)
    ((syndromeRegisterBasis (Report v) b.1).2.2,(syndromeRegisterBasis (Report v) b.1).2.1)
    (syndromeRegisterBasis (Report v) b.1).1 b.2 = _
  rw [← hR,hD]
  exact hs

/-- The source's local round 141 is this syndrome command on the same
original placed wires. -/
theorem roundEval_syndrome_eq
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    P.roundEval split tracks node member ⟨141,by decide⟩ = nativeSyndromeEval (P.syndromePlace node member) := rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeSyndromeDecoderSeparation


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

private def cvqcPrivate11_syndromeCheckPacket : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9) → CCZNodeAuxPacket
  | .inl (i,j) => CCZNodeAuxPacket.checkX i j
  | .inr (i,j) => CCZNodeAuxPacket.checkZ i j

private theorem cvqcPrivate11_syndromeCheck_ne_useOutput (a : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9))
    (m : Fin 3 → Bool) (i : Fin 14) (j : Fin 3) : cvqcPrivate11_syndromeCheckPacket a ≠ CCZNodeAuxPacket.useOutput m i j := by
  rcases a with ⟨r,c⟩ | ⟨r,c⟩ <;> fin_cases j <;> (intro h; cases h)

private theorem cvqcPrivate11_syndromeCheck_ne_decoderH (a : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9))
    (g : Fin 11) (s : Fin 2) : cvqcPrivate11_syndromeCheckPacket a ≠ CCZNodeAuxPacket.decoderH g s := by
  rcases a with ⟨r,c⟩ | ⟨r,c⟩ <;> (intro h; cases h)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem cvqcPrivate11_syndromeCheck_outsideOuter (a : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9)) (p : Positions v) :
    P.place (.inr (node,cvqcPrivate11_syndromeCheckPacket a),finProdFinEquiv p) ∉ Set.range (P.outerDecoderPlace node member) := by
  rintro ⟨⟨r,j⟩,h⟩
  let k : Fin 3 × Fin 14 := finProdFinEquiv.symm r
  have he := congrArg Prod.fst (P.place.injective h)
  change node.decoderInputPacket member r = .inr (node,cvqcPrivate11_syndromeCheckPacket a) at he
  rw [← node.decoderWorkingPackets_zero member] at he
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 0 k) = _ at he
  rw [CCZNodeAuxPacket.decoderPacketAfter_zero] at he
  exact cvqcPrivate11_syndromeCheck_ne_useOutput a (member node k.2) k.2 k.1 (congrArg Prod.snd (Sum.inr.inj he.symm))

private theorem cvqcPrivate11_syndromeCheck_outsideBell (a : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9)) (g : Fin 11) (p : Positions v) :
    P.place (.inr (node,cvqcPrivate11_syndromeCheckPacket a),finProdFinEquiv p) ∉ Set.range (P.decoderBellPlace node member g) := by
  rintro ⟨⟨r,j⟩,h⟩
  have he := congrArg Prod.fst (P.place.injective h)
  change cczDecoderBellPacket node member g r = .inr (node,cvqcPrivate11_syndromeCheckPacket a) at he
  fin_cases r
  · change Sum.inr (node,(cczDecoderBellPacketChoice g 0).selected (member node)) = _ at he
    rw [cczDecoderBellPacketChoice_data] at he
    exact cvqcPrivate11_syndromeCheck_ne_useOutput a _ _ _ (congrArg Prod.snd (Sum.inr.inj he.symm))
  · change Sum.inr (node,(cczDecoderBellPacketChoice g 1).selected (member node)) = _ at he
    rw [cczDecoderBellPacketChoice_first] at he
    exact cvqcPrivate11_syndromeCheck_ne_decoderH a g 0 (congrArg Prod.snd (Sum.inr.inj he.symm))

private theorem cvqcPrivate11_syndromeBasisReport_congr (x z : Qubits ambient)
    (h : ∀ (a : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9)) (p : Positions v),
      z (P.place (.inr (node,cvqcPrivate11_syndromeCheckPacket a),finProdFinEquiv p)) =
        x (P.place (.inr (node,cvqcPrivate11_syndromeCheckPacket a),finProdFinEquiv p))) :
    P.syndromeBasisReport node member z = P.syndromeBasisReport node member x := by
  rw [P.syndromeBasisReport_eq node member z,P.syndromeBasisReport_eq node member x]
  let q := P.syndromePlace node member
  apply Prod.ext <;> funext i j p
  · change (ambientPacketBasis q z).1 (syndromeZSite i j) p = (ambientPacketBasis q x).1 (syndromeZSite i j) p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    have hr : (node.syndromePacket member) (syndromeZSite i j) = .inr (node,CCZNodeAuxPacket.checkZ i j) := by
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inr (i,j)))) with
        | .inl (r,k) => CCZNodeAuxPacket.useOutput (member node k) k r
        | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
        | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
      rw [Equiv.symm_apply_apply]
    change packetBit (z (P.place (node.syndromePacket member (syndromeZSite i j),finProdFinEquiv p))) =
      packetBit (x (P.place (node.syndromePacket member (syndromeZSite i j),finProdFinEquiv p)))
    rw [hr]
    exact congrArg packetBit (h (.inr (i,j)) p)
  · change (ambientPacketBasis q z).1 (syndromeXSite i j) p = (ambientPacketBasis q x).1 (syndromeXSite i j) p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    have hr : (node.syndromePacket member) (syndromeXSite i j) = .inr (node,CCZNodeAuxPacket.checkX i j) := by
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inl (i,j)))) with
        | .inl (r,k) => CCZNodeAuxPacket.useOutput (member node k) k r
        | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
        | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
      rw [Equiv.symm_apply_apply]
    change packetBit (z (P.place (node.syndromePacket member (syndromeXSite i j),finProdFinEquiv p))) =
      packetBit (x (P.place (node.syndromePacket member (syndromeXSite i j),finProdFinEquiv p)))
    rw [hr]
    exact congrArg packetBit (h (.inl (i,j)) p)

/-- An original syndrome report stays in untouched coordinates throughout
the inverse and the following eleven Bell commands. -/
theorem syndromeBasisReport_outerFiber (x : Qubits ambient) :
    P.syndromeBasisReport node member (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = P.syndromeBasisReport node member x := by
  apply P.cvqcPrivate11_syndromeBasisReport_congr node member x
  intro a p
  let q := P.outerDecoderPlace node member
  let z := P.outerDecoderFiberBase node member (ambientPacketBasis q x).2
  let j := P.place (.inr (node,cvqcPrivate11_syndromeCheckPacket a),finProdFinEquiv p)
  have hj := P.cvqcPrivate11_syndromeCheck_outsideOuter node member a p
  have h := ambientPacketBasis_unused q z ⟨j,hj⟩
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  rw [hz] at h
  exact h.symm

theorem syndromeBasisReport_bellFiber (g : Fin 11) (x : Qubits ambient) :
    P.syndromeBasisReport node member (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) x).2) = P.syndromeBasisReport node member x := by
  apply P.cvqcPrivate11_syndromeBasisReport_congr node member x
  intro a p
  exact P.decoderFiberBase_agrees node member g x _ (P.cvqcPrivate11_syndromeCheck_outsideBell node member a g p)

/-- The original fresh decoder resources survive the earlier syndrome measurement. -/
theorem decoderResource_outsideSyndrome (g : Fin 11) (s : Fin 2) (p : Positions v) :
    P.place (.inr (node,CCZNodeAuxPacket.decoderH g s),finProdFinEquiv p) ∉ Set.range (P.syndromePlace node member) := by
  rintro ⟨⟨r,j⟩,h⟩
  have he := congrArg Prod.fst (P.place.injective h)
  change Sum.inr (node,match syndromeSites.symm r with
    | .inl (i,k) => CCZNodeAuxPacket.useOutput (member node k) k i
    | .inr (.inl (i,c)) => CCZNodeAuxPacket.checkX i c
    | .inr (.inr (i,c)) => CCZNodeAuxPacket.checkZ i c) = .inr (node,CCZNodeAuxPacket.decoderH g s) at he
  rcases hSite : syndromeSites.symm r with ⟨i,k⟩ | (⟨i,c⟩ | ⟨i,c⟩) <;> simp only [hSite] at he
  · have hh := congrArg Prod.snd (Sum.inr.inj he)
    fin_cases i
    · cases hh
    · cases hh
    · exact CCZNodeAuxPacket.useH_ne_decoderH k 3 g 1 s hh
  · exact cvqcPrivate11_syndromeCheck_ne_decoderH (.inl (i,c)) g s (congrArg Prod.snd (Sum.inr.inj he))
  · exact cvqcPrivate11_syndromeCheck_ne_decoderH (.inr (i,c)) g s (congrArg Prod.snd (Sum.inr.inj he))

/-- A canonical representative of the syndrome command's unmeasured fiber. -/
noncomputable def syndromeFiberBase (r : AmbientPacketReference (P.syndromePlace node member)) : Qubits ambient :=
  (ambientPacketBasis (P.syndromePlace node member)).symm (0,r)

theorem decoderFutureAmplitude_syndromeFiber (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (x : Qubits ambient) :
    P.decoderFutureAmplitude node π keys 0 (P.syndromeFiberBase node member
      (ambientPacketBasis (P.syndromePlace node member) x).2) = P.decoderFutureAmplitude node π keys 0 x := by
  unfold decoderFutureAmplitude
  apply Finset.prod_congr rfl
  intro g _
  let q := P.syndromePlace node member
  let z := P.syndromeFiberBase node member (ambientPacketBasis q x).2
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  have h (s : Fin 2) : P.decoderPacketReport z (.inr (node,CCZNodeAuxPacket.decoderH g s)) =
      P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g s)) := by
    funext p
    let j := P.place (.inr (node,CCZNodeAuxPacket.decoderH g s),finProdFinEquiv p)
    have ho := ambientPacketBasis_unused q z ⟨j,P.decoderResource_outsideSyndrome node member g s p⟩
    rw [hz] at ho
    exact congrArg packetBit ho.symm
  unfold decoderFreshAmplitude
  exact congrArg₂ (encryptedHadamardResource v π (keys g).1 (keys g).2) (h 0) (h 1)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHonestSyndromeDecoder


set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2350000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical

private noncomputable def cvqcPrivate12_codedNodePhase {Ref : Type*} (η : Ref → ℂ) (a : Qubits 42) (r : Ref) : ℂ :=
  let p := transversalBasis a
  PauliBinary.sign (parity p.1 p.2.1 p.2.2) * encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t) p r

private noncomputable def cvqcPrivate12_logicalNodePhase {Ref : Type*} (η : Ref → ℂ) (a : Blocks Logical) (r : Ref) : ℂ :=
  PauliBinary.sign (parity a.1 a.2.1 a.2.2) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η r)

private theorem cvqcPrivate12_logicalNodePhase_encoded {Ref : Type*} (η : Ref → ℂ) :
    (fun a r => encodeThree (cvqcPrivate12_logicalNodePhase η) (transversalBasis a) r) = cvqcPrivate12_codedNodePhase η := by
  funext a r
  exact (transversal_ccz_encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t) (transversalBasis a) r).symm

private theorem cvqcPrivate12_encodeRegister_codedNodePhase_scale {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (η : Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) (s : ℂ) :
    encodeRegister v 42 π keys (cvqcPrivate12_codedNodePhase (fun q : Ref × ℂ => η q.1 * q.2)) a (r,s) =
      encodeRegister v 42 π keys (cvqcPrivate12_codedNodePhase η) a r * s := by
  unfold encodeRegister
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  have h : cvqcPrivate12_codedNodePhase (fun q : Ref × ℂ => η q.1 * q.2) b (r,s) = cvqcPrivate12_codedNodePhase η b r * s := by
    unfold cvqcPrivate12_codedNodePhase encodeThree
    dsimp only
    rw [mul_assoc,Finset.sum_mul]
    apply congrArg ((PauliBinary.sign (parity (transversalBasis b).1 (transversalBasis b).2.1 (transversalBasis b).2.2)) * ·)
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    split <;> simp_all only [zero_mul,mul_assoc]
  rw [h,mul_assoc]

/-- The live phased outer-code amplitude used by the original syndrome
input, evaluated in the logical reference coordinate. -/
noncomputable abbrev placedSyndromePhase {Ref : Type*} (η : Ref → ℂ) := cvqcPrivate12_codedNodePhase η

theorem encodedPlacedSyndromePhase_value {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 42) (η : Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    encodeRegister v 42 π keys (placedSyndromePhase η) a r =
      encodeRegister v 42 π keys (placedSyndromePhase (fun _ : Unit => 1)) a () * η r := by
  unfold encodeRegister
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  have he : placedSyndromePhase η b r = placedSyndromePhase (fun _ : Unit => 1) b () * η r := by
    unfold placedSyndromePhase cvqcPrivate12_codedNodePhase encodeThree
    dsimp only
    rw [mul_assoc,Finset.sum_mul]
    apply congrArg ((PauliBinary.sign (parity (transversalBasis b).1 (transversalBasis b).2.1 (transversalBasis b).2.2)) * ·)
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    split <;> simp_all only [zero_mul,mul_assoc,mul_one]
  rw [he,mul_assoc]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The loaded syndrome input carries the entire original unopened H bank
in the untouched reference of the syndrome command. -/
noncomputable def honestSyndromeDecoderInput {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v) (η : Ref → ℂ) : QState ambient :=
  let q := P.syndromePlace node member
  ambientPacketState q fun a r =>
    let x := P.syndromeFiberBase node member r
    let κ := (memory x,P.decoderFutureAmplitude node π decoderKeys 0 x)
    encodeRegister v 78 π syndromeKeys (initializedSyndromeState (cvqcPrivate12_codedNodePhase (fun t : Ref × ℂ => η t.1 * t.2))) a κ

/-- Direct basis evaluation of the original loaded syndrome input. -/
theorem honestSyndromeDecoderInput_evalCipher {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v)
    (η : Ref → ℂ) (x : Qubits ambient) :
    let q := P.syndromePlace node member
    let a := ambientPacketBasis q x
    let y := P.syndromeFiberBase node member a.2
    P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys η x =
      encodeRegister v 78 π syndromeKeys (initializedSyndromeState (placedSyndromePhase (fun t : Ref × ℂ => η t.1 * t.2)))
        a.1 (memory y,P.decoderFutureAmplitude node π decoderKeys 0 y) := rfl

/-- The complete reported syndrome branch preserves its measured words in
basis and contributes the exact fine-grained syndrome coefficient. -/
noncomputable def syndromeDecoderBranch (raw : SyndromeRegisters (Report v)) (ψ : QState ambient) : QState ambient :=
  fun x => if P.syndromeBasisReport node member x = raw then
    runLayered (nativeSyndromeEval (P.syndromePlace node member)).circ ψ x else 0

private theorem cvqcPrivate12_syndromeDecoderBranch_eq_boundary {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v)
    (syndromeRaw : SyndromeRegisters (Report v)) (raw : Fin 11 → BellRecord v) (η : Ref → ℂ)
    (hMemory : ∀ x, memory (P.syndromeFiberBase node member
      (ambientPacketBasis (P.syndromePlace node member) x).2) = memory x) :
    let newKeys := runSyndromeKeys syndromeKeys
    let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys newKeys) (zeroSyndromePads v) syndromeRaw
    let nextMemory (x : Qubits ambient) := (memory x,if P.syndromeBasisReport node member x = syndromeRaw then coeff else 0)
    P.syndromeDecoderBranch node member syndromeRaw (P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys η) =
      P.decoderBoundaryAmplitude node member nextMemory π decoderKeys raw 0
        (encodeRegister v 42 π (syndromeDataKeys newKeys) (cvqcPrivate12_codedNodePhase (fun r : Ref × ℂ => η r.1 * r.2))) := by
  intro newKeys coeff nextMemory
  funext x
  let q := P.syndromePlace node member
  let κ (r : AmbientPacketReference q) :=
    let z := P.syndromeFiberBase node member r
    (memory z,P.decoderFutureAmplitude node π decoderKeys 0 z)
  let μ (r : Ref × ℂ) := η r.1 * r.2
  let a := P.decoderWorkingReport node member 0 x
  have hκ : κ (ambientPacketBasis q x).2 = (memory x,P.decoderFutureAmplitude node π decoderKeys 0 x) :=
    Prod.ext (hMemory x) (P.decoderFutureAmplitude_syndromeFiber node member π decoderKeys x)
  have h := P.syndromeEval_honest_factor node member κ π syndromeKeys (cvqcPrivate12_logicalNodePhase μ) x
  dsimp only at h
  rw [cvqcPrivate12_logicalNodePhase_encoded] at h
  let U : Layered ambient := (nativeSyndromeEval q).circ
  change runLayered U (P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys η) x =
    referenceSyndromeAmplitude v π (syndromeReportKeys newKeys) (zeroSyndromePads v)
      (P.syndromeBasisReport node member x) * encodeRegister v 42 π (syndromeDataKeys newKeys) (cvqcPrivate12_codedNodePhase μ) a
        (κ (ambientPacketBasis q x).2) at h
  unfold syndromeDecoderBranch decoderBoundaryAmplitude
  change (if P.syndromeBasisReport node member x = syndromeRaw then
    runLayered U (P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys η) x else 0) = _
  rw [h,hκ]
  have hR0 : P.decoderReportsMatch node member raw 0 x := fun g hg => False.elim (Nat.not_lt_zero g.val hg)
  rw [if_pos hR0]
  dsimp only [μ,nextMemory]
  rw [cvqcPrivate12_encodeRegister_codedNodePhase_scale,cvqcPrivate12_encodeRegister_codedNodePhase_scale]
  by_cases hRaw : P.syndromeBasisReport node member x = syndromeRaw
  · simp only [hRaw,if_true,a,coeff]
    ring
  · rw [if_neg hRaw,if_neg hRaw,mul_zero,zero_mul]

/-- The original syndrome command and complete final decoder place the
ideal authenticated CCZ state on the exact three retained node packets.
The syndrome coefficient joins the complete fine-grained Bell coefficient. -/
theorem honestSyndromeFinalDecoder_retained {Ref : Type*} (memory : Qubits ambient → Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v)
    (syndromeRaw : SyndromeRegisters (Report v)) (raw : Fin 11 → BellRecord v) (η : Ref → ℂ)
    (final : RegisterKeys v 42) (c : ℂ)
    (hSyndromeMemory : ∀ x, memory (P.syndromeFiberBase node member
      (ambientPacketBasis (P.syndromePlace node member) x).2) = memory x)
    (hOuterMemory : ∀ x, memory (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = memory x)
    (hBellMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (hAccepted : decoderFramePrefix π decoderKeys raw
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndromeKeys))) 11 = some (final,c)) :
    let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys (runSyndromeKeys syndromeKeys)) (zeroSyndromePads v) syndromeRaw
    let start := P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys η
    let after := P.syndromeDecoderBranch node member syndromeRaw start
    let out := P.decoderCommandPrefix node member split tracks raw
      (runLayered (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ after) 11
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∀ x : Qubits ambient, P.syndromeBasisReport node member x = syndromeRaw →
        (∀ g, P.decoderBasisBellReport node member g x = raw g) →
        let kept := fun j : Fin 3 => P.decoderPacketReport x (node.retainedPacket member j)
        let rest := (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
        out x = c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept * (η (memory x) * coeff)) * outside rest) := by
  intro coeff start after out
  let mem (x : Qubits ambient) := (memory x,if P.syndromeBasisReport node member x = syndromeRaw then coeff else 0)
  have hO (y : Qubits ambient) : mem (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) y).2) = mem y := by
    unfold mem
    rw [hOuterMemory,P.syndromeBasisReport_outerFiber node member y]
  have hB (g : Fin 11) (y : Qubits ambient) : mem (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = mem y := by
    unfold mem
    rw [hBellMemory,P.syndromeBasisReport_bellFiber node member g y]
  obtain ⟨outside,hWeight,hRetain⟩ := P.honestFinalDecoder_retained node member mem split tracks π decoderKeys raw
    (syndromeDataKeys (runSyndromeKeys syndromeKeys)) final c (fun r => η r.1 * r.2) hO hB hAccepted
  refine ⟨outside,hWeight,?_⟩
  intro x hSy hRaw kept rest
  have h := hRetain x hRaw
  let layers : Layered ambient := (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ
  have hAfter := P.cvqcPrivate12_syndromeDecoderBranch_eq_boundary node member memory π syndromeKeys decoderKeys syndromeRaw raw η hSyndromeMemory
  dsimp only at hAfter
  change after = _ at hAfter
  change P.decoderCommandPrefix node member split tracks raw (runLayered layers after) 11 x = _
  rw [hAfter]
  have hx : mem x = (memory x,coeff) := by unfold mem; rw [if_pos hSy]
  change P.decoderCommandPrefix node member split tracks raw (runLayered layers _) 11 x =
    c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept * (η (mem x).1 * (mem x).2)) * outside rest) at h
  rw [hx] at h
  exact h

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePreludePlacement


set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

private theorem cvqcPrivate13_cnotPlacedHead_eq {roles₁ roles₂ width ambient : ℕ}
    (p : Fin roles₁ × Fin width ↪ Fin ambient) (q : Fin roles₂ × Fin width ↪ Fin ambient)
    (g : Fin 2 ↪ Fin roles₁) (h : Fin 2 ↪ Fin roles₂)
    (same : ∀ i j, p (g i,j) = q (h i,j)) :
    (show Layered ambient from (packetCliffordEval [.cnot g] [] p).circ) =
      (show Layered ambient from (packetCliffordEval [.cnot h] [] q).circ) := by
  simp only [packetCliffordEval_circuit,List.flatMap_singleton]
  apply congrArg List.ofFn
  funext j
  have he : g.trans (placedPacketColumn p j) = h.trans (placedPacketColumn q j) :=
    Function.Embedding.ext fun i => same i j
  simp only [PacketGate.cnot]
  rw [he]

private theorem cvqcPrivate13_cnotPlacedTwo_eq {roles₁ roles₂ width ambient : ℕ}
    (p : Fin roles₁ × Fin width ↪ Fin ambient) (q : Fin roles₂ × Fin width ↪ Fin ambient)
    (g₀ g₁ : Fin 2 ↪ Fin roles₁) (h₀ h₁ : Fin 2 ↪ Fin roles₂)
    (same₀ : ∀ i j, p (g₀ i,j) = q (h₀ i,j)) (same₁ : ∀ i j, p (g₁ i,j) = q (h₁ i,j)) :
    (show Layered ambient from (packetCliffordEval [.cnot g₀,.cnot g₁] [] p).circ) =
      (show Layered ambient from (packetCliffordEval [.cnot h₀,.cnot h₁] [] q).circ) := by
  have hA := cvqcPrivate13_cnotPlacedHead_eq p q g₀ h₀ same₀
  have hB := cvqcPrivate13_cnotPlacedHead_eq p q g₁ h₁ same₁
  simp only [packetCliffordEval_circuit,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hA hB ⊢
  rw [hA,hB]

private def cvqcPrivate13_stageOneResolved (member : Fin 14 → Fin 3 → Bool) (i : Fin 14) (j : Fin 6) : CCZResolvedUsePacket :=
  if j = 5 then resolveUsePacket member (useHadamard i 0 1) else .inl j

private theorem cvqcPrivate13_stageOneResolved_h (member : Fin 14 → Fin 3 → Bool) (i : Fin 14) :
    resolveUsePacket member (useHadamard i 0 1) = .inr (CCZNodeAuxPacket.useH i 0 1) := by
  change Sum.inr (if member 0 0 then _ else _) = _
  split <;> rfl

/-- Six live ciphertexts after the first H. Wire 5 is the original
teleportation recipient and every other wire still uses its incoming packet. -/
def CCZTreeNode.useAfterFirstH {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) : Fin 6 ↪ CCZTreePacket depth := by
  refine ⟨node.resolveUseAddress member i ∘ cvqcPrivate13_stageOneResolved (member node) i,
    node.resolveUseAddress_injective member i _ ?_ ?_⟩
  · intro a b he
    unfold cvqcPrivate13_stageOneResolved at he
    rw [cvqcPrivate13_stageOneResolved_h] at he
    by_cases ha : a = 5 <;> by_cases hb : b = 5 <;> simp [ha,hb] at he ⊢
    · exact he
  · intro a r he
    unfold cvqcPrivate13_stageOneResolved at he
    rw [cvqcPrivate13_stageOneResolved_h] at he
    split at he
    · exact Sum.inr_ne_inl (Sum.inr.inj he)
    · exact Sum.inl_ne_inr he

theorem CCZTreeNode.useAfterFirstH_at {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) : node.useAfterFirstH member i 5 = .inr (node,CCZNodeAuxPacket.useH i 0 1) := by
  change node.resolveUseAddress member i (cvqcPrivate13_stageOneResolved (member node) i 5) = _
  unfold cvqcPrivate13_stageOneResolved
  rw [if_pos rfl,cvqcPrivate13_stageOneResolved_h]
  rfl

theorem CCZTreeNode.useAfterFirstH_away {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) {r : Fin 6} (h : r ≠ 5) : node.useAfterFirstH member i r = node.useInputPacket member i r := by
  change node.resolveUseAddress member i (cvqcPrivate13_stageOneResolved (member node) i r) = _
  unfold cvqcPrivate13_stageOneResolved
  rw [if_neg h]
  rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

/-- Both prelude CNOTs at the first cut act on the original live working
packets, at positions 0→3 and 1→4 in the analysis. -/
theorem firstUsePrelude_circuit :
    (cczUseReadSplit 0).beforeCircuit (P.useReadPlace node member split tracks i 0) =
      (show Layered ambient from
        (packetCliffordEval [.cnot (useAddressPair (0 : Fin 6) 3 (by decide)),
          .cnot (useAddressPair (1 : Fin 6) 4 (by decide))] [] (P.useInput node member i)).circ) := by
  let p : Fin 6 × Fin (3*7^v) ↪ Fin ambient := P.useReadPlace node member split tracks i 0
  let q := P.useInput node member i
  exact cvqcPrivate13_cnotPlacedTwo_eq p q (useAddressPair (2 : Fin 6) 3 (by decide)) (useAddressPair (4 : Fin 6) 5 (by decide))
    (useAddressPair (0 : Fin 6) 3 (by decide)) (useAddressPair (1 : Fin 6) 4 (by decide))
    (fun b j => by fin_cases b <;> rfl) (fun b j => by fin_cases b <;> rfl)

/-- The second-cut prelude is the CNOT from the newly teleported packet 5
into the original live working packet 2. -/
theorem secondUsePrelude_circuit :
    (cczUseReadSplit 1).beforeCircuit (P.useReadPlace node member split tracks i 1) =
      (show Layered ambient from
        (packetCliffordEval [.cnot (useAddressPair (5 : Fin 6) 2 (by decide))] []
          (CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place)).circ) := by
  let p : Fin 2 × Fin (3*7^v) ↪ Fin ambient := P.useReadPlace node member split tracks i 1
  let q := CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place
  exact cvqcPrivate13_cnotPlacedHead_eq p q (useAddressPair (0 : Fin 2) 1 (by decide)) (useAddressPair (5 : Fin 6) 2 (by decide))
    (fun b j => by fin_cases b <;> rfl)

/-- Its literal first command therefore uses exactly the working pullback
of `nativeUseCutPrelude`, even with all other packets entangled. -/
theorem firstUsePrelude_run (φ : RegisterBasis v 6 → AmbientPacketReference (P.useInput node member i) → ℂ) :
    let q := P.useInput node member i
    runLayered ((cczUseReadSplit 0).beforeCircuit (P.useReadPlace node member split tracks i 0)) (ambientPacketState q φ) =
      ambientPacketState q (fun a r => φ (nativeCNOTAtEquiv (useAddressPair 0 3 (by decide))
        (nativeCNOTAtEquiv (useAddressPair 1 4 (by decide)) a)) r) := by
  intro q
  rw [P.firstUsePrelude_circuit node member split tracks i]
  exact packetCnotWordEval_run q [useAddressPair 0 3 (by decide),useAddressPair 1 4 (by decide)] [] φ

theorem secondUsePrelude_run (φ : RegisterBasis v 6 →
    AmbientPacketReference (CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place) → ℂ) :
    let q := CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place
    runLayered ((cczUseReadSplit 1).beforeCircuit (P.useReadPlace node member split tracks i 1)) (ambientPacketState q φ) =
      ambientPacketState q (fun a r => φ (nativeCNOTAtEquiv (useAddressPair 5 2 (by decide)) a) r) := by
  intro q
  rw [P.secondUsePrelude_circuit node member split tracks i]
  exact packetCnotWordEval_run q [useAddressPair 5 2 (by decide)] [] φ

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderChart


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7600

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix

/-- Packets still unread after the indicated number of original decoder
Bell callbacks. -/
abbrev OriginalDecoderRemaining (k : ℕ) := {g : Fin 11 // k ≤ g.val}

abbrev OriginalDecoderBasis (v : ℕ) (Ref : Type*) (k : ℕ) :=
  (OriginalDecoderRemaining k → BellRecord v) × Ref

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}

/-- The physical union of the original eleven disjoint decoder Bell
measurements in their chronological packet order. -/
noncomputable def originalDecoderMeasuredPlace (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) : Fin (11*2) × Fin (3*7^v) ↪ Fin ambient where
  toFun x := let a := (finProdFinEquiv : Fin 11 × Fin 2 ≃ Fin (11*2)).symm x.1
    P.decoderBellPlace node member a.1 (a.2,x.2)
  inj' := by
    intro a b h
    let E : Fin 11 × Fin 2 ≃ Fin (11*2) := finProdFinEquiv
    let l := E.symm a.1
    let r := E.symm b.1
    have he : P.decoderBellPlace node member l.1 (l.2,a.2) = P.decoderBellPlace node member r.1 (r.2,b.2) := h
    have hNode : l.1 = r.1 := by
      by_contra hNe
      exact Set.disjoint_left.mp (P.decoderBellPlace_disjoint node member hNe)
        ⟨(l.2,a.2),rfl⟩ ⟨(r.2,b.2),he.symm⟩
    have hl : (l.2,a.2) = (r.2,b.2) := (P.decoderBellPlace node member l.1).injective
      (he.trans (congrArg (fun j => P.decoderBellPlace node member j (r.2,b.2)) hNode.symm))
    have hFirst : a.1 = b.1 := E.symm.injective (Prod.ext hNode (congrArg Prod.fst hl))
    have hSecond : a.2 = b.2 := congrArg (fun p : Fin 2 × Fin (3*7^v) => p.2) hl
    exact Prod.ext hFirst hSecond

theorem originalDecoderMeasuredPlace_at (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (g : Fin 11) (r : Fin 2) (j : Fin (3*7^v)) :
    P.originalDecoderMeasuredPlace node member (finProdFinEquiv (g,r),j) = P.decoderBellPlace node member g (r,j) := by
  change (let a := (finProdFinEquiv : Fin 11 × Fin 2 ≃ Fin (11*2)).symm (finProdFinEquiv (g,r));
    P.decoderBellPlace node member a.1 (a.2,j)) = _
  rw [Equiv.symm_apply_apply]

private def cvqcPrivate14_decoderPacketPairChart (v : ℕ) : RegisterBasis v (11*2) ≃ (OriginalDecoderRemaining 0 → BellRecord v) :=
  let E : Fin 11 × Fin 2 ≃ Fin (11*2) := finProdFinEquiv
  let U : OriginalDecoderRemaining 0 ≃ Fin 11 := ⟨Subtype.val,fun g => ⟨g,Nat.zero_le _⟩,fun _ => rfl,fun _ => rfl⟩
  (((Equiv.arrowCongr E.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)).trans
    (Equiv.piCongrRight (fun _ => finTwoArrowEquiv (Report v)))).trans (Equiv.arrowCongr U.symm (Equiv.refl _))

/-- The original complete incoming reference chart keeps every decoder
packet as a separate pair and every outside physical wire in place. -/
noncomputable def originalDecoderInitialBasis (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) : Qubits ambient ≃
      OriginalDecoderBasis v (AmbientPacketReference (P.originalDecoderMeasuredPlace node member)) 0 :=
  (ambientPacketBasis (P.originalDecoderMeasuredPlace node member)).trans ((cvqcPrivate14_decoderPacketPairChart v).prodCongr (Equiv.refl _))

theorem originalDecoderInitialBasis_pair (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (x : Qubits ambient) (g : Fin 11) :
    (P.originalDecoderInitialBasis node member x).1 ⟨g,Nat.zero_le _⟩ = P.decoderBasisBellReport node member g x := by
  let E := ambientPacketBasis (P.originalDecoderMeasuredPlace node member)
  let B := ambientPacketBasis (P.decoderBellPlace node member g)
  change ((E x).1 (finProdFinEquiv (g,0)),(E x).1 (finProdFinEquiv (g,1))) = ((B x).1 0,(B x).1 1)
  have h (r : Fin 2) (p : Positions v) : (E x).1 (finProdFinEquiv (g,r)) p = (B x).1 r p := by
    rw [show (E x).1 (finProdFinEquiv (g,r)) p = _ from
        ambientPacketBasis_used (P.originalDecoderMeasuredPlace node member) x (finProdFinEquiv (g,r)) p,
      show (B x).1 r p = _ from ambientPacketBasis_used (P.decoderBellPlace node member g) x r p,
      P.originalDecoderMeasuredPlace_at]
  exact Prod.ext (funext (h 0)) (funext (h 1))

end CCZGlobalPreparationLayout

/-- Carry the same original packet into the preceding boundary. -/
def decoderRemainingTail (k : ℕ) : OriginalDecoderRemaining (k+1) → OriginalDecoderRemaining k :=
  fun g => ⟨g.1,(Nat.le_succ k).trans g.2⟩

/-- Expose one original chronological Bell pair and keep the exact
unread tail and outside reference. -/
def originalDecoderBasisSplit (v : ℕ) (Ref : Type*) (k : ℕ) (hk : k < 11) :
    OriginalDecoderBasis v Ref k ≃ (Fin 1 → BellRecord v) × OriginalDecoderBasis v Ref (k+1) where
  toFun x := (fun _ => x.1 ⟨⟨k,hk⟩,le_rfl⟩,x.1 ∘ decoderRemainingTail k,x.2)
  invFun y := (fun g => if h : g.1.val = k then y.1 0 else y.2.1 ⟨g.1,by have := g.2; omega⟩,y.2.2)
  left_inv x := by
    apply Prod.ext
    · funext g
      by_cases h : g.1.val = k
      · change (if hh : g.1.val = k then x.1 ⟨⟨k,hk⟩,le_rfl⟩ else
          x.1 (decoderRemainingTail k ⟨g.1,by have := g.2; omega⟩)) = x.1 g
        rw [dif_pos h]
        exact congrArg x.1 (Subtype.ext (Fin.ext h.symm))
      · change (if hh : g.1.val = k then x.1 ⟨⟨k,hk⟩,le_rfl⟩ else
          x.1 (decoderRemainingTail k ⟨g.1,by have := g.2; omega⟩)) = x.1 g
        rw [dif_neg h]
        rfl
    · rfl
  right_inv y := by
    apply Prod.ext
    · funext j
      have h : j = 0 := Subsingleton.elim ..
      subst j
      exact dif_pos rfl
    · apply Prod.ext
      · funext g
        have h : (decoderRemainingTail k g).1.val ≠ k := by
          change g.1.val ≠ k
          have hg := g.2
          omega
        exact dif_neg h
      · rfl

/-- No measured Bell pair survives the last original read. -/
def originalDecoderFinalBasis (v : ℕ) (Ref : Type*) : OriginalDecoderBasis v Ref 11 ≃ Ref where
  toFun := Prod.snd
  invFun r := (fun g => (Nat.not_le_of_lt g.1.isLt g.2).elim,r)
  left_inv _ := Prod.ext (funext fun g => (Nat.not_le_of_lt g.1.isLt g.2).elim) rfl
  right_inv _ := rfl

/-- The literal two-packet split, leaving all other Bell pairs and the
same outside register as the next native boundary. -/
noncomputable def originalDecoderSplitMatrix (v : ℕ) (Ref : Type*) [Fintype Ref]
    (k : ℕ) (hk : k < 11) :
    Matrix ((Fin 1 → BellRecord v) × OriginalDecoderBasis v Ref (k+1)) (OriginalDecoderBasis v Ref k) ℂ :=
  (1 : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ).submatrix
    (originalDecoderBasisSplit v Ref k hk).symm id

theorem originalDecoderSplitMatrix_apply {v : ℕ} {Ref : Type*} [Fintype Ref]
    (k : ℕ) (hk : k < 11) (ξ : OriginalDecoderBasis v Ref k → ℂ)
    (u : (Fin 1 → BellRecord v) × OriginalDecoderBasis v Ref (k+1)) :
    (originalDecoderSplitMatrix v Ref k hk *ᵥ ξ) u = ξ ((originalDecoderBasisSplit v Ref k hk).symm u) := by
  change ((1 : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ) *ᵥ ξ)
    ((originalDecoderBasisSplit v Ref k hk).symm u) = _
  rw [Matrix.one_mulVec]

theorem originalDecoderSplitMatrix_unitary (v : ℕ) (Ref : Type*) [Fintype Ref] (k : ℕ) (hk : k < 11) :
    let P := originalDecoderSplitMatrix v Ref k hk
    Pᴴ * P = 1 ∧ P * Pᴴ = 1 := by
  intro P
  let E := originalDecoderBasisSplit v Ref k hk
  let O : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ := 1
  change (O.submatrix E.symm (Equiv.refl _))ᴴ * O.submatrix E.symm (Equiv.refl _) = 1 ∧
    O.submatrix E.symm (Equiv.refl _) * (O.submatrix E.symm (Equiv.refl _))ᴴ = 1
  constructor
  · rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    simp only [O,Matrix.conjTranspose_one,Matrix.one_mul]
    rfl
  · rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    simp only [O,Matrix.conjTranspose_one,Matrix.one_mul]
    ext x y
    simp only [Matrix.submatrix_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]

/-- The original one-Bell measurement transform, with its X/Z row
order and the untouched future physical packets carried as reference. -/
noncomputable def originalDecoderPrepareAt (v : ℕ) (Ref : Type*) [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (k : ℕ) :
    Matrix (NativeMeasuredWord (1*(3*7^v+3*7^v)) × OriginalDecoderBasis v Ref (k+1)) (OriginalDecoderBasis v Ref k) ℂ :=
  if h : k < 11 then preparePhysicalBellRead v 1 π (originalDecoderSplitMatrix v Ref k h) else 0

theorem originalDecoderPrepareAt_isometry (v : ℕ) (Ref : Type*) [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (k : ℕ) (hk : k < 11) :
    let W := originalDecoderPrepareAt v Ref π k
    Wᴴ * W = 1 := by
  intro W
  change (originalDecoderPrepareAt v Ref π k)ᴴ * originalDecoderPrepareAt v Ref π k = 1
  rw [originalDecoderPrepareAt,dif_pos hk]
  let R := originalDecoderSplitMatrix v Ref k hk
  have hR := originalDecoderSplitMatrix_unitary v Ref k hk
  have hW := (preparePhysicalBellRead_unitary v 1 π R (by
    constructor
    · ext x y
      have he := congrArg (fun M => M x y) hR.1
      by_cases h : x = y <;> simpa only [Matrix.one_apply,h,if_true,if_false] using he
    · ext x y
      have he := congrArg (fun M => M x y) hR.2
      by_cases h : x = y <;> simpa only [Matrix.one_apply,h,if_true,if_false] using he)).1
  ext x y
  have he := congrArg (fun M => M x y) hW
  by_cases h : x = y <;> simpa only [Matrix.one_apply,h,if_true,if_false] using he

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeTreeDecoderMass


set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical

private theorem cvqcPrivate15_decoderHData_injective : Function.Injective decoderHData :=
  fun _ _ h => decoderHadamardWire.injective (finProdFinEquiv.injective h)

/-- Each original decoder read preserves the key on every later data packet. -/
theorem decoderFramePrefix_pending {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (k : RegisterKeys v 42) (n : Fin 12)
    (z : RegisterKeys v 42 × ℂ) (h : decoderFramePrefix π keys raw k n = some z)
    (g : Fin 11) (hg : n.val ≤ g.val) : z.1 (decoderHData g) = k (decoderHData g) := by
  induction n using Fin.induction generalizing z with
  | zero =>
    change some (k,1) = some z at h
    exact congrArg (fun p : RegisterKeys v 42 × ℂ => p.1 (decoderHData g)) (Option.some.inj h).symm
  | succ j ih =>
    have hjg : j.val < g.val := Nat.lt_of_succ_le hg
    have hNe : decoderHData g ≠ decoderHData j := fun he =>
      (Nat.ne_of_gt hjg) (congrArg Fin.val (cvqcPrivate15_decoderHData_injective he))
    simp only [decoderFramePrefix,Fin.induction_succ] at h
    change ((decoderFramePrefix π keys raw k j.castSucc).bind (decoderFrameStep π keys raw j)) = some z at h
    cases hPrev : decoderFramePrefix π keys raw k j.castSucc with
    | none => simp [hPrev] at h
    | some old =>
      simp only [hPrev,Option.bind_some,decoderFrameStep] at h
      cases hd : decodeBell v π (old.1 (decoderHData j)) (keys j).1 (raw j) with
      | none => simp [hd] at h
      | some b =>
        simp only [hd,Option.pure_def] at h
        rw [← Option.some.inj h]
        dsimp only
        rw [Function.update_of_ne hNe]
        exact ih old hPrev hjg.le

private theorem cvqcPrivate15_decoderFrameStep_weight {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (g : Fin 11) (p : RegisterKeys v 42 × ℂ) :
    acceptedTraceWeight (decoderFrameStep π keys raw g p) =
      ‖p.2‖^2 * ‖authenticatedHadamardScale v π (p.1 (decoderHData g)) (keys g).1 (keys g).2 (raw g)‖^2 := by
  unfold decoderFrameStep authenticatedHadamardScale
  cases he : decodeBell v π (p.1 (decoderHData g)) (keys g).1 (raw g) <;>
    simp [he,acceptedTraceWeight,mul_pow]

/-- The raw decoder coefficients factor exactly over the eleven original
physical Bell records. No other decoder measurement can change the key on
a still-open decoder input. -/
theorem decoderFramePrefix_weight_product {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (k : RegisterKeys v 42) (n : Fin 12) :
    acceptedTraceWeight (decoderFramePrefix π keys raw k n) =
      ∏ g ∈ Finset.univ.filter (fun g : Fin 11 => g.val < n.val),
        ‖authenticatedHadamardScale v π (k (decoderHData g)) (keys g).1 (keys g).2 (raw g)‖^2 := by
  induction n using Fin.induction with
  | zero => simp [decoderFramePrefix,acceptedTraceWeight]
  | succ j ih =>
    let prev := Finset.univ.filter (fun g : Fin 11 => g.val < j.val)
    have hNew : Finset.univ.filter (fun g : Fin 11 => g.val < j.succ.val) = insert j prev := by
      ext g
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_succ,Finset.mem_insert,prev]
      constructor
      · intro h
        by_cases he : g = j
        · exact Or.inl he
        · exact Or.inr (by have hne : g.val ≠ j.val := fun e => he (Fin.ext e); omega)
      · rintro (rfl | h) <;> omega
    rw [hNew,Finset.prod_insert (by simp [prev])]
    change acceptedTraceWeight ((decoderFramePrefix π keys raw k j.castSucc).bind (decoderFrameStep π keys raw j)) =
      ‖authenticatedHadamardScale v π (k (decoderHData j)) (keys j).1 (keys j).2 (raw j)‖^2 * _
    change acceptedTraceWeight (decoderFramePrefix π keys raw k j.castSucc) =
      ∏ g ∈ prev, ‖authenticatedHadamardScale v π (k (decoderHData g)) (keys g).1 (keys g).2 (raw g)‖^2 at ih
    rw [← ih]
    cases hPrev : decoderFramePrefix π keys raw k j.castSucc with
    | none => simp [acceptedTraceWeight]
    | some p =>
      simp only [Option.bind_some,cvqcPrivate15_decoderFrameStep_weight]
      rw [decoderFramePrefix_pending π keys raw k j.castSucc p hPrev j (by rfl)]
      exact mul_comm _ _

/-- Over all original eleven-packet records, the decoder accepts with
total coefficient weight one for arbitrary incoming and fresh pair keys. -/
theorem decoderFramePrefix_totalWeight {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : DecoderPairKeys v) (k : RegisterKeys v 42) :
    ∑ raw, acceptedTraceWeight (decoderFramePrefix π keys raw k 11) = 1 := by
  let f (g : Fin 11) (r : BellRecord v) :=
    ‖authenticatedHadamardScale v π (k (decoderHData g)) (keys g).1 (keys g).2 r‖^2
  simp only [decoderFramePrefix_weight_product]
  have he : Finset.univ.filter (fun g : Fin 11 => g.val < (11 : Fin 12).val) = Finset.univ :=
    Finset.filter_true_of_mem fun g _ => g.isLt
  rw [he]
  change (∑ raw : Fin 11 → BellRecord v, ∏ g, f g (raw g)) = 1
  rw [← Fintype.prod_sum f]
  simp only [f,authenticatedHadamardScale_weight,Finset.prod_const_one]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeDecoderTerminalChart


set_option autoImplicit false
set_option maxRecDepth 8600
set_option maxHeartbeats 2900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

/-- The original decoder's 42 data packets and its two fresh packets
for each of the eleven H reads. -/
abbrev NativeDecoderBank := (Fin 3 × Fin 14) ⊕ (Fin 11 × Fin 2)

/-- An H read retains its first resource packet and original data as
the raw Bell pair, and installs its second resource packet as live data. -/
def decoderTerminalRelabel : NativeDecoderBank → NativeDecoderBank
  | .inl p =>
    if h : decoderHadamards.idxOf p < 11 then .inr (⟨decoderHadamards.idxOf p,h⟩,1) else .inl p
  | .inr (g,b) => if b = 1 then .inl (decoderHadamardWire g) else .inr (g,b)

private theorem cvqcPrivate16_decoderHadamardWire_idx (g : Fin 11) : decoderHadamards.idxOf (decoderHadamardWire g) = g.val :=
  decoderHadamards_nodup.idxOf_getElem g.val g.isLt

theorem decoderTerminalRelabel_involutive : Function.Involutive decoderTerminalRelabel := by
  intro a
  rcases a with p | ⟨g,b⟩
  · by_cases h : decoderHadamards.idxOf p < 11
    · rw [show decoderTerminalRelabel (.inl p) = .inr (⟨decoderHadamards.idxOf p,h⟩,1) from dif_pos h]
      change (if (1 : Fin 2) = 1 then (Sum.inl (decoderHadamardWire ⟨decoderHadamards.idxOf p,h⟩) : NativeDecoderBank)
        else .inr (⟨decoderHadamards.idxOf p,h⟩,1)) = .inl p
      rw [if_pos rfl]
      exact congrArg Sum.inl (List.getElem_idxOf h)
    · rw [show decoderTerminalRelabel (.inl p) = .inl p from dif_neg h]
      exact dif_neg h
  · fin_cases b
    · rfl
    · change decoderTerminalRelabel (decoderTerminalRelabel (.inr (g,1))) = _
      have h : decoderHadamards.idxOf (decoderHadamardWire g) < 11 := by rw [cvqcPrivate16_decoderHadamardWire_idx]; exact g.isLt
      rw [show decoderTerminalRelabel (.inr (g,1)) = .inl (decoderHadamardWire g) by
        change (if (1 : Fin 2) = 1 then (Sum.inl (decoderHadamardWire g) : NativeDecoderBank) else .inr (g,1)) = _
        rw [if_pos rfl]]
      rw [show decoderTerminalRelabel (.inl (decoderHadamardWire g)) =
        .inr (⟨decoderHadamards.idxOf (decoderHadamardWire g),h⟩,1) from dif_pos h]
      exact congrArg (fun j : Fin 11 => Sum.inr (j,(1 : Fin 2))) (Fin.ext (cvqcPrivate16_decoderHadamardWire_idx g))

def decoderTerminalRelabelEquiv : NativeDecoderBank ≃ NativeDecoderBank :=
  decoderTerminalRelabel_involutive.toPerm decoderTerminalRelabel

/-- The mathematical relabeling is precisely the physical packet row
written by the original decoder, with its member selections already fixed. -/
def decoderBankAux (member : Fin 14 → Fin 3 → Bool) : NativeDecoderBank → CCZNodeAuxPacket
  | .inl (r,i) => CCZNodeAuxPacket.useOutput (member i) i r
  | .inr (g,b) => CCZNodeAuxPacket.decoderH g b

theorem decoderBankAux_terminalWork (member : Fin 14 → Fin 3 → Bool) (p : Fin 3 × Fin 14) :
    decoderBankAux member (decoderTerminalRelabelEquiv (.inl p)) = CCZNodeAuxPacket.decoderPacketAfter member 11 p := by
  change decoderBankAux member (decoderTerminalRelabel (.inl p)) = _
  unfold CCZNodeAuxPacket.decoderPacketAfter
  change decoderBankAux member (if h : decoderHadamards.idxOf p < 11 then .inr (⟨decoderHadamards.idxOf p,h⟩,1) else .inl p) =
    if h : decoderHadamards.idxOf p < 11 then CCZNodeAuxPacket.decoderH ⟨decoderHadamards.idxOf p,h⟩ 1
    else CCZNodeAuxPacket.useOutput (member p.2) p.2 p.1
  by_cases hp : decoderHadamards.idxOf p < 11
  · rw [dif_pos hp,dif_pos hp]
    rfl
  · rw [dif_neg hp,dif_neg hp]
    rfl

theorem decoderBankAux_terminalRead (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) (b : Fin 2) :
    decoderBankAux member (decoderTerminalRelabelEquiv (.inr (g,1-b))) =
      (cczDecoderBellPacketChoice g b).selected member := by
  fin_cases b
  · change decoderBankAux member (decoderTerminalRelabelEquiv (.inr (g,1))) =
      (cczDecoderBellPacketChoice g 0).selected member
    rw [cczDecoderBellPacketChoice_data]
    rfl
  · change decoderBankAux member (decoderTerminalRelabelEquiv (.inr (g,0))) =
      (cczDecoderBellPacketChoice g 1).selected member
    rw [cczDecoderBellPacketChoice_first]
    rfl

end QSampVerif.TriorthogonalCCZ

end


