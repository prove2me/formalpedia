-- Prove2me | Definitions.hex_76.hex_a4.Def_CVQC_QuantumCircuits_87c0491eff
-- name    : CVQC_QuantumCircuits_87c0491eff
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T21:59:08.544617+00:00
-- url     : https://prove2.me/theorems/76a45d3f-426d-5015-b5a8-ad7a98a6731b
-- title:
--   Native evaluation pipeline serialization and shared scheduling
-- statement:
--   - **Eval Pipeline Serialization.** The classical compiler occupies a fresh prefix, preserving the original quantum data bank and both interpreter workspaces.
--   - **Shared Pipeline Round.** An Eval round shares the old data core. Its classical compiler, program records, readout wires and all scratch use a fresh interval.
--   - **Shared Pipeline Schedule.** Appending scratch space leaves the original round's wire addresses and simultaneous gate layers in their original order.
--   - **Shared Pipeline Input.** The verifier sends the two encoded Eval fields. The padded machine extracts both fields and writes their concatenation for the native loader.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeEvalPipelineSerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeEvalPipelineSerialization.lean), [Lem_QSampVerif_NativeSharedPipelineRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedPipelineRound.lean), [Lem_QSampVerif_NativeSharedPipelineSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedPipelineSchedule.lean), [Lem_QSampVerif_NativeSharedPipelineInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedPipelineInput.lean), [Lem_QSampVerif_NativeDisclosureRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDisclosureRound.lean), [Lem_QSampVerif_NativeAdaptiveProgramRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveProgramRound.lean), [Lem_QSampVerif_NativeAdaptiveReportTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveReportTape.lean), [Lem_QSampVerif_NativeAdaptiveRoundIntoTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveRoundIntoTape.lean), [Lem_QSampVerif_NativeAdaptiveTapeSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveTapeSchedule.lean), [Lem_QSampVerif_NativeAdaptiveRawTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveRawTape.lean), [Lem_QSampVerif_NativeAdaptiveRawViewTemplate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveRawViewTemplate.lean), [Lem_QSampVerif_NativeReportOnlySchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeReportOnlySchedule.lean), [Lem_QSampVerif_NativeAdaptiveTerminalProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveTerminalProgram.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeEvalPipelineSerialization.lean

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

import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_21.hex_b3.Def_CVQC_Compiler_1b9866a3f8
import Definitions.hex_7f.hex_42.Def_CVQC_QuantumCircuits_6fec1fad9e
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_58.hex_9f.Def_CVQC_QuantumCircuits_78a26fb0a2


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeEvalPipelineSerialization


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeRoundSerializer NativeProgramEncoding
open BoundedStackExecution UnaryTupleArithmetic

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

def Layout.embed {n m gates reports k : ℕ} (L : Layout m n gates reports) (e : Fin m ↪ Fin k) :
    Layout k n gates reports where
  program := L.program.trans e
  readout := L.readout.trans e
  dataAgreement j := congrArg e (L.dataAgreement j)
  disjointBanks g r h := L.disjointBanks g r (e.injective h)

theorem Layout.circuit_embed {n m gates reports k : ℕ} (L : Layout m n gates reports) (e : Fin m ↪ Fin k) :
    circuit (L.embed e) = Steane.embedCircuit e (circuit L) := by
  simp only [circuit, Layout.embed, Steane.embedCircuit, List.map_append, List.map_map, Function.comp_def]
  have he {q : ℕ} (f : Fin q ↪ Fin m) (ls : List (Instr q)) :
      ls.map (Steane.embedInstr (f.trans e)) = ls.map (fun g => Steane.embedInstr e (Steane.embedInstr f g)) := by
    apply List.map_congr_left
    intro g _
    cases g <;> rfl
  congr 1
  · exact List.map_congr_left (fun ls _ => he L.program ls)
  · exact List.map_congr_left (fun ls _ => he L.readout ls)

/-- Bounds for the complete padded classical-to-quantum evaluation pipeline. -/
structure PipelineBounds where
  cap : ℕ
  time : ℕ
  data : ℕ
  gates : ℕ
  reports : ℕ
  fits : gates * NativeProgramCode.recordWidth data + reports * data ≤ cap

abbrev PipelineBounds.evalWidth (d : PipelineBounds) : ℕ := width d.data d.gates d.reports

def pipelineArgs (d : PipelineBounds) : Fin 5 → ℕ :=
  ![d.cap, d.time, d.data, d.gates, d.reports]

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

abbrev PipelineBounds.compilerWidth (d : PipelineBounds) := Padded.width A d.cap d.time

abbrev PipelineBounds.width (d : PipelineBounds) := d.compilerWidth A + d.evalWidth

def PipelineBounds.layout (d : PipelineBounds) : Layout (d.width A) d.data d.gates d.reports :=
  (contiguous d.data d.gates d.reports).embed (Fin.natAddEmb (d.compilerWidth A))

/-- The classical compiler occupies a fresh prefix, preserving the original
quantum data bank and both interpreter workspaces. -/
def PipelineBounds.compilerWires (d : PipelineBounds) : CompilerWires (d.layout A) (d.compilerWidth A) d.cap where
  localBank := Fin.castAddEmb d.evalWidth
  paddedOutput := Padded.outputWire A d.cap d.time
  offGate i j := by
    intro h
    have he := congrArg Fin.val h
    change i.val = d.compilerWidth A + _ at he
    have hi := i.isLt
    omega
  offReadout i j := by
    intro h
    have he := congrArg Fin.val h
    change i.val = d.compilerWidth A + _ at he
    have hi := i.isLt
    omega

def PipelineBounds.circuit (d : PipelineBounds) : Layered (d.width A) :=
  (d.compilerWires A).circuit d.fits (Padded.circuit A d.cap d.time)

theorem compilerWidth_hasProgram {k : ℕ} {cap time : (Fin k → ℕ) → ℕ}
    (hc : HasProgram cap) (ht : HasProgram time) :
    HasProgram (fun a => Padded.width A (cap a) (time a)) := by
  have hCount := fieldCount_hasProgram (Γ := A.tm.Γ) (Λ := A.tm.Λ) (σ := A.tm.σ) hc
  have hSlots := mul (constant 2) hc
  have hOut := add hCount (interpreterWidth_hasProgram hSlots hSlots (constant 2))
  exact add (add (Padded.inputWidth_hasProgram A hc) (Padded.historyWidth_hasProgram A hc ht)) hOut

private abbrev cvqcPrivate1_outputBase (cap time : ℕ) :=
  inputCodecWidth A cap + historyWidth A.tm.m cap time + fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap

private theorem cvqcPrivate1_outputBase_hasProgram {k : ℕ} {cap time : (Fin k → ℕ) → ℕ}
    (hc : HasProgram cap) (ht : HasProgram time) :
    HasProgram (fun a => cvqcPrivate1_outputBase A (cap a) (time a)) :=
  add (add (Padded.inputWidth_hasProgram A hc) (Padded.historyWidth_hasProgram A hc ht))
    (fieldCount_hasProgram hc)

private theorem cvqcPrivate1_record_number (n slots bits : ℕ) (j : Fin (slots * bits)) :
    (NativeProgramInterpreter.recordWire n slots bits (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).val =
      n + j.val := by
  let q : Fin slots × Fin bits := finProdFinEquiv.symm j
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
  change q.2.val + bits * q.1.val = j.val at h
  change n + q.1.val * bits + q.2.val = n + j.val
  rw [Nat.mul_comm q.1.val]
  omega

private abbrev cvqcPrivate1_gateCount (n gates : ℕ) := gates * NativeProgramCode.recordWidth n
private abbrev cvqcPrivate1_readoutCount (n reports : ℕ) := reports * n

private def cvqcPrivate1_transferCount (readout : Bool) (n gates reports : ℕ) : ℕ :=
  if readout then cvqcPrivate1_readoutCount n reports else cvqcPrivate1_gateCount n gates

private def cvqcPrivate1_transferLayout (d : PipelineBounds) (readout : Bool) :
    NativeWireGather.Layout (d.width A) (cvqcPrivate1_gateCount d.data d.gates + cvqcPrivate1_readoutCount d.data d.reports)
      (cvqcPrivate1_transferCount readout d.data d.gates d.reports) :=
  match readout with
  | false => gateLoad ((d.compilerWires A).loader d.fits)
  | true => addressLoad ((d.compilerWires A).loader d.fits)

private def cvqcPrivate1_transferSource (d : PipelineBounds) :
    (readout : Bool) → Fin (cvqcPrivate1_transferCount readout d.data d.gates d.reports) →
      Fin (cvqcPrivate1_gateCount d.data d.gates + cvqcPrivate1_readoutCount d.data d.reports)
  | false, j => Fin.castAdd _ j
  | true, j => Fin.natAdd _ j

private theorem cvqcPrivate1_transferRoute (d : PipelineBounds) (isReadout : Bool)
    (j : Fin (cvqcPrivate1_transferCount isReadout d.data d.gates d.reports)) :
    (cvqcPrivate1_transferLayout A d isReadout).route j = some (cvqcPrivate1_transferSource d isReadout j) := by
  cases isReadout <;> rfl

private theorem cvqcPrivate1_transferSource_number (d : PipelineBounds) (isReadout : Bool)
    (j : Fin (cvqcPrivate1_transferCount isReadout d.data d.gates d.reports)) :
    ((cvqcPrivate1_transferLayout A d isReadout).input (cvqcPrivate1_transferSource d isReadout j)).val =
      cvqcPrivate1_outputBase A d.cap d.time + (2 * (if isReadout then cvqcPrivate1_gateCount d.data d.gates + j.val else j.val) + 1) := by
  let pre := inputCodecWidth A d.cap + historyWidth A.tm.m d.cap d.time
  let fields := fieldCount A.tm.Γ A.tm.Λ A.tm.σ d.cap
  cases isReadout
  · change pre + (fields + (2 * j.val + 1)) = pre + fields + (2 * j.val + 1)
    omega
  · let q := cvqcPrivate1_gateCount d.data d.gates + j.val
    change pre + (fields + (2 * q + 1)) = pre + fields + (2 * q + 1)
    omega

private theorem cvqcPrivate1_transferDest_number (d : PipelineBounds) (isReadout : Bool)
    (j : Fin (cvqcPrivate1_transferCount isReadout d.data d.gates d.reports)) :
    ((cvqcPrivate1_transferLayout A d isReadout).output j).val =
      d.compilerWidth A +
        (if isReadout then d.data + d.reports + j.val + (NativeProgramCode.width d.data d.gates - d.data)
          else d.data + j.val) := by
  cases isReadout
  · change Fin (cvqcPrivate1_gateCount d.data d.gates) at j
    change d.compilerWidth A + (NativeProgramInterpreter.recordWire d.data d.gates (NativeProgramCode.recordWidth d.data)
      (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).val = d.compilerWidth A + (d.data + j.val)
    rw [cvqcPrivate1_record_number]
  · change Fin (cvqcPrivate1_readoutCount d.data d.reports) at j
    let i := NativeProgramInterpreter.recordWire (d.data + d.reports) d.reports d.data
      (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    change d.compilerWidth A + (if i.val < d.data then i.val else i.val + (NativeProgramCode.width d.data d.gates - d.data)) =
      d.compilerWidth A + (d.data + d.reports + j.val + (NativeProgramCode.width d.data d.gates - d.data))
    have he : i.val = d.data + d.reports + j.val := cvqcPrivate1_record_number (d.data + d.reports) d.reports d.data j
    rw [he, if_neg (by omega)]

private theorem cvqcPrivate1_transfer_polytime (isReadout : Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = encCirc (singletonLayers (NativeWireGather.circuit (cvqcPrivate1_transferLayout A d isReadout))) := by
  let c (a : Fin 5 → ℕ) := cvqcPrivate1_transferCount isReadout (a 2) (a 3) (a 4)
  let e (d : PipelineBounds) (j : Fin (c (pipelineArgs d))) :=
    let g := cvqcPrivate1_transferLayout A d isReadout
    let i := cvqcPrivate1_transferSource d isReadout j
    NativeWireGather.pairEmbedding (g.input i) (g.output j) (g.disjoint i j)
  have hCount : HasProgram c := by
    cases isReadout
    · exact mul (argument 3) (add (constant 5) (add (argument 2) (argument 2)))
    · exact mul (argument 4) (argument 2)
  let g (a : Fin 6 → ℕ) := cvqcPrivate1_gateCount (a 2) (a 3)
  let shift (a : Fin 6 → ℕ) := Padded.width A (a 0) (a 1)
  let out (a : Fin 6 → ℕ) := cvqcPrivate1_outputBase A (a 0) (a 1)
  let source (a : Fin 6 → ℕ) := out a + (2 * (if isReadout then g a + a 5 else a 5) + 1)
  let dest (a : Fin 6 → ℕ) := shift a +
    (if isReadout then a 2 + a 4 + a 5 + (NativeProgramCode.width (a 2) (a 3) - a 2) else a 2 + a 5)
  let value (b : Fin 2) := if b = 0 then source else dest
  have hGate : HasProgram g := mul (argument 3) (add (constant 5) (add (argument 2) (argument 2)))
  have hShift : HasProgram shift := compilerWidth_hasProgram A (argument 0) (argument 1)
  have hOut : HasProgram out := cvqcPrivate1_outputBase_hasProgram A (argument 0) (argument 1)
  have hValue (b : Fin 2) : HasProgram (value b) := by
    fin_cases b
    · cases isReadout
      · exact add hOut (add (mul (constant 2) (argument 5)) (constant 1))
      · exact add hOut (add (mul (constant 2) (add hGate (argument 5))) (constant 1))
    · cases isReadout
      · exact add hShift (add (argument 2) (argument 5))
      · exact add hShift (add (add (add (argument 2) (argument 4)) (argument 5))
          (sub (programWidth_hasProgram (argument 2) (argument 3)) (argument 2)))
  have he (d : PipelineBounds) (j : Fin (c (pipelineArgs d))) (b : Fin 2) :
      value b (Fin.snoc (pipelineArgs d) j.val) = (e d j b).val := by
    fin_cases b
    · change _ = ((cvqcPrivate1_transferLayout A d isReadout).input (cvqcPrivate1_transferSource d isReadout j)).val
      exact (cvqcPrivate1_transferSource_number A d isReadout j).symm
    · change _ = ((cvqcPrivate1_transferLayout A d isReadout).output j).val
      exact (cvqcPrivate1_transferDest_number A d isReadout j).symm
  obtain ⟨f, hf, hs⟩ := NativeCopySerialization.circuit_polytime pipelineArgs hCount e value hValue he
  refine ⟨f, hf, fun d => (hs d).trans ?_⟩
  have h := NativeCopySerialization.circuit_eq_gather_map (cvqcPrivate1_transferLayout A d isReadout)
    (cvqcPrivate1_transferSource d isReadout) (cvqcPrivate1_transferRoute A d isReadout)
  exact congrArg (fun c => encCirc (singletonLayers c)) h

private theorem cvqcPrivate1_flatten_singletons {n : ℕ} (p : Layered n) :
    (singletonLayers p).flatten = p.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' p.flatten

private theorem cvqcPrivate1_flatten_embed {n m : ℕ} (e : Fin n ↪ Fin m) (p : Layered n) :
    (Steane.embedCircuit e p).flatten = p.flatten.map (Steane.embedInstr e) := by
  rw [Steane.embedCircuit, List.map_flatten]

private theorem cvqcPrivate1_place_polytime {D : Type} {k : ℕ} {n m : D → ℕ} (args : D → Fin k → ℕ)
    (p : ∀ d, Layered (n d)) (e : ∀ d, Fin (n d) ↪ Fin (m d))
    (base : (Fin k → ℕ) → ℕ) (hBase : HasProgram base)
    (hFits : ∀ d, base (args d) + n d ≤ m d)
    (he : ∀ d i, (e d i).val = base (args d) + i.val)
    (hC : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = encCirc (singletonLayers (p d))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = encCirc (singletonLayers (Steane.embedCircuit (e d) (p d))) := by
  obtain ⟨f, hf, hs⟩ := hC
  obtain ⟨b, hb, hbSpec⟩ := hBase
  obtain ⟨shift, hShift, hShiftSpec⟩ := offsetCircuit_polytime
  refine ⟨shift ∘ (fun w => tup [b w, f w]), hShift.comp (hb.tup2 hf), fun d => ?_⟩
  change shift (tup [b (input (args d)), f (input (args d))]) = _
  rw [hbSpec, hs, hShiftSpec _ _ _ (hFits d)]
  have hE : wireOffset (base (args d)) (hFits d) = e d := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    exact (he d i).symm
  rw [hE]
  apply congrArg encCirc
  change ((Steane.embedCircuit (e d) (singletonLayers (p d))).flatten.map (fun g => [g])) =
    (Steane.embedCircuit (e d) (p d)).flatten.map (fun g => [g])
  rw [cvqcPrivate1_flatten_embed, cvqcPrivate1_flatten_singletons, ← cvqcPrivate1_flatten_embed]

private theorem cvqcPrivate1_placedCompiler_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = encCirc (singletonLayers
        (Steane.embedCircuit (d.compilerWires A).localBank (Padded.circuit A d.cap d.time))) := by
  obtain ⟨code, hCode, hc⟩ := Padded.circuit_polytime A
  let fields (i : Fin 2) (a : Fin 5 → ℕ) := ![a 0, a 1] i
  have hFields (i : Fin 2) : HasProgram (fields i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
  obtain ⟨pack, hPack, hp⟩ := repack_polytime fields hFields
  apply cvqcPrivate1_place_polytime pipelineArgs (fun d => Padded.circuit A d.cap d.time)
    (fun d => (d.compilerWires A).localBank) (fun _ => 0) (constant 0)
  · intro d
    change 0 + d.compilerWidth A ≤ d.compilerWidth A + d.evalWidth
    omega
  · intro d j
    change j.val = 0 + j.val
    omega
  · refine ⟨code ∘ pack, hCode.comp hPack, fun d => ?_⟩
    change code (pack (input (pipelineArgs d))) = _
    rw [hp]
    exact hc d.cap d.time

private theorem cvqcPrivate1_placedInterpreter_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = encCirc (singletonLayers (circuit (d.layout A))) := by
  obtain ⟨code, hCode, hc⟩ := circuit_polytime
  let fields (i : Fin 3) (a : Fin 5 → ℕ) := ![a 2, a 3, a 4] i
  have hFields (i : Fin 3) : HasProgram (fields i) := by
    fin_cases i
    · exact argument 2
    · exact argument 3
    · exact argument 4
  obtain ⟨pack, hPack, hp⟩ := repack_polytime fields hFields
  let prefixWidth (a : Fin 5 → ℕ) := Padded.width A (a 0) (a 1)
  have hWidth : HasProgram prefixWidth := compilerWidth_hasProgram A (argument 0) (argument 1)
  have hCodeAt : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) =
        encCirc (singletonLayers (circuit (contiguous d.data d.gates d.reports))) := by
    refine ⟨code ∘ pack, hCode.comp hPack, fun d => ?_⟩
    change code (pack (input (pipelineArgs d))) = _
    rw [hp]
    exact hc d.data d.gates d.reports
  obtain ⟨f, hf, hs⟩ := cvqcPrivate1_place_polytime pipelineArgs
    (fun d => circuit (contiguous d.data d.gates d.reports)) (fun d => Fin.natAddEmb (d.compilerWidth A))
    prefixWidth hWidth (fun _ => le_rfl) (fun _ _ => rfl) hCodeAt
  refine ⟨f, hf, fun d => ?_⟩
  rw [hs, PipelineBounds.layout, Layout.circuit_embed]

private def cvqcPrivate1_parts (d : PipelineBounds) : List (Layered (d.width A)) :=
  [singletonLayers (Steane.embedCircuit (d.compilerWires A).localBank (Padded.circuit A d.cap d.time)),
   singletonLayers (NativeWireGather.circuit (cvqcPrivate1_transferLayout A d false)),
   singletonLayers (NativeWireGather.circuit (cvqcPrivate1_transferLayout A d true)),
   singletonLayers (circuit (d.layout A))]

/-- The padded classical compiler, both program transfer banks, and the shared
native Eval interpreter are one uniformly generated fixed circuit. -/
theorem pipelineCircuit_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = encCirc (singletonLayers (d.circuit A)) := by
  obtain ⟨compiler, hCompiler, hC⟩ := cvqcPrivate1_placedCompiler_polytime A
  obtain ⟨gate, hGate, hG⟩ := cvqcPrivate1_transfer_polytime A false
  obtain ⟨readout, hReadout, hR⟩ := cvqcPrivate1_transfer_polytime A true
  obtain ⟨interpreter, hInterpreter, hI⟩ := cvqcPrivate1_placedInterpreter_polytime A
  let fs := [compiler, gate, readout, interpreter]
  have hTuple : PolyTimeComputable (fun w => tup (fs.map fun f => f w)) := by
    apply tuple_polytime
    intro f hf
    simp [fs] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hCompiler
    · exact hGate
    · exact hReadout
    · exact hInterpreter
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  refine ⟨join ∘ (fun w => tup (fs.map fun f => f w)), hJoin.comp hTuple, fun d => ?_⟩
  have hFrame : tup (fs.map fun f => f (input (pipelineArgs d))) = tup ((cvqcPrivate1_parts A d).map encCirc) := by
    simp [fs, cvqcPrivate1_parts, hC, hG, hR, hI]
  change join (tup (fs.map fun f => f (input (pipelineArgs d)))) = _
  rw [hFrame, hj]
  have hFlat : (cvqcPrivate1_parts A d).flatten.flatten = (d.circuit A).flatten := by
    simp only [cvqcPrivate1_parts, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append, cvqcPrivate1_flatten_singletons,
      PipelineBounds.circuit, CompilerWires.circuit, Loader.circuit, cvqcPrivate1_transferLayout, List.append_assoc]
    rfl
  simp only [singletonLayers, hFlat]

def PipelineBounds.inputWire (d : PipelineBounds) : Fin (2 * d.cap) ↪ Fin (d.width A) :=
  (Padded.inputWire A d.cap d.time).trans (d.compilerWires A).localBank

def PipelineBounds.roundStep (d : PipelineBounds) : RoundStep (d.width A) where
  inW := List.ofFn (d.inputWire A)
  circ := singletonLayers (d.circuit A)
  outW := List.ofFn (reportWire (d.layout A))

def PipelineBounds.prover (d : PipelineBounds) : Prover :=
  ⟨d.width A, [d.roundStep A]⟩

private theorem cvqcPrivate1_normalizedProver_valid {n inputs reports : ℕ}
    (inputWire : Fin inputs ↪ Fin n) (outWire : Fin reports ↪ Fin n) (p : Layered n) :
    (⟨n, [⟨List.ofFn inputWire, singletonLayers p, List.ofFn outWire⟩]⟩ : Prover).Valid := by
  intro w hw
  have hw' := List.mem_singleton.mp hw
  subst w
  exact ⟨List.nodup_ofFn_ofInjective inputWire.injective,
    List.nodup_ofFn_ofInjective outWire.injective, singletonLayers_layerOk _⟩

set_option maxHeartbeats 3000000 in
theorem PipelineBounds.prover_valid (d : PipelineBounds) : (d.prover A).Valid := by
  unfold PipelineBounds.prover PipelineBounds.roundStep
  exact cvqcPrivate1_normalizedProver_valid (d.inputWire A) (reportWire (d.layout A)) (d.circuit A)

private theorem cvqcPrivate1_pipelineInput_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = wireList (List.ofFn (d.inputWire A)) := by
  have hCount : HasProgram (fun a : Fin 5 → ℕ => 2 * a 0) := mul (constant 2) (argument 0)
  exact NativeDynamicWireList.wireList_polytime pipelineArgs hCount (fun d => d.inputWire A)
    (fun a => a 5) (argument 5) (fun _ _ => rfl)

theorem pipelineOutput_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = wireList (List.ofFn (reportWire (d.layout A))) := by
  let offset (a : Fin 6 → ℕ) := Padded.width A (a 0) (a 1)
  let gap (a : Fin 6 → ℕ) := NativeProgramCode.width (a 2) (a 3) - a 2
  let address (a : Fin 6 → ℕ) := offset a + (a 2 + a 5 + gap a)
  have hOffset : HasProgram offset := compilerWidth_hasProgram A (argument 0) (argument 1)
  have hGap : HasProgram gap := sub (programWidth_hasProgram (argument 2) (argument 3)) (argument 2)
  have hAddress : HasProgram address := add hOffset (add (add (argument 2) (argument 5)) hGap)
  refine NativeDynamicWireList.wireList_polytime pipelineArgs (argument (k := 5) 4)
    (fun d => reportWire (d.layout A)) address hAddress (fun d i => ?_)
  change d.compilerWidth A + (d.data + i.val + (NativeProgramCode.width d.data d.gates - d.data)) =
    d.compilerWidth A + (if d.data + i.val < d.data then d.data + i.val
      else d.data + i.val + (NativeProgramCode.width d.data d.gates - d.data))
  rw [if_neg (by omega)]

/-- The complete padded Eval round has the published prover encoding, including
its fixed input bank, persistent width, native circuit, and ordered report bank. -/
theorem pipelineProver_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = (d.prover A).encode := by
  obtain ⟨ins, hIn, hi⟩ := cvqcPrivate1_pipelineInput_polytime A
  obtain ⟨outs, hOut, ho⟩ := pipelineOutput_polytime A
  obtain ⟨code, hCode, hc⟩ := pipelineCircuit_polytime A
  have hCompiler := compilerWidth_hasProgram A (argument (k := 5) 0) (argument (k := 5) 1)
  have hInterp := width_hasProgram (argument (k := 5) 2) (argument (k := 5) 3) (argument (k := 5) 4)
  obtain ⟨size, hSize, hSizeSpec⟩ := add hCompiler hInterp
  let round := fun w => tup [ins w, code w, outs w]
  have hRound : PolyTimeComputable round := by
    have h := tuple_polytime [ins, code, outs] (by
      intro f hf
      simp at hf
      rcases hf with rfl | rfl | rfl
      · exact hIn
      · exact hCode
      · exact hOut)
    exact h
  refine ⟨fun w => tup [size w, selfDelim (round w)], hSize.tup2 (StringTransducers.selfDelim_polytime.comp hRound),
    fun d => ?_⟩
  simp [round, PipelineBounds.prover, PipelineBounds.roundStep, Prover.encode, hSizeSpec, hi, ho, hc]
  simp [pipelineArgs, PipelineBounds.width, tup]

/-- Computable padded bounds supply an actual QPT family under the published
round interface for the complete coherent Eval pipeline. -/
theorem pipelineProver_qpt (family : ℕ → TargetCircuit → PipelineBounds)
    (hFamily : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = input (pipelineArgs (family lam C))) :
    IsQPTProver (fun lam C => (family lam C).prover A) := by
  obtain ⟨bounds, hBounds, hb⟩ := hFamily
  obtain ⟨prover, hProver, hp⟩ := pipelineProver_polytime A
  refine ⟨fun lam C => PipelineBounds.prover_valid A (family lam C),
    prover ∘ bounds, hProver.comp hBounds, fun lam C => ?_⟩
  simp [hb, hp]

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedPipelineRound


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing UnaryTupleArithmetic HonestSourceEval NativeRoundSerializer BoundedStackExecution
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- An Eval round shares the old data core. Its classical compiler,
program records, readout wires and all scratch use a fresh interval. -/
structure SharedPipelinePlacement where
  bounds : PipelineBounds
  ambient : ℕ
  fresh : ℕ
  afterData : bounds.data ≤ fresh
  fits : fresh+(bounds.width A-bounds.data) ≤ ambient

private theorem PipelineBounds.cvqcPrivate2_sharedDataFits (d : PipelineBounds) :
    d.compilerWidth A+d.data ≤ d.width A := by
  change d.compilerWidth A+d.data ≤ d.compilerWidth A+
    (NativeProgramCode.width d.data d.gates + (NativeProgrammableReadout.width d.data d.reports-d.data))
  have h := Nat.le_add_right (NativeProgramCode.width d.data d.gates)
    (NativeProgrammableReadout.width d.data d.reports-d.data)
  have hb : d.data ≤ NativeProgramCode.width d.data d.gates := by
    change d.data ≤ d.data+d.gates*NativeProgramCode.recordWidth d.data+NativeProgramCode.recordWidth d.data+5
    omega
  exact Nat.add_le_add_left (hb.trans h) _

/-- Place the pipeline's middle data register on the original core prefix
and preserve the order of both remaining parts in the fresh interval. -/
def SharedPipelinePlacement.wires (R : SharedPipelinePlacement A) : Fin (R.bounds.width A) ↪ Fin R.ambient where
  toFun i := ⟨if i.val < R.bounds.compilerWidth A then R.fresh+i.val
    else if i.val < R.bounds.compilerWidth A+R.bounds.data then i.val-R.bounds.compilerWidth A
    else R.fresh+(i.val-R.bounds.data),by
    have h1 := R.bounds.cvqcPrivate2_sharedDataFits A
    have h2 := R.fits
    have h3 := R.afterData
    have h4 := i.isLt
    split
    · omega
    · split <;> omega⟩
  inj' := by
    intro i j he
    apply Fin.ext
    have h := congrArg Fin.val he
    change (if i.val < R.bounds.compilerWidth A then R.fresh+i.val
      else if i.val < R.bounds.compilerWidth A+R.bounds.data then i.val-R.bounds.compilerWidth A else R.fresh+(i.val-R.bounds.data)) =
      (if j.val < R.bounds.compilerWidth A then R.fresh+j.val
        else if j.val < R.bounds.compilerWidth A+R.bounds.data then j.val-R.bounds.compilerWidth A else R.fresh+(j.val-R.bounds.data)) at h
    have hAfter := R.afterData
    split_ifs at h <;> omega

/-- The dynamic Eval round acts on the input core wires at their original
addresses, with no copy of the unknown quantum data. -/
theorem SharedPipelinePlacement.dataWire_val (R : SharedPipelinePlacement A) (i : Fin R.bounds.data) :
    (R.wires A (dataWire (R.bounds.layout A) i)).val = i.val := by
  let c := R.bounds.compilerWidth A
  have hi : (dataWire (R.bounds.layout A) i).val = c+i.val := rfl
  change (if (dataWire (R.bounds.layout A) i).val < c then R.fresh+(dataWire (R.bounds.layout A) i).val
    else if (dataWire (R.bounds.layout A) i).val < c+R.bounds.data then (dataWire (R.bounds.layout A) i).val-c
    else R.fresh+((dataWire (R.bounds.layout A) i).val-R.bounds.data)) = i.val
  rw [hi,if_neg (by omega),if_pos (Nat.add_lt_add_left i.isLt c),Nat.add_sub_cancel_left]

noncomputable def SharedPipelinePlacement.step (R : SharedPipelinePlacement A) : RoundStep R.ambient :=
  remapStep (R.wires A) (R.bounds.roundStep A)

private theorem cvqcPrivate2_remapStep_valid {n m : ℕ} (e : Fin n ↪ Fin m) (s : RoundStep n) (hi : s.inW.Nodup) (ho : s.outW.Nodup) :
    let t := remapStep e s
    t.inW.Nodup ∧ t.outW.Nodup ∧ ∀ l ∈ t.circ,LayerOk l :=
  ⟨hi.map e.injective,ho.map e.injective,singletonLayers_layerOk _⟩

theorem SharedPipelinePlacement.step_valid (R : SharedPipelinePlacement A) :
    let s := R.step A
    s.inW.Nodup ∧ s.outW.Nodup ∧ ∀ l ∈ s.circ,LayerOk l := by
  intro s
  let d := R.bounds
  let t := d.roundStep A
  have hi : t.inW.Nodup := List.nodup_ofFn_ofInjective (d.inputWire A).injective
  have ho : t.outW.Nodup := List.nodup_ofFn_ofInjective (reportWire (d.layout A)).injective
  exact cvqcPrivate2_remapStep_valid (R.wires A) t hi ho

def SharedPipelinePlacement.args (R : SharedPipelinePlacement A) : Fin 6 → ℕ :=
  ![R.bounds.cap,R.bounds.time,R.bounds.data,R.bounds.gates,R.bounds.reports,R.fresh]

private theorem cvqcPrivate2_sharedPipelineAddress_program : HasProgram (fun a : Fin 7 → ℕ =>
    let c := Padded.width A (a 0) (a 1)
    if a 6 < c then a 5+a 6
    else if a 6 < c+a 2 then a 6-c
    else a 5+(a 6-a 2)) := by
  have hC := compilerWidth_hasProgram A (argument (0 : Fin 7)) (argument 1)
  exact ifLt (argument 6) hC (add (argument 5) (argument 6))
    (ifLt (argument 6) (add hC (argument 2)) (sub (argument 6) hC) (add (argument 5) (sub (argument 6) (argument 2))))

/-- Serialize a dynamic embedded Eval round from the public bounds of
its preserved data bank and its disjoint private workspace. -/
theorem sharedPipelineRound_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ R : SharedPipelinePlacement A,
      f (input (R.args A)) = roundCode (R.step A) := by
  have hC := compilerWidth_hasProgram A (argument (0 : Fin 6)) (argument 1)
  have hCount := add hC (width_hasProgram (argument 2) (argument 3) (argument 4))
  obtain ⟨wires,hWires,hw⟩ := NativeDynamicWireList.wireList_polytime (SharedPipelinePlacement.args A) hCount
    (fun R => R.wires A) _ (cvqcPrivate2_sharedPipelineAddress_program A) (fun _ _ => rfl)
  obtain ⟨pipeline,hPipeline,hp⟩ := pipelineProver_polytime A
  let initial (i : Fin 5) (a : Fin 6 → ℕ) := a (i.castLE (by decide : 5 ≤ 6))
  obtain ⟨headArgs,hHeadArgs,hx⟩ := repack_polytime initial (fun i => argument (i.castLE (by decide)))
  obtain ⟨rounds,hRounds,hr⟩ := tupField_polytime (1 : Fin 2)
  obtain ⟨only,hOnly,ho⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨remap,hRemap,he⟩ := remapRoundCode_polytime
  let code := only ∘ rounds ∘ pipeline ∘ headArgs
  have hCode : PolyTimeComputable code := hOnly.comp (hRounds.comp (hPipeline.comp hHeadArgs))
  refine ⟨fun w => remap (tup [wires w,code w]),hRemap.comp (hWires.tup2 hCode),?_⟩
  intro R
  let d := R.bounds
  let w := input (R.args A)
  let step := roundCode (d.roundStep A)
  have hFields : (fun i => initial i (R.args A)) = pipelineArgs d := by
    funext i
    fin_cases i <;> rfl
  have hWidth : headArgs w = input (pipelineArgs d) := (hx (R.args A)).trans (congrArg input hFields)
  have hEncode : (d.prover A).encode = tup [unary (d.width A),tup [step]] := rfl
  have hStep : code w = step := by
    change only (rounds (pipeline (headArgs w))) = _
    rw [hWidth,hp,hEncode,show rounds (tup [unary (d.width A),tup [step]]) = tup [step] from hr ![unary (d.width A),tup [step]]]
    have hOne : tup [step] = tup [] ++ selfDelim step ++ [] := by simp [tup]
    rw [hOne]
    exact ho [] rfl step []
  change remap (tup [wires w,code w]) = _
  rw [show wires w = wireList (List.ofFn (R.wires A)) from hw R,hStep,he]
  rfl

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedPipelineSchedule


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing UnaryTupleArithmetic HonestSourceEval NativeRoundSerializer BoundedStackExecution
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- Appending scratch space leaves the original round's wire addresses
and simultaneous gate layers in their original order. -/
def widenPipelinePrefixStep {n ambient : ℕ} (hle : n ≤ ambient) (s : RoundStep n) : RoundStep ambient :=
  let e := Fin.castLEEmb hle
  ⟨s.inW.map e,Steane.embedCircuit e s.circ,s.outW.map e⟩

private theorem cvqcPrivate3_widenPipelinePrefixStep_code {n ambient : ℕ} (hle : n ≤ ambient) (s : RoundStep n) :
    roundCode (widenPipelinePrefixStep hle s) = roundCode s := by
  let e := Fin.castLEEmb hle
  have hW (xs : List (Fin n)) : wireList (xs.map e) = wireList xs := by
    simp only [wireList,List.map_map,Function.comp_def]
    rfl
  have hg (g : Instr n) : encInstr (Steane.embedInstr e g) = encInstr g := by cases g <;> rfl
  have hg' (l : List (Instr n)) : (l.map (Steane.embedInstr e)).map encInstr = l.map encInstr := by
    rw [List.map_map]
    exact List.map_congr_left fun g _ => hg g
  have hc : encCirc (Steane.embedCircuit e s.circ) = encCirc s.circ := by
    simp only [Steane.embedCircuit,encCirc,List.map_map,Function.comp_def]
    exact congrArg encStr (List.map_congr_left fun l _ => congrArg encStr (hg' l))
  change tup [wireList (s.inW.map e),encCirc (Steane.embedCircuit e s.circ),wireList (s.outW.map e)] = _
  rw [hW,hc,hW]
  rfl

/-- Every scheduled Eval round reuses the original data core and appends
only its private scratch, with no overlap with earlier rounds. -/
noncomputable def sharedPipelineAt (P : Prover) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ)
    (i : Fin rounds) : SharedPipelinePlacement A where
  bounds := d
  ambient := P.n+rounds*(d.width A-d.data)
  fresh := P.n+i.val*(d.width A-d.data)
  afterData := by rw [hData]; omega
  fits := by
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _

noncomputable def appendSharedPipeline (P : Prover) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ) : Prover where
  n := P.n+rounds*(d.width A-d.data)
  steps := P.steps.map (widenPipelinePrefixStep (Nat.le_add_right ..)) ++
    List.ofFn (fun i => (sharedPipelineAt A P d hData rounds i).step A)

theorem appendSharedPipeline_rounds (P : Prover) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ) :
    (appendSharedPipeline A P d hData rounds).steps.length = P.steps.length+rounds := by
  let ts : List (RoundStep (P.n+rounds*(d.width A-d.data))) :=
    List.ofFn (fun i : Fin rounds => (sharedPipelineAt A P d hData rounds i).step A)
  change ((P.steps.map (widenPipelinePrefixStep (Nat.le_add_right ..)))++ts).length = _
  rw [List.length_append,List.length_map,show ts.length = rounds from List.length_ofFn]

theorem appendSharedPipeline_valid (P : Prover) (hP : P.Valid) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ) :
    (appendSharedPipeline A P d hData rounds).Valid := by
  intro s hs
  obtain h | h := List.mem_append.mp hs
  · obtain ⟨old,ho,rfl⟩ := List.mem_map.mp h
    obtain ⟨hi,hout,hl⟩ := hP old ho
    let e := Fin.castLEEmb (Nat.le_add_right P.n (rounds*(d.width A-d.data)))
    exact ⟨hi.map e.injective,hout.map e.injective,NativeRoutedLookup.embedCircuit_valid e old.circ hl⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show s ∈ List.ofFn _ from h)
    exact (sharedPipelineAt A P d hData rounds i).step_valid A

/-- The common public sizes of the repeated authenticated Eval rounds. -/
def appendPipelineArgs (d : PipelineBounds) (rounds : ℕ) : Fin 6 → ℕ :=
  ![d.cap,d.time,d.data,d.gates,d.reports,rounds]

private theorem cvqcPrivate3_pipelineWorkspace_program {k : ℕ} (cap time data gates reports : (Fin k → ℕ) → ℕ)
    (hCap : HasProgram cap) (hTime : HasProgram time) (hData : HasProgram data) (hGates : HasProgram gates)
    (hReports : HasProgram reports) :
    HasProgram (fun a : Fin k → ℕ => Padded.width A (cap a) (time a)+width (data a) (gates a) (reports a)-data a) :=
  sub (add (compilerWidth_hasProgram A hCap hTime) (width_hasProgram hData hGates hReports)) hData

private theorem cvqcPrivate3_sharedPipelineTail_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (P : Prover) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ),
      f (input (appendPipelineArgs d rounds)) =
        tup (List.ofFn fun i => roundCode ((sharedPipelineAt A P d hData rounds i).step A)) := by
  obtain ⟨step,hStep,hs⟩ := sharedPipelineRound_polytime A
  let fresh (a : Fin 7 → ℕ) := a 2+a 6*(Padded.width A (a 0) (a 1)+width (a 2) (a 3) (a 4)-a 2)
  have hScratch := cvqcPrivate3_pipelineWorkspace_program A (fun a : Fin 7 → ℕ => a 0) (fun a => a 1) (fun a => a 2)
    (fun a => a 3) (fun a => a 4) (argument 0) (argument 1) (argument 2) (argument 3) (argument 4)
  have hFresh : HasProgram fresh := add (argument 2) (mul (argument 6) hScratch)
  let fields : Fin 6 → (Fin 7 → ℕ) → ℕ := ![fun a => a 0,fun a => a 1,fun a => a 2,fun a => a 3,fun a => a 4,fresh]
  have hFields (i : Fin 6) : HasProgram (fields i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
    · exact argument 3
    · exact argument 4
    · exact hFresh
  obtain ⟨pack,hPack,hp⟩ := repack_polytime fields hFields
  let emit := selfDelim ∘ step ∘ pack
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hStep.comp hPack)
  obtain ⟨f,hf,h⟩ := NativeTemplateStream.indexedTupleRows_polytime hEmit (argument (5 : Fin 6))
  refine ⟨f,hf,?_⟩
  intro P d hData rounds
  let a := appendPipelineArgs d rounds
  let code (i : Fin rounds) := roundCode ((sharedPipelineAt A P d hData rounds i).step A)
  have hAt (i : Fin rounds) : emit (input (Fin.snoc a i.val)) = selfDelim (code i) := by
    let R := sharedPipelineAt A P d hData rounds i
    have hArgs : (fun j => fields j (Fin.snoc a i.val)) = R.args A := by
      funext j
      fin_cases j
      all_goals simp only [fields,a,appendPipelineArgs,SharedPipelinePlacement.args,R,sharedPipelineAt]
      all_goals try rfl
      change d.data+i.val*(d.width A-d.data) = P.n+i.val*(d.width A-d.data)
      rw [hData]
    change selfDelim (step (pack (input (Fin.snoc a i.val)))) = _
    rw [hp,hArgs,hs]
  change f (input a) = tup (List.ofFn code)
  rw [h,show a 5 = rounds from rfl,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange rounds).flatMap (fun i => emit (input (Fin.snoc a i.val))) = _
  rw [List.flatMap_congr (fun i _ => hAt i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

/-- Compile the widened original prover and every additional Eval round
uniformly, appending a fresh interpreter interval for each round. -/
theorem appendSharedPipeline_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (P : Prover) (d : PipelineBounds) (hData : d.data = P.n) (rounds : ℕ),
      f (tup [P.encode,input (appendPipelineArgs d rounds)]) = (appendSharedPipeline A P d hData rounds).encode := by
  obtain ⟨tail,hTail,ht⟩ := cvqcPrivate3_sharedPipelineTail_polytime A
  have hWork := cvqcPrivate3_pipelineWorkspace_program A (fun a : Fin 6 → ℕ => a 0) (fun a => a 1) (fun a => a 2)
    (fun a => a 3) (fun a => a 4) (argument 0) (argument 1) (argument 2) (argument 3) (argument 4)
  obtain ⟨size,hSize,hn⟩ := add (argument (2 : Fin 6)) (mul (argument 5) hWork)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let old := field 1 ∘ field 0
  have hOld : PolyTimeComputable old := (hField 1).comp (hField 0)
  let payload (w : Str) := old w ++ tail (field 1 w)
  have hPayload : PolyTimeComputable payload := hOld.append (hTail.comp (hField 1))
  refine ⟨fun w => tup [size (field 1 w),payload w],(hSize.comp (hField 1)).tup2 hPayload,?_⟩
  intro P d hData rounds
  let params := input (appendPipelineArgs d rounds)
  let w := tup [P.encode,params]
  let original := tup (P.steps.map roundCode)
  let new : List (RoundStep (P.n+rounds*(d.width A-d.data))) :=
    List.ofFn fun i : Fin rounds => (sharedPipelineAt A P d hData rounds i).step A
  have h0 : field 0 w = P.encode := hF 0 ![P.encode,params]
  have h1 : field 1 w = params := hF 1 ![P.encode,params]
  have hOriginal : old w = original := by
    change field 1 (field 0 w) = _
    rw [h0]
    exact hF 1 ![unary P.n,original]
  have hN : size (field 1 w) = unary (appendSharedPipeline A P d hData rounds).n := by
    rw [h1,show params = input (appendPipelineArgs d rounds) from rfl,hn]
    change unary (d.data+rounds*(d.width A-d.data)) = unary (P.n+rounds*(d.width A-d.data))
    rw [hData]
  have hTailCode : tail (field 1 w) = tup (new.map roundCode) := by
    rw [h1,show params = input (appendPipelineArgs d rounds) from rfl,ht P d hData rounds]
    let stepAt (i : Fin rounds) : RoundStep (P.n+rounds*(d.width A-d.data)) :=
      (sharedPipelineAt A P d hData rounds i).step A
    change tup (List.ofFn (roundCode ∘ stepAt)) = tup ((List.ofFn stepAt).map roundCode)
    rw [List.map_ofFn]
  have hPayloadEq : payload w = tup ((appendSharedPipeline A P d hData rounds).steps.map roundCode) := by
    change old w ++ tail (field 1 w) = tup (((P.steps.map (widenPipelinePrefixStep (Nat.le_add_right ..)))++new).map roundCode)
    rw [hOriginal,hTailCode,List.map_append,List.map_map]
    have hSame : P.steps.map (roundCode ∘ widenPipelinePrefixStep (Nat.le_add_right P.n (rounds*(d.width A-d.data)))) =
        P.steps.map roundCode := List.map_congr_left fun s _ => cvqcPrivate3_widenPipelinePrefixStep_code _ s
    rw [hSame]
    simp only [original,tup,List.flatMap_append]
  change tup [size (field 1 w),payload w] = _
  rw [hN,hPayloadEq]
  rfl

/-- A uniformly prescribed authenticated horizon and uniformly computed
interpreter bounds extend any already implemented honest QPT front. -/
theorem appendSharedPipeline_qpt (P : ℕ → TargetCircuit → Prover) (hP : IsQPTProver P)
    (bounds : ℕ → TargetCircuit → PipelineBounds) (rounds : ℕ → TargetCircuit → ℕ)
    (hData : ∀ lam C, (bounds lam C).data = (P lam C).n)
    (hBounds : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = input (appendPipelineArgs (bounds lam C) (rounds lam C))) :
    IsQPTProver (fun lam C => appendSharedPipeline A (P lam C) (bounds lam C) (hData lam C) (rounds lam C)) := by
  obtain ⟨valid,encode,hEncode,he⟩ := hP
  obtain ⟨param,hParam,hp⟩ := hBounds
  obtain ⟨append,hAppend,ha⟩ := appendSharedPipeline_polytime A
  refine ⟨fun lam C => appendSharedPipeline_valid A (P lam C) (valid lam C) _ _ _,
    fun w => append (tup [encode w,param w]),hAppend.comp (hEncode.tup2 hParam),?_⟩
  intro lam C
  change append (tup [encode (commonInput lam C),param (commonInput lam C)]) = _
  rw [he,hp,ha (P lam C) (bounds lam C) (hData lam C)]

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedPipelineInput


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeProgramEncoding
open NativeRoundSerializer NativeFixedTranscript BoundedStackExecution

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The verifier sends the two encoded Eval fields. The padded machine
extracts both fields and writes their concatenation for the native loader. -/
theorem evalProgramDecoder_exists : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n gates reports E hFit) = rawEvalProgram n gates reports E hFit := by
  obtain ⟨gate,hGate,he⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨report,hReport,hr⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨fun w => gate w ++ report w,hGate.append hReport,?_⟩
  intro n gates reports E hFit
  let g := gateProgram (evalWord E hFit) gates
  let r := readoutProgram (E.outW.map (Fin.castLEEmb hFit)) reports
  change gate (tup (List.ofFn (![g,r] : Fin 2 → Str))) ++ report (tup (List.ofFn (![g,r] : Fin 2 → Str))) = g++r
  rw [he,hr]
  rfl

/-- The physical verifier message length follows from the public record counts
and includes both self-delimiting fields. -/
theorem evalProgram_inputLength (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n) :
    (evalProgram n gates reports E hFit).length = 2*(gates*NativeProgramCode.recordWidth n + reports*n)+2 := by
  simp only [evalProgram,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
    selfDelim_length,gateProgram_ofFn,readoutProgram_ofFn,List.length_ofFn]
  omega

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

noncomputable section

/-- The shared data is the original leading bank. -/
def SharedPipelinePlacement.core (R : SharedPipelinePlacement A) : Fin R.bounds.data ↪ Fin R.ambient :=
  Fin.castLEEmb (R.afterData.trans (Nat.le_trans (Nat.le_add_right ..) R.fits))

theorem SharedPipelinePlacement.dataWire_eq_core (R : SharedPipelinePlacement A) :
    (dataWire (R.bounds.layout A)).trans (R.wires A) = R.core A := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  exact R.dataWire_val A i

/-- In the placed interpreter, every position outside its preserved data
register falls in the current round's allocated workspace interval. -/
theorem SharedPipelinePlacement.workspace_bounds (R : SharedPipelinePlacement A) (i : Fin (R.bounds.width A))
    (hi : i ∉ Set.range (dataWire (R.bounds.layout A))) :
    R.fresh ≤ (R.wires A i).val ∧ (R.wires A i).val < R.fresh+(R.bounds.width A-R.bounds.data) := by
  let d := R.bounds
  let c := d.compilerWidth A
  have hOutside : ¬(c ≤ i.val ∧ i.val < c+d.data) := by
    rintro ⟨hl,hr⟩
    have hInd : i.val-c < d.data := by omega
    exact hi ⟨⟨i.val-c,hInd⟩,Fin.ext (by change c+(i.val-c) = i.val; omega)⟩
  have hFit : c+d.data ≤ d.width A := by
    have he : d.data ≤ d.evalWidth := by
      change d.data ≤ NativeProgramCode.width d.data d.gates + (NativeProgrammableReadout.width d.data d.reports - d.data)
      change d.data ≤ d.data+d.gates*NativeProgramCode.recordWidth d.data+NativeProgramCode.recordWidth d.data+5+_
      omega
    exact Nat.add_le_add_left he _
  have hI : i.val < d.width A := i.isLt
  change R.fresh ≤ (if i.val < c then R.fresh+i.val else if i.val < c+d.data then i.val-c
    else R.fresh+(i.val-d.data)) ∧ (if i.val < c then R.fresh+i.val else if i.val < c+d.data then i.val-c
    else R.fresh+(i.val-d.data)) < R.fresh+(d.width A-d.data)
  by_cases hc : i.val < c
  · rw [if_pos hc]
    omega
  · have hb : ¬i.val < c+d.data := fun h => hOutside ⟨Nat.le_of_not_gt hc,h⟩
    rw [if_neg hc,if_neg hb]
    omega

/-- Execute a native round in its exact ordered embedding. The original
amplitudes outside that embedding remain as spectator coordinates in each
conditional raw-report branch. -/
theorem rawResponse_remapStep_apply {n ambient : ℕ} (e : Fin n ↪ Fin ambient) (s : RoundStep n)
    (msg raw : Str) (ψ : QState ambient) (x : Qubits ambient) :
    rawResponse (some (remapStep e s)) msg raw ψ x =
      rawResponse (some s) msg raw (fun y => ψ (Steane.replaceBits e x y)) (x ∘ e) := by
  let moved := remapStep e s
  have hRead : moved.outW.map x = s.outW.map (x ∘ e) := List.map_map ..
  have hCircuit : runLayered moved.circ (loadX moved.inW (padEnc msg) ψ) x =
      runLayered s.circ (loadX s.inW (padEnc msg) (fun y => ψ (Steane.replaceBits e x y))) (x ∘ e) := by
    dsimp only [moved,remapStep]
    rw [singletonLayers_run,Steane.runEmbedded_apply,loadX_embedded]
  change (if moved.outW.map x = raw then runLayered moved.circ (loadX moved.inW (padEnc msg) ψ) x else 0) = _
  rw [hRead,hCircuit]
  rfl

/-- At each literal suffix index the appended prover executes that exact
embedded pipeline round. -/
theorem appendSharedPipeline_step_at (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (i : Fin rounds) :
    (appendSharedPipeline A P d hData rounds).steps[P.steps.length+i.val]? =
      some ((sharedPipelineAt A P d hData rounds i).step A) := by
  let before := P.steps.map (widenPipelinePrefixStep (Nat.le_add_right P.n (rounds*(d.width A-d.data))))
  let tail (j : Fin rounds) : RoundStep (P.n+rounds*(d.width A-d.data)) := (sharedPipelineAt A P d hData rounds j).step A
  have hLen : before.length = P.steps.length := List.length_map _
  have hOf : (List.ofFn tail)[i.val]? = some (tail i) := by
    rw [List.getElem?_ofFn,dif_pos i.isLt]
  change (before ++ List.ofFn tail)[P.steps.length+i.val]? = _
  rw [List.getElem?_append_right (by rw [hLen]; omega),hLen,Nat.add_sub_cancel_left]
  exact hOf

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDisclosureRound


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer HonestSourceEval

/-- The disclosure transmits the identities of the selected preparation
copies. It does not change the honest prover's quantum state and has
an empty honest reply. -/
def Prover.appendDisclosure (P : Prover) : Prover :=
  ⟨P.n,P.steps ++ [⟨[],[],[]⟩]⟩

@[simp] theorem Prover.appendDisclosure_rounds (P : Prover) :
    P.appendDisclosure.steps.length = P.steps.length+1 := by simp [Prover.appendDisclosure]

theorem Prover.appendDisclosure_valid (P : Prover) (hP : P.Valid) : P.appendDisclosure.Valid := by
  intro s hs
  obtain h | h := List.mem_append.mp hs
  · exact hP s h
  · have he : s = ⟨[],[],[]⟩ := List.mem_singleton.mp h
    rw [he]
    simp

/-- Append the public disclosure round to an arbitrary uniform
preparation prover without changing its quantum register. -/
theorem Prover.appendDisclosure_qpt (P : ℕ → TargetCircuit → Prover) (hP : IsQPTProver P) :
    IsQPTProver (fun lam C => (P lam C).appendDisclosure) := by
  obtain ⟨hValid,encode,hEncode,he⟩ := hP
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let code := selfDelim (roundCode (⟨[],[],[]⟩ : RoundStep 0))
  let suffix := StringTransducers.rewriteBits code [] (fun _ => [])
  have hSuffix : PolyTimeComputable suffix := StringTransducers.rewriteBits_polytime ..
  let grow (w : Str) := tup [field 0 w,field 1 w ++ suffix w]
  have hGrow : PolyTimeComputable grow := (hField 0).tup2 ((hField 1).append hSuffix)
  refine ⟨fun lam C => (P lam C).appendDisclosure_valid (hValid lam C),grow ∘ encode,hGrow.comp hEncode,?_⟩
  intro lam C
  let base := P lam C
  let body := tup (base.steps.map roundCode)
  let w := base.encode
  have h0 : field 0 w = unary base.n := hF 0 ![unary base.n,body]
  have h1 : field 1 w = body := hF 1 ![unary base.n,body]
  have hSuffix' : suffix w = code := by
    have h : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [suffix,StringTransducers.rewriteBits,h,List.append_nil]
  change grow (encode (commonInput lam C)) = _
  rw [he]
  change tup [field 0 w,field 1 w ++ suffix w] = _
  rw [h0,h1,hSuffix']
  have hCode : code = selfDelim (roundCode (⟨[],[],[]⟩ : RoundStep base.n)) := rfl
  rw [hCode]
  change tup [unary base.n,body ++ selfDelim (roundCode (⟨[],[],[]⟩ : RoundStep base.n))] =
    tup [unary base.n,tup ((base.steps ++ [(⟨[],[],[]⟩ : RoundStep base.n)]).map roundCode)]
  simp only [List.map_append,List.map_cons,List.map_nil,body,tup,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveProgramRound


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7600

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate
open NativePacket (coreWire packetWire withPacket)
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- Read the padded output of a reversible callback as a prover message.
The original input slots, including repeated destinations, are left in
their submitted order. -/
noncomputable def adaptiveProgramBank {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) : MessageBank s.inW.length tape where
  input := ((Fin.castLEEmb hSize).trans (Padded.outputWire M.toTM2ComputableAux cap t)).trans L.work
  scratch := scratch
  apart := by
    intro i j h
    exact hOff j ⟨_,h⟩

/-- Run one classical callback on the protected prior report tape, then
run and record the actual quantum response on the original core. -/
noncomputable def adaptiveProgramRound {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) : Layered (n+tape+s.outW.length) :=
  let prepare := Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w)
  Steane.embedCircuit (coreWire (n+tape) s.outW.length) prepare ++
    runtimeRecord s (adaptiveProgramBank M s cap t L scratch hSize hOff)

/-- In every original raw-reply fiber, the compiled callback and the
quantum step implement the literal projected response. The challenge,
protected history and loader scratch are preserved outside the
callback's new work box. -/
theorem adaptiveProgramRound_fiber {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work)
    (a : Qubits tape) (ψ : QState n) (hZero : ∀ j, a (L.work j) = false)
    (hScratch : ∀ j, a (scratch j) = false)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) :
    let msg := f (instantiate (a ∘ L.source) w)
    ∃ b : Qubits tape,
      (∀ j, j ∉ Set.range L.work → b j = a j) ∧
      (∀ j, b (L.source j) = a (L.source j)) ∧
      ∀ x : Qubits (n+tape+s.outW.length),
        let report := x ∘ packetWire (n+tape) s.outW.length
        let core := x ∘ coreWire (n+tape) s.outW.length
        runLayered (adaptiveProgramRound M s cap t L w scratch hSize hOff) (withPacket (withPacket ψ a) (fun _ => false)) x =
          withPacket (response (some s) msg ψ report) b core := by
  intro msg
  obtain ⟨z,hProg,hOut⟩ := programCircuit_basis M cap t L w a hZero hTime hCap
  let b := Steane.replaceBits L.work a z
  have hFixed (j : Fin tape) (hj : j ∉ Set.range L.work) : b j = a j :=
    Steane.replaceBits_outside L.work a z j hj
  have hRead (j : Fin width) : b (L.source j) = a (L.source j) :=
    hFixed _ (fun ⟨k,hk⟩ => L.disjoint j k hk.symm)
  refine ⟨b,hFixed,hRead,?_⟩
  let bank := adaptiveProgramBank M s cap t L scratch hSize hOff
  have hReady (i : Fin s.inW.length) : b (bank.input i) = (padEnc msg).getD i.val false := by
    let wire := Padded.outputWire M.toTM2ComputableAux cap t (Fin.castLEEmb hSize i)
    change b (L.work wire) = _
    rw [show b (L.work wire) = z wire from Steane.replaceBits_inside L.work a z wire]
    exact congrFun hOut (Fin.castLEEmb hSize i)
  have hClean (j : Fin (s.inW.length+4)) : b (bank.scratch j) = false :=
    (hFixed _ (hOff j)).trans (hScratch j)
  intro x report core
  have hCompute : runLayered (Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w))
      (withPacket ψ a) = withPacket ψ b :=
    NativePacket.withPacket_compute _ a b hProg ψ
  have hAppend {m : ℕ} (u v : Layered m) (state : QState m) :
      runLayered (u++v) state = runLayered v (runLayered u state) := List.foldl_append
  simp only [adaptiveProgramRound,hAppend]
  rw [NativePacket.withPacket_embed,hCompute]
  exact runtimeRecord_fiber s bank msg b ψ hReady hClean x

/-- The callback's physical instruction count adds to the original
response and report-copy costs. -/
theorem adaptiveProgramRound_numInstr_le {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) :
    numInstr (adaptiveProgramRound M s cap t L w scratch hSize hOff) ≤
      4*cap + numInstr (Padded.circuit M.toTM2ComputableAux cap t) +
        (s.inW.length*(3+35*(126*(s.inW.length+1)+92)) + numInstr s.circ + s.outW.length) := by
  have hAdd {m : ℕ} (left right : Layered m) : numInstr (left++right) = numInstr left+numInstr right := by
    simp [numInstr]
  simp only [adaptiveProgramRound,hAdd,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (programCircuit_numInstr_le M cap t L w) (runtimeRecord_numInstr_le s _)

/-- Combining the reversible callback with the original response and
the fresh report copy yields a valid native word. -/
theorem adaptiveProgramRound_valid {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) :
    ∀ l ∈ adaptiveProgramRound M s cap t L w scratch hSize hOff, LayerOk l := by
  intro l hl
  unfold adaptiveProgramRound runtimeRecord at hl
  rw [List.mem_append,List.mem_append] at hl
  rcases hl with h | h | h
  · exact NativeRoutedLookup.embedCircuit_valid _ _
      (NativeRoutedLookup.embedCircuit_valid _ _ (programCircuit_valid M cap t L w)) _ h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (runtimeResponse_valid s _) _ h
  · change l ∈ NativeWireGather.circuit _ at h
    exact NativeWireGather.circuit_valid _ _ h

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveReportTape


set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

private theorem cvqcPrivate7_packet_ne_core (n tape : ℕ) (i : Fin tape) (j : Fin n) :
    packetWire n tape i ≠ coreWire n tape j := by
  intro he
  have h := congrArg Fin.val he
  change n+i.val = j.val at h
  have hj := j.isLt
  omega

/-- Copy each original measured wire, with repetitions, to its own
location in the external report tape. -/
def reportIntoTapeLayout {n tape : ℕ} (out : List (Fin n)) (dst : Fin out.length ↪ Fin tape) :
    NativeWireGather.Layout (n+tape) n out.length where
  input := coreWire n tape
  output := dst.trans (packetWire n tape)
  disjoint i j := (cvqcPrivate7_packet_ne_core n tape (dst j) i).symm
  route j := some (out.get j)

/-- The new report bank contains the actual raw projection. All other
classical bits and the core coordinates use their original locations. -/
theorem reportIntoTape_fiber {n tape : ℕ} (out : List (Fin n)) (dst : Fin out.length ↪ Fin tape)
    (ψ : QState n) (old : Qubits tape) (hZero : ∀ j, old (dst j) = false) (x : Qubits (n+tape)) :
    let raw := (x ∘ packetWire n tape) ∘ dst
    runLayered (NativeWireGather.circuit (reportIntoTapeLayout out dst)) (withPacket ψ old) x =
      withPacket (project out raw ψ) (Steane.replaceBits dst old raw) x := by
  intro raw
  let G := reportIntoTapeLayout out dst
  let y := NativeWireGather.gatherBasis G x
  let core := x ∘ coreWire n tape
  let current := x ∘ packetWire n tape
  let isMatch : Prop := ∀ j : Fin out.length, core (out.get j) = raw j
  have hCore : y ∘ coreWire n tape = core := by
    funext i
    exact NativeWireGather.gatherBasis_input G x i
  have hAt (j : Fin out.length) : (y ∘ packetWire n tape) (dst j) = xor (raw j) (core (out.get j)) :=
    NativeWireGather.gatherBasis_output G x j
  have hOff (j : Fin tape) (hj : j ∉ Set.range dst) : (y ∘ packetWire n tape) j = current j :=
    NativeWireGather.gatherBasis_outside G x _ (fun ⟨i,he⟩ => hj ⟨i,(packetWire n tape).injective he⟩)
  have hXor (a b : Bool) : xor a b = false ↔ b = a := by cases a <;> cases b <;> decide
  have hCondition : (y ∘ packetWire n tape = old) ↔ isMatch ∧ current = Steane.replaceBits dst old raw := by
    constructor
    · intro hTape
      constructor
      · intro j
        apply (hXor _ _).mp
        rw [← hAt,hTape,hZero]
      · funext j
        by_cases hj : j ∈ Set.range dst
        · obtain ⟨i,rfl⟩ := hj
          exact (Steane.replaceBits_inside dst old raw i).symm
        · rw [Steane.replaceBits_outside _ _ _ _ hj,← hOff j hj,hTape]
    · rintro ⟨hReport,hTape⟩
      funext j
      by_cases hj : j ∈ Set.range dst
      · obtain ⟨i,rfl⟩ := hj
        rw [hAt,hZero]
        exact (hXor _ _).mpr (hReport i)
      · rw [hOff j hj,hTape,Steane.replaceBits_outside _ _ _ _ hj]
  rw [NativeWireGather.run_circuit]
  change withPacket ψ old y = withPacket (project out raw ψ) (Steane.replaceBits dst old raw) x
  unfold withPacket
  rw [hCore]
  change (if (y ∘ packetWire n tape = old) then ψ core else 0) =
    (if current = Steane.replaceBits dst old raw then (if isMatch then ψ core else 0) else 0)
  by_cases hTape : current = Steane.replaceBits dst old raw
  · by_cases hMatch : isMatch
    · rw [if_pos (hCondition.mpr ⟨hMatch,hTape⟩),if_pos hTape,if_pos hMatch]
    · rw [if_neg (fun h => hMatch (hCondition.mp h).1),if_pos hTape,if_neg hMatch]
  · rw [if_neg (fun h => hTape (hCondition.mp h).2),if_neg hTape]

/-- The circuit for a same-width report copy uses at most one CNOT per
raw position and has valid layers. -/
theorem reportIntoTape_cost {n tape : ℕ} (out : List (Fin n)) (dst : Fin out.length ↪ Fin tape) :
    numInstr (NativeWireGather.circuit (reportIntoTapeLayout out dst)) ≤ out.length :=
  NativeWireGather.circuit_numInstr_le _

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveRoundIntoTape


set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7600

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate
open NativePacket (coreWire packetWire withPacket)
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The native callback, original response, and raw report copy all use a
common fixed-width tape. Later callbacks can read this round's reports. -/
noncomputable def adaptiveRoundIntoTape {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) (dst : Fin s.outW.length ↪ Fin tape) : Layered (n+tape) :=
  Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w) ++
    runtimeResponse s (adaptiveProgramBank M s cap t L scratch hSize hOff) ++
    NativeWireGather.circuit (reportIntoTapeLayout s.outW dst)

/-- One adaptive native stage is the coherent sum of the original raw
branches, with a separate stored record for each branch. The complete
callback and report copy preserve every other classical bit. -/
theorem adaptiveRoundIntoTape_sum {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work)
    (dst : Fin s.outW.length ↪ Fin tape) (hDstOff : ∀ j, dst j ∉ Set.range L.work)
    (a : Qubits tape) (hZero : ∀ j, a (L.work j) = false) (hScratch : ∀ j, a (scratch j) = false)
    (hDst : ∀ j, a (dst j) = false) (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) :
    let msg := f (instantiate (a ∘ L.source) w)
    ∃ b : Qubits tape,
      (∀ raw : Qubits s.outW.length, ∀ j, j ∉ Set.range L.work → j ∉ Set.range dst → Steane.replaceBits dst b raw j = a j) ∧
      ∀ ψ : QState n, runLayered (adaptiveRoundIntoTape M s cap t L w scratch hSize hOff dst) (withPacket ψ a) =
        ∑ raw : Qubits s.outW.length, withPacket (response (some s) msg ψ raw) (Steane.replaceBits dst b raw) := by
  intro msg
  obtain ⟨z,hProg,hOut⟩ := programCircuit_basis M cap t L w a hZero hTime hCap
  let b := Steane.replaceBits L.work a z
  have hFixed (j : Fin tape) (hj : j ∉ Set.range L.work) : b j = a j :=
    Steane.replaceBits_outside L.work a z j hj
  let bank := adaptiveProgramBank M s cap t L scratch hSize hOff
  have hReady (i : Fin s.inW.length) : b (bank.input i) = (padEnc msg).getD i.val false := by
    let wire := Padded.outputWire M.toTM2ComputableAux cap t (Fin.castLEEmb hSize i)
    change b (L.work wire) = _
    rw [show b (L.work wire) = z wire from Steane.replaceBits_inside L.work a z wire]
    exact congrFun hOut (Fin.castLEEmb hSize i)
  have hClean (j : Fin (s.inW.length+4)) : b (bank.scratch j) = false :=
    (hFixed _ (hOff j)).trans (hScratch j)
  have hReport (j : Fin s.outW.length) : b (dst j) = false := (hFixed _ (hDstOff j)).trans (hDst j)
  refine ⟨b,fun raw j h₁ h₂ => (Steane.replaceBits_outside dst b raw j h₂).trans (hFixed j h₁),?_⟩
  intro ψ
  have hCompute : runLayered (Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w))
      (withPacket ψ a) = withPacket ψ b :=
    NativePacket.withPacket_compute _ a b hProg ψ
  have hAppend {m : ℕ} (u v : Layered m) (state : QState m) :
      runLayered (u++v) state = runLayered v (runLayered u state) := List.foldl_append
  simp only [adaptiveRoundIntoTape,hAppend,hCompute]
  rw [runtimeResponse_run s bank msg b ψ hReady hClean]
  funext x
  rw [reportIntoTape_fiber s.outW dst _ b hReport x,Finset.sum_apply]
  let raw : Qubits s.outW.length := (x ∘ packetWire n tape) ∘ dst
  rw [Finset.sum_eq_single raw]
  · rfl
  · intro other _ hOther
    have hTape : x ∘ packetWire n tape ≠ Steane.replaceBits dst b other := by
      intro he
      apply hOther
      funext i
      exact ((congrFun he (dst i)).trans (Steane.replaceBits_inside dst b other i)).symm
    simp only [NativePacket.withPacket,if_neg hTape]
  · simp

/-- The same-width controller has the stated callback and original
response gate cost, plus one CNOT per raw report cell. -/
theorem adaptiveRoundIntoTape_numInstr_le {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) (dst : Fin s.outW.length ↪ Fin tape) :
    numInstr (adaptiveRoundIntoTape M s cap t L w scratch hSize hOff dst) ≤
      4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap t) +
        (s.inW.length*(3+35*(126*(s.inW.length+1)+92))+numInstr s.circ)+s.outW.length := by
  have hAdd {m : ℕ} (left right : Layered m) : numInstr (left++right) = numInstr left+numInstr right := by simp [numInstr]
  simp only [adaptiveRoundIntoTape,hAdd,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (Nat.add_le_add (programCircuit_numInstr_le M cap t L w) (runtimeResponse_numInstr_le s _))
    (reportIntoTape_cost _ _)

theorem adaptiveRoundIntoTape_valid {n tape width : ℕ} (s : RoundStep n)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (scratch : Fin (s.inW.length+4) ↪ Fin tape) (hSize : s.inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work) (dst : Fin s.outW.length ↪ Fin tape) :
    ∀ l ∈ adaptiveRoundIntoTape M s cap t L w scratch hSize hOff dst, LayerOk l := by
  intro l hl
  simp only [adaptiveRoundIntoTape,List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (programCircuit_valid M cap t L w) _ hl
  · exact runtimeResponse_valid s _ _ hl
  · exact NativeWireGather.circuit_valid _ _ hl

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveTapeSchedule


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

/-- When a coherent sum has disjoint recorded packet values, measuring
a predicate of the packet is the sum of the original branch masses. -/
theorem withPacket_sum_event {n tape : ℕ} {I : Type} [Fintype I] (record : I → Qubits tape)
    (hRecord : Function.Injective record) (ψ : I → QState n) (event : Qubits tape → Bool) :
    (∑ x : Qubits (n+tape), if event (x ∘ packetWire n tape) then ‖(∑ p, withPacket (ψ p) (record p)) x‖^2 else 0) =
      ∑ p, if event (record p) then bornWeight (ψ p) else 0 := by
  let branch (p : I) := withPacket (ψ p) (record p)
  have hAt (p : I) (x : Qubits (n+tape)) (h : x ∘ packetWire n tape ≠ record p) : branch p x = 0 := by
    simp only [branch,withPacket,if_neg h]
  have hBorn (x : Qubits (n+tape)) : ‖(∑ p, branch p) x‖^2 = ∑ p, ‖branch p x‖^2 := by
    rw [Finset.sum_apply]
    by_cases hex : ∃ p, x ∘ packetWire n tape = record p
    · obtain ⟨p,hp⟩ := hex
      have hOther (q : I) (hq : q ≠ p) : branch q x = 0 :=
        hAt q x (fun he => hq (hRecord (he.symm.trans hp)))
      rw [Finset.sum_eq_single p (fun q _ hq => hOther q hq) (by simp),
        Finset.sum_eq_single p (fun q _ hq => by rw [hOther q hq]; simp) (by simp)]
    · have hz (p : I) : branch p x = 0 := hAt p x (fun he => hex ⟨p,he⟩)
      simp only [hz,Finset.sum_const_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  calc
    _ = ∑ x : Qubits (n+tape), ∑ p : I,
        if event (x ∘ packetWire n tape) then ‖branch p x‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      change (if event (x ∘ packetWire n tape) then ‖(∑ p, branch p) x‖^2 else 0) = _
      rw [hBorn]
      split <;> simp_all
    _ = ∑ p : I, ∑ x : Qubits (n+tape),
        if event (x ∘ packetWire n tape) then ‖branch p x‖^2 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      have hFilter :
          (∑ x : Qubits (n+tape), if event (x ∘ packetWire n tape) then ‖branch p x‖^2 else 0) =
          ∑ x : Qubits (n+tape), if event (record p) then ‖branch p x‖^2 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases he : x ∘ packetWire n tape = record p
        · rw [show event (x ∘ packetWire n tape) = event (record p) from congrArg event he]
        · rw [hAt p x he]
          simp
      rw [hFilter]
      split
      · simpa only [branch,bornWeight,if_true] using withPacket_event (ψ p) (record p) (fun _ => true)
      · simp

/-- A native adaptive schedule retains a classical transcript tape.
Its round law accounts for every measured branch of the submitted
prover, including an omitted round's unique empty reply. -/
structure AdaptiveTapeSchedule (P : Prover) (tape : ℕ) where
  next : Transcript → Str
  read : ℕ → Qubits tape → Transcript
  ready : ℕ → Qubits tape → Prop
  stage : ℕ → Layered (P.n+tape)
  update : (i : ℕ) → Qubits tape → Outcome P.steps[i]? → Qubits tape
  advance : ∀ i a, ready i a → ∀ raw, ready (i+1) (update i a raw) ∧
    read (i+1) (update i a raw) = read i a++[(next (read i a),reply P.steps[i]? raw)]
  responseSum : ∀ i a, ready i a → ∀ ψ : QState P.n,
    runLayered (stage i) (withPacket ψ a) =
      ∑ raw : Outcome P.steps[i]?, withPacket (response P.steps[i]? (next (read i a)) ψ raw) (update i a raw)

namespace AdaptiveTapeSchedule

variable {P : Prover} {tape : ℕ} (T : AdaptiveTapeSchedule P tape)

def circuit : (i k : ℕ) → Layered (P.n+tape)
  | _,0 => []
  | i,k+1 => T.stage i ++ circuit (i+1) k

def tapeAt : (i k : ℕ) → Qubits tape → Path P i k → Qubits tape
  | _,0,a,_ => a
  | i,k+1,a,(raw,tail) => tapeAt (i+1) k (T.update i a raw) tail

/-- The tape of each coherent branch records the exact original
message and raw reply history. -/
theorem tapeAt_read (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a) (p : Path P i k) (ψ : QState P.n) :
    T.read (i+k) (T.tapeAt i k a p) = (adaptivePath P T.next i k p (T.read i a) ψ).1 := by
  induction k generalizing i a ψ with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨raw,tail⟩
    obtain ⟨hNext,hRead⟩ := T.advance i a hReady raw
    change T.read (i+(k+1)) (T.tapeAt (i+1) k (T.update i a raw) tail) =
      (adaptivePath P T.next (i+1) k tail (T.read i a++[(T.next (T.read i a),reply P.steps[i]? raw)])
        (response P.steps[i]? (T.next (T.read i a)) ψ raw)).1
    rw [show i+(k+1) = i+1+k by omega,ih (i+1) _ hNext tail _,hRead]

/-- All stages compose coherently into the actual adaptive path sum. -/
theorem circuit_sum (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a) (ψ : QState P.n) :
    runLayered (T.circuit i k) (withPacket ψ a) =
      ∑ p : Path P i k, withPacket (adaptivePath P T.next i k p (T.read i a) ψ).2 (T.tapeAt i k a p) := by
  have hAppend {m : ℕ} (left right : Layered m) (u : QState m) :
      runLayered (left++right) u = runLayered right (runLayered left u) := List.foldl_append
  have hSum {m : ℕ} (c : Layered m) {I : Type} [Fintype I] (states : I → QState m) :
      runLayered c (∑ p, states p) = ∑ p, runLayered c (states p) := by
    simpa only [nativeCircuitLinear_apply] using map_sum (nativeCircuitLinear c) states Finset.univ
  induction k generalizing i a ψ with
  | zero => simp only [circuit,runLayered,List.foldl_nil]; change _ = ∑ _ : Unit, withPacket ψ a; simp
  | succ k ih =>
    rw [circuit,hAppend,T.responseSum i a hReady ψ,hSum]
    change _ = ∑ p : Outcome P.steps[i]? × Path P (i+1) k,
      withPacket (adaptivePath P T.next (i+1) k p.2
          (T.read i a++[(T.next (T.read i a),reply P.steps[i]? p.1)])
          (response P.steps[i]? (T.next (T.read i a)) ψ p.1)).2
        (T.tapeAt (i+1) k (T.update i a p.1) p.2)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro raw _
    obtain ⟨hNext,hRead⟩ := T.advance i a hReady raw
    rw [ih (i+1) _ hNext,hRead]

private theorem cvqcPrivate9_reply_injective {n : ℕ} (s : Option (RoundStep n)) : Function.Injective (reply s) := by
  cases s with
  | none => intro a b _; exact Subsingleton.elim (α := Unit) a b
  | some s =>
    intro a b h
    exact List.ofFn_injective (n := s.outW.length) h

private theorem cvqcPrivate9_adaptivePath_raw (next : Transcript → Str) (i k : ℕ) (p : Path P i k)
    (tr : Transcript) (ψ : QState P.n) :
    (adaptivePath P next i k p tr ψ).1.map Prod.snd =
      tr.map Prod.snd ++ (pathTranscript P (fun _ => []) i k p).map Prod.snd := by
  induction k generalizing i tr ψ with
  | zero => simp [adaptivePath,pathTranscript]
  | succ k ih =>
    rcases p with ⟨raw,tail⟩
    rw [adaptivePath,ih]
    simp only [pathTranscript,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]

private theorem cvqcPrivate9_rawPath_injective (i k : ℕ) :
    Function.Injective (fun p : Path P i k => (pathTranscript P (fun _ => []) i k p).map Prod.snd) := by
  induction k generalizing i with
  | zero => intro a b _; exact Subsingleton.elim (α := Unit) a b
  | succ k ih =>
    intro a b h
    rcases a with ⟨raw,tail⟩
    rcases b with ⟨other,last⟩
    simp only [pathTranscript,List.map_cons,List.cons.injEq] at h
    have hRaw := cvqcPrivate9_reply_injective P.steps[i]? h.1
    have hTail := ih (i+1) h.2
    exact Prod.ext hRaw hTail

/-- Distinct measured paths give distinct raw transcript replays. -/
theorem tapeAt_replay_injective (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a) :
    Function.Injective (fun p : Path P i k => T.read (i+k) (T.tapeAt i k a p)) := by
  intro p q h
  have hReplay := congrArg (List.map (Prod.snd : Str × Str → Str)) h
  change (T.read (i+k) (T.tapeAt i k a p)).map Prod.snd =
    (T.read (i+k) (T.tapeAt i k a q)).map Prod.snd at hReplay
  simp only [T.tapeAt_read i k a hReady p (zeroState P.n),T.tapeAt_read i k a hReady q (zeroState P.n),
    cvqcPrivate9_adaptivePath_raw] at hReplay
  exact cvqcPrivate9_rawPath_injective i k (List.append_cancel_left hReplay)

/-- Distinct original measured paths have distinct recorded tapes, even
when the verifier sends equal messages or the core states overlap. -/
theorem tapeAt_injective (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a) :
    Function.Injective (T.tapeAt i k a) := by
  intro p q h
  exact T.tapeAt_replay_injective i k a hReady (congrArg (T.read (i+k)) h)

/-- Reading an output event from the final coherent tape gives the
literal adaptive interaction probability for an arbitrary input state. -/
theorem circuit_output (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a)
    (ψ : QState P.n) (decision : Transcript → Option Str) (output : Option Str) :
    runFrom (adaptiveParty T.next decision) P output i k (T.read i a) ψ =
      ∑ x : Qubits (P.n+tape),
        if decision (T.read (i+k) (x ∘ packetWire P.n tape)) = output then
          ‖runLayered (T.circuit i k) (withPacket ψ a) x‖^2 else 0 := by
  rw [runFrom_eq_adaptivePaths,T.circuit_sum i k a hReady ψ]
  let hist (p : Path P i k) := T.tapeAt i k a p
  let leaf (p : Path P i k) := adaptivePath P T.next i k p (T.read i a) ψ
  let event (a : Qubits tape) := decide (decision (T.read (i+k) a) = output)
  have hBorn := withPacket_sum_event hist (T.tapeAt_injective i k a hReady) (fun p => (leaf p).2) event
  simp only [event,decide_eq_true_eq] at hBorn
  rw [hBorn]
  apply Finset.sum_congr rfl
  intro p _
  change (if decision (leaf p).1 = output then bornWeight (leaf p).2 else 0) =
    if decision (T.read (i+k) (hist p)) = output then bornWeight (leaf p).2 else 0
  rw [show T.read (i+k) (hist p) = (leaf p).1 from T.tapeAt_read i k a hReady p ψ]

/-- Stage validity is preserved by compiling the full consecutive schedule. -/
theorem circuit_valid (i k : ℕ)
    (hValid : ∀ j, i ≤ j → j < i+k → ∀ l ∈ T.stage j, LayerOk l) :
    ∀ l ∈ T.circuit i k, LayerOk l := by
  induction k generalizing i with
  | zero => simp [circuit]
  | succ k ih =>
    intro l hl
    simp only [circuit,List.mem_append] at hl
    rcases hl with hl | hl
    · exact hValid i (Nat.le_refl i) (by omega) l hl
    · exact ih (i+1) (fun j hlo hhi => hValid j (by omega) (by omega)) l hl

/-- The physical gate cost is exactly the sum of the stage costs. -/
theorem circuit_numInstr (i k : ℕ) :
    numInstr (T.circuit i k) = ∑ j ∈ Finset.range k, numInstr (T.stage (i+j)) := by
  induction k generalizing i with
  | zero => simp [circuit,numInstr]
  | succ k ih =>
    simp only [circuit, show ∀ (u v : Layered (P.n+tape)), numInstr (u++v) = numInstr u+numInstr v by intro u v; simp [numInstr]]
    rw [ih,Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    exact Nat.add_comm _ _

end AdaptiveTapeSchedule

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveRawTape


set_option autoImplicit false
set_option maxHeartbeats 600000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Physical report addresses for the literal ordered prover rounds.
An omitted round has the empty reply and consumes no tape addresses. -/
structure AdaptiveRawTape (P : Prover) (tape : ℕ) where
  dst : ∀ (i : ℕ) (s : RoundStep P.n), P.steps[i]? = some s → Fin s.outW.length ↪ Fin tape
  apart : ∀ (i j : ℕ) (s t : RoundStep P.n) (hs : P.steps[i]? = some s) (ht : P.steps[j]? = some t),
    i ≠ j → ∀ p q, dst i s hs p ≠ dst j t ht q

namespace AdaptiveRawTape

variable {P : Prover} {tape : ℕ} (D : AdaptiveRawTape P tape)

/-- The original raw word, with one output slot for every report entry
in the submitted step. Repeated output wires retain their separate slots. -/
def raw (i : ℕ) (a : Qubits tape) : Str :=
  match hs : P.steps[i]? with
  | none => []
  | some s => List.ofFn (a ∘ D.dst i s hs)

/-- Read the same adaptive verifier messages from the recorded replies.
The initial transcript can read a protected earlier history or challenge packet. -/
def replay (next : Transcript → Str) (initial : Qubits tape → Transcript) : ℕ → Qubits tape → Transcript
  | 0,a => initial a
  | i+1,a => let h := replay next initial i a; h++[(next h,D.raw i a)]

theorem raw_eq (i : ℕ) (s : RoundStep P.n) (hs : P.steps[i]? = some s) (a : Qubits tape) :
    D.raw i a = List.ofFn (a ∘ D.dst i s hs) := by
  unfold raw
  split
  · rename_i h
    rw [hs] at h
    contradiction
  · rename_i t ht
    have he : t = s := Option.some.inj (ht.symm.trans hs)
    subst t
    rfl

theorem raw_none (i : ℕ) (hi : P.steps[i]? = none) (a : Qubits tape) : D.raw i a = [] := by
  unfold raw
  split
  · rfl
  · rename_i s hs
    rw [hi] at hs
    contradiction

/-- Replaying the first i rounds only reads their original raw slots. -/
theorem replay_eq (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i : ℕ) {a b : Qubits tape} (hInitial : initial a = initial b)
    (h : ∀ j < i, D.raw j a = D.raw j b) :
    D.replay next initial i a = D.replay next initial i b := by
  induction i with
  | zero => exact hInitial
  | succ i ih =>
    simp only [replay, ih (fun j hj => h j (by omega)),h i (by omega)]

/-- A final callback may update its whole private work box while the
original raw replay stays unchanged. -/
theorem replay_replaceBits (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i : ℕ) {work : ℕ} (box : Fin work ↪ Fin tape) (a : Qubits tape) (z : Qubits work)
    (hInitial : initial (Steane.replaceBits box a z) = initial a)
    (hOff : ∀ j < i, ∀ (s : RoundStep P.n) (hs : P.steps[j]? = some s) p, D.dst j s hs p ∉ Set.range box) :
    D.replay next initial i (Steane.replaceBits box a z) = D.replay next initial i a := by
  apply D.replay_eq next initial i hInitial
  intro j hj
  cases hs : P.steps[j]? with
  | none => rw [D.raw_none _ hs,D.raw_none _ hs]
  | some s =>
    rw [D.raw_eq _ _ hs,D.raw_eq _ _ hs]
    exact congrArg List.ofFn (funext fun p => Steane.replaceBits_outside _ _ _ _ (hOff j hj s hs p))

/-- Each newly recorded raw word extends the exact replay of the previous
rounds, provided the compiled callback leaves earlier report addresses alone. -/
theorem replay_record (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    (a b : Qubits tape) (r : Qubits s.outW.length)
    (hInitial : initial (Steane.replaceBits (D.dst i s hi) b r) = initial a)
    (hPreserve : ∀ j < i, ∀ (t : RoundStep P.n) (hj : P.steps[j]? = some t) (p : Fin t.outW.length), b (D.dst j t hj p) = a (D.dst j t hj p)) :
    D.replay next initial (i+1) (Steane.replaceBits (D.dst i s hi) b r) =
      D.replay next initial i a++[(next (D.replay next initial i a),List.ofFn r)] := by
  let new := Steane.replaceBits (D.dst i s hi) b r
  have hReplay : D.replay next initial i new = D.replay next initial i a := by
    apply D.replay_eq next initial i hInitial
    intro j hj
    cases ht : P.steps[j]? with
    | none => rw [D.raw_none _ ht,D.raw_none _ ht]
    | some t =>
      rw [D.raw_eq _ _ ht,D.raw_eq _ _ ht]
      apply congrArg List.ofFn
      funext p
      exact (Steane.replaceBits_outside _ _ _ _
        (fun ⟨q,hq⟩ => D.apart i j s t hi ht (by omega) q p hq)).trans
        (hPreserve j hj t ht p)
  have hRaw : D.raw i new = List.ofFn r := by
    rw [D.raw_eq i s hi]
    exact congrArg List.ofFn (funext (Steane.replaceBits_inside _ _ _))
  change (D.replay next initial i new)++[(next (D.replay next initial i new),D.raw i new)] = _
  rw [hReplay,hRaw]

end AdaptiveRawTape

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveRawViewTemplate


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript.AdaptiveRawTape

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate

variable {P : Prover} {tape : ℕ} (D : AdaptiveRawTape P tape)

/-- The raw reply cells used by the verifier after its public length cap.
Their count is fixed by the submitted step and the verifier's cap. -/
def clippedTemplate (i cap : ℕ) : Template tape :=
  match hi : P.steps[i]? with
  | none => []
  | some s => List.ofFn (fun p : Fin (min cap s.outW.length) =>
      Sum.inr (D.dst i s hi (Fin.castLE (Nat.min_le_right ..) p)))

theorem clippedTemplate_some (i cap : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s) :
    D.clippedTemplate i cap = List.ofFn (fun p : Fin (min cap s.outW.length) =>
      Sum.inr (D.dst i s hi (Fin.castLE (Nat.min_le_right ..) p))) := by
  unfold clippedTemplate
  split
  · rename_i h
    rw [hi] at h
    contradiction
  · rename_i t ht
    have he : t = s := Option.some.inj (ht.symm.trans hi)
    subst t
    rfl

theorem clippedTemplate_none (i cap : ℕ) (hi : P.steps[i]? = none) : D.clippedTemplate i cap = [] := by
  unfold clippedTemplate
  split
  · rfl
  · rename_i s hs
    rw [hi] at hs
    contradiction

theorem instantiate_clippedTemplate (i cap : ℕ) (a : Qubits tape) :
    instantiate a (D.clippedTemplate i cap) = (D.raw i a).take cap := by
  cases hi : P.steps[i]? with
  | none => simp [D.clippedTemplate_none _ _ hi,D.raw_none _ hi,instantiate]
  | some s =>
    rw [D.clippedTemplate_some i cap s hi,D.raw_eq i s hi]
    simp only [instantiate,List.map_ofFn,Function.comp_def,Sum.elim_inr]
    apply List.ext_getElem
    · simp
    · intro j hj hk
      rw [List.getElem_ofFn,List.getElem_take,List.getElem_ofFn]
      rfl

/-- A reply-only view uses the original absolute clock, with blank records
up to the start of the part of the protocol that reads the reply tape. -/
def replyOnlyTranscript (first rounds cap : ℕ) (a : Qubits tape) : Transcript :=
  List.replicate first ([],[]) ++ (List.range rounds).map (fun j => ([],(D.raw (first+j) a).take cap))

theorem replyOnlyTranscript_length (first rounds cap : ℕ) (a : Qubits tape) :
    (D.replyOnlyTranscript first rounds cap a).length = first+rounds := by
  simp [replyOnlyTranscript]

/-- Starting at the original absolute source cutoff, the synthetic
transcript contains precisely the clipped measured replies. -/
theorem replyOnlyTranscript_raw (first rounds cap : ℕ) (a : Qubits tape) {j : ℕ} (hj : j < rounds) :
    ((D.replyOnlyTranscript first rounds cap a).getD (first+j) ([],[])).2 = (D.raw (first+j) a).take cap := by
  have hAppend : (List.replicate first (([],[]) : Str × Str)).length ≤ first+j := by simp
  simp only [replyOnlyTranscript,List.getD_eq_getElem?_getD,List.getElem?_append_right hAppend,
    List.length_replicate,Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_range hj,
    Option.map_some,Option.getD_some]

/-- The synthetic view can replace any original prefix with the same
absolute length and the same recorded later replies. -/
theorem replyOnlyTranscript_matches (first rounds cap : ℕ) (a : Qubits tape) (tr : Transcript)
    (hLength : tr.length = first+rounds)
    (hReplies : ∀ j < rounds, ((tr.getD (first+j) ([],[])).2).take cap = (D.raw (first+j) a).take cap) :
    ∀ k ≥ first, (((D.replyOnlyTranscript first rounds cap a).getD k ([],[])).2).take cap =
      (((tr.getD k ([],[])).2)).take cap := by
  intro k hk
  by_cases hlo : k-first < rounds
  · rw [show k = first+(k-first) by omega, D.replyOnlyTranscript_raw first rounds cap a hlo,
      hReplies _ hlo,List.take_take,Nat.min_self]
  · have hOutside : ¬k < first+rounds := by omega
    simp [List.getD_eq_getElem?_getD,D.replyOnlyTranscript_length,hLength,hOutside]

/-- A symbolic verifier view with fixed common input and a protected tape template.
The callback gets the exact clipped reports for the later stages and
blank source records to maintain their original absolute addresses. -/
def replyOnlyViewTemplate (x : Str) (privateTape : Template tape) (first rounds cap : ℕ) : Template tape :=
  tuple [literal x,privateTape,tuple (List.replicate (2*first) [] ++
    (List.range rounds).flatMap (fun j => [[],D.clippedTemplate (first+j) cap]))]

theorem instantiate_replyOnlyViewTemplate (V : ClassicalVerifier) (x : Str) (privateTape : Template tape)
    (first rounds : ℕ) (a : Qubits tape) :
    instantiate a (D.replyOnlyViewTemplate x privateTape first rounds (V.msgBound x)) =
      V.view x (instantiate a privateTape) (D.replyOnlyTranscript first rounds (V.msgBound x) a) := by
  have hClip (j : ℕ) : ((D.raw (first+j) a).take (V.msgBound x)).take (V.msgBound x) =
      (D.raw (first+j) a).take (V.msgBound x) := by simp [List.take_take]
  have hEmpty (n : ℕ) :
      (List.replicate n (([],[]) : Str × Str)).flatMap (fun _ => ([[],[]] : List Str)) = List.replicate (2*n) [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatMap_cons,ih,Nat.mul_succ,Nat.add_comm (2*n),List.replicate_add]
      rfl
  have hSource : (List.replicate first (([],[]) : Str × Str)).flatMap
      (fun p => [p.1.take (V.msgBound x),p.2.take (V.msgBound x)]) = List.replicate (2*first) [] := by
    rw [List.flatMap_congr (g := fun _ => [[],[]])]
    · exact hEmpty first
    · intro p hp
      obtain rfl := List.eq_of_mem_replicate hp
      simp
  simp only [replyOnlyViewTemplate,instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal,
    replyOnlyTranscript,ClassicalVerifier.view,List.map_append,List.flatMap_append,List.map_replicate,
    List.map_flatMap,List.flatMap_map,List.take_nil,instantiate_clippedTemplate,hClip,hSource]
  rfl

end QSampVerif.NativeFixedTranscript.AdaptiveRawTape

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeReportOnlySchedule


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate

/-- Keep the full live data register while numbering a continuation's
original prover steps from zero. -/
def relativeProver (P : Prover) (start : ℕ) : Prover := ⟨P.n,P.steps.drop start⟩

/-- The absolute clock and the zero-based native suffix execute the same
ordered operations, with the same messages and reply projections. -/
theorem runFrom_relativeProver (A : ClassicalParty) (P : Prover) (z : Option Str) (start i k : ℕ)
    (history : Transcript) (ψ : QState P.n) :
    runFrom A (relativeProver P start) z i k history ψ = runFrom A P z (start+i) k history ψ := by
  induction k generalizing i history ψ with
  | zero => rfl
  | succ k ih =>
    have hs : (relativeProver P start).steps[i]? = P.steps[start+i]? := List.getElem?_drop
    simp only [runFrom,hs]
    congr 1
    apply Finset.sum_congr rfl
    intro coins _
    cases h : P.steps[start+i]? with
    | none => exact ih (i+1) _ _
    | some s =>
      apply Finset.sum_congr rfl
      intro reply _
      exact ih (i+1) _ _

namespace AdaptiveRawTape

variable {P : Prover} {tape : ℕ} (D : AdaptiveRawTape P tape)

/-- Every completed adaptive round appends exactly one chronological
reply pair, including steps with zero report bits. -/
theorem replay_length (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i : ℕ) (a : Qubits tape) : (D.replay next initial i a).length = (initial a).length+i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [replay,List.length_append,List.length_singleton,ih]; omega

/-- Once the private initial records are removed, the reply-only
transcript is exactly the ordered list of copied reports. -/
theorem replay_onlyRaw (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i : ℕ) (a : Qubits tape) :
    replayTail true ((D.replay next initial i a).drop (initial a).length) =
      (List.range i).map (fun j => ([],D.raw j a)) := by
  induction i with
  | zero => simp only [replay,List.drop_length,replayTail,List.map_nil,List.range_zero]; rfl
  | succ i ih =>
    rw [replay,List.drop_append_of_le_length (by rw [D.replay_length]; omega),replayTail_append,ih,List.range_succ,List.map_append]
    rfl

/-- Serialize the clipped chronological report banks as the ordinary
framed transcript with blank outgoing fields. -/
def clippedReplyTailTemplate (i cap : ℕ) : Template tape :=
  tuple ((List.range i).flatMap fun j => [[],D.clippedTemplate j cap])

theorem instantiate_clippedReplyTailTemplate (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i cap : ℕ) (a : Qubits tape) :
    instantiate a (D.clippedReplyTailTemplate i cap) =
      tup ((replayTail true ((D.replay next initial i a).drop (initial a).length)).flatMap
        fun row => [row.1.take cap,row.2.take cap]) := by
  rw [D.replay_onlyRaw next initial i a]
  simp only [clippedReplyTailTemplate,instantiate_tuple,List.map_flatMap,List.flatMap_map,
    List.map_cons,List.map_nil,List.take_nil,D.instantiate_clippedTemplate]
  rfl

end AdaptiveRawTape
end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveTerminalProgram


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate
open NativePacket (packetWire withPacket)
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

namespace AdaptiveTapeSchedule

variable {P : Prover} {tape : ℕ} (T : AdaptiveTapeSchedule P tape)

theorem tapeAt_ready (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a) (p : Path P i k) :
    T.ready (i+k) (T.tapeAt i k a p) := by
  induction k generalizing i a with
  | zero => exact hReady
  | succ k ih =>
    rcases p with ⟨raw,tail⟩
    change T.ready (i+(k+1)) (T.tapeAt (i+1) k (T.update i a raw) tail)
    rw [show i+(k+1) = i+1+k by omega]
    exact ih (i+1) _ (T.advance i a hReady raw).1 tail

variable {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The second padded cell carries the Boolean terminal answer. -/
noncomputable def terminalAnswer {width : ℕ} (cap t : ℕ)
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (hCap : 0 < cap) : Fin tape :=
  L.work (Padded.outputWire M.toTM2ComputableAux cap t ⟨1,by omega⟩)

/-- A final reversible bounded classical callback writes the actual
acceptance bit after the coherent adaptive schedule. The callback can
read data from the private tape and must preserve its original reports. -/
theorem circuit_terminal_flag {width : ℕ} (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a)
    (ψ : QState P.n) (check : Transcript → Bool) (cap t : ℕ)
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hCapPos : 0 < cap) (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (hFresh : ∀ b, T.ready (i+k) b → ∀ j, b (L.work j) = false)
    (hInput : ∀ b, T.ready (i+k) b → f (instantiate (b ∘ L.source) w) = [check (T.read (i+k) b)])
    (hKeep : ∀ b z, T.read (i+k) (Steane.replaceBits L.work b z) = T.read (i+k) b) :
    runFrom (adaptiveParty T.next (fun h => some [check h])) P (some [true]) i k (T.read i a) ψ =
      ∑ x : Qubits (P.n+tape), if x (packetWire P.n tape (terminalAnswer M cap t L hCapPos)) then
        ‖runLayered (T.circuit i k ++ Steane.embedCircuit (packetWire P.n tape) (programCircuit M cap t L w))
          (withPacket ψ a) x‖^2 else 0 := by
  classical
  let hist (p : Path P i k) := T.tapeAt i k a p
  let leaf (p : Path P i k) := adaptivePath P T.next i k p (T.read i a) ψ
  let F := Steane.embedCircuit (packetWire P.n tape) (programCircuit M cap t L w)
  have hBorn (p : Path P i k) : T.ready (i+k) (hist p) := T.tapeAt_ready i k a hReady p
  have hWork (p : Path P i k) := programCircuit_basis M cap t L w (hist p) (hFresh _ (hBorn p)) hTime hCap
  let work (p : Path P i k) := Classical.choose (hWork p)
  let written (p : Path P i k) := Steane.replaceBits L.work (hist p) (work p)
  have hInj : Function.Injective written := by
    intro p q he
    exact T.tapeAt_replay_injective i k a hReady
      ((hKeep _ _).symm.trans ((congrArg (T.read (i+k)) he).trans (hKeep _ _)))
  have hAnswer (p : Path P i k) : written p (terminalAnswer M cap t L hCapPos) = check (leaf p).1 := by
    let wire : Fin (2*cap) := ⟨1,by omega⟩
    let cell := Padded.outputWire M.toTM2ComputableAux cap t wire
    have hOut := congrFun (Classical.choose_spec (hWork p)).2 wire
    change work p cell = paddedBank cap (f (instantiate (hist p ∘ L.source) w)) wire at hOut
    rw [hInput _ (hBorn p)] at hOut
    exact (Steane.replaceBits_inside L.work (hist p) (work p) cell).trans
      (hOut.trans (by rw [← T.tapeAt_read i k a hReady p ψ]; rfl))
  have hEnd (p : Path P i k) : runLayered F (withPacket (leaf p).2 (hist p)) = withPacket (leaf p).2 (written p) :=
    NativePacket.withPacket_compute _ _ _ (Classical.choose_spec (hWork p)).1 _
  have hRun : runLayered (T.circuit i k ++ F) (withPacket ψ a) =
      ∑ p : Path P i k, withPacket (leaf p).2 (written p) := by
    rw [show runLayered (T.circuit i k ++ F) (withPacket ψ a) =
      runLayered F (runLayered (T.circuit i k) (withPacket ψ a)) from List.foldl_append,
      T.circuit_sum i k a hReady ψ]
    rw [← nativeCircuitLinear_apply]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [nativeCircuitLinear_apply]
      exact hEnd p
  rw [runFrom_eq_adaptivePaths,hRun]
  let event (z : Qubits tape) := z (terminalAnswer M cap t L hCapPos)
  have hEvent := withPacket_sum_event written hInj (fun p => (leaf p).2) event
  change _ = ∑ x : Qubits (P.n+tape), if event (x ∘ packetWire P.n tape) then
    ‖(∑ p : Path P i k, withPacket (leaf p).2 (written p)) x‖^2 else 0
  rw [hEvent]
  apply Finset.sum_congr rfl
  intro p _
  change _ = if written p (terminalAnswer M cap t L hCapPos) then bornWeight (leaf p).2 else 0
  rw [hAnswer]
  change (if some [check (leaf p).1] = some [true] then bornWeight (leaf p).2 else 0) = _
  cases check (leaf p).1 <;> simp

end AdaptiveTapeSchedule

end QSampVerif.NativeFixedTranscript

end


