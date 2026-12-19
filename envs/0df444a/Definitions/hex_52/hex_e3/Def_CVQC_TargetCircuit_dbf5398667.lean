-- Prove2me | Definitions.hex_52.hex_e3.Def_CVQC_TargetCircuit_dbf5398667
-- name    : CVQC_TargetCircuit_dbf5398667
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:13:45.498718+00:00
-- url     : https://prove2.me/theorems/52e319db-d8da-5a2b-a20b-d3a29db38ccb
-- title:
--   Target Native Readouts
-- statement:
--   - **Target Native Readouts.** The first resource job allocated to this compiled instruction in the original chronological roster. Its interval follows every preceding instruction's complete resource interval.
--   - **Target Native Schedule.** Compute a job's absolute original roster address from the literal compiled word and the public number of auxiliary nodes per CCZ.
--   - **Target Output.** The terminal report is accepted exactly when every packet decodes. All decoded bit values are returned in their chronological order.
--   - **Target CCZ Operands.** The operand order is the order of the original compiled instruction.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetNativeReadouts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetNativeReadouts.lean), [Lem_QSampVerif_ProtocolTargetNativeSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetNativeSchedule.lean), [Lem_QSampVerif_ProtocolTargetOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOutput.lean), [Lem_QSampVerif_ProtocolTargetCCZOperands](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZOperands.lean), [Lem_QSampVerif_ProtocolTargetHonestMarginal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetHonestMarginal.lean), [Lem_QSampVerif_ProtocolTargetHonestReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetHonestReadout.lean), [Lem_QSampVerif_ProtocolTargetCCZAuxiliary](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZAuxiliary.lean), [Lem_QSampVerif_ProtocolTargetTerminalPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalPath.lean), [Lem_QSampVerif_ProtocolTargetCCZReadPackets](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZReadPackets.lean), [Lem_QSampVerif_ProtocolTargetRosterWire](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetRosterWire.lean), [Lem_QSampVerif_ProtocolTargetTerminalConsumedPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalConsumedPads.lean), [Lem_QSampVerif_ProtocolTargetTerminalDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalDensity.lean), [Lem_QSampVerif_ProtocolTargetCCZKeyOrigins](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZKeyOrigins.lean), [Lem_QSampVerif_ProtocolTargetCCZReadProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZReadProgram.lean), [Lem_QSampVerif_ProtocolTargetCCZPlacedContext](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZPlacedContext.lean), [Lem_QSampVerif_ProtocolTargetCCZReplyRequest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZReplyRequest.lean), [Lem_QSampVerif_ProtocolTargetLiveCapacity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetLiveCapacity.lean), [Lem_QSampVerif_ProtocolTargetRoundSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetRoundSchedule.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetNativeReadouts.lean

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

import Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_4c.hex_25.Def_CVQC_Compiler_4613863376
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_2a.hex_73.Def_CVQC_QuantumCircuits_adf97e4abc
import Definitions.hex_b2.hex_62.Def_CVQC_Protocol_951c089fea
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_4c.hex_e9.Def_CVQC_QuantumCircuits_86b4a3e2d9
import Definitions.hex_4d.hex_9c.Def_CVQC_QuantumCircuits_5d1316e4bb
import Definitions.hex_de.hex_a7.Def_CVQC_QuantumCircuits_13665c1257
import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
import Definitions.hex_6c.hex_f3.Def_CVQC_Protocol_d5478aff05
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06
import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74
import Definitions.hex_9e.hex_3e.Def_CVQC_Authentication_38f8c303ce
import Definitions.hex_53.hex_e8.Def_CVQC_CCZ_f40e83122b
import Definitions.hex_a8.hex_ff.Def_CVQC_CCZ_a272d04878
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetNativeReadouts


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeProgramEncoding UnaryTupleArithmetic
open TriorthogonalCCZ RealCompilerLayout CCZInjection

/-- The first resource job allocated to this compiled instruction in the
original chronological roster. Its interval follows every preceding
instruction's complete resource interval. -/
def targetInstructionRosterBase (lam : ℕ) (C : TargetCircuit) (i : ℕ) : ℕ :=
  let μ := protocolScale lam C.encode.length
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  ambientWidth C.n (targetTicketBits lam C)+
    (((compiledTargetWord lam C).take i).flatMap
      (gatePreparationJobs (cczDistillationNodes depth) ∘ PhysicalEmitter.gateTag)).length

theorem targetHadamardRosterJob (lam : ℕ) (C : TargetCircuit)
    (i : Fin (compiledTargetWord lam C).length) (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (h : (compiledTargetWord lam C)[i] = .h wire) :
    (protocolPreparationJobs lam C)[targetInstructionRosterBase lam C i.val]? = some .hadamard := by
  let μ := protocolScale lam C.encode.length
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let n := ambientWidth C.n (targetTicketBits lam C)
  let word := compiledTargetWord lam C
  let job : RealInstr n → List PreparationTreeKind :=
    gatePreparationJobs (cczDistillationNodes depth) ∘ PhysicalEmitter.gateTag
  have hJobs : protocolPreparationJobs lam C = List.replicate n .zero ++ word.flatMap job := by
    simp only [protocolPreparationJobs,preparationJobs,List.flatMap_map,Function.comp_def,n,word,job,μ,depth]
  have hWord : word = word.take i.val ++ word[i] :: word.drop (i.val+1) := by
    calc
      word = word.take i.val ++ word.drop i.val := (List.take_append_drop i.val word).symm
      _ = _ := congrArg (fun tail => word.take i.val ++ tail)
        (List.drop_eq_getElem_cons (show i.val < word.length from i.isLt))
  have hEarly (r : List PreparationTreeKind) :
      ((List.replicate n .zero ++ (word.take i.val).flatMap job) ++ r)[n+((word.take i.val).flatMap job).length]? = r[0]? := by
    rw [List.getElem?_append_right (by simp),List.length_append,List.length_replicate,Nat.sub_self]
  have hHead : job word[i] = [.hadamard] := congrArg job h
  have hFlatten : word.flatMap job =
      (word.take i.val).flatMap job ++ .hadamard :: (word.drop (i.val+1)).flatMap job := by
    calc
      _ = (word.take i.val ++ word[i] :: word.drop (i.val+1)).flatMap job := congrArg (List.flatMap job) hWord
      _ = _ := by simp only [List.flatMap_append,List.flatMap_cons,hHead,List.singleton_append]
  rw [hJobs]
  change (List.replicate n .zero ++ word.flatMap job)[n+((word.take i.val).flatMap job).length]? = _
  rw [hFlatten,← List.append_assoc,hEarly]
  rfl

/-- The designated final Z measurements use the original target output order
on the real compiler's data wires. -/
def targetTerminalWires (lam : ℕ) (C : TargetCircuit) : List (Fin (ambientWidth C.n (targetTicketBits lam C))) :=
  C.outW.map (ambientData C.n (targetTicketBits lam C))

theorem targetTerminalWires_readout (lam : ℕ) (C : TargetCircuit)
    (x : Qubits (ambientWidth C.n (targetTicketBits lam C))) :
    some ((targetTerminalWires lam C).map x) = ambientReadout (targetTicketBits lam C) C x := by
  unfold targetTerminalWires ambientReadout
  simp only [List.map_map,Function.comp_def]
  let read := fun i => x (ambientData C.n (targetTicketBits lam C) i)
  change some (C.outW.map read) = some (List.ofFn (read ∘ C.outW.get))
  rw [← List.map_ofFn,show List.ofFn C.outW.get = C.outW from List.ofFn_getElem]

/-- Compile one Hadamard Bell read using the current authenticated data wire
list and the original first endpoint of its accepted H resource. The second
field is the surviving endpoint's unchanged physical wire list. -/
theorem targetHadamardReadProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 2 × Fin n ↪ Fin ambient) (gates reports : ℕ)
      (roster wires : List Str) (keys : Str) (tail : List Str)
      (job : ℕ) (hJob : job < roster.length),
      roster[job] = tup (tup [tup wires,keys] :: tail) → 2*n ≤ wires.length →
      tup (wires.take n) = wireList (List.ofFn fun i : Fin n => place (1,i)) →
      2*n ≤ gates → 2*n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,unary n,unary job,tup roster,
        wireList (List.ofFn fun i : Fin n => place (0,i))]) =
        tup [evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) place) le_rfl,
          tup ((wires.drop n).take n)] := by
  obtain ⟨bell,hBell,hb⟩ := nativeBellReadProgram_polytime 1
  obtain ⟨lookup,hLookup,hl⟩ := cczRosterPacketLookup_polytime
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let constant (w : Str) := StringTransducers.rewriteBits w [] (fun _ => [])
  have hConst (r : Str) : PolyTimeComputable (constant r) := StringTransducers.rewriteBits_polytime ..
  have hVal (r w : Str) : constant r w = r := by simp [constant,StringTransducers.rewriteBits]
  let args (row : ℕ) (w : Str) := tup [constant (unary 0) w,field 4 w,constant (unary row) w,field 3 w,field 5 w]
  have hArgs (row : ℕ) : PolyTimeComputable (args row) := by
    apply tuple_polytime [constant (unary 0),field 4,constant (unary row),field 3,field 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hConst _
  let endpoint (row : ℕ) := lookup ∘ args row
  have hEndpoint (row : ℕ) : PolyTimeComputable (endpoint row) := hLookup.comp (hArgs row)
  let rows (w : Str) := tup [field 6 w,endpoint 0 w]
  have hRows : PolyTimeComputable rows := (hField 6).tup2 (hEndpoint 0)
  let req (w : Str) := tup [field 0 w,field 1 w,field 2 w,rows w,field 3 w]
  have hReq : PolyTimeComputable req := by
    apply tuple_polytime [field 0,field 1,field 2,rows,field 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hRows
  refine ⟨fun w => tup [bell (req w),endpoint 1 w],(hBell.comp hReq).tup2 (hEndpoint 1),?_⟩
  intro n ambient place gates reports roster wires keys tail job hJob hAt hFit hSecond hGates hReports
  let live := wireList (List.ofFn fun i : Fin n => place (0,i))
  let resource := wireList (List.ofFn fun i : Fin n => place (1,i))
  let a : Fin 7 → Str := ![unary ambient,unary gates,unary reports,unary n,unary job,tup roster,live]
  let w := tup (List.ofFn a)
  have hA (i : Fin 7) : field i w = a i := hF i a
  have hRoot (r : ℕ) (hr : r*n+n ≤ wires.length) :
      endpoint r w = tup ((wires.drop (r*n)).take n) := by
    change lookup (tup [constant (unary 0) w,field 4 w,constant (unary r) w,field 3 w,field 5 w]) = _
    rw [hVal,hVal,hA 4,hA 3,hA 5]
    exact hl roster wires keys tail 0 job r n (by simpa using hJob) (by simpa using hAt) hr
  have hInput : rows w = packetRows place := by
    change tup [field 6 w,endpoint 0 w] = _
    rw [hA 6,hRoot 0 (by omega),Nat.zero_mul,List.drop_zero,hSecond]
    rfl
  have hReq' : req w = tup [unary ambient,unary gates,unary reports,packetRows place,unary n] := by
    change tup [field 0 w,field 1 w,field 2 w,rows w,field 3 w] = _
    rw [hA 0,hA 1,hA 2,hA 3,hInput]
    rfl
  change tup [bell (req w),endpoint 1 w] = _
  rw [hReq',hb place gates reports (by simpa using hGates) (by simpa using hReports),
    hRoot 1 (by omega),Nat.one_mul]

/-- Compile one terminal Z read on the verifier's current physical packet
in its existing coordinate order. No quantum gates are added. -/
theorem targetTerminalReadProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 1 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,unary n,
        wireList (List.ofFn fun i : Fin n => place (0,i))]) =
        evalProgram ambient gates reports (nativePacketReadEval .z place) le_rfl := by
  obtain ⟨read,hRead,hr⟩ := packetCliffordProgramFromRows_polytime ([] : List (PacketGate 1)) [0]
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let row := selfDelim ∘ field 4
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp (hField 4)
  let args (w : Str) := tup [field 0 w,field 1 w,field 2 w,row w,field 3 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,field 2,row,field 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hRow
  refine ⟨read ∘ args,hRead.comp hArgs,?_⟩
  intro n ambient place gates reports hReports
  let live := wireList (List.ofFn fun i : Fin n => place (0,i))
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,unary n,live]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  have hRow' : row w = packetRows place := by
    change selfDelim (field 4 w) = _
    rw [hA 4]
    simp only [packetRows,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  change read (tup [field 0 w,field 1 w,field 2 w,row w,field 3 w]) = _
  rw [hA 0,hA 1,hA 2,hRow',hA 3]
  exact hr place gates reports (by simp) (by simpa using hReports)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetNativeSchedule


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open Distillation RealCompilerLayout

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetWord

private theorem cvqcPrivate2_countGateBit_polytime (tag : Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ w : Str, f w = unary (w.count tag) := by
  let emit (b : Bool) : Str := if b = tag then [true] else []
  let f := StringTransducers.rewriteBits [] [] emit
  refine ⟨f,StringTransducers.rewriteBits_polytime ..,?_⟩
  intro w
  simp only [f,StringTransducers.rewriteBits,List.nil_append,List.append_nil]
  induction w with
  | nil => rfl
  | cons b tail ih =>
    rw [List.flatMap_cons,ih,List.count_cons]
    by_cases h : b = tag
    · simp [emit,h,unary,List.replicate_succ]
    · simp [emit,h]

private theorem cvqcPrivate2_gatePreparationJobs_prefix_length (nodes : ℕ) (tags : Str) :
    (tags.flatMap (gatePreparationJobs nodes)).length = tags.count false + tags.count true*(14+271*nodes) := by
  induction tags with
  | nil => simp
  | cons b rest ih =>
    have hh : (gatePreparationJobs nodes false).length = 1 := rfl
    have hc : (gatePreparationJobs nodes true).length = 14+271*nodes := by
      have hNode : cczDistillationNodeJobs.length = 271 := by
        simp only [cczDistillationNodeJobs,List.length_append,List.length_replicate]
      have hEval : cczEvaluationJobs.length = 14 := by
        simp only [cczEvaluationJobs,List.length_append,List.length_replicate,List.length_singleton]
      have hRepeated (m : ℕ) : (List.replicate m cczDistillationNodeJobs).flatten.length = 271*m := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.replicate_succ,List.flatten_cons,List.length_append,hNode,ih]
          omega
      rw [gatePreparationJobs,List.length_append,hEval,hRepeated]
    rw [List.flatMap_cons,List.length_append,ih,List.count_cons,List.count_cons]
    cases b <;> simp [hh,hc,Nat.add_mul] <;> omega

/-- Compute a job's absolute original roster address from the literal
compiled word and the public number of auxiliary nodes per CCZ. -/
theorem targetInstructionRosterBase_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C i, i ≤ (compiledTargetWord lam C).length →
      f (tup [commonInput lam C,unary i]) = unary (targetInstructionRosterBase lam C i) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨target,hTarget,hT⟩ := compiledTargetCircuit_polytime
  obtain ⟨tags,hTags,hTag⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨fourteen,hFourteen,hF⟩ := tupField_polytime (3 : Fin 4)
  obtain ⟨width,hWidth,hW⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨nNodes,hNodes,hN⟩ := UnaryVariableDivision.div
    (sub (argument (0 : Fin 1)) (constant 1)) (constant 13)
  obtain ⟨take,hTake,ht⟩ := rawBitSlice_polytime
  obtain ⟨nH,hNH,hH⟩ := cvqcPrivate2_countGateBit_polytime false
  obtain ⟨nC,hNC,hC⟩ := cvqcPrivate2_countGateBit_polytime true
  obtain ⟨addJobs,hAdd,hA⟩ := add (add (argument (0 : Fin 4)) (argument 1))
    (mul (argument 2) (add (constant 14) (mul (constant 271) (argument 3))))
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let compiledTags := tags ∘ compile ∘ pair 0
  have hCompiledTags : PolyTimeComputable compiledTags := hTags.comp (hCompile.comp (hPair 0))
  let tagPrefix (w : Str) := take (tup [compiledTags w,zero w,pair 1 w])
  have hPrefix : PolyTimeComputable tagPrefix := by
    apply hTake.comp
    apply tuple_polytime [compiledTags,zero,pair 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hCompiledTags
    · exact hZero
    · exact hPair 1
  let nodes := nNodes ∘ selfDelim ∘ fourteen ∘ header ∘ pair 0
  have hNodeCount : PolyTimeComputable nodes := hNodes.comp
    (StringTransducers.selfDelim_polytime.comp (hFourteen.comp (hHeader.comp (hPair 0))))
  let data := width ∘ target ∘ pair 0
  have hData : PolyTimeComputable data := hWidth.comp (hTarget.comp (hPair 0))
  let args (w : Str) := tup [data w,nH (tagPrefix w),nC (tagPrefix w),nodes w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [data,nH ∘ tagPrefix,nC ∘ tagPrefix,nodes]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hData
    · exact hNH.comp hPrefix
    · exact hNC.comp hPrefix
    · exact hNodeCount
  refine ⟨addJobs ∘ args,hAdd.comp hArgs,?_⟩
  intro lam C i hi
  let x := commonInput lam C
  let w := tup [x,unary i]
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let n := ambientWidth C.n (targetTicketBits lam C)
  let word := compiledTargetWord lam C
  let tagsBefore := (word.map PhysicalEmitter.gateTag).take i
  have h0 : pair 0 w = x := hP 0 ![x,unary i]
  have h1 : pair 1 w = unary i := hP 1 ![x,unary i]
  have hData' : data w = unary n := by
    change width (target (pair 0 w)) = _
    rw [h0,show target x = (compiledTargetCircuit lam C).encode from hT lam C]
    exact hW ![unary n,encCirc (compiledTargetCircuit lam C).circ,wireList (compiledTargetCircuit lam C).outW]
  have hPrefix' : tagPrefix w = tagsBefore := by
    have hTags' : compiledTags w = word.map PhysicalEmitter.gateTag := by
      change tags (compile (pair 0 w)) = _
      rw [h0,show compile x = PhysicalEmitter.encodeWord word from hc lam C,hTag]
    have hz : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
    change take (tup [compiledTags w,zero w,pair 1 w]) = _
    rw [hTags',hz,h1,ht _ 0 i (by simpa only [Nat.zero_add,List.length_map,word] using hi),List.drop_zero]
  have hNodes' : nodes w = unary (cczDistillationNodes depth) := by
    change nNodes (selfDelim (fourteen (header (pair 0 w)))) = _
    rw [h0,show header x = preparationTapeHeader μ from hh lam C,
      show fourteen (preparationTapeHeader μ) = unary (14^depth) from
        hF ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]]
    have hIn : selfDelim (unary (14^depth)) = input (![14^depth] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hIn,hN]
    rfl
  change addJobs (tup [data w,nH (tagPrefix w),nC (tagPrefix w),nodes w]) = _
  rw [hData',hPrefix',hH,hC,hNodes']
  change addJobs (input ![n,tagsBefore.count false,tagsBefore.count true,cczDistillationNodes depth]) = _
  rw [hA]
  change unary (n+(tagsBefore.count false)+tagsBefore.count true*(14+271*cczDistillationNodes depth)) =
    unary (targetInstructionRosterBase lam C i)
  congr 1
  rw [Nat.add_assoc,← cvqcPrivate2_gatePreparationJobs_prefix_length]
  simp only [targetInstructionRosterBase,tagsBefore,← List.map_take,List.flatMap_map,Function.comp_def,n,word,μ,depth]

/-- Select the wire and its H resource from the same original compiled
instruction. The emitted pair feeds the public Bell program and live table. -/
theorem targetHadamardSchedule_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (compiledTargetWord lam C).length)
      (wire : Fin (ambientWidth C.n (targetTicketBits lam C))),
      (compiledTargetWord lam C)[i] = .h wire →
      f (tup [commonInput lam C,unary i.val]) =
        tup [unary wire.val,unary (targetInstructionRosterBase lam C i.val)] := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨records,hRecords,hr⟩ := PhysicalEmitter.gateRecords_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨base,hBase,hb⟩ := targetInstructionRosterBase_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let fetch (w : Str) := lookup (tup [pair 1 w,records (compile (pair 0 w))])
  have hFetch : PolyTimeComputable fetch := hLookup.comp ((hPair 1).tup2 (hRecords.comp (hCompile.comp (hPair 0))))
  let operand := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hOperand : PolyTimeComputable operand := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [operand (fetch w),base w],(hOperand.comp hFetch).tup2 hBase,?_⟩
  intro lam C i wire hi
  let x := commonInput lam C
  let word := compiledTargetWord lam C
  let w := tup [x,unary i.val]
  have hFetch' : fetch w = PhysicalEmitter.encodeGate (.h wire) := by
    change lookup (tup [pair 1 w,records (compile (pair 0 w))]) = _
    rw [show pair 0 w = x from hP 0 ![x,unary i.val],show pair 1 w = unary i.val from hP 1 ![x,unary i.val],
      show compile x = PhysicalEmitter.encodeWord word from hc lam C,hr,
      hl _ _ (by simpa only [List.length_map,word] using i.isLt),List.getElem_map]
    exact congrArg PhysicalEmitter.encodeGate hi
  have hWire : operand (PhysicalEmitter.encodeGate (.h wire)) = unary wire.val := by
    simp only [operand,PhysicalEmitter.encodeGate,encNat,unary,StringTransducers.rewriteBits,List.flatMap_cons,
      List.flatMap_append,List.flatMap_nil,Bool.false_eq_true,if_false,List.nil_append,List.append_nil]
    generalize wire.val = m
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,ih]
  change tup [operand (fetch w),base w] = _
  rw [hFetch',hWire,hb lam C i.val i.isLt.le]

/-- Extract the ordered logical operands of the terminal Z reads in uniform
polynomial time from the original target input. -/
theorem targetTerminalWires_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = wireList (targetTerminalWires lam C) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetCircuit_polytime
  obtain ⟨out,hOut,ho⟩ := tupField_polytime (2 : Fin 3)
  refine ⟨out ∘ compile,hOut.comp hCompile,?_⟩
  intro lam C
  change out (compile (commonInput lam C)) = _
  rw [hc]
  exact ho ![unary (compiledTargetCircuit lam C).n,encCirc (compiledTargetCircuit lam C).circ,
    wireList (compiledTargetCircuit lam C).outW]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOutput


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout

/-- The terminal report is accepted exactly when every packet decodes.
All decoded bit values are returned in their chronological order. -/
def targetTerminalOutput (answers : List (Option Bool)) : Option Str :=
  if answers.all Option.isSome then some (answers.map fun answer => answer.getD false) else none

theorem targetTerminalOutput_isSome (answers : List (Option Bool)) :
    (targetTerminalOutput answers).isSome = answers.all Option.isSome := by
  unfold targetTerminalOutput
  cases answers.all Option.isSome <;> rfl

/-- An accepted sample records exactly the successful bit decoded at each
terminal position. -/
theorem targetTerminalOutput_eq_some_iff (answers : List (Option Bool)) (sample : Str) :
    targetTerminalOutput answers = some sample ↔ answers = sample.map some := by
  constructor
  · intro h
    have hPresent : answers.all Option.isSome = true := by
      rw [← targetTerminalOutput_isSome,h]
      rfl
    have hBits : answers.map (fun answer => answer.getD false) = sample := by
      unfold targetTerminalOutput at h
      rw [if_pos hPresent,Option.some.injEq] at h
      exact h
    rw [← hBits,List.map_map]
    have hMap : answers.map ((some : Bool → Option Bool) ∘ fun answer => answer.getD false) = answers.map id := by
      apply List.map_congr_left
      intro answer hMem
      have hs := List.all_eq_true.mp hPresent answer hMem
      obtain ⟨bit,rfl⟩ := Option.isSome_iff_exists.mp hs
      rfl
    simpa only [List.map_id] using hMap.symm
  · rintro rfl
    unfold targetTerminalOutput
    have hPresent : (sample.map some).all Option.isSome = true := by simp
    rw [if_pos hPresent,List.map_map]
    change some (sample.map id) = some sample
    rw [List.map_id]

theorem targetTerminalOutput_nativeOrder (lam : ℕ) (C : TargetCircuit)
    (x : Qubits (ambientWidth C.n (targetTicketBits lam C))) :
    targetTerminalOutput ((targetTerminalWires lam C).map (fun i => some (x i))) =
      ambientReadout (targetTicketBits lam C) C x := by
  rw [← targetTerminalWires_readout]
  unfold targetTerminalOutput
  simp only [List.all_map,Function.comp_def,Option.isSome_some,List.map_map,Option.getD_some]
  rw [if_pos (List.all_eq_true.mpr fun _ _ => rfl)]

private theorem cvqcPrivate3_mapTerminalAnswer_polytime (spec : Option Bool → Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ answers : List (Option Bool),
      f (tup (answers.map encOptBool)) = answers.map spec := by
  let field (w : Str) := [spec (if w.getD 0 false then some (w.getD 1 false) else none)]
  obtain ⟨read,hRead,hr⟩ := FiniteStateReadout.bounded_polytime 2 field
  have hField (answer : Option Bool) : read (encOptBool answer) = [spec answer] := by
    rw [hr _ (by cases answer <;> simp [encOptBool])]
    cases answer <;> rfl
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hRead
  refine ⟨f,hf,?_⟩
  intro answers
  rw [h,List.flatMap_map,List.flatMap_congr (fun x _ => hField x)]
  induction answers with
  | nil => rfl
  | cons a tail ih => simp [ih]

/-- Assemble the final verifier output from the actual terminal decoder
replies. Their success flags determine acceptance and their bits determine
the returned sample. -/
theorem targetTerminalOutput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ answers : List (Option Bool), f (tup (answers.map encOptBool)) = encOpt (targetTerminalOutput answers) := by
  obtain ⟨flags,hFlags,hf⟩ := cvqcPrivate3_mapTerminalAnswer_polytime Option.isSome
  obtain ⟨bits,hBits,hb⟩ := cvqcPrivate3_mapTerminalAnswer_polytime (fun v => v.getD false)
  obtain ⟨select,hSelect,hs⟩ := unaryTupleLookup_polytime
  let check (w : Str) := unary (w.foldl Bool.and true).toNat
  have hCheck : PolyTimeComputable check := FiniteStateReadout.polytime Bool.and (fun b => unary b.toNat) true
  have hFold (w : Str) (b : Bool) : w.foldl Bool.and b = (b && w.all id) := by
    induction w generalizing b with
    | nil => cases b <;> rfl
    | cons a w ih => simp [ih,Bool.and_assoc]
  let fail := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hFail : PolyTimeComputable fail := StringTransducers.rewriteBits_polytime ..
  let accept (w : Str) := true :: bits w
  have hAccept : PolyTimeComputable accept := (StringTransducers.prepend_polytime [true]).comp hBits
  refine ⟨fun w => select (tup [check (flags w),tup [fail w,accept w]]),
    hSelect.comp ((hCheck.comp hFlags).tup2 (hFail.tup2 hAccept)),?_⟩
  intro answers
  let w := tup (answers.map encOptBool)
  have hFail' : fail w = [false] := by simp [fail,StringTransducers.rewriteBits]
  have hFlag' : check (flags w) = unary (answers.all Option.isSome).toNat := by
    change unary (List.foldl Bool.and true (flags w)).toNat = _
    rw [show flags w = answers.map Option.isSome from hf answers,hFold]
    simp [List.all_map]
  have hAccept' : accept w = encOpt (some (answers.map fun a => a.getD false)) :=
    congrArg (fun xs => true::xs) (hb answers)
  change select (tup [check (flags w),tup [fail w,accept w]]) = _
  rw [hFlag',hFail',hAccept']
  unfold targetTerminalOutput
  by_cases h : answers.all Option.isSome = true
  · rw [h]
    change select (tup [unary 1,tup [[false],encOpt (some _)]]) = _
    rw [hs [[false],encOpt (some _)] 1 (by simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT])]
    rfl
  · have hh : answers.all Option.isSome = false := Bool.eq_false_of_not_eq_true h
    rw [hh]
    change select (tup [unary 0,tup [[false],encOpt (some _)]]) = _
    rw [hs [[false],encOpt (some _)] 0 (by simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT])]
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZOperands


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout Distillation

/-- The operand order is the order of the original compiled instruction. -/
def PhysicalEmitter.operands {n : ℕ} : RealInstr n → List (Fin n)
  | .h i => [i]
  | .ccz i j k => [i,j,k]

/-- Remove a one-bit prefix while preserving every subsequent bit. -/
theorem dropLeadingBit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (tag : Bool) (w : Str), f (tag::w) = w := by
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨subtract,hSubtract,hsub⟩ := sub (argument (0 : Fin 1)) (constant 1)
  let length (w : Str) := subtract (selfDelim (unary w.length))
  have hLength : PolyTimeComputable length := hSubtract.comp
    (StringTransducers.selfDelim_polytime.comp unaryLength_polytime)
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
    funext w
    simp [StringTransducers.rewriteBits,List.flatMap_singleton']
  have hId : PolyTimeComputable (id : Str → Str) := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  let args (w : Str) := tup [w,one w,length w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [id,one,length]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hId
    · exact hOne
    · exact hLength
  refine ⟨slice ∘ args,hSlice.comp hArgs,?_⟩
  intro tag w
  have ho : one (tag::w) = unary 1 := by simp [one,StringTransducers.rewriteBits,unary]
  have hLen : length (tag::w) = unary w.length := by
    change subtract (selfDelim (unary (w.length+1))) = _
    have hx : selfDelim (unary (w.length+1)) = UnaryTupleArithmetic.input (![w.length+1] : Fin 1 → ℕ) := by
      simp [UnaryTupleArithmetic.input,tup]
    rw [hx,hsub]
    rfl
  change slice (tup [tag::w,one (tag::w),length (tag::w)]) = _
  rw [ho,hLen,hs _ 1 _ (by simp [Nat.add_comm]),List.drop_succ_cons,List.drop_zero,List.take_length]

/-- Reframe the literal operand bytes of a compiled instruction as a list
of publicly addressed target wires. -/
theorem PhysicalEmitter.gateOperands_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n : ℕ} (g : RealInstr n), f (PhysicalEmitter.encodeGate g) = wireList (PhysicalEmitter.operands g) := by
  obtain ⟨tail,hTail,ht⟩ := dropLeadingBit_polytime
  let reframe := StringTransducers.rewriteBits [] [] (fun b => if b then [true,true] else [false])
  have hReframe : PolyTimeComputable reframe := StringTransducers.rewriteBits_polytime ..
  refine ⟨reframe ∘ tail,hReframe.comp hTail,?_⟩
  let emit (b : Bool) : Str := if b then [true,true] else [false]
  have hUnit (j : ℕ) : (encNat j).flatMap emit = selfDelim (unary j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (true :: encNat j).flatMap emit = selfDelim (true :: unary j)
      rw [List.flatMap_cons,ih]
      rfl
  intro n g
  cases g with
  | h i =>
    change reframe (tail (false :: encNat i.val)) = _
    rw [ht]
    simpa only [reframe,StringTransducers.rewriteBits,List.nil_append,List.append_nil,operands,wireList,
      List.map_cons,List.map_nil,tup,List.flatMap_cons,List.flatMap_nil] using hUnit i.val
  | ccz i j k =>
    change reframe (tail (true :: (encNat i.val ++ encNat j.val ++ encNat k.val))) = _
    rw [ht]
    simp only [reframe,StringTransducers.rewriteBits,List.nil_append,List.append_nil,operands]
    change (encNat i.val ++ encNat j.val ++ encNat k.val).flatMap emit = wireList [i,j,k]
    rw [List.flatMap_append,List.flatMap_append,hUnit,hUnit,hUnit]
    simp [wireList,tup,List.append_assoc]

/-- Obtain the actual wire ordinals and the opening absolute resource
address for a literal gate of the compiled target. -/
theorem targetInstructionOperands_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (compiledTargetWord lam C).length),
      f (tup [commonInput lam C,unary i.val]) =
        tup [wireList (PhysicalEmitter.operands ((compiledTargetWord lam C)[i])),
          unary (targetInstructionRosterBase lam C i.val)] := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨records,hRecords,hr⟩ := PhysicalEmitter.gateRecords_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨base,hBase,hb⟩ := targetInstructionRosterBase_polytime
  obtain ⟨operands,hOperands,ho⟩ := PhysicalEmitter.gateOperands_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let fetch (w : Str) := lookup (tup [pair 1 w,records (compile (pair 0 w))])
  have hFetch : PolyTimeComputable fetch := hLookup.comp ((hPair 1).tup2 (hRecords.comp (hCompile.comp (hPair 0))))
  refine ⟨fun w => tup [operands (fetch w),base w],(hOperands.comp hFetch).tup2 hBase,?_⟩
  intro lam C i
  let x := commonInput lam C
  let word := compiledTargetWord lam C
  let w := tup [x,unary i.val]
  have hFetch' : fetch w = PhysicalEmitter.encodeGate word[i] := by
    change lookup (tup [pair 1 w,records (compile (pair 0 w))]) = _
    rw [show pair 0 w = x from hP 0 ![x,unary i.val],show pair 1 w = unary i.val from hP 1 ![x,unary i.val],
      show compile x = PhysicalEmitter.encodeWord word from hc lam C,hr,
      hl _ _ (by simpa only [List.length_map,word] using i.isLt),List.getElem_map]
    rfl
  change tup [operands (fetch w),base w] = _
  rw [hFetch',ho,hb lam C i.val i.isLt.le]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetHonestMarginal


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode RealCompilerLayout

/-- Read only the verifier's selected logical output wires, in their declared
order, by the original strict trap decoder on each reported packet. -/
noncomputable def targetSelectedTerminalOutput {v n : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v n) (wires : List (Fin n)) (raw : RegisterBasis v n) : Option Str :=
  targetTerminalOutput (wires.map fun i => MeasurementBasis.z.decode v π (keys i) (raw i))

/-- A fully decoded physical basis coordinate gives the same ordered output
under the verifier's selected readout. -/
theorem targetSelectedTerminalOutput_of_decode {v n : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v n) (wires : List (Fin n)) (raw : RegisterBasis v n) (y : Qubits n)
    (hDecode : decodeRegisterZ v n π keys raw = some y) :
    targetSelectedTerminalOutput π keys wires raw = some (wires.map y) := by
  have hAt (i : Fin n) : MeasurementBasis.z.decode v π (keys i) (raw i) = some (y i) :=
    (decodeRegisterZ_eq_some v n π keys raw y).mp hDecode i
  apply (targetTerminalOutput_eq_some_iff _ _).mpr
  simp only [hAt,List.map_map,Function.comp_def]

/-- Summing the physical terminal reports and all unmeasured logical
coordinates gives the ideal Born marginal. In particular no terminal
trap/code rejection has positive weight on correctly encoded data. -/
theorem targetSelectedTerminalOutput_weight {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v n) (wires : List (Fin n)) (ψ : Qubits n → Ref → ℂ) (r : Ref) (sample : Option Str) :
    (∑ raw : RegisterBasis v n, if targetSelectedTerminalOutput π keys wires raw = sample then
      ‖encodeRegister v n π keys ψ raw r‖ ^ 2 else 0) =
    ∑ y : Qubits n, if some (wires.map y) = sample then ‖ψ y r‖ ^ 2 else 0 := by
  classical
  let accepted (y : Qubits n) := some (wires.map y) = sample
  let weight (raw : RegisterBasis v n) := ‖encodeRegister v n π keys ψ raw r‖ ^ 2
  let branch (raw : RegisterBasis v n) (y : Qubits n) :=
    if decodeRegisterZ v n π keys raw = some y then weight raw else 0
  have hAt (raw : RegisterBasis v n) :
      (if targetSelectedTerminalOutput π keys wires raw = sample then weight raw else 0) =
        ∑ y : Qubits n, if accepted y then branch raw y else 0 := by
    cases hDecode : decodeRegisterZ v n π keys raw with
    | none =>
      have hZero : weight raw = 0 := by simp only [weight,encodeRegister_decodeZ_factor,hDecode,norm_zero,zero_pow,ne_eq,
          OfNat.ofNat_ne_zero,not_false_eq_true]
      rw [hZero,ite_self]
      simp [branch,hDecode]
    | some y =>
      rw [targetSelectedTerminalOutput_of_decode π keys wires raw y hDecode]
      have hTerm (z : Qubits n) : (if accepted z then branch raw z else 0) =
          if z = y then (if accepted y then weight raw else 0) else 0 := by
        by_cases he : z = y
        · subst z
          simp [branch,hDecode]
        · simp [branch,hDecode,he,Ne.symm he]
      rw [Finset.sum_congr rfl (fun z _ => hTerm z),Finset.sum_ite_eq']
      simp [accepted]
  change (∑ raw : RegisterBasis v n, if targetSelectedTerminalOutput π keys wires raw = sample then weight raw else 0) = _
  simp only [hAt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : accepted y
  · rw [if_pos (show some (wires.map y) = sample from h)]
    simp only [h,if_true,branch,weight]
    exact encodeRegister_decodeZ_weight v n π keys ψ y r
  · rw [if_neg (show ¬some (wires.map y) = sample from h)]
    simp only [if_neg h,Finset.sum_const_zero]

/-- On the compiler's public output order the selected terminal measurements
produce exactly the logical ambient readout marginal. -/
theorem targetHonestTerminalWeight {Ref : Type*} {v : ℕ} (lam : ℕ) (C : TargetCircuit)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (ψ : Qubits (ambientWidth C.n (targetTicketBits lam C)) → Ref → ℂ) (r : Ref) (sample : Option Str) :
    (∑ raw, if targetSelectedTerminalOutput π keys (targetTerminalWires lam C) raw = sample then
      ‖encodeRegister v _ π keys ψ raw r‖ ^ 2 else 0) =
    ∑ y, if ambientReadout (targetTicketBits lam C) C y = sample then ‖ψ y r‖ ^ 2 else 0 := by
  rw [targetSelectedTerminalOutput_weight]
  simp only [targetTerminalWires_readout]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetHonestReadout


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection TriorthogonalCCZ NativeEvalProgram Steane

/-- A full-width native command acts directly on the original core, with
exactly the shared interpreter's padded chronological projector. -/
theorem sharedEvalCoreStep_fullWidth {gates reports : ℕ} (E : EvalCircuit)
    (hGates : E.circ.flatten.length ≤ gates) (reply : Qubits reports) (ψ : QState E.N) (x : Qubits E.N) :
    sharedEvalCoreStep ψ (⟨E,le_rfl,hGates,reply⟩ : SharedEvalRecord E.N gates reports) x =
      if evalReport E reports x = reply then runLayered E.circ ψ x else 0 := by
  classical
  let e : Fin E.N ↪ Fin E.N := Fin.castLEEmb le_rfl
  have hWire (j : Fin E.N) : e j = j := Fin.ext rfl
  have hBasis : x ∘ e = x := funext fun j => congrArg x (hWire j)
  have hState : (fun a => ψ (replaceBits e x a)) = ψ := by
    funext a
    apply congrArg ψ
    funext j
    have h := replaceBits_inside e x a j
    rwa [hWire] at h
  change (if desiredReport E.outW (x ∘ e) = reply then runLayered (embedCircuit e E.circ) ψ x else 0) = _
  rw [runEmbedded_apply,hBasis,hState]
  rfl

/-- Terminal commands have no intervening circuit operations. Their
shared interpreter step projects the original core in the reported basis. -/
theorem sharedEvalCoreStep_nativeTerminal {v ambient gates reports : ℕ}
    (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient) (reply : Qubits reports) (ψ : QState ambient) (x : Qubits ambient) :
    let E := nativePacketReadEval .z place
    let record : SharedEvalRecord ambient gates reports := ⟨E,le_rfl,Nat.zero_le _,reply⟩
    sharedEvalCoreStep ψ record x = if evalReport E reports x = reply then ψ x else 0 :=
  sharedEvalCoreStep_fullWidth (nativePacketReadEval .z place) (Nat.zero_le gates) reply ψ x

/-- The beginning of a literal padded reply is the same ordered report
as the native command with its exact report width. -/
theorem evalReport_getD_padded {reports count : ℕ} (E : EvalCircuit) (hCount : count ≤ reports) (x : Qubits E.N) :
    (fun j : Fin count => (List.ofFn (evalReport E reports x)).getD j.val false) = evalReport E count x := by
  funext j
  have h : j.val < (List.ofFn (evalReport E reports x)).length := by
    rw [List.length_ofFn]
    exact j.isLt.trans_le hCount
  rw [List.getD_eq_getElem _ _ h,List.getElem_ofFn]
  rfl

/-- The H verifier consumes the actual two Bell packets at the beginning
of the honest shared interpreter's padded reply. -/
theorem targetNativeHadamardReport {v ambient reports : ℕ}
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (hCount : 2*(3*7^v) ≤ reports) (x : Qubits ambient) :
    let b := (ambientPacketBasis place x).1
    let E := nativeBellReadEval (pairs := 1) place
    let raw := List.ofFn (evalReport E reports x)
    nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0 = (b 0,b 1) := by
  intro b E raw
  dsimp only [raw]
  rw [evalReport_getD_padded E hCount x]
  exact congrFun (nativeBellReadEval_rawPairs (pairs := 1) place x) 0

/-- A terminal Z command consumes the actual ordered physical packet at
the beginning of the same public padded reply format. -/
theorem targetNativeTerminalReport {v ambient reports : ℕ}
    (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient) (hCount : 3*7^v ≤ reports) (x : Qubits ambient) :
    let E := nativePacketReadEval .z place
    let raw := List.ofFn (evalReport E reports x)
    nativeRawPacket (reports := 1) (fun j => raw.getD j.val false) 0 = (ambientPacketBasis place x).1 0 := by
  intro E raw
  dsimp only [raw]
  rw [evalReport_getD_padded E (show 1*(3*7^v) ≤ reports by simpa only [Nat.one_mul] using hCount) x]
  exact packetCliffordEval_rawPacket_of_length place [] [0] rfl x 0

/-- The literal padded H decoder rejects only zero-amplitude honest branches.
Every supported branch is the encoded logical H with its decoded frame. -/
theorem targetNativeHadamardFactor {Ref : Type*} {v n ambient reports : ℕ}
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (hCount : 2*(3*7^v) ≤ reports) (i : Fin n)
    (spectator : AmbientPacketReference place → Report v × (Off i → Report v) × Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (keys : RegisterKeys v n)
    (ψ : Qubits n → Ref → ℂ) (x : Qubits ambient) :
    let E := nativeBellReadEval (pairs := 1) place
    let basis := ambientPacketBasis place x
    let retained := spectator basis.2
    let padded := List.ofFn (evalReport E reports x)
    let raw := nativeBellRawPair (pairs := 1) (fun j => padded.getD j.val false) 0
    runLayered E.circ (ambientHonestHadamardState place i spectator π first second (encodeRegister v n π keys ψ)) x =
      match decodeBell v π (keys i) first raw with
      | none => 0
      | some b => authenticatedHadamardCoeff v π (keys i) first second raw b *
          encodeRegister v n π (Function.update keys i (absorbLogicalFrame π second b.1 b.2))
            (logicalHadamardAt i ψ) ((splitAt i (Report v)).symm (retained.1,retained.2.1)) retained.2.2 := by
  intro E basis retained padded raw
  have h := targetNativeHadamardReport place hCount x
  change raw = (basis.1 0,basis.1 1) at h
  rw [h]
  exact nativeBellReadEval_honestHadamardFactor place i spectator π first second keys ψ x

/-- The literal padded terminal Z decoder rejects only zero-amplitude honest
branches, leaving the remaining encoded state and all references intact. -/
theorem targetNativeTerminalFactor {Ref : Type*} {v n ambient reports : ℕ}
    (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient) (hCount : 3*7^v ≤ reports)
    (spectator : AmbientPacketReference place → RegisterBasis v n × Ref)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (n+1))
    (ψ : Qubits (n+1) → Ref → ℂ) (x : Qubits ambient) :
    let E := nativePacketReadEval .z place
    let basis := ambientPacketBasis place x
    let retained := spectator basis.2
    let padded := List.ofFn (evalReport E reports x)
    let raw := nativeRawPacket (reports := 1) (fun j => padded.getD j.val false) 0
    let input := ambientPacketState place fun b r => encodeRegister v (n+1) π keys ψ
      (Fin.snoc (spectator r).1 (b 0)) (spectator r).2
    runLayered E.circ input x =
      match decodeRawZ (strictDecZ (Steane.checks v)) π (keys (Fin.last n)) raw with
      | none => 0
      | some b => zBranchScale v (keys (Fin.last n)) raw *
          encodeRegister v n π (fun j => keys j.castSucc) (logicalReadLast .z b ψ) retained.1 retained.2 := by
  intro E basis retained padded raw input
  have h := targetNativeTerminalReport place hCount x
  change raw = basis.1 0 at h
  rw [h]
  have hRead := nativePacketReadEval_amplitude .z place
    (fun b r => encodeRegister v (n+1) π keys ψ (Fin.snoc (spectator r).1 b) (spectator r).2) x
  change runLayered E.circ input x = encodeRegister v (n+1) π keys ψ (Fin.snoc retained.1 (basis.1 0)) retained.2 at hRead
  exact hRead.trans ((physicalReadLast_eq_basisAmplitude .z (basis.1 0) (encodeRegister v (n+1) π keys ψ)
    retained.1 retained.2).symm.trans (physicalReadLast_z π keys ψ (basis.1 0) retained.1 retained.2))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZAuxiliary


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open Distillation TriorthogonalCCZ

/-- Fresh auxiliary packets used by one target CCZ invocation. The
magic triple is provided separately by the completed Section 10 tree. -/
inductive TargetCCZAuxPacket where
  | hadamard (call : Fin 4) (endpoint : Fin 2)
  | gadget (call : Fin 3) (endpoint : GadgetEndpoint 2)
  | lower (call : Fin 3) (port : Fin 2)

namespace TargetCCZAuxPacket

def kind : TargetCCZAuxPacket → PreparationTreeKind
  | .hadamard .. => .hadamard
  | .gadget .. => .cnotPair
  | .lower .. => .zero

def jobOffset : TargetCCZAuxPacket → ℕ
  | .hadamard g _ => 1+g.val
  | .gadget g _ => 5+g.val
  | .lower g port => 8+2*g.val+port.val

def row : (p : TargetCCZAuxPacket) → Fin p.kind.logicalWires
  | .hadamard _ e => e
  | .gadget _ e => PreparationTreeKind.cnotGadgetEndpoints e
  | .lower .. => ⟨0,by change 0 < 1; decide⟩

private theorem cvqcPrivate7_jobOffset_lt (p : TargetCCZAuxPacket) : p.jobOffset < cczEvaluationJobs.length := by
  have hLength : cczEvaluationJobs.length = 14 := rfl
  rw [hLength]
  cases p with
  | hadamard g e => have := g.isLt; simp only [jobOffset]; omega
  | gadget g e => have := g.isLt; simp only [jobOffset]; omega
  | lower g r => have := g.isLt; have := r.isLt; simp only [jobOffset]; omega

/-- The offsets in a target injection select the original fresh
Hadamard, decorated-pair, and zero preparation jobs. -/
theorem rosterKind (p : TargetCCZAuxPacket) : cczEvaluationJobs[p.jobOffset]? = some p.kind := by
  cases p with
  | hadamard g e => fin_cases g <;> rfl
  | gadget g e => fin_cases g <;> rfl
  | lower g r => fin_cases g <;> fin_cases r <;> rfl

end TargetCCZAuxPacket

/-- A target CCZ's auxiliaries lie in its own fixed evaluation prefix,
strictly before the auxiliary jobs of its Section 10 tree. -/
theorem targetCCZAuxRosterJob (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length)
    (a b c : Fin (ambientWidth C.n (targetTicketBits lam C))) (p : TargetCCZAuxPacket)
    (h : (compiledTargetWord lam C)[i] = .ccz a b c) :
    (protocolPreparationJobs lam C)[targetInstructionRosterBase lam C i.val+p.jobOffset]? = some p.kind := by
  let μ := protocolScale lam C.encode.length
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let n := ambientWidth C.n (targetTicketBits lam C)
  let word := compiledTargetWord lam C
  let nodes := cczDistillationNodes depth
  let job : RealInstr n → List PreparationTreeKind := gatePreparationJobs nodes ∘ PhysicalEmitter.gateTag
  let before := List.replicate n PreparationTreeKind.zero ++ (word.take i.val).flatMap job
  let after := (word.drop (i.val+1)).flatMap job
  have hWord : word = word.take i.val ++ word[i] :: word.drop (i.val+1) := by
    calc
      word = word.take i.val ++ word.drop i.val := (List.take_append_drop i.val word).symm
      _ = _ := congrArg (fun tail => word.take i.val ++ tail)
        (List.drop_eq_getElem_cons (show i.val < word.length from i.isLt))
  have hGate : job word[i] = cczEvaluationJobs ++ (List.replicate nodes cczDistillationNodeJobs).flatten := by
    rw [h]
    rfl
  have hJobs : protocolPreparationJobs lam C = before ++
      (cczEvaluationJobs ++ ((List.replicate nodes cczDistillationNodeJobs).flatten ++ after)) := by
    calc
      protocolPreparationJobs lam C = List.replicate n .zero ++ word.flatMap job := by
        simp only [protocolPreparationJobs,preparationJobs,List.flatMap_map,Function.comp_def,n,word,job,nodes,μ,depth]
      _ = _ := by
        nth_rw 1 [hWord]
        rw [List.flatMap_append,List.flatMap_cons,hGate]
        simp only [before,after,List.append_assoc]
  have hBase : targetInstructionRosterBase lam C i.val = before.length := by
    simp only [targetInstructionRosterBase,before,List.length_append,List.length_replicate,n,job,nodes,depth,word,μ]
  rw [hJobs,hBase,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left p.cvqcPrivate7_jobOffset_lt,p.rosterKind]

private theorem cvqcPrivate7_constantPacketField_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- Read one original auxiliary packet from the exact target CCZ roster.
Its key includes the terminal lower-track CNOTs for a gadget job. -/
theorem targetCCZAuxPreparedPacket_polytime (p : TargetCCZAuxPacket) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ v (roster wireWords rootDigits : List Str) (tail : List (Str × List Str)) (base height : ℕ)
        (hJob : base+p.jobOffset < roster.length),
        let bank := (tup wireWords,rootDigits) :: tail
        roster[base+p.jobOffset] = distillationKeyRecords bank →
        p.row.val*(3*7^v)+(3*7^v) ≤ wireWords.length →
        4^height ≤ bank.length →
        (∀ leaf ∈ bank, p.kind.resourceRows v ≤ leaf.2.length) →
        (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
        f (tup [unary (3*7^v),unary (4^height),unary base,tup roster]) =
          tup [tup ((wireWords.drop (p.row.val*(3*7^v))).take (3*7^v)),
            nativePacketKey (nativePreparedPacketKeys p.kind v bank 0 height p.row)] := by
  obtain ⟨address,hAddress,ha⟩ := cczRosterPacketLookup_polytime
  obtain ⟨key,hKey,hk⟩ := nativeRosterPacketKey_polytime
  obtain ⟨addBase,hAddBase,hb⟩ := add (argument (0 : Fin 1)) (constant p.jobOffset)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let offset := fun _ : Str => unary p.jobOffset
  let row := fun _ : Str => unary p.row.val
  let zero := fun _ : Str => unary 0
  let kind := fun _ : Str => p.kind.code
  let absJob := addBase ∘ selfDelim ∘ field 2
  have hJobWord : PolyTimeComputable absJob := hAddBase.comp (StringTransducers.selfDelim_polytime.comp (hField 2))
  let addressInput := [field 2,offset,row,field 0,field 3]
  let addresses (w : Str) := address (tup (addressInput.map fun fn => fn w))
  have hAddresses : PolyTimeComputable addresses := by
    apply hAddress.comp
    apply tuple_polytime addressInput
    intro f hf
    simp only [addressInput,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact cvqcPrivate7_constantPacketField_polytime _
  let keyInput := [field 0,zero,field 1,absJob,row,field 3]
  let keys (w : Str) := key (tup [kind w,tup (keyInput.map fun fn => fn w)])
  have hKeys : PolyTimeComputable keys := by
    apply hKey.comp
    apply (cvqcPrivate7_constantPacketField_polytime _).tup2
    apply tuple_polytime keyInput
    intro f hf
    simp only [keyInput,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hJobWord | exact cvqcPrivate7_constantPacketField_polytime _
  refine ⟨fun w => tup [addresses w,keys w],hAddresses.tup2 hKeys,?_⟩
  intro v roster wireWords digits tail base height hJob bank hRoster hWireFits hBank hWidth hDigits
  let n := 3*7^v
  let a : Fin 4 → Str := ![unary n,unary (4^height),unary base,tup roster]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hAddresses' : addresses w = tup ((wireWords.drop (p.row.val*n)).take n) := by
    change address (tup [field 2 w,unary p.jobOffset,unary p.row.val,field 0 w,field 3 w]) = _
    rw [hA,hA,hA]
    exact ha roster wireWords (tup digits) (tail.map fun leaf => tup [leaf.1,tup leaf.2])
      base p.jobOffset p.row.val n hJob (by simpa only [bank,distillationKeyRecords,List.map_cons] using hRoster) hWireFits
  have hAbsolute : absJob w = unary (base+p.jobOffset) := by
    change addBase (selfDelim (field 2 w)) = _
    rw [show field 2 w = unary base from hA 2]
    simpa only [UnaryTupleArithmetic.input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Matrix.cons_val_zero] using hb ![base]
  have hKeys' : keys w = nativePacketKey (nativePreparedPacketKeys p.kind v bank 0 height p.row) := by
    change key (tup [p.kind.code,tup [field 0 w,unary 0,field 1 w,absJob w,unary p.row.val,field 3 w]]) = _
    rw [hA,hA,hAbsolute,hA]
    exact hk p.kind v roster bank 0 height ⟨base+p.jobOffset,hJob⟩ p.row hRoster
      (by simpa only [Nat.zero_add] using hBank) hWidth hDigits
  change tup [addresses w,keys w] = _
  rw [hAddresses',hKeys']

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTerminalPath


set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 10100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ NativeEvalProgram RealCompilerLayout

/-- Read the packet currently occupying one logical slot of a physical
register, in the retained packet's original coordinate order. -/
def targetTerminalPacketPlace {n width ambient : ℕ} (place : Fin n × Fin width ↪ Fin ambient) (q : Fin n) :
    Fin 1 × Fin width ↪ Fin ambient :=
  ((⟨fun _ => q,fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin n).prodMap (Function.Embedding.refl _)).trans place

private def cvqcPrivate8_terminalPacketRecord {v n ambient gates reports : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin ambient)
    (q : Fin n) (raw : Qubits reports) : SharedEvalRecord ambient gates reports :=
  ⟨nativePacketReadEval .z (targetTerminalPacketPlace place q),le_rfl,Nat.zero_le gates,raw⟩

/-- The terminal slice of the original shared physical clock uses one
complete padded Z reply for each declared logical output wire. -/
def targetTerminalEvalRecords {v n ambient gates reports : ℕ} (place : Fin n × Fin (3*7^v) ↪ Fin ambient)
    (wires : List (Fin n)) (raw : Fin wires.length → Qubits reports) : List (SharedEvalRecord ambient gates reports) :=
  List.ofFn fun i => cvqcPrivate8_terminalPacketRecord place wires[i] (raw i)

/-- The suffix of Z-only physical commands is the original basis projection
onto the jointly recorded padded outcomes. -/
theorem targetTerminalEvalRecords_apply {v n ambient gates reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin n))
    (raw : Fin wires.length → Qubits reports) (ψ : QState ambient) (y : Qubits ambient) :
    (targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep ψ y =
      if (fun i => evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) reports y) = raw then ψ y else 0 := by
  classical
  let emit (q : Fin n) := evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place q)) reports y
  let project (r : Fin n × Qubits reports) := cvqcPrivate8_terminalPacketRecord (gates := gates) place r.1 r.2
  have hFold (rs : List (Fin n × Qubits reports)) (φ : QState ambient) :
      (rs.map project).foldl sharedEvalCoreStep φ y =
        if ∀ r ∈ rs, emit r.1 = r.2 then φ y else 0 := by
    induction rs generalizing φ with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons,List.foldl_cons,ih,List.forall_mem_cons]
      have h := sharedEvalCoreStep_nativeTerminal (gates := gates) (targetTerminalPacketPlace place r.1) r.2 φ y
      change sharedEvalCoreStep φ (project r) y = (if emit r.1 = r.2 then φ y else 0) at h
      rw [h]
      by_cases hHead : emit r.1 = r.2
      · simp [hHead]
      · by_cases hTail : ∀ a ∈ rs, emit a.1 = a.2 <;> simp [hHead]
  let rs := List.ofFn fun i : Fin wires.length => (wires[i],raw i)
  have hList : targetTerminalEvalRecords (gates := gates) place wires raw = rs.map project := by
    simp only [targetTerminalEvalRecords,rs,List.map_ofFn,Function.comp_def,project]
  rw [hList,hFold]
  congr 1
  apply propext
  constructor
  · intro h
    funext i
    exact h (wires[i],raw i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact congrFun h i

/-- The actual verifier decodes the prefix of each literal padded report
using the key of that terminal logical output packet. -/
noncomputable def targetTerminalReplyOutput {v n reports : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (wires : List (Fin n)) (raw : Fin wires.length → Qubits reports) : Option Str :=
  targetTerminalOutput (List.ofFn fun i =>
    let word := List.ofFn (raw i)
    MeasurementBasis.z.decode v π (keys wires[i]) (nativeRawPacket (reports := 1) (fun j => word.getD j.val false) 0))

theorem targetTerminalReplyOutput_onBasis {v n ambient reports : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin n)) (hCount : 3*7^v ≤ reports) (y : Qubits ambient) :
    targetTerminalReplyOutput π keys wires (fun i =>
      evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) reports y) =
      targetSelectedTerminalOutput π keys wires (ambientPacketBasis place y).1 := by
  unfold targetTerminalReplyOutput targetSelectedTerminalOutput
  apply congrArg targetTerminalOutput
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_map]
  · intro j hj hj'
    simp only [List.getElem_ofFn,List.getElem_map]
    have hj : j < wires.length := by simpa only [List.length_map] using hj'
    let address := targetTerminalPacketPlace place (wires[j]'hj)
    have hRead := targetNativeTerminalReport address hCount y
    change MeasurementBasis.z.decode v π (keys (wires[j]'hj))
      (nativeRawPacket (reports := 1) (fun k => (List.ofFn (evalReport (nativePacketReadEval .z address) reports y)).getD k.val false) 0) =
      MeasurementBasis.z.decode v π (keys (wires[j]'hj)) ((ambientPacketBasis place y).1 (wires[j]'hj))
    rw [hRead]
    apply congrArg
    funext p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    rfl

/-- Summing the literal terminal Eval paths on the original core returns
exactly the verifier's ordered Born marginal, with no honest rejection. -/
theorem targetTerminalEvalRecords_born {v n ambient gates reports : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin n)) (hCount : 3*7^v ≤ reports)
    (ψ : Qubits n → AmbientPacketReference place → ℂ) (sample : Option Str) :
    let input := ambientPacketState place (encodeRegister v n π keys ψ)
    (∑ raw : Fin wires.length → Qubits reports, if targetTerminalReplyOutput π keys wires raw = sample then
      bornWeight ((targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep input) else 0) =
      ∑ ref : AmbientPacketReference place, ∑ y : Qubits n, if some (wires.map y) = sample then ‖ψ y ref‖^2 else 0 := by
  classical
  intro input
  let emit (y : Qubits ambient) (i : Fin wires.length) := evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) reports y
  let weight (y : Qubits ambient) := ‖input y‖^2
  let value (y : Qubits ambient) := if targetTerminalReplyOutput π keys wires (emit y) = sample then weight y else 0
  have hSlice (raw : Fin wires.length → Qubits reports) :
      (if targetTerminalReplyOutput π keys wires raw = sample then
        bornWeight ((targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep input) else 0) =
      ∑ y : Qubits ambient, if raw = emit y then value y else 0 := by
    by_cases h : targetTerminalReplyOutput π keys wires raw = sample
    · rw [if_pos h]
      unfold bornWeight
      apply Finset.sum_congr rfl
      intro y _
      rw [targetTerminalEvalRecords_apply]
      by_cases he : raw = emit y
      · subst raw
        change ‖(if emit y = emit y then input y else 0)‖^2 = if emit y = emit y then value y else 0
        simp only [value,h,if_true,weight]
      · have he' : emit y ≠ raw := Ne.symm he
        change ‖(if emit y = raw then input y else 0)‖^2 = _
        simp [he,he']
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro y _
      by_cases he : raw = emit y
      · subst raw
        simp [value,h]
      · simp [he]
  simp only [hSlice]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  calc
    (∑ y : Qubits ambient, value y) = ∑ z, value ((ambientPacketBasis place).symm z) :=
      ((ambientPacketBasis place).symm.sum_comp value).symm
    _ = ∑ raw : RegisterBasis v n, ∑ ref : AmbientPacketReference place,
        if targetSelectedTerminalOutput π keys wires raw = sample then ‖encodeRegister v n π keys ψ raw ref‖^2 else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro r _
      simp only [value,emit,targetTerminalReplyOutput_onBasis π keys place wires hCount,weight,input,ambientPacketState,Equiv.apply_symm_apply]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ref _ => targetSelectedTerminalOutput_weight π keys wires ψ ref sample

/-- The literal guarded terminal callback on the original transcript sees the
exact same padded reports as the shared physical record array. -/
theorem targetTerminalReplyOutput_ofTranscript {v n reports : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (wires : List (Fin n)) (raw : Fin wires.length → Qubits reports) (tr : List (Str × Str)) (start cap : ℕ)
    (hRounds : start+wires.length ≤ tr.length) (hCount : 3*7^v ≤ reports)
    (hRaw : ∀ i : Fin wires.length, (tr[start+i.val]'(by have := i.isLt; omega)).2.take cap = List.ofFn (raw i)) :
    targetTerminalOutput (List.ofFn fun i : Fin wires.length =>
      let word := (tr[start+i.val]'(by have := i.isLt; omega)).2.take cap
      if 3*7^v ≤ word.length then MeasurementBasis.z.decode v π (keys wires[i])
        (nativeRawPacket (reports := 1) (fun j => word.getD j.val false) 0) else none) =
      targetTerminalReplyOutput π keys wires raw := by
  apply congrArg targetTerminalOutput
  apply congrArg List.ofFn
  funext i
  dsimp only
  rw [hRaw i,List.length_ofFn,if_pos hCount]

/-- A physical terminal suffix fed by the compiled logical state gives its
exact Born law. The original unmeasured reference contributes its norm
squared, allowing a subnormalized earlier preparation branch. -/
theorem targetTerminalEvalRecords_compiledBorn {v ambient gates reports : ℕ}
    (lam : ℕ) (C : TargetCircuit) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin ambient)
    (hCount : 3*7^v ≤ reports) (ξ : AmbientPacketReference place → ℂ) (sample : Option Str) :
    let wires := targetTerminalWires lam C
    let logical (y : Qubits (ambientWidth C.n (targetTicketBits lam C))) := RealInstr.run (compiledTargetWord lam C) (fun _ => false) y
    let input := ambientPacketState place (encodeRegister v _ π keys (fun y r => (logical y : ℂ) * ξ r))
    (∑ raw : Fin wires.length → Qubits reports, if targetTerminalReplyOutput π keys wires raw = sample then
      bornWeight ((targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep input) else 0) =
      (∑ ref : AmbientPacketReference place, ‖ξ ref‖^2) * compiledTargetLaw lam C sample := by
  classical
  intro wires logical input
  have h := targetTerminalEvalRecords_born (gates := gates) π keys place wires hCount (fun y r => (logical y : ℂ) * ξ r) sample
  change (∑ raw : Fin wires.length → Qubits reports, if targetTerminalReplyOutput π keys wires raw = sample then
      bornWeight ((targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep input) else 0) = _
  rw [h,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ref _
  change (∑ y, if some (wires.map y) = sample then ‖(logical y : ℂ) * ξ ref‖^2 else 0) =
    ‖ξ ref‖^2 * (∑ y, if ambientReadout (targetTicketBits lam C) C y = sample then (logical y)^2 else 0)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [show some (wires.map y) = ambientReadout (targetTicketBits lam C) C y from targetTerminalWires_readout lam C y]
  by_cases hy : ambientReadout (targetTicketBits lam C) C y = sample
  · rw [if_pos hy,if_pos hy,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
  · simp [hy]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZReadPackets


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation TriorthogonalCCZ

namespace TargetCCZAuxPacket

/-- One invocation of the native injection catalogue uses coordinate zero.
Its fresh arguments are supplied by the target instruction's roster. -/
def toUseAddress : TargetCCZAuxPacket → CCZNodeAuxPacket
  | .hadamard g e => CCZNodeAuxPacket.useH 0 g e
  | .gadget g e => CCZNodeAuxPacket.gadget 0 g e
  | .lower g r => CCZNodeAuxPacket.lower 0 g r

/-- Interpret the native injection's relative calls in the target roster. -/
def fromUseAddress : CCZNodeAuxPacket → TargetCCZAuxPacket
  | .inr (.inr (.inr (.inl (g,e)))) => .hadamard ⟨g.val%4,Nat.mod_lt _ (by decide)⟩ e
  | .inr (.inr (.inr (.inr (.inl (_,g,e))))) => .gadget g e
  | .inr (.inr (.inr (.inr (.inr (_,g,r))))) => .lower g r
  | _ => .lower 0 0

theorem fromUseAddress_toUseAddress (p : TargetCCZAuxPacket) : fromUseAddress p.toUseAddress = p := by
  cases p with
  | gadget g e => rfl
  | lower g r => rfl
  | hadamard g e =>
    change TargetCCZAuxPacket.hadamard ⟨(CCZNodeAuxPacket.hadamardRoster (.inl (0,g))).val%4,_⟩ e =
      TargetCCZAuxPacket.hadamard g e
    congr 1
    apply Fin.ext
    change (CCZNodeAuxPacket.hadamardRoster (.inl (0,g))).val%4 = g.val
    simp only [CCZNodeAuxPacket.hadamardRoster_use,Fin.val_zero,Nat.mul_zero,Nat.zero_add,Nat.mod_eq_of_lt g.isLt]

end TargetCCZAuxPacket

/-- The records and terminal replay keys of the original target CCZ
auxiliary jobs at the literal absolute instruction offset. -/
structure TargetCCZAuxiliaryBank (v base height : ℕ) (roster : List Str) where
  wires : TargetCCZAuxPacket → List Str
  rootDigits : TargetCCZAuxPacket → List Str
  tail : TargetCCZAuxPacket → List (Str × List Str)
  jobFits (p : TargetCCZAuxPacket) : base+p.jobOffset < roster.length
  original (p : TargetCCZAuxPacket) : roster[base+p.jobOffset]'(jobFits p) =
    distillationKeyRecords ((tup (wires p),rootDigits p) :: tail p)
  wireFits (p : TargetCCZAuxPacket) : p.row.val*(3*7^v)+(3*7^v) ≤ (wires p).length
  bankFits (p : TargetCCZAuxPacket) : 4^height ≤ ((tup (wires p),rootDigits p) :: tail p).length
  rowFits (p : TargetCCZAuxPacket) : ∀ leaf ∈ (tup (wires p),rootDigits p) :: tail p, p.kind.resourceRows v ≤ leaf.2.length
  digitFits (p : TargetCCZAuxPacket) : ∀ leaf ∈ (tup (wires p),rootDigits p) :: tail p, ∀ w ∈ leaf.2, w.length ≤ 2

noncomputable def TargetCCZAuxiliaryBank.packet {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (p : TargetCCZAuxPacket) : Str :=
  tup [tup (((R.wires p).drop (p.row.val*(3*7^v))).take (3*7^v)),nativePacketKey
    (nativePreparedPacketKeys p.kind v ((tup (R.wires p),R.rootDigits p) :: R.tail p) 0 height p.row)]

/-- The selected packet read by one native role. Incoming roles contain
the actual retained magic triple followed by the three live target records. -/
noncomputable def targetCCZUsePacketRecord {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (member : Fin 3 → Bool) (incoming : Fin 6 → Str) :
    CCZUsePacketChoice → Str
  | .inl r => incoming r
  | .inr q => R.packet (TargetCCZAuxPacket.fromUseAddress (q.selected fun _ => member))

private theorem cvqcPrivate9_targetCCZOneReadPacket_polytime (p : CCZUsePacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str),
        f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
          tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]) =
          targetCCZUsePacketRecord R member incoming p := by
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  cases p with
  | inl r =>
    obtain ⟨get,hGet,hg⟩ := tupField_polytime r
    refine ⟨get ∘ field 2,hGet.comp (hField 2),?_⟩
    intro v base height roster R member incoming
    change get (field 2 (tup [_,_,tup (List.ofFn incoming)])) = incoming r
    exact (congrArg get (hF 2 ![tup [unary (3*7^v),unary (4^height),unary base,tup roster],
      tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)])).trans (hg incoming)
  | inr q =>
    let choose (b : Bool) := TargetCCZAuxPacket.fromUseAddress (if b then q.ifTrue else q.ifFalse)
    choose get hGet hg using (fun b => targetCCZAuxPreparedPacket_polytime (choose b))
    obtain ⟨bit,hBit,hb⟩ := tupField_polytime q.selector.2
    obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
    let chooseBit := bit ∘ field 1
    let choices (w : Str) := tup [get false (field 0 w),get true (field 0 w)]
    refine ⟨fun w => lookup (tup [chooseBit w,choices w]),hLookup.comp
      ((hBit.comp (hField 1)).tup2 (((hGet false).comp (hField 0)).tup2 ((hGet true).comp (hField 0)))),?_⟩
    intro v base height roster R member incoming
    let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
    let bits (g : Fin 3) := unary (member g).toNat
    let fields : Fin 3 → Str := ![header,tup (List.ofFn bits),tup (List.ofFn incoming)]
    let w := tup (List.ofFn fields)
    have hHead : field 0 w = header := hF 0 fields
    have hChosen : chooseBit w = unary (member q.selector.2).toNat :=
      (congrArg bit (hF 1 fields)).trans (hb bits)
    have hGet' (b : Bool) : get b header = R.packet (choose b) := by
      let p := choose b
      exact hg b v roster (R.wires p) (R.rootDigits p) (R.tail p) base height (R.jobFits p)
        (R.original p) (R.wireFits p) (R.bankFits p) (R.rowFits p) (R.digitFits p)
    change lookup (tup [chooseBit w,tup [get false (field 0 w),get true (field 0 w)]]) = _
    rw [hChosen,hHead,hGet',hGet']
    have hSplit : targetCCZUsePacketRecord R member incoming (.inr q) = R.packet (choose (member q.selector.2)) := rfl
    rw [hSplit]
    cases member q.selector.2 with
    | false =>
      change lookup (tup [unary 0,tup [R.packet (choose false),R.packet (choose true)]]) = _
      rw [hl _ 0 (by simp)]
      rfl
    | true =>
      change lookup (tup [unary 1,tup [R.packet (choose false),R.packet (choose true)]]) = _
      rw [hl _ 1 (by simp)]
      rfl

/-- Read the original address and initial key of every packet needed by
any ordered native target-injection role list. -/
theorem targetCCZReadPacketsFromRoles_polytime {roles : ℕ} (plan : Fin roles → CCZUsePacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str),
        f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
          tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]) =
          tup (List.ofFn fun r => targetCCZUsePacketRecord R member incoming (plan r)) := by
  choose get hGet hg using (fun r => cvqcPrivate9_targetCCZOneReadPacket_polytime (plan r))
  refine ⟨fun w => tup ((List.ofFn get).map fun f => f w),tuple_polytime (List.ofFn get) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hGet r
  intro v base height roster R member incoming
  simp only [List.map_ofFn,Function.comp_def,fun r => hg r R member incoming]

/-- The ten target CCZ read stages use the same native instructions as
one injection inside a Section 10 block, with their own roster records. -/
theorem targetCCZReadPackets_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str),
        f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
          tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]) =
          tup (List.ofFn fun r => targetCCZUsePacketRecord R member incoming (cczUseReadRole split tracks 0 s r)) :=
  targetCCZReadPacketsFromRoles_polytime (cczUseReadRole split tracks 0 s)

/-- The actual read catalogue selects only incoming packets and fresh
arguments of this same injection. Mapping those relative addresses to
the target roster preserves each original native role. -/
theorem targetCCZReadRole_roundtrip (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 3 → Bool) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    let p := resolveUsePacket (fun _ => member) (cczUseReadRole split tracks 0 s r)
    Sum.map id (TargetCCZAuxPacket.toUseAddress ∘ TargetCCZAuxPacket.fromUseAddress) p = p := by
  refine cczUseReadRole_cases split tracks (fun _ => member) 0
    (fun p => Sum.map id (TargetCCZAuxPacket.toUseAddress ∘ TargetCCZAuxPacket.fromUseAddress) p = p)
    ?_ ?_ ?_ ?_ s r
  · intro r
    rfl
  · intro g e
    exact congrArg Sum.inr (congrArg TargetCCZAuxPacket.toUseAddress
      (TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g e)))
  · intro g e
    rfl
  · intro g r
    rfl

/-- Physical addresses for the actual target injection are resolved in
the literal read order. No auxiliary outside this instruction can be
selected by these role maps. -/
def targetCCZReadAddress (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 3 → Bool) (s : Fin 10) : Fin (cczUseReadRoleCount s) ↪ (Fin 6 ⊕ TargetCCZAuxPacket) where
  toFun r := Sum.map id TargetCCZAuxPacket.fromUseAddress
    (resolveUsePacket (fun _ => member) (cczUseReadRole split tracks 0 s r))
  inj' := by
    intro x y h
    apply cczUseReadRole_injective split tracks (fun _ => member) 0 s
    have he := congrArg (Sum.map (@id (Fin 6)) TargetCCZAuxPacket.toUseAddress) h
    change Sum.map id TargetCCZAuxPacket.toUseAddress
        (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseReadRole split tracks 0 s x))) =
      Sum.map id TargetCCZAuxPacket.toUseAddress
        (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseReadRole split tracks 0 s y))) at he
    rw [Sum.map_map,Sum.map_map,Function.id_comp,
      targetCCZReadRole_roundtrip split tracks member s x,targetCCZReadRole_roundtrip split tracks member s y] at he
    exact he

def targetCCZReadPlacement {width ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 3 → Bool) (s : Fin 10)
    (placement : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin width ↪ Fin ambient) :
    Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient :=
  ((targetCCZReadAddress split tracks member s).prodMap (Function.Embedding.refl _)).trans placement

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetRosterWire


set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation

/-- Decode a selected physical coordinate from the original roster's
literal job, leaf and wire fields. -/
theorem preparationRosterWireFromRecord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v depth bits base ambient sourceRounds (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes keys : List Str)
      (hLen : jobs.length = tapes.length)
      (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
      (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
        MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
      (addr : PreparedRosterAddress v depth jobs),
      let plans := preparationRosterPlans v depth bits π jobs tapes
      let copies := mbqcVerifierCopies 0 0 sourceRounds plans
      let reveals := preparationRosterRevealRows v depth bits π jobs tapes
      let roster := preparationSelectedRosterBank v base jobs reveals copies keys
      let global := preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys
      f (tup [unary addr.1.val,unary addr.2.1.val,unary addr.2.2.val,tup roster]) = unary (global addr).val := by
  obtain ⟨read,hRead,hr⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨wire,hWire,hw⟩ := tupField_polytime (0 : Fin 2)
  let job (w : Str) := read (tup [field 0 w,field 3 w])
  have hJob : PolyTimeComputable job := hRead.comp ((hField 0).tup2 (hField 3))
  let leaf (w : Str) := read (tup [field 1 w,job w])
  have hLeaf : PolyTimeComputable leaf := hRead.comp ((hField 1).tup2 hJob)
  let row := wire ∘ leaf
  have hRow : PolyTimeComputable row := hWire.comp hLeaf
  refine ⟨fun w => read (tup [field 2 w,row w]),hRead.comp ((hField 2).tup2 hRow),?_⟩
  intro v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr plans copies reveals roster global
  rcases addr with ⟨i,j,r⟩
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
  let hL : L.selected.length = jobs[i].realCopies depth :=
    preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
  let selected := Fin.cast hL.symm j
  let a : Fin 4 → Str := ![unary i.val,unary j.val,unary r.val,tup roster]
  let w := tup (List.ofFn a)
  have hA (q : Fin 4) : field q w = a q := hF q a
  let bank := L.distillationBank keys
  have hR : roster[i.val]? = some (distillationKeyRecords bank) :=
    (preparationRosterLeafPlacement_at v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i).trans
      (congrArg some (L.distillationBank_encode keys).symm)
  obtain ⟨hi,hRoster⟩ := List.getElem?_eq_some_iff.mp hR
  have hJob' : job w = distillationKeyRecords bank := by
    change read (tup [field 0 w,field 3 w]) = _
    rw [show field 0 w = unary i.val from hA 0,show field 3 w = tup roster from hA 3,hr _ _ hi,hRoster]
  have hBank : j.val < bank.length := by
    rw [show bank.length = L.selected.length from L.distillationBank_length keys,hL]
    exact j.isLt
  have hLeaf' : leaf w = tup [bank[j.val].1,tup bank[j.val].2] := by
    change read (tup [field 1 w,job w]) = _
    rw [show field 1 w = unary j.val from hA 1,hJob',distillationKeyRecords,hr _ _ (by simpa only [List.length_map] using hBank),
      List.getElem_map]
  have hBankRow : bank[j.val].1 = wireList (List.ofFn fun t => L.wire selected t) := by
    simp only [bank,PreparationLeafPlacement.distillationBank,List.getElem_ofFn]
    rfl
  have hRow' : row w = wireList (List.ofFn fun t => L.wire selected t) := by
    change wire (leaf w) = _
    rw [hLeaf',show wire (tup [bank[j.val].1,tup bank[j.val].2]) = bank[j.val].1 from hw ![bank[j.val].1,tup bank[j.val].2],hBankRow]
  change read (tup [field 2 w,row w]) = _
  rw [show field 2 w = unary r.val from hA 2,hRow']
  unfold wireList
  rw [hr _ _ (by simpa only [List.length_map,List.length_ofFn] using r.isLt),List.getElem_map,List.getElem_ofFn]
  rfl

/-- The placed selected coordinates are determined by the actual
serialized roster, so two certified charts of the same records agree. -/
theorem preparationRosterWirePlacement_eq_of_roster (v depth ambient : ℕ) (jobs : List PreparationTreeKind)
    (bits₁ base₁ rounds₁ bits₂ base₂ rounds₂ : ℕ) (π₁ π₂ : Equiv.Perm (Fin (3*7^v)))
    (tapes₁ keys₁ tapes₂ keys₂ : List Str)
    (hLen₁ : jobs.length = tapes₁.length) (hLen₂ : jobs.length = tapes₂.length)
    (hData₁ : base₁+mbqcPlanVertices (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁) ≤ ambient)
    (hData₂ : base₂+mbqcPlanVertices (preparationRosterPlans v depth bits₂ π₂ jobs tapes₂) ≤ ambient)
    (hKeys₁ : ((mbqcVerifierCopies 0 0 rounds₁ (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₁.length)
    (hKeys₂ : ((mbqcVerifierCopies 0 0 rounds₂ (preparationRosterPlans v depth bits₂ π₂ jobs tapes₂)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₂.length) :
    let roster₁ := preparationSelectedRosterBank v base₁ jobs (preparationRosterRevealRows v depth bits₁ π₁ jobs tapes₁)
      (mbqcVerifierCopies 0 0 rounds₁ (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁)) keys₁
    let roster₂ := preparationSelectedRosterBank v base₂ jobs (preparationRosterRevealRows v depth bits₂ π₂ jobs tapes₂)
      (mbqcVerifierCopies 0 0 rounds₂ (preparationRosterPlans v depth bits₂ π₂ jobs tapes₂)) keys₂
    roster₁ = roster₂ →
    preparationRosterWirePlacement v depth bits₁ base₁ ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ =
      preparationRosterWirePlacement v depth bits₂ base₂ ambient rounds₂ π₂ jobs tapes₂ keys₂ hLen₂ hData₂ hKeys₂ := by
  intro roster₁ roster₂ hRoster
  obtain ⟨f,_,hf⟩ := preparationRosterWireFromRecord_polytime
  ext addr
  have hFirst := hf v depth bits₁ base₁ ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ addr
  have hSecond := hf v depth bits₂ base₂ ambient rounds₂ π₂ jobs tapes₂ keys₂ hLen₂ hData₂ hKeys₂ addr
  let req (roster : List Str) := tup [unary addr.1.val,unary addr.2.1.val,unary addr.2.2.val,tup roster]
  change f (req roster₁) = _ at hFirst
  change f (req roster₂) = _ at hSecond
  have he := hFirst.symm.trans ((congrArg (f ∘ req) hRoster).trans hSecond)
  simpa only [unary,List.length_replicate] using congrArg List.length he

/-- Once two accepted banks share the original number of jobs, equality
of their tuple encodings identifies every record. -/
theorem preparationRosterRecords_eq_of_code {a b : List Str} (hLength : a.length = b.length)
    (hCode : tup a = tup b) : a = b := by
  obtain ⟨read,_,hr⟩ := unaryTupleLookup_polytime
  apply List.ext_getElem hLength
  intro i ha hb
  have he : read (tup [unary i,tup a]) = read (tup [unary i,tup b]) := by rw [hCode]
  exact (hr a i ha).symm.trans (he.trans (hr b i hb))

/-- The flattened permutation is determined coordinate by coordinate by
the original serialized ordered wire list. -/
theorem preparationPermutation_eq_of_code {n : ℕ} {a b : Equiv.Perm (Fin n)}
    (hCode : wireList (List.ofFn a) = wireList (List.ofFn b)) : a = b := by
  obtain ⟨read,_,hr⟩ := unaryTupleLookup_polytime
  ext i
  let ar := (List.ofFn a).map (fun j : Fin n => unary j.val)
  let br := (List.ofFn b).map (fun j : Fin n => unary j.val)
  have hAr : i.val < ar.length := by simpa only [ar,List.length_map,List.length_ofFn] using i.isLt
  have hBr : i.val < br.length := by simpa only [br,List.length_map,List.length_ofFn] using i.isLt
  have he : read (tup [unary i.val,tup ar]) = read (tup [unary i.val,tup br]) :=
    congrArg (fun s => read (tup [unary i.val,s])) hCode
  have hEq := (hr ar i.val hAr).symm.trans (he.trans (hr br i.val hBr))
  simp only [ar,br,List.getElem_map,List.getElem_ofFn,Fin.eta] at hEq
  simpa only [unary,List.length_replicate] using congrArg List.length hEq

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTerminalConsumedPads


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- The actual physical Pauli acts before the strict terminal decoder. The
measured physical report remains a fixed original ciphertext label. -/
noncomputable def terminalAttackedCipherBasis (v : ℕ) (π : Equiv.Perm (Positions v))
    (e p : Pad (Positions v)) (b : Bool) (raw : Report v) : ℂ :=
  encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0))) raw ()

private theorem cvqcPrivate11_terminalCipherBasis_decode (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (b : Bool) (raw : Report v) :
    cipherBasis v π p b raw =
      if MeasurementBasis.z.decode v π p raw = some b then zBranchScale v p raw else 0 := by
  classical
  change encrypt π p (encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0)) raw () =
    if decodeRawZ (strictDecZ (Steane.checks v)) π p raw = some b then zBranchScale v p raw else 0
  rw [decodeRawZ_branch]
  cases h : decodeRawZ (strictDecZ (Steane.checks v)) π p raw with
  | none => simp
  | some c => by_cases hc : c = b <;> simp [hc,zBranchScale,mul_assoc]

private theorem cvqcPrivate11_terminalCipherBasis_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (b : Bool) : ∑ raw, ‖cipherBasis v π p b raw‖ ^ 2 = 1 := by
  unfold cipherBasis
  rw [encrypt_preserves_weight,encodeWithTraps_preserves_weight]
  cases b <;> simp

private theorem cvqcPrivate11_sign_norm_terminal (a : ZMod 2) : ‖sign a‖ = 1 := by
  by_cases h : a = 0 <;> simp [sign,h]

/-- With the public report fixed, translating the entire consumed X mask
turns its sum into the complete honest Born sum. This keeps every copy of
the raw report available to an arbitrary ciphertext continuation. -/
theorem terminalCipherBasis_sum_fixedRaw (v : ℕ) (π : Equiv.Perm (Positions v))
    (b : Bool) (raw : Report v) :
    (∑ p : Report v × Report v, ‖cipherBasis v π (padComponents _ p) b raw‖ ^ 2) =
      (Fintype.card (Report v) : ℝ) := by
  classical
  let zeroPad : Pad (Positions v) := ⟨0,0⟩
  have hNorm (p : Report v × Report v) :
      ‖cipherBasis v π (padComponents _ p) b raw‖ ^ 2 =
        ‖cipherBasis v π zeroPad b (raw + p.1)‖ ^ 2 := by
    simp only [cipherBasis,encrypt,rawZIndex,padComponents,zeroPad,add_zero,zero_dotProduct,
      PauliBinary.sign_zero,norm_mul,cvqcPrivate11_sign_norm_terminal,one_mul]
    rfl
  simp only [hNorm]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  have h := Equiv.sum_comp (Equiv.addLeft raw) (fun r => ‖cipherBasis v π zeroPad b r‖ ^ 2)
  change (∑ x, ‖cipherBasis v π zeroPad b (raw + x)‖ ^ 2) = ∑ r, ‖cipherBasis v π zeroPad b r‖ ^ 2 at h
  rw [h,cvqcPrivate11_terminalCipherBasis_weight,mul_one]

private theorem cvqcPrivate11_terminalAttackedCipherBasis_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (e p : Pad (Positions v)) (b : Bool) (raw : Report v) :
    terminalAttackedCipherBasis v π e p b raw =
      MeasurementBasis.z.reportPhase e p raw *
        cipherBasis v π (MeasurementBasis.z.translateKey e p) b raw :=
  MeasurementBasis.z.amplitude_translateKey π e p
    (encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0)) raw ()

/-- If the original decoder accepts, only its decoded logical column can
contribute to an accepted low-weight terminal report. -/
theorem terminalAttackedCipherBasis_eq_zero_of_ne (v : ℕ) (π : Equiv.Perm (Positions v))
    (e p : Pad (Positions v)) (b c : Bool) (raw : Report v)
    (hLow : (MeasurementBasis.z.flipSupport e).card < 3 ^ v)
    (hDecode : MeasurementBasis.z.decode v π p raw = some b) (hNe : c ≠ b) :
    terminalAttackedCipherBasis v π e p c raw = 0 := by
  classical
  rw [cvqcPrivate11_terminalAttackedCipherBasis_eq,cvqcPrivate11_terminalCipherBasis_decode]
  by_cases h : MeasurementBasis.z.decode v π (MeasurementBasis.z.translateKey e p) raw = some c
  · rw [MeasurementBasis.z.decode_lowWeight π e p raw c hLow h] at hDecode
    split at hDecode
    · exact (hNe (Option.some.inj hDecode)).elim
    · cases hDecode
  · rw [if_neg h,mul_zero]

/-- A fixed low-weight error either vetoes all terminal samples or has the
same uniform original raw report, for every decoded bit and reference. -/
theorem terminalAttackedCipherBasis_sum_fixedRaw (v : ℕ) (π : Equiv.Perm (Positions v))
    (e : Pad (Positions v)) (b : Bool) (raw : Report v)
    (hLow : (MeasurementBasis.z.flipSupport e).card < 3 ^ v) :
    (∑ p : Report v × Report v, if MeasurementBasis.z.decode v π (padComponents _ p) raw = some b then
      ‖terminalAttackedCipherBasis v π e (padComponents _ p) b raw‖ ^ 2 else 0) =
    if MeasurementBasis.z.undetectedFlip v π e then (Fintype.card (Report v) : ℝ) else 0 := by
  classical
  let term (p : Pad (Positions v)) := ‖cipherBasis v π p b raw‖ ^ 2
  have hTerm (p : Pad (Positions v)) :
      (if MeasurementBasis.z.decode v π p raw = some b then
        ‖terminalAttackedCipherBasis v π e p b raw‖ ^ 2 else 0) =
      if MeasurementBasis.z.undetectedFlip v π e then term (MeasurementBasis.z.translateKey e p) else 0 := by
    by_cases hd : MeasurementBasis.z.decode v π (MeasurementBasis.z.translateKey e p) raw = some b
    · rw [MeasurementBasis.z.decode_lowWeight π e p raw b hLow hd]
      by_cases he : MeasurementBasis.z.undetectedFlip v π e
      · simp only [he,if_true,cvqcPrivate11_terminalAttackedCipherBasis_eq,MeasurementBasis.reportPhase,norm_mul,
          cvqcPrivate11_sign_norm_terminal,one_mul,term]
      · simp [he]
    · simp only [cvqcPrivate11_terminalAttackedCipherBasis_eq,term,cvqcPrivate11_terminalCipherBasis_decode,hd,if_false,
        mul_zero,norm_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,ite_self]
  simp only [hTerm]
  by_cases he : MeasurementBasis.z.undetectedFlip v π e
  · simp only [he,if_true]
    let changeKey := (padComponents (Positions v)).trans
      ((MeasurementBasis.z.translateKeyEquiv e).trans (padComponents (Positions v)).symm)
    have h := Equiv.sum_comp changeKey (fun p => term (padComponents _ p))
    exact h.trans (terminalCipherBasis_sum_fixedRaw v π b raw)
  · simp [he]

/-- Physical terminal data amplitudes immediately before the strict Z
output projector, after the fixed Pauli label for this good history. -/
noncomputable def terminalAttackedRegister {R : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (errors keys : RegisterKeys v n) (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (r : R) : ℂ :=
  ∑ y : Qubits n, (∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (y i) (raw i)) * ψ y r

/-- The fixed Pauli branch acts directly on the complete authenticated
output register. Its physical X shift and phase agree with the packetwise
expansion on every retained reference amplitude. -/
theorem terminalAttackedRegister_physical {R : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (errors keys : RegisterKeys v n) (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (r : R) :
    terminalAttackedRegister π errors keys ψ raw r =
      (∏ i, sign ((errors i).z ⬝ᵥ (raw i + (errors i).x))) *
        encodeRegister v n π keys ψ (fun i => raw i + (errors i).x) r := by
  unfold terminalAttackedRegister encodeRegister
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have h (i : Fin n) :
      terminalAttackedCipherBasis v π (errors i) (keys i) (y i) (raw i) =
        sign ((errors i).z ⬝ᵥ (raw i + (errors i).x)) *
          cipherBasis v π (keys i) (y i) (raw i + (errors i).x) := rfl
  simp only [h,Finset.prod_mul_distrib,mul_assoc]

/-- This is an operator-valued terminal branch. It can be followed by an
arbitrary continuation that retains the original report as side information. -/
noncomputable def terminalAttackedDecodedDensity {R : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (errors keys : RegisterKeys v n)
    (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (b : Qubits n) : Matrix R R ℂ :=
  open Classical in
  if decodeRegisterZ v n π keys raw = some b then
    Matrix.vecMulVec (terminalAttackedRegister π errors keys ψ raw)
      (star (terminalAttackedRegister π errors keys ψ raw))
  else 0

private theorem cvqcPrivate11_terminalAttackedDecodedDensity_factor {R : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (errors keys : RegisterKeys v n)
    (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (b : Qubits n)
    (hLow : ∀ i, (MeasurementBasis.z.flipSupport (errors i)).card < 3 ^ v) :
    terminalAttackedDecodedDensity π errors keys ψ raw b =
      Complex.ofReal (∏ i, if MeasurementBasis.z.decode v π (keys i) (raw i) = some (b i) then
        ‖terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i)‖ ^ 2 else 0) •
      Matrix.vecMulVec (ψ b) (star (ψ b)) := by
  classical
  by_cases h : decodeRegisterZ v n π keys raw = some b
  · have hAt := (decodeRegisterZ_eq_some v n π keys raw b).mp h
    have hCoeff (y : Qubits n) : (∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (y i) (raw i)) =
        if y = b then ∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i) else 0 := by
      by_cases hy : y = b
      · subst y
        rw [if_pos rfl]
      · rw [if_neg hy]
        obtain ⟨i,hi⟩ : ∃ i, y i ≠ b i := by simpa only [funext_iff,not_forall] using hy
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (terminalAttackedCipherBasis_eq_zero_of_ne v π (errors i) (keys i) (b i) (y i) (raw i) (hLow i) (hAt i) hi)
    have hAmp (r : R) : terminalAttackedRegister π errors keys ψ raw r =
        (∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i)) * ψ b r := by
      unfold terminalAttackedRegister
      calc
        _ = ∑ y : Qubits n, if y = b then
            (∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i)) * ψ b r else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hCoeff]
          by_cases he : y = b
          · subst y
            rw [if_pos rfl,if_pos rfl]
          · rw [if_neg he,if_neg he,zero_mul]
        _ = _ := by rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
    ext r s
    simp only [terminalAttackedDecodedDensity,h,if_true,Matrix.vecMulVec_apply,Pi.star_apply,
      Matrix.smul_apply,smul_eq_mul,hAmp,show ∀ i, MeasurementBasis.z.decode v π (keys i) (raw i) = some (b i) from hAt]
    let c := ∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i)
    have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    change (c * ψ b r) * star (c * ψ b s) = _ * (ψ b r * star (ψ b s))
    rw [star_mul]
    calc
      _ = (c * star c) * (ψ b r * star (ψ b s)) := by ring
      _ = _ := by rw [hc]; simp only [c,norm_prod,Finset.prod_pow,Complex.ofReal_pow,Complex.ofReal_prod]
  · obtain ⟨i,hi⟩ := not_forall.mp (mt (decodeRegisterZ_eq_some v n π keys raw b).mpr h)
    have hz : (if MeasurementBasis.z.decode v π (keys i) (raw i) = some (b i) then
        ‖terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i)‖ ^ 2 else (0 : ℝ)) = 0 := if_neg hi
    rw [terminalAttackedDecodedDensity,if_neg h,Finset.prod_eq_zero (Finset.mem_univ i) hz,Complex.ofReal_zero,zero_smul]

/-- A map on the surviving reference commutes with reading and decoding
a terminal physical packet. This includes a joint map on compiler work
wires and unrelated ciphertext systems. -/
theorem terminalAttackedDecodedDensity_map {R S : Type*} [Fintype R] {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (errors keys : RegisterKeys v n)
    (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (b : Qubits n) (L : Matrix S R ℂ) :
    terminalAttackedDecodedDensity π errors keys (fun y => L *ᵥ ψ y) raw b =
      L * terminalAttackedDecodedDensity π errors keys ψ raw b * Lᴴ := by
  have h (s : S) : terminalAttackedRegister π errors keys (fun y => L *ᵥ ψ y) raw s =
      (L *ᵥ terminalAttackedRegister π errors keys ψ raw) s := by
    simp only [terminalAttackedRegister,Matrix.mulVec,dotProduct,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hh := funext h
  unfold terminalAttackedDecodedDensity
  by_cases hd : decodeRegisterZ v n π keys raw = some b
  · rw [if_pos hd,if_pos hd,hh,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  · simp only [if_neg hd,Matrix.mul_zero,Matrix.zero_mul]

/-- If a fixed terminal Pauli hits a checked trap, the original strict
decoder has zero accepted amplitude on the entire encoded input. The
flip can have arbitrary weight and the report and reference remain fixed. -/
theorem terminalAttackedDecodedDensity_trapZero {R : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (errors keys : RegisterKeys v n)
    (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (b : Qubits n)
    (j : Fin n)
    (hTrap : ¬ (MeasurementBasis.z.flipSupport (errors j)).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked) :
    terminalAttackedDecodedDensity π errors keys ψ raw b = 0 := by
  classical
  unfold terminalAttackedDecodedDensity
  by_cases h : decodeRegisterZ v n π keys raw = some b
  · rw [if_pos h]
    have hj := (decodeRegisterZ_eq_some v n π keys raw b).1 h j
    let shifted := MeasurementBasis.z.translateKey (errors j) (keys j)
    have hBack : MeasurementBasis.z.translateKey (errors j) shifted = keys j := by
      have hX : (keys j).x + (errors j).x + (errors j).x = (keys j).x := by
        funext w
        simp only [Pi.add_apply,add_assoc]
        have hz : ∀ t : ZMod 2, t + t = 0 := by decide
        rw [hz,add_zero]
      change Pad.mk ((keys j).x + (errors j).x + (errors j).x) (keys j).z = keys j
      rw [hX]
    have hRejected : MeasurementBasis.z.decode v π shifted (raw j) = none := by
      cases he : MeasurementBasis.z.decode v π shifted (raw j) with
      | none => rfl
      | some c =>
        have hz := MeasurementBasis.z.decode_translate_trap_zero π (errors j) shifted (raw j) c he hTrap
        rw [hBack] at hz
        change MeasurementBasis.z.decode v π (keys j) (raw j) = some (b j) at hj
        rw [hj] at hz
        contradiction
    have hZero (c : Bool) : terminalAttackedCipherBasis v π (errors j) (keys j) c (raw j) = 0 := by
      rw [cvqcPrivate11_terminalAttackedCipherBasis_eq,cvqcPrivate11_terminalCipherBasis_decode]
      change MeasurementBasis.z.reportPhase (errors j) (keys j) (raw j) * (if
        MeasurementBasis.z.decode v π shifted (raw j) = some c then zBranchScale v shifted (raw j) else 0) = 0
      simp [hRejected]
    have hReg : terminalAttackedRegister π errors keys ψ raw = 0 := by
      funext r
      unfold terminalAttackedRegister
      apply Finset.sum_eq_zero
      intro y _
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (hZero (y j)),zero_mul]
    rw [hReg]
    ext r s
    simp only [Matrix.vecMulVec_apply,Pi.zero_apply,zero_mul,Matrix.zero_apply]
  · rw [if_neg h]

/-- Average the actual output pad variables with every original terminal
report fixed. A passing low-weight history leaves the ideal reference dyad
times the uniform raw-report probability. No reference dimension or
product-state assumption is required. -/
theorem terminalAttackedDecodedDensity_average {R : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (errors : RegisterKeys v n)
    (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (b : Qubits n)
    (hLow : ∀ i, (MeasurementBasis.z.flipSupport (errors i)).card < 3 ^ v) :
    let P := Fin n → Report v × Report v
    (Fintype.card P : ℂ)⁻¹ • (∑ p : P,
      terminalAttackedDecodedDensity π errors (fun i => padComponents _ (p i)) ψ raw b) =
    if ∀ i, MeasurementBasis.z.undetectedFlip v π (errors i) then
      (Fintype.card (RegisterBasis v n) : ℂ)⁻¹ • Matrix.vecMulVec (ψ b) (star (ψ b))
    else 0 := by
  classical
  dsimp only
  let w (i : Fin n) (p : Report v × Report v) :=
    if MeasurementBasis.z.decode v π (padComponents _ p) (raw i) = some (b i) then
      ‖terminalAttackedCipherBasis v π (errors i) (padComponents _ p) (b i) (raw i)‖ ^ 2 else (0 : ℝ)
  simp only [cvqcPrivate11_terminalAttackedDecodedDensity_factor π errors _ ψ raw b hLow]
  change (Fintype.card (Fin n → Report v × Report v) : ℂ)⁻¹ •
      (∑ p : Fin n → Report v × Report v, ((∏ i, w i (p i) : ℝ) : ℂ) • Matrix.vecMulVec (ψ b) (star (ψ b))) = _
  rw [← Finset.sum_smul,← Complex.ofReal_sum,← Fintype.prod_sum w,smul_smul]
  have hOne (i : Fin n) := terminalAttackedCipherBasis_sum_fixedRaw v π (errors i) (b i) (raw i) (hLow i)
  change ∀ i, (∑ p, w i p) =
    if MeasurementBasis.z.undetectedFlip v π (errors i) then (Fintype.card (Report v) : ℝ) else 0 at hOne
  simp only [hOne]
  by_cases hAll : ∀ i, MeasurementBasis.z.undetectedFlip v π (errors i)
  · rw [if_pos hAll]
    simp only [hAll,if_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.card_fun,
      Fintype.card_prod,Nat.cast_pow,Nat.cast_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
    congr 1
    have hD : (Fintype.card (Report v) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Report v) ≠ 0)
    rw [mul_pow,mul_inv_rev]
    field_simp
  · obtain ⟨i,hi⟩ := not_forall.mp hAll
    rw [if_neg hAll,Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),Complex.ofReal_zero,mul_zero,zero_smul]

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTerminalDensity


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ RealCompilerLayout NativeEvalProgram
open scoped Matrix Kronecker

/-- The public padded terminal reply is unchanged by the unmeasured
coordinates of the original core basis. -/
theorem targetTerminalEmit_eq_of_basis {v n ambient reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (q : Fin n) {x y : Qubits ambient}
    (h : (ambientPacketBasis place x).1 = (ambientPacketBasis place y).1) :
    evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place q)) reports x =
      evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place q)) reports y := by
  have hWire (i : Fin (3*7^v)) : x (place (q,i)) = y (place (q,i)) := by
    have hBit := congrFun (congrFun h q) (finProdFinEquiv.symm i)
    simp only [ambientPacketBasis_used,Equiv.apply_symm_apply] at hBit
    have hInject : Function.Injective packetBit := by decide
    exact hInject hBit
  funext j
  unfold evalReport nativePacketReadEval packetCliffordEval
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (Option.map x (List.ofFn (fun i : Fin (3*7^v) => place (q,i)))[j.val]?).getD false =
    (Option.map y (List.ofFn (fun i : Fin (3*7^v) => place (q,i)))[j.val]?).getD false
  by_cases hj : j.val < 3*7^v
  · rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hj),List.getElem_ofFn]
    exact hWire ⟨j.val,hj⟩
  · rw [List.getElem?_eq_none (by simpa only [List.length_ofFn,Nat.not_lt] using hj)]
    rfl

/-- Sum the actual padded terminal transcript fibers, keeping both entries
of the unmeasured physical reference. The placed packet index is traced
out, including the logical work wires discarded by the compiler. -/
noncomputable def targetTerminalEvalDensity {v n ambient gates reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin n))
    (ψ : QState ambient) (accepts : (Fin wires.length → Qubits reports) → Prop) :
    Matrix (AmbientPacketReference place) (AmbientPacketReference place) ℂ := by
  classical
  exact ∑ raw : Fin wires.length → Qubits reports,
    if accepts raw then
      ∑ a : RegisterBasis v n, let φ := (targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep ψ
        let retained (r : AmbientPacketReference place) := φ ((ambientPacketBasis place).symm (a,r))
        Matrix.vecMulVec retained (star retained)
    else 0

/-- The strict selected decoder gives the same reference-valued effect
as measuring the corresponding logical output wires in their declared order. -/
theorem targetSelectedTerminalDensity_eq {R : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (wires : List (Fin n)) (ψ : Qubits n → R → ℂ) (sample : Option Str) :
    (∑ raw : RegisterBasis v n, if targetSelectedTerminalOutput π keys wires raw = sample then
      Matrix.vecMulVec (encodeRegister v n π keys ψ raw) (star (encodeRegister v n π keys ψ raw)) else 0) =
    ∑ y : Qubits n, if some (wires.map y) = sample then Matrix.vecMulVec (ψ y) (star (ψ y)) else 0 := by
  classical
  let D (a : RegisterBasis v n) := Matrix.vecMulVec (encodeRegister v n π keys ψ a) (star (encodeRegister v n π keys ψ a))
  have hAt (a : RegisterBasis v n) :
      (if targetSelectedTerminalOutput π keys wires a = sample then D a else 0) =
        ∑ y : Qubits n, if some (wires.map y) = sample then
          (if decodeRegisterZ v n π keys a = some y then D a else 0) else 0 := by
    cases hDecode : decodeRegisterZ v n π keys a with
    | none =>
      have hZero : D a = 0 := by
        ext r s
        simp [D,Matrix.vecMulVec_apply,encodeRegister_decodeZ_factor,hDecode]
      simp [hZero]
    | some y =>
      rw [targetSelectedTerminalOutput_of_decode π keys wires a y hDecode]
      have hTerm (z : Qubits n) : (if some (wires.map z) = sample then
          (if some y = some z then D a else 0) else 0) =
          if z = y then (if some (wires.map y) = sample then D a else 0) else 0 := by
        by_cases he : z = y
        · subst z
          simp
        · simp [he,Ne.symm he]
      simp only [hTerm,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change (∑ a : RegisterBasis v n, if targetSelectedTerminalOutput π keys wires a = sample then D a else 0) = _
  simp only [hAt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : some (wires.map y) = sample
  · simp only [h,if_true]
    exact decodedRegisterZDensity_eq v n π keys ψ y
  · simp only [h,if_false,Finset.sum_const_zero]

/-- Keep an arbitrary quantum reference through the original padded Z
commands and through the strict verifier output decoder. -/
theorem targetTerminalEvalRecords_density {v n ambient gates reports : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin n)) (hCount : 3*7^v ≤ reports)
    (ψ : Qubits n → AmbientPacketReference place → ℂ) (sample : Option Str) :
    targetTerminalEvalDensity (gates := gates) place wires (ambientPacketState place (encodeRegister v n π keys ψ))
      (fun raw : Fin wires.length → Qubits reports => targetTerminalReplyOutput π keys wires raw = sample) =
    ∑ y : Qubits n, if some (wires.map y) = sample then Matrix.vecMulVec (ψ y) (star (ψ y)) else 0 := by
  classical
  let basis (a : RegisterBasis v n) (r : AmbientPacketReference place) := (ambientPacketBasis place).symm (a,r)
  let emit (a : RegisterBasis v n) (i : Fin wires.length) :=
    evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) reports (basis a (fun _ => false))
  have hEmit (a : RegisterBasis v n) (r : AmbientPacketReference place) (i : Fin wires.length) :
      evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) reports (basis a r) = emit a i :=
    targetTerminalEmit_eq_of_basis place wires[i] (by simp only [basis,Equiv.apply_symm_apply])
  have hDecode (a : RegisterBasis v n) :
      targetTerminalReplyOutput π keys wires (emit a) = targetSelectedTerminalOutput π keys wires a := by
    simpa only [basis,Equiv.apply_symm_apply,emit] using
      targetTerminalReplyOutput_onBasis π keys place wires hCount (basis a (fun _ => false))
  let D (a : RegisterBasis v n) := Matrix.vecMulVec (encodeRegister v n π keys ψ a) (star (encodeRegister v n π keys ψ a))
  have hPart (a : RegisterBasis v n) (raw : Fin wires.length → Qubits reports) :
      (let φ := (targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep
          (ambientPacketState place (encodeRegister v n π keys ψ))
       let retained (r : AmbientPacketReference place) := φ (basis a r)
       Matrix.vecMulVec retained (star retained)) =
      if raw = emit a then D a else 0 := by
    have hVec (r : AmbientPacketReference place) :
        (targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep
          (ambientPacketState place (encodeRegister v n π keys ψ)) (basis a r) =
        if emit a = raw then encodeRegister v n π keys ψ a r else 0 := by
      simp only [targetTerminalEvalRecords_apply,hEmit,ambientPacketState,basis,Equiv.apply_symm_apply]
    dsimp only
    ext r s
    dsimp only [Matrix.vecMulVec_apply,Pi.star_apply]
    rw [hVec,hVec]
    by_cases h : raw = emit a
    · simp [h,D,Matrix.vecMulVec_apply]
    · simp [h,Ne.symm h]
  rw [← targetSelectedTerminalDensity_eq π keys wires ψ sample]
  dsimp only [basis] at hPart
  simp only [targetTerminalEvalDensity,hPart]
  change (∑ raw, if targetTerminalReplyOutput π keys wires raw = sample then
        ∑ a, if raw = emit a then D a else 0 else 0) =
    ∑ a, if targetSelectedTerminalOutput π keys wires a = sample then D a else 0
  have hMove (raw : Fin wires.length → Qubits reports) :
      (if targetTerminalReplyOutput π keys wires raw = sample then
          ∑ a, if raw = emit a then D a else 0 else 0) =
        ∑ a, if raw = emit a then
          (if targetSelectedTerminalOutput π keys wires a = sample then D a else 0) else 0 := by
    by_cases hOut : targetTerminalReplyOutput π keys wires raw = sample
    · rw [if_pos hOut]
      apply Finset.sum_congr rfl
      intro a _
      by_cases he : raw = emit a
      · subst raw
        simp [← hDecode,hOut]
      · simp [he]
    · rw [if_neg hOut]
      symm
      apply Finset.sum_eq_zero
      intro a _
      by_cases he : raw = emit a
      · subst raw
        simp [← hDecode,hOut]
      · simp [he]
  simp only [hMove]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZKeyOrigins


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1750000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- Each CCZ auxiliary's fallback is its original accepted preparation
record. The terminal CNOT-aware key decoder reads this same job and row. -/
def TargetCCZAuxiliaryBank.keyOrigin {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (p : TargetCCZAuxPacket) : NativeRosterKeyOrigin v roster where
  kind := p.kind
  bank := (tup (R.wires p),R.rootDigits p) :: R.tail p
  first := 0
  height := height
  job := ⟨base+p.jobOffset,R.jobFits p⟩
  row := p.row
  jobRecord := R.original p
  fits := by simpa only [Nat.zero_add] using R.bankFits p
  rows := R.rowFits p
  digits := R.digitFits p


/-- A read or patch role has the original packet provenance of exactly
that physical address. An incoming role may use a supplied fallback
because its current pad is seeded in the store. -/
def targetCCZUseKeyOrigin {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (incoming : Fin 6 → NativeRosterKeyOrigin v roster)
    (member : Fin 3 → Bool) (role : CCZUsePacketChoice) : NativeRosterKeyOrigin v roster :=
  match role with
  | .inl r => incoming r
  | .inr r => R.keyOrigin (TargetCCZAuxPacket.fromUseAddress (r.selected (fun _ => member)))

private theorem cvqcPrivate13_constantOriginField_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

private theorem cvqcPrivate13_targetCCZOriginAt_polytime (p : TargetCCZAuxPacket) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster),
        f (tup [unary base,unary (4^height)]) = (R.keyOrigin p).code := by
  obtain ⟨offset,hOffset,ho⟩ := add (argument (0 : Fin 1)) (constant p.jobOffset)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let job := offset ∘ selfDelim ∘ pair 0
  have hJob : PolyTimeComputable job := hOffset.comp (StringTransducers.selfDelim_polytime.comp (hPair 0))
  let fs := [(fun _ : Str => p.kind.code),(fun _ => unary 0),pair 1,job,(fun _ => unary p.row.val)]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPair _ | exact hJob | exact cvqcPrivate13_constantOriginField_polytime _
  intro v base height roster R
  let w := tup [unary base,unary (4^height)]
  have hJob' : job w = unary (base+p.jobOffset) := by
    change offset (selfDelim (pair 0 w)) = _
    rw [show pair 0 w = unary base from hP 0 ![unary base,unary (4^height)]]
    simpa only [UnaryTupleArithmetic.input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Matrix.cons_val_zero] using ho ![base]
  change tup [p.kind.code,unary 0,pair 1 w,job w,unary p.row.val] = _
  rw [show pair 1 w = unary (4^height) from hP 1 ![unary base,unary (4^height)],hJob']
  rfl

private theorem cvqcPrivate13_targetCCZUseOriginAt_polytime (p : CCZUsePacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (incoming : Fin 6 → NativeRosterKeyOrigin v roster) (member : Fin 3 → Bool),
        f (tup [tup [unary base,unary (4^height)],tup (List.ofFn fun g => unary (member g).toNat),
          tup (List.ofFn fun r => (incoming r).code)]) = (targetCCZUseKeyOrigin R incoming member p).code := by
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  cases p with
  | inl r =>
    obtain ⟨get,hGet,hg⟩ := tupField_polytime r
    refine ⟨get ∘ field 2,hGet.comp (hField 2),?_⟩
    intro v base height roster R incoming member
    let c : Fin 6 → Str := fun i => (incoming i).code
    let a : Fin 3 → Str := ![tup [unary base,unary (4^height)],tup (List.ofFn fun g => unary (member g).toNat),
      tup (List.ofFn c)]
    change get (field 2 (tup (List.ofFn a))) = c r
    rw [hF 2 a]
    exact hg c
  | inr q =>
    let slot (b : Bool) := TargetCCZAuxPacket.fromUseAddress (if b then q.ifTrue else q.ifFalse)
    choose code hCode hC using (fun b => cvqcPrivate13_targetCCZOriginAt_polytime (slot b))
    obtain ⟨bit,hBit,hb⟩ := tupField_polytime q.selector.2
    obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
    let chooseBit := bit ∘ field 1
    let codes (w : Str) := tup [code false (field 0 w),code true (field 0 w)]
    refine ⟨fun w => lookup (tup [chooseBit w,codes w]),hLookup.comp
      ((hBit.comp (hField 1)).tup2 (((hCode false).comp (hField 0)).tup2 ((hCode true).comp (hField 0)))),?_⟩
    intro v base height roster R incoming member
    let hdr := tup [unary base,unary (4^height)]
    let bits (g : Fin 3) := unary (member g).toNat
    let a : Fin 3 → Str := ![hdr,tup (List.ofFn bits),tup (List.ofFn fun r => (incoming r).code)]
    let w := tup (List.ofFn a)
    have hHead : field 0 w = hdr := hF 0 a
    have hChosen : chooseBit w = unary (member q.selector.2).toNat :=
      (congrArg bit (hF 1 a)).trans (hb bits)
    have hCode' (b : Bool) : code b hdr = (R.keyOrigin (slot b)).code := hC b R
    change lookup (tup [chooseBit w,tup [code false (field 0 w),code true (field 0 w)]]) = _
    rw [hChosen,hHead,hCode',hCode']
    change lookup (tup [unary (member q.selector.2).toNat,
      tup [(R.keyOrigin (slot false)).code,(R.keyOrigin (slot true)).code]]) =
      (R.keyOrigin (slot (member q.selector.2))).code
    cases member q.selector.2 with
    | false =>
      change lookup (tup [unary 0,tup [(R.keyOrigin (slot false)).code,(R.keyOrigin (slot true)).code]]) = _
      rw [hl _ 0 (by simp)]
      rfl
    | true =>
      change lookup (tup [unary 1,tup [(R.keyOrigin (slot false)).code,(R.keyOrigin (slot true)).code]]) = _
      rw [hl _ 1 (by simp)]
      rfl

/-- Serialize original key provenance in the actual target injection
role order. The same compiler handles read, write, and survivor roles. -/
theorem targetCCZUseKeyOrigins_polytime {roles : ℕ} (plan : Fin roles → CCZUsePacketChoice) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (incoming : Fin 6 → NativeRosterKeyOrigin v roster) (member : Fin 3 → Bool),
        f (tup [tup [unary base,unary (4^height)],tup (List.ofFn fun g => unary (member g).toNat),
          tup (List.ofFn fun r => (incoming r).code)]) =
          tup (List.ofFn fun r => (targetCCZUseKeyOrigin R incoming member (plan r)).code) := by
  choose get hGet hg using (fun r => cvqcPrivate13_targetCCZUseOriginAt_polytime (plan r))
  refine ⟨fun w => tup ((List.ofFn get).map fun f => f w),tuple_polytime (List.ofFn get) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hGet r
  intro v base height roster R incoming member
  simp only [List.map_ofFn,Function.comp_def,fun r => hg r R incoming member]

/-- The target invocation reads exactly the three masked member choices
of its one active use coordinate from the native chronological state. -/
theorem targetCCZCurrentMembers_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (state : NativeCCZVerifierState), 42 ≤ state.controls.length →
      (∀ entry ∈ state.controls, entry.length ≤ 2) →
      f state.code = tup (List.ofFn fun g : Fin 3 => unary (state.member 0 0 g).toNat) := by
  obtain ⟨members,hMembers,hm⟩ := nativeCCZNodeMembers_polytime
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  let node (w : Str) := members (tup [unary 0,w])
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  have hNode : PolyTimeComputable node := hMembers.comp ((cvqcPrivate13_constantOriginField_polytime _).tup2 hIdentity)
  let args (w : Str) := tup [tup [node w,unary 0],unary 3]
  have hArgs : PolyTimeComputable args :=
    (hNode.tup2 (cvqcPrivate13_constantOriginField_polytime _)).tup2 (cvqcPrivate13_constantOriginField_polytime _)
  refine ⟨slice ∘ args,hSlice.comp hArgs,?_⟩
  intro state hLen hDigits
  let cells := List.ofFn fun i : Fin 42 =>
    let j := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm i
    unary (state.member 0 j.1 j.2).toNat
  have hNode' : node state.code = tup cells := hm 0 state (by simpa using hLen) hDigits
  change slice (tup [tup [node state.code,unary 0],unary 3]) = _
  rw [hNode',hs _ _ _ (by simp [cells]),List.drop_zero]
  apply congrArg tup
  apply List.ext_getElem
  · simp [cells]
  · intro j hj hk
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    let g : Fin 3 := ⟨j,by simpa only [List.length_ofFn] using hk⟩
    have hSmall : j < 3 := g.isLt
    have hIdx : ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm ⟨j,by omega⟩) = (0,g) := by
      apply (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      rfl
    rw [hIdx]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZReadProgram


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ
open NativeProgramEncoding

/-- Drop the private mask fields before producing a public command. -/
theorem targetPacketRecordAddresses_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ packets : List (Str × Str),
      f (tup (packets.map fun p => tup [p.1,p.2])) = tup (packets.map Prod.fst) := by
  obtain ⟨address,hAddress,ha⟩ := tupField_polytime (0 : Fin 2)
  let row := selfDelim ∘ address
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp hAddress
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hRow
  refine ⟨f,hf,?_⟩
  intro packets
  rw [h,List.flatMap_map]
  simp only [tup,List.flatMap_map]
  apply List.flatMap_congr
  intro p hp
  change selfDelim (address (tup [p.1,p.2])) = selfDelim p.1
  exact congrArg selfDelim (ha ![p.1,p.2])

/-- Compile the actual physical read at one of the ten target injection
stages. Its native gate and report orders are those of the shared
injection catalogue. The supplied placement refers to the same packet
records used to replay the private masks. -/
theorem targetCCZReadProgramAt_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str)
        (place : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
        (keys : Fin (cczUseReadRoleCount s) → Str) (gates reports : ℕ),
        (∀ r, targetCCZUsePacketRecord R member incoming (cczUseReadRole split tracks 0 s r) =
          tup [wireList (List.ofFn fun j => place (r,j)),keys r]) →
        16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
        f (tup [unary ambient,unary gates,unary reports,unary (3*7^v),
          tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
            tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]]) =
          evalProgram ambient gates reports
            (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place) le_rfl := by
  obtain ⟨packets,hPackets,hp⟩ := targetCCZReadPackets_polytime split tracks s
  obtain ⟨addresses,hAddresses,ha⟩ := targetPacketRecordAddresses_polytime
  obtain ⟨emit,hEmit,he⟩ := cczUseReadProgram_polytime s
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let rows := addresses ∘ packets ∘ field 4
  have hRows : PolyTimeComputable rows := hAddresses.comp (hPackets.comp (hField 4))
  let fs := [field 0,field 1,field 2,rows,field 3]
  refine ⟨fun w => emit (tup (fs.map fun f => f w)),hEmit.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hRows | exact hField _
  intro v base height ambient roster R member incoming place keys gates reports hPlace hg hR
  let n := 3*7^v
  let cfg := tup [tup [unary n,unary (4^height),unary base,tup roster],
    tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,unary n,cfg]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hRows' : rows w = packetRows place := by
    change addresses (packets (field 4 w)) = _
    rw [show field 4 w = cfg from hA 4,hp R member incoming]
    simp only [hPlace]
    let pairs := List.ofFn fun r : Fin (cczUseReadRoleCount s) => (wireList (List.ofFn fun j => place (r,j)),keys r)
    simpa only [pairs,List.map_ofFn,Function.comp_def,packetRows] using ha pairs
  change emit (tup [field 0 w,field 1 w,field 2 w,rows w,field 3 w]) = _
  rw [hA,hA,hA,hRows',hA]
  exact he place gates reports ((Nat.mul_le_mul_right n (cczUseReadGateWord_bound s)).trans hg)
    ((Nat.mul_le_mul_right n (cczUseReadWord_bound s)).trans hR)

/-- Dispatch each chronological native read of a compiled target CCZ
using its public stage number. -/
theorem targetCCZReadProgram_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (s : Fin 10) {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str)
        (place : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
        (keys : Fin (cczUseReadRoleCount s) → Str) (gates reports : ℕ),
        (∀ r, targetCCZUsePacketRecord R member incoming (cczUseReadRole split tracks 0 s r) =
          tup [wireList (List.ofFn fun j => place (r,j)),keys r]) →
        16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
        f (tup [unary s.val,tup [unary ambient,unary gates,unary reports,unary (3*7^v),
          tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
            tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]]]) =
          evalProgram ambient gates reports
            (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place) le_rfl := by
  choose emit hEmit he using (fun s => targetCCZReadProgramAt_polytime split tracks s)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let table (w : Str) := tup ((List.ofFn fun s => emit s ∘ field 1).map fun f => f w)
  have hTable : PolyTimeComputable table := by
    apply tuple_polytime
    intro f hf
    obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hf
    exact (hEmit s).comp (hField 1)
  refine ⟨fun w => lookup (tup [field 0 w,table w]),hLookup.comp ((hField 0).tup2 hTable),?_⟩
  intro s v base height ambient roster R member incoming place keys gates reports hPlace hg hR
  let cfg := tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
    tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming)]
  let cmd := tup [unary ambient,unary gates,unary reports,unary (3*7^v),cfg]
  let w := tup [unary s.val,cmd]
  have hTable' : table w = tup (List.ofFn fun j => emit j cmd) := by
    simp only [table,List.map_ofFn,Function.comp_def,show field 1 w = cmd from hF 1 ![unary s.val,cmd]]
  change lookup (tup [field 0 w,table w]) = _
  rw [show field 0 w = unary s.val from hF 0 ![unary s.val,cmd],hTable',hl _ _ (by simp),List.getElem_ofFn]
  exact he s R member incoming place keys gates reports hPlace hg hR

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZPlacedContext


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- The relative origin conversion is exact for every actual patch
recipient in the native chronological chart. -/
theorem targetCCZWriteRole_roundtrip (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 3 → Bool) (s : Fin 10) (r : Fin (cczUseUpdateChoices tracks 0 s).length) :
    let p := resolveUsePacket (fun _ => member) (cczUseUpdateChoices tracks 0 s)[r]
    Sum.map id (TargetCCZAuxPacket.toUseAddress ∘ TargetCCZAuxPacket.fromUseAddress) p = p := by
  refine cczUseUpdateRole_cases tracks (fun _ => member) 0
    (fun p => Sum.map id (TargetCCZAuxPacket.toUseAddress ∘ TargetCCZAuxPacket.fromUseAddress) p = p)
    ?_ ?_ ?_ s r
  · intro r
    rfl
  · intro g e
    exact congrArg Sum.inr (congrArg TargetCCZAuxPacket.toUseAddress
      (TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g e)))
  · intro g e
    rfl

/-- The native patch chart selects distinct addressed packets of this
target invocation. -/
def targetCCZWriteAddress (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool) (s : Fin 10) :
    Fin (cczUseUpdateChoices tracks 0 s).length ↪ (Fin 6 ⊕ TargetCCZAuxPacket) where
  toFun r := Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseUpdateChoices tracks 0 s)[r])
  inj' := by
    intro x y h
    apply cczUseUpdateRole_injective tracks (fun _ => member) 0 s
    have he := congrArg (Sum.map (@id (Fin 6)) TargetCCZAuxPacket.toUseAddress) h
    change Sum.map id TargetCCZAuxPacket.toUseAddress
        (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseUpdateChoices tracks 0 s)[x])) =
      Sum.map id TargetCCZAuxPacket.toUseAddress
        (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseUpdateChoices tracks 0 s)[y])) at he
    rw [Sum.map_map,Sum.map_map,Function.id_comp,
      targetCCZWriteRole_roundtrip tracks member s x,targetCCZWriteRole_roundtrip tracks member s y] at he
    exact he

def targetCCZWritePlacement {width ambient : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2)
    (member : Fin 3 → Bool) (s : Fin 10)
    (placement : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin width ↪ Fin ambient) :
    Fin (cczUseUpdateChoices tracks 0 s).length × Fin width ↪ Fin ambient :=
  ((targetCCZWriteAddress tracks member s).prodMap (Function.Embedding.refl _)).trans placement

/-- Resolve a target injection's exact read and update charts to the
common physical verifier format. The measured rows, update destinations,
and original key identifiers all come from the same accepted roster. -/
theorem targetCCZPlacedRoles_polytime {reads writes : ℕ} (readPlan : Fin reads → CCZUsePacketChoice)
    (writePlan : Fin writes → CCZUsePacketChoice) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
        (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (write : Fin writes × Fin (3*7^v) ↪ Fin ambient)
        (readKeys : Fin reads → Str) (writeKeys : Fin writes → Str),
        (∀ r, targetCCZUsePacketRecord R member incoming (readPlan r) =
          tup [wireList (List.ofFn fun j => read (r,j)),readKeys r]) →
        (∀ r, targetCCZUsePacketRecord R member incoming (writePlan r) =
          tup [wireList (List.ofFn fun j => write (r,j)),writeKeys r]) →
        f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
          tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming),
          tup (List.ofFn fun r => (fallback r).code)]) =
          cczPlacedKeyContext read (fun r => targetCCZUseKeyOrigin R fallback member (readPlan r))
            write (fun r => targetCCZUseKeyOrigin R fallback member (writePlan r)) := by
  obtain ⟨readPackets,hReadPackets,hr⟩ := targetCCZReadPacketsFromRoles_polytime readPlan
  obtain ⟨writePackets,hWritePackets,hw⟩ := targetCCZReadPacketsFromRoles_polytime writePlan
  obtain ⟨readIds,hReadIds,hri⟩ := targetCCZUseKeyOrigins_polytime readPlan
  obtain ⟨writeIds,hWriteIds,hwi⟩ := targetCCZUseKeyOrigins_polytime writePlan
  obtain ⟨addresses,hAddresses,ha⟩ := targetPacketRecordAddresses_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let packetArgs (w : Str) := tup [field 0 w,field 1 w,field 2 w]
  have hPacketArgs : PolyTimeComputable packetArgs := by
    apply tuple_polytime [field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let header (w : Str) := tup [field 2 (field 0 w),field 1 (field 0 w)]
  have hHeader : PolyTimeComputable header := ((hField 2).comp (hField 0)).tup2 ((hField 1).comp (hField 0))
  let keyArgs (w : Str) := tup [header w,field 1 w,field 3 w]
  have hKeyArgs : PolyTimeComputable keyArgs := by
    apply tuple_polytime [header,field 1,field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hHeader | exact hField _
  let fs := [addresses ∘ readPackets ∘ packetArgs,readIds ∘ keyArgs,
    addresses ∘ writePackets ∘ packetArgs,writeIds ∘ keyArgs]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hAddresses.comp (hReadPackets.comp hPacketArgs)
    · exact hReadIds.comp hKeyArgs
    · exact hAddresses.comp (hWritePackets.comp hPacketArgs)
    · exact hWriteIds.comp hKeyArgs
  intro v base height ambient roster R member incoming fallback read write readKeys writeKeys hRead hWrite
  let metaFields : Fin 4 → Str := ![unary (3*7^v),unary (4^height),unary base,tup roster]
  let members := tup (List.ofFn fun g => unary (member g).toNat)
  let a : Fin 4 → Str := ![tup (List.ofFn metaFields),members,tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code)]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hKeyArgs' : keyArgs w = tup [tup [unary base,unary (4^height)],members,a 3] := by
    change tup [tup [field 2 (field 0 w),field 1 (field 0 w)],field 1 w,field 3 w] = _
    rw [show field 0 w = tup (List.ofFn metaFields) from hA 0,hF 2 metaFields,hF 1 metaFields,hA 1,hA 3]
    rfl
  have hPacketArgs' : packetArgs w = tup [a 0,members,tup (List.ofFn incoming)] := by
    change tup [field 0 w,field 1 w,field 2 w] = _
    rw [hA,hA,hA]
    rfl
  have hRead' : addresses (readPackets (packetArgs w)) = packetRows read := by
    have h' := hr R member incoming
    change readPackets (tup [a 0,members,tup (List.ofFn incoming)]) = _ at h'
    rw [hPacketArgs',h']
    simp only [hRead]
    let pairs := List.ofFn fun r : Fin reads => (wireList (List.ofFn fun j => read (r,j)),readKeys r)
    simpa only [pairs,List.map_ofFn,Function.comp_def,packetRows] using ha pairs
  have hWrite' : addresses (writePackets (packetArgs w)) = packetRows write := by
    have h' := hw R member incoming
    change writePackets (tup [a 0,members,tup (List.ofFn incoming)]) = _ at h'
    rw [hPacketArgs',h']
    simp only [hWrite]
    let pairs := List.ofFn fun r : Fin writes => (wireList (List.ofFn fun j => write (r,j)),writeKeys r)
    simpa only [pairs,List.map_ofFn,Function.comp_def,packetRows] using ha pairs
  change tup [addresses (readPackets (packetArgs w)),readIds (keyArgs w),
    addresses (writePackets (packetArgs w)),writeIds (keyArgs w)] = _
  rw [hRead',hWrite',hKeyArgs']
  have hri' := hri R fallback member
  have hwi' := hwi R fallback member
  change readIds (tup [tup [unary base,unary (4^height)],members,a 3]) = _ at hri'
  change writeIds (tup [tup [unary base,unary (4^height)],members,a 3]) = _ at hwi'
  rw [hri',hwi']
  rfl

/-- Use the literal Section 11 cut and its actual native patch
recipients, including the separate Pauli correction recipient. -/
theorem targetCCZPlacedContextAt_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (member : Fin 3 → Bool) (incoming : Fin 6 → Str) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
        (read : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
        (write : Fin (cczUseUpdateChoices tracks 0 s).length × Fin (3*7^v) ↪ Fin ambient)
        (readKeys : Fin (cczUseReadRoleCount s) → Str) (writeKeys : Fin (cczUseUpdateChoices tracks 0 s).length → Str),
        let readPlan := cczUseReadRole split tracks 0 s
        let writePlan := fun r : Fin (cczUseUpdateChoices tracks 0 s).length => (cczUseUpdateChoices tracks 0 s)[r]
        (∀ r, targetCCZUsePacketRecord R member incoming (readPlan r) =
          tup [wireList (List.ofFn fun j => read (r,j)),readKeys r]) →
        (∀ r, targetCCZUsePacketRecord R member incoming (writePlan r) =
          tup [wireList (List.ofFn fun j => write (r,j)),writeKeys r]) →
        f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
          tup (List.ofFn fun g => unary (member g).toNat),tup (List.ofFn incoming),
          tup (List.ofFn fun r => (fallback r).code)]) =
          cczPlacedKeyContext read (fun r => targetCCZUseKeyOrigin R fallback member (readPlan r))
            write (fun r => targetCCZUseKeyOrigin R fallback member (writePlan r)) :=
  targetCCZPlacedRoles_polytime (cczUseReadRole split tracks 0 s)
    (fun r : Fin (cczUseUpdateChoices tracks 0 s).length => (cczUseUpdateChoices tracks 0 s)[r])

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZReplyRequest


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2000000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ TrapCode

/-- The three direct controls and their three corresponding controlled
calls share the same private cells. The H stages ignore this field. -/
def targetCCZControlOrdinal : Fin 10 → Fin 3 := ![0,0,0,0,0,1,1,2,2,0]

private theorem cvqcPrivate16_const_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

def TargetCCZReplyRequestSpec (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) (f : Str → Str) : Prop :=
  ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (state : NativeCCZVerifierState) (incoming : Fin 6 → Str) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (π : Equiv.Perm (Positions v)) (raw : Str) (order : Fin 3 → Bool)
    (read : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient)
    (write : Fin (cczUseUpdateChoices tracks 0 s).length × Fin (3*7^v) ↪ Fin ambient)
    (readKeys : Fin (cczUseReadRoleCount s) → Str) (writeKeys : Fin (cczUseUpdateChoices tracks 0 s).length → Str),
    42 ≤ state.controls.length → (∀ entry ∈ state.controls, entry.length ≤ 2) →
    let member := state.member 0 0
    let readPlan := cczUseReadRole split tracks 0 s
    let writePlan := fun r : Fin (cczUseUpdateChoices tracks 0 s).length => (cczUseUpdateChoices tracks 0 s)[r]
    (∀ r, targetCCZUsePacketRecord R member incoming (readPlan r) =
      tup [wireList (List.ofFn fun j => read (r,j)),readKeys r]) →
    (∀ r, targetCCZUsePacketRecord R member incoming (writePlan r) =
      tup [wireList (List.ofFn fun j => write (r,j)),writeKeys r]) →
    let placed := cczPlacedKeyContext read (fun r => targetCCZUseKeyOrigin R fallback member (readPlan r))
      write (fun r => targetCCZUseKeyOrigin R fallback member (writePlan r))
    let g := targetCCZControlOrdinal s
    f (tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
      tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),unary (7^v),
      wireList (List.ofFn (flatTrapPermutation π)),raw,tup (List.ofFn fun g => [order g]),state.code]) =
      tup [unary s.val,tup [tup [unary (3*7^v),tup roster,placed,
        cczUseReplyContext π raw (state.privateControl 0 0 g) (order g),unary g.val],state.code]]

/-- Reconstruct one target native reply request from the same physical
charts that select its public command. The secret member order and the
prior decoded control are kept separate from the public selector word. -/
theorem targetCCZReplyRequestAt_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZReplyRequestSpec split tracks s f := by
  obtain ⟨placement,hPlacement,hp⟩ := targetCCZPlacedContextAt_polytime split tracks s
  obtain ⟨members,hMembers,hm⟩ := targetCCZCurrentMembers_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 2 (fun w : Str => [w.getD 0 false])
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  choose metaField hMeta hM using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨controls,hControls,hCtl⟩ := tupField_polytime (1 : Fin 2)
  let g := targetCCZControlOrdinal s
  obtain ⟨order,hOrder,ho⟩ := tupField_polytime g
  let member := members ∘ field 7
  have hMember : PolyTimeComputable member := hMembers.comp (hField 7)
  let chartArgs := [field 0,member,field 1,field 2]
  let placed (w : Str) := placement (tup (chartArgs.map fun f => f w))
  have hPlaced : PolyTimeComputable placed := by
    apply hPlacement.comp
    apply tuple_polytime chartArgs
    intro f hf
    simp only [chartArgs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hMember
  let ctls := controls ∘ field 7
  have hCtls : PolyTimeComputable ctls := hControls.comp (hField 7)
  let decoded (w : Str) := bit (lookup (tup [unary g.val,ctls w]))
  have hDecoded : PolyTimeComputable decoded := hBit.comp (hLookup.comp ((cvqcPrivate16_const_polytime _).tup2 hCtls))
  let ord := order ∘ field 6
  have hOrd : PolyTimeComputable ord := hOrder.comp (hField 6)
  let width := metaField 0 ∘ field 0
  let roster := metaField 3 ∘ field 0
  have hWidth : PolyTimeComputable width := (hMeta 0).comp (hField 0)
  have hRoster : PolyTimeComputable roster := (hMeta 3).comp (hField 0)
  let rawArgs := [width,field 3,field 4,field 5]
  let rawContext (w : Str) := tup (rawArgs.map fun f => f w)
  have hRawContext : PolyTimeComputable rawContext := by
    apply tuple_polytime rawArgs
    intro f hf
    simp only [rawArgs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hWidth | exact hField _
  let frame (w : Str) := tup [rawContext w,decoded w,ord w]
  have hFrame : PolyTimeComputable frame := by
    apply tuple_polytime [rawContext,decoded,ord]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hRawContext
    · exact hDecoded
    · exact hOrd
  let args := [width,roster,placed,frame,(fun _ : Str => unary g.val)]
  let run (w : Str) := tup (args.map fun f => f w)
  have hRun : PolyTimeComputable run := by
    apply tuple_polytime args
    intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hWidth | exact hRoster | exact hPlaced | exact hFrame | exact cvqcPrivate16_const_polytime _
  refine ⟨fun w => tup [unary s.val,tup [run w,field 7 w]],(cvqcPrivate16_const_polytime _).tup2 (hRun.tup2 (hField 7)),?_⟩
  intro v base height ambient original R state incoming fallback π raw secret read write readKeys writeKeys
    hLen hDigits publicMember readPlan writePlan hRead hWrite actualPlacement control
  let n := 3*7^v
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let secrets (j : Fin 3) := [secret j]
  let header : Fin 4 → Str := ![unary n,unary (4^height),unary base,tup original]
  let cells : Fin 8 → Str := ![tup (List.ofFn header),tup (List.ofFn incoming),tup (List.ofFn fun r => (fallback r).code),
    unary (7^v),perm,raw,tup (List.ofFn secrets),state.code]
  let w := tup (List.ofFn cells)
  have hA (j : Fin 8) : field j w = cells j := hF j cells
  have hB (j : Fin 4) : metaField j (field 0 w) = header j := (congrArg (metaField j) (hA 0)).trans (hM j header)
  have hMember' : member w = tup (List.ofFn fun j : Fin 3 => unary (publicMember j).toNat) :=
    (congrArg members (hA 7)).trans (hm state hLen hDigits)
  have hPlaced' : placed w = actualPlacement := by
    change placement (tup [field 0 w,member w,field 1 w,field 2 w]) = _
    rw [hA 0,hMember',hA 1,hA 2]
    exact hp R publicMember incoming fallback read write readKeys writeKeys hRead hWrite
  have hOrd' : ord w = [secret g] := (congrArg order (hA 6)).trans (ho secrets)
  have hDecoded' : decoded w = [state.privateControl 0 0 g] := by
    have hCells : ctls w = tup state.controls := (congrArg controls (hA 7)).trans (hCtl ![tup state.pads,tup state.controls])
    have hFit : g.val < state.controls.length := by have := g.isLt; omega
    have hCell : state.controls[g.val].length ≤ 2 := hDigits _ (List.getElem_mem hFit)
    have hIndex : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by
      simp [NativeCCZVerifierState.controlIndex,finProdFinEquiv]
    change bit (lookup (tup [unary g.val,ctls w])) = _
    rw [hCells,hl _ _ hFit,hb _ hCell]
    simp only [NativeCCZVerifierState.privateControl,hIndex,List.getElem?_eq_getElem hFit,Option.getD_some]
  have hFrame' : frame w = cczUseReplyContext π raw (state.privateControl 0 0 g) (secret g) := by
    change tup [tup [metaField 0 (field 0 w),field 3 w,field 4 w,field 5 w],decoded w,ord w] = _
    rw [hB,hA,hA,hA,hDecoded',hOrd']
    rfl
  change tup [unary s.val,tup [tup [metaField 0 (field 0 w),metaField 3 (field 0 w),placed w,frame w,unary g.val],field 7 w]] = _
  rw [hB,hB,hPlaced',hFrame',hA]
  rfl

/-- Choose the actual native reply request from the literal stage index. -/
theorem targetCCZReplyRequest_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ s : Fin 10, TargetCCZReplyRequestSpec split tracks s (fun w => f (tup [unary s.val,w])) := by
  choose request hRequest hr using (fun s => targetCCZReplyRequestAt_polytime split tracks s)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let row (s : Fin 10) := request s ∘ pair 1
  let table (w : Str) := tup ((List.ofFn row).map fun f => f w)
  have hTable : PolyTimeComputable table := by
    apply tuple_polytime (List.ofFn row)
    intro f hf
    obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hf
    exact (hRequest s).comp (hPair 1)
  let f (w : Str) := lookup (tup [pair 0 w,table w])
  refine ⟨f,hLookup.comp ((hPair 0).tup2 hTable),?_⟩
  intro s
  have hAt : (fun w => f (tup [unary s.val,w])) = request s := by
    funext w
    let p := tup [unary s.val,w]
    have hTable' : table p = tup (List.ofFn fun r => request r w) := by
      simp only [table,row,List.map_ofFn,Function.comp_def,show pair 1 p = w from hP 1 ![unary s.val,w]]
    change lookup (tup [pair 0 p,table p]) = _
    rw [show pair 0 p = unary s.val from hP 0 ![unary s.val,w],hTable',hl _ _ (by simp),List.getElem_ofFn]
  rw [hAt]
  exact @hr s

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetLiveCapacity


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity TrapCode TriorthogonalCCZ UnaryTupleArithmetic

/-- The verifier stores one address and one private Pauli key for each
current logical wire, in its original physical coordinate order. -/
def targetLivePacket {v ambient : ℕ} (place : Fin (3*7^v) → Fin ambient) (key : Pad (Positions v)) : Str :=
  tup [wireList (List.ofFn place),nativePacketKey key]

/-- A serialized live packet fits the public address and block geometry. -/
def targetLivePacketCapacity (width ambient : ℕ) : ℕ := 2*(width*(2*ambient+1)+(4*width+2))+2

/-- Public room for the success flag and the entire logical packet table. -/
def targetLiveTableCapacity (logical width ambient : ℕ) : ℕ := 1+logical*(2*targetLivePacketCapacity width ambient+1)

private theorem cvqcPrivate17_liveWireList_bound {ambient : ℕ} (wires : List (Fin ambient)) :
    (wireList wires).length ≤ wires.length*(2*ambient+1) := by
  induction wires with
  | nil => simp [wireList,tup]
  | cons i tail ih =>
    change (selfDelim (unary i.val) ++ wireList tail).length ≤ (tail.length+1)*(2*ambient+1)
    simp only [List.length_append,selfDelim_length,unary,List.length_replicate,Nat.add_mul,Nat.one_mul]
    have := i.isLt
    omega

/-- A current physical packet may use any address below the public
ambient width, including a fresh endpoint after teleportation. -/
theorem targetLivePacket_length_le {v ambient : ℕ} (place : Fin (3*7^v) → Fin ambient) (key : Pad (Positions v)) :
    (targetLivePacket place key).length ≤ targetLivePacketCapacity (3*7^v) ambient := by
  have hw := cvqcPrivate17_liveWireList_bound (List.ofFn place)
  have hk : (nativePacketKey key).length = 4*(3*7^v)+2 := by
    simp only [nativePacketKey,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,wordStr,List.length_ofFn]
    omega
  simp only [targetLivePacket,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
    selfDelim_length,targetLivePacketCapacity]
  rw [hk]
  simp only [List.length_ofFn] at hw
  omega

/-- A tape-independent size bound works for every live table satisfying
the public geometry, as well as for the rejected state. -/
theorem targetLiveTable_length_le (logical width ambient : ℕ) (rows : Option (List Str))
    (hSize : ∀ ls, rows = some ls → ls.length ≤ logical ∧
      ∀ row ∈ ls, row.length ≤ targetLivePacketCapacity width ambient) :
    (encOpt (rows.map tup)).length ≤ targetLiveTableCapacity logical width ambient := by
  cases rows with
  | none => exact Nat.le_add_right 1 _
  | some ls =>
    obtain ⟨hLen,hRows⟩ := hSize ls rfl
    have hLocal : (tup ls).length ≤ ls.length*(2*targetLivePacketCapacity width ambient+1) := by
      clear hSize hLen
      induction ls with
      | nil => simp [tup]
      | cons row tail ih =>
        have hRow := hRows row List.mem_cons_self
        have hTail : (tup tail).length ≤ tail.length*(2*targetLivePacketCapacity width ambient+1) :=
          ih (fun s hs => hRows s (List.mem_cons_of_mem _ hs))
        change (selfDelim row ++ tup tail).length ≤ (tail.length+1)*(2*targetLivePacketCapacity width ambient+1)
        simp only [List.length_append,selfDelim_length,Nat.add_mul,Nat.one_mul]
        omega
    change (tup ls).length+1 ≤ 1+logical*(2*targetLivePacketCapacity width ambient+1)
    exact (Nat.add_le_add_right (hLocal.trans (Nat.mul_le_mul_right _ hLen)) 1).trans_eq (Nat.add_comm ..)

/-- Compute the capacity using the same public widths supplied to the
program emitter. The machine uses unary bounded arithmetic. -/
theorem targetLiveTableCapacity_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ logical width ambient,
      f (tup [unary logical,unary width,unary ambient]) = unary (targetLiveTableCapacity logical width ambient) := by
  let width := argument (1 : Fin 3)
  let ambient := argument (2 : Fin 3)
  let packet := add (mul (constant 2) (add (mul width (add (mul (constant 2) ambient) (constant 1)))
    (add (mul (constant 4) width) (constant 2)))) (constant 2)
  obtain ⟨f,hf,h⟩ := add (constant 1) (mul (argument (0 : Fin 3)) (add (mul (constant 2) packet) (constant 1)))
  refine ⟨f,hf,fun logical n m => ?_⟩
  exact h ![logical,n,m]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetRoundSchedule


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout Distillation

/-- The literal quantum commands of the target suffix. A CCZ use is
recorded as its ten native read stages, including the three prelude
CNOTs in stages zero and one. -/
inductive TargetReadRound where
  | hadamard (instruction : ℕ)
  | ccz (instruction : ℕ) (stage : Fin 10)
  | terminalZ (output : ℕ)
  deriving DecidableEq

namespace TargetReadRound

def code : TargetReadRound → Str
  | .hadamard i => tup [unary 0,unary i,unary 0]
  | .ccz i stage => tup [unary 1,unary i,unary stage.val]
  | .terminalZ i => tup [unary 2,unary i,unary 0]

def gateRounds (tag : Bool) (i : ℕ) : List TargetReadRound :=
  if tag then List.ofFn (.ccz i) else [.hadamard i]

@[simp] theorem gateRounds_hadamard (i : ℕ) : gateRounds false i = [.hadamard i] := rfl
@[simp] theorem gateRounds_ccz (i : ℕ) : gateRounds true i = List.ofFn (.ccz i) := rfl

end TargetReadRound

private def cvqcPrivate18_targetReadGatePrefix (lam : ℕ) (C : TargetCircuit) (n : ℕ) : List TargetReadRound :=
  let tags := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  (List.range n).flatMap (fun i => TargetReadRound.gateRounds (tags.getD i false) i)

/-- Execute compiled instructions in order and then read the designated
logical outputs in the original target output order. -/
def targetReadRounds (lam : ℕ) (C : TargetCircuit) : List TargetReadRound :=
  cvqcPrivate18_targetReadGatePrefix lam C (compiledTargetWord lam C).length ++
    (List.range (targetTerminalWires lam C).length).map .terminalZ

def targetReadGateStart (lam : ℕ) (C : TargetCircuit) (i : ℕ) : ℕ :=
  (cvqcPrivate18_targetReadGatePrefix lam C i).length

private theorem cvqcPrivate18_targetReadRound_gate (lam : ℕ) (C : TargetCircuit)
    (i : Fin (compiledTargetWord lam C).length) (r : ℕ)
    (h : r < (TargetReadRound.gateRounds (PhysicalEmitter.gateTag ((compiledTargetWord lam C)[i])) i.val).length) :
    (targetReadRounds lam C)[targetReadGateStart lam C i.val+r]? =
      (TargetReadRound.gateRounds (PhysicalEmitter.gateTag ((compiledTargetWord lam C)[i])) i.val)[r]? := by
  let word := compiledTargetWord lam C
  let tags := word.map PhysicalEmitter.gateTag
  let step (j : ℕ) := TargetReadRound.gateRounds (tags.getD j false) j
  let before := (List.range i.val).flatMap step
  let next := TargetReadRound.gateRounds (PhysicalEmitter.gateTag word[i]) i.val
  let rest := ((List.range word.length).drop (i.val+1)).flatMap step
  have hI : i.val < (List.range word.length).length := by simpa only [List.length_range] using i.isLt
  have hRange : List.range word.length = List.range i.val ++ i.val :: (List.range word.length).drop (i.val+1) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.range word.length)]
    rw [List.take_range,Nat.min_eq_left i.isLt.le,List.drop_eq_getElem_cons hI,List.getElem_range]
  have hStep : step i.val = next := by
    have hTag : i.val < tags.length := by simpa only [tags,List.length_map] using i.isLt
    change TargetReadRound.gateRounds (tags.getD i.val false) i.val = _
    rw [List.getD_eq_getElem _ _ hTag,List.getElem_map]
    rfl
  have hAll : cvqcPrivate18_targetReadGatePrefix lam C word.length = before ++ next ++ rest := by
    change (List.range word.length).flatMap step = _
    conv_lhs => rw [hRange]
    rw [List.flatMap_append,List.flatMap_cons,hStep,List.append_assoc]
  change (cvqcPrivate18_targetReadGatePrefix lam C word.length ++ _)[before.length+r]? = next[r]?
  rw [hAll,List.append_assoc,List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left h]

/-- At the actual start index of a compiled H, the suffix issues its
one Bell read before later instructions can use the surviving packet. -/
theorem targetReadRound_hadamard (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length)
    (wire : Fin (ambientWidth C.n (targetTicketBits lam C))) (h : (compiledTargetWord lam C)[i] = .h wire) :
    (targetReadRounds lam C)[targetReadGateStart lam C i.val]? = some (.hadamard i.val) := by
  have ht := cvqcPrivate18_targetReadRound_gate lam C i 0 (by rw [h]; change 0 < 1; decide)
  rw [h] at ht
  change (targetReadRounds lam C)[targetReadGateStart lam C i.val+0]? = some (.hadamard i.val) at ht
  simpa only [Nat.add_zero] using ht

/-- All ten reads of a literal CCZ are consecutive in the correct
stage order. -/
theorem targetReadRound_ccz (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length)
    (a b c : Fin (ambientWidth C.n (targetTicketBits lam C))) (s : Fin 10)
    (h : (compiledTargetWord lam C)[i] = .ccz a b c) :
    (targetReadRounds lam C)[targetReadGateStart lam C i.val+s.val]? = some (.ccz i.val s) := by
  have ht := cvqcPrivate18_targetReadRound_gate lam C i s.val (by
    rw [h]
    change s.val < (List.ofFn (TargetReadRound.ccz i.val)).length
    simpa only [List.length_ofFn] using s.isLt)
  rw [h] at ht
  rw [ht]
  change (List.ofFn (TargetReadRound.ccz i.val))[s.val]? = _
  rw [List.getElem?_ofFn,dif_pos s.isLt]

/-- Terminal measurements occur after all target gates, keeping the
logical output order even when physical packet addresses have changed. -/
theorem targetReadRound_terminal (lam : ℕ) (C : TargetCircuit) (i : Fin (targetTerminalWires lam C).length) :
    (targetReadRounds lam C)[targetReadGateStart lam C (compiledTargetWord lam C).length+i.val]? = some (.terminalZ i.val) := by
  let before := cvqcPrivate18_targetReadGatePrefix lam C (compiledTargetWord lam C).length
  change (before ++ (List.range (targetTerminalWires lam C).length).map TargetReadRound.terminalZ)[before.length+i.val]? = _
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_eq_getElem (by simpa only [List.length_range] using i.isLt),List.getElem_range]
  rfl

/-- The native reply windows of successive logical instructions are
chronological and never overlap. -/
theorem targetReadGateStart_mono (lam : ℕ) (C : TargetCircuit) : Monotone (targetReadGateStart lam C) := by
  intro i j h
  have hRange : List.range j = List.range i ++ (List.range (j-i)).map (i+·) := by
    conv_lhs => rw [show j = i+(j-i) by omega]
    exact List.range_add
  unfold targetReadGateStart cvqcPrivate18_targetReadGatePrefix
  rw [hRange,List.flatMap_append,List.length_append]
  exact Nat.le_add_right ..

/-- The completed target gate consumes exactly one H read or all ten
CCZ stages before the next gate's absolute read window begins. -/
theorem targetReadGateStart_succ (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length) :
    targetReadGateStart lam C (i.val+1) = targetReadGateStart lam C i.val +
      (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length := by
  let tags := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  let step (j : ℕ) := TargetReadRound.gateRounds (tags.getD j false) j
  change ((List.range (i.val+1)).flatMap step).length =
    ((List.range i.val).flatMap step).length + _
  rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_singleton]
  have hTag : i.val < tags.length := by simpa only [tags,List.length_map] using i.isLt
  unfold step
  rw [List.getD_eq_getElem _ _ hTag,List.getElem_map]
  rfl

theorem targetReadRounds_length_eq (lam : ℕ) (C : TargetCircuit) :
    (targetReadRounds lam C).length = targetReadGateStart lam C (compiledTargetWord lam C).length+
      (targetTerminalWires lam C).length := by
  simp only [targetReadRounds,targetReadGateStart,List.length_append,List.length_map,List.length_range]

/-- Every nonterminal native descriptor names an original compiled
logical gate. -/
theorem targetReadRounds_gateIndex_lt (lam : ℕ) (C : TargetCircuit) (round : TargetReadRound)
    (h : round ∈ targetReadRounds lam C) :
    match round with
    | .hadamard i | .ccz i _ => i < (compiledTargetWord lam C).length
    | .terminalZ _ => True := by
  rw [targetReadRounds,List.mem_append] at h
  rcases h with h | h
  · obtain ⟨i,hi,hRound⟩ := List.mem_flatMap.mp h
    have hLt := List.mem_range.mp hi
    cases ht : ((compiledTargetWord lam C).map PhysicalEmitter.gateTag).getD i false with
    | false =>
      change round ∈ TargetReadRound.gateRounds (((compiledTargetWord lam C).map PhysicalEmitter.gateTag).getD i false) i at hRound
      rw [ht,TargetReadRound.gateRounds_hadamard,List.mem_singleton] at hRound
      subst round
      exact hLt
    | true =>
      change round ∈ TargetReadRound.gateRounds (((compiledTargetWord lam C).map PhysicalEmitter.gateTag).getD i false) i at hRound
      rw [ht,TargetReadRound.gateRounds_ccz] at hRound
      obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hRound
      exact hLt
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    trivial

private def cvqcPrivate18_targetReadGateIndex : TargetReadRound → Option ℕ
  | .hadamard i | .ccz i _ => some i
  | .terminalZ _ => none

private theorem cvqcPrivate18_targetReadGateIndex_of_mem (tag : Bool) (i : ℕ) (r : TargetReadRound)
    (hr : r ∈ TargetReadRound.gateRounds tag i) : cvqcPrivate18_targetReadGateIndex r = some i := by
  cases tag
  · rw [TargetReadRound.gateRounds_hadamard,List.mem_singleton] at hr
    subst r
    rfl
  · rw [TargetReadRound.gateRounds_ccz] at hr
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hr
    rfl

/-- Every native target descriptor has a unique chronological index. -/
theorem targetReadRounds_nodup (lam : ℕ) (C : TargetCircuit) : (targetReadRounds lam C).Nodup := by
  let tags := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  let width := (compiledTargetWord lam C).length
  let outputs := (targetTerminalWires lam C).length
  let step (i : ℕ) := TargetReadRound.gateRounds (tags.getD i false) i
  change ((List.range width).flatMap step ++ (List.range outputs).map TargetReadRound.terminalZ).Nodup
  rw [List.nodup_append]
  refine ⟨List.nodup_flatMap.mpr ⟨?_,?_⟩,List.Nodup.map (fun a b e => TargetReadRound.terminalZ.inj e) List.nodup_range,?_⟩
  · intro i _
    unfold step
    cases tags.getD i false
    · simp
    · rw [TargetReadRound.gateRounds_ccz]
      exact List.nodup_ofFn_ofInjective (fun a b h => (TargetReadRound.ccz.inj h).2)
  · apply List.nodup_range.imp
    intro a b h
    apply List.disjoint_left.mpr
    intro r ha hb
    exact h (Option.some.inj ((cvqcPrivate18_targetReadGateIndex_of_mem _ _ _ ha).symm.trans (cvqcPrivate18_targetReadGateIndex_of_mem _ _ _ hb)))
  · intro r hGate terminal hTerminal he
    subst terminal
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hGate
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hTerminal
    have h := cvqcPrivate18_targetReadGateIndex_of_mem _ i _ hi
    contradiction

/-- Recover the exact logical instruction and native read stage from
any actual target suffix position. -/
theorem targetReadRound_cases_at (lam : ℕ) (C : TargetCircuit) (r : Fin (targetReadRounds lam C).length) :
    (∃ (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C))),
      (compiledTargetWord lam C)[i] = .h q ∧ r.val = targetReadGateStart lam C i.val ∧
      (targetReadRounds lam C)[r] = .hadamard i.val) ∨
    (∃ (i : Fin (compiledTargetWord lam C).length) (a b c : Fin (ambientWidth C.n (targetTicketBits lam C))) (s : Fin 10),
      (compiledTargetWord lam C)[i] = .ccz a b c ∧ r.val = targetReadGateStart lam C i.val+s.val ∧
      (targetReadRounds lam C)[r] = .ccz i.val s) ∨
    (∃ out : Fin (targetTerminalWires lam C).length,
      r.val = targetReadGateStart lam C (compiledTargetWord lam C).length+out.val ∧
      (targetReadRounds lam C)[r] = .terminalZ out.val) := by
  let descriptor := (targetReadRounds lam C)[r]
  have hMem : descriptor ∈ targetReadRounds lam C := List.getElem_mem r.isLt
  have hPosition (j : ℕ) (hj : (targetReadRounds lam C)[j]? = some descriptor) : r.val = j := by
    obtain ⟨hj',he⟩ := List.getElem?_eq_some_iff.mp hj
    exact (targetReadRounds_nodup lam C).getElem_inj_iff.mp he.symm
  rw [targetReadRounds,List.mem_append] at hMem
  rcases hMem with h | h
  · obtain ⟨j,hj,hDesc⟩ := List.mem_flatMap.mp h
    let i : Fin (compiledTargetWord lam C).length := ⟨j,List.mem_range.mp hj⟩
    have hTag : (((compiledTargetWord lam C).map PhysicalEmitter.gateTag).getD j false) =
        PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] := by
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
      rfl
    change descriptor ∈ TargetReadRound.gateRounds (((compiledTargetWord lam C).map PhysicalEmitter.gateTag).getD j false) j at hDesc
    rw [hTag] at hDesc
    cases hGate : (compiledTargetWord lam C)[i] with
    | h q =>
      rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.mem_singleton] at hDesc
      refine Or.inl ⟨i,q,hGate,?_,hDesc⟩
      apply hPosition
      rw [hDesc]
      exact targetReadRound_hadamard lam C i q hGate
    | ccz a b c =>
      rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz] at hDesc
      obtain ⟨s,hs⟩ := List.mem_ofFn.mp hDesc
      refine Or.inr (Or.inl ⟨i,a,b,c,s,hGate,?_,hs.symm⟩)
      apply hPosition
      rw [← hs]
      exact targetReadRound_ccz lam C i a b c s hGate
  · obtain ⟨j,hj,hDesc⟩ := List.mem_map.mp h
    let out : Fin (targetTerminalWires lam C).length := ⟨j,List.mem_range.mp hj⟩
    refine Or.inr (Or.inr ⟨out,?_,hDesc.symm⟩)
    apply hPosition
    rw [← hDesc]
    exact targetReadRound_terminal lam C out

private theorem cvqcPrivate18_const_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

private theorem cvqcPrivate18_keep_polytime : PolyTimeComputable (id : Str → Str) := by
  have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
    funext w
    simp [StringTransducers.rewriteBits,List.flatMap_singleton']
  exact he ▸ StringTransducers.rewriteBits_polytime ..

private theorem cvqcPrivate18_framedArity_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ fields : List Str, f (tup fields) = unary fields.length := by
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (cvqcPrivate18_const_polytime [true])
  refine ⟨f,hf,?_⟩
  intro fields
  rw [h]
  induction fields with
  | nil => rfl
  | cons a fields ih =>
    rw [List.flatMap_cons,ih]
    rfl

private theorem cvqcPrivate18_emitGateRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (i : ℕ) (tag : Bool),
      f (tup [unary tag.toNat,unary i]) = tup ((TargetReadRound.gateRounds tag i).map TargetReadRound.code) := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let h (w : Str) := selfDelim (tup [unary 0,pair 1 w,unary 0])
  have hh : PolyTimeComputable h := StringTransducers.selfDelim_polytime.comp
    (tuple_polytime [(fun _ => unary 0),pair 1,(fun _ => unary 0)] (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl
      all_goals first | exact hPair 1 | exact cvqcPrivate18_const_polytime _))
  let c (s : Fin 10) (w : Str) := tup [unary 1,pair 1 w,unary s.val]
  have hc (s : Fin 10) : PolyTimeComputable (c s) := by
    apply tuple_polytime [(fun _ => unary 1),pair 1,(fun _ => unary s.val)]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hPair 1 | exact cvqcPrivate18_const_polytime _
  let many (w : Str) := tup ((List.ofFn c).map fun f => f w)
  have hMany : PolyTimeComputable many := by
    apply tuple_polytime (List.ofFn c)
    intro f hf
    obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hf
    exact hc s
  refine ⟨fun w => lookup (tup [pair 0 w,tup [h w,many w]]),hLookup.comp ((hPair 0).tup2 (hh.tup2 hMany)),?_⟩
  intro i tag
  let w := tup [unary tag.toNat,unary i]
  have hw : pair 1 w = unary i := hP 1 ![unary tag.toNat,unary i]
  have hH : h w = tup [TargetReadRound.code (.hadamard i)] := by simp [h,hw,TargetReadRound.code,tup]
  have hC : many w = tup ((List.ofFn (TargetReadRound.ccz i)).map TargetReadRound.code) := by
    simp only [many,List.map_ofFn,Function.comp_def,c,hw,TargetReadRound.code]
  change lookup (tup [pair 0 w,tup [h w,many w]]) = _
  rw [show pair 0 w = unary tag.toNat from hP 0 ![unary tag.toNat,unary i],hH,hC]
  cases tag with
  | false =>
    change lookup (tup [unary 0,tup [tup [TargetReadRound.code (.hadamard i)],_]]) = _
    rw [hl _ 0 (by simp)]
    rfl
  | true =>
    change lookup (tup [unary 1,tup [tup [TargetReadRound.code (.hadamard i)],_]]) = _
    rw [hl _ 1 (by simp)]
    rfl

private theorem cvqcPrivate18_gateRoundRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ tags : Str,
      f tags = tup (((List.range tags.length).flatMap fun i =>
        TargetReadRound.gateRounds (tags.getD i false) i).map TargetReadRound.code) := by
  obtain ⟨emit,hEmit,he⟩ := cvqcPrivate18_emitGateRounds_polytime
  obtain ⟨bit,hBit,hb⟩ := rawBitSlice_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let read (w : Str) := bit (tup [pair 0 w,pair 1 w,unary 1])
  have hRead : PolyTimeComputable read := by
    apply hBit.comp
    apply tuple_polytime [pair 0,pair 1,(fun _ => unary 1)]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hPair _ | exact cvqcPrivate18_const_polytime _
  let code (w : Str) := unary (w.head?.getD false).toNat
  obtain ⟨selector,hSelector,hs⟩ := FiniteStateReadout.bounded_polytime 1 code
  let one (w : Str) := emit (tup [selector (read w),pair 1 w])
  have hOne : PolyTimeComputable one := hEmit.comp ((hSelector.comp hRead).tup2 (hPair 1))
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hOne
  refine ⟨fun w => loop (tup [w,unary w.length]),hLoop.comp (cvqcPrivate18_keep_polytime.tup2 unaryLength_polytime),?_⟩
  intro tags
  change loop (tup [tags,unary tags.length]) = _
  rw [hl]
  have hi (i : ℕ) (hm : i ∈ List.range tags.length) :
      one (tup [tags,unary i]) = tup ((TargetReadRound.gateRounds (tags.getD i false) i).map TargetReadRound.code) := by
    have hLt := List.mem_range.mp hm
    let w := tup [tags,unary i]
    have hIndex : pair 1 w = unary i := hP 1 ![tags,unary i]
    have hRead' : read w = [tags.getD i false] := by
      change bit (tup [pair 0 w,pair 1 w,unary 1]) = _
      rw [show pair 0 w = tags from hP 0 ![tags,unary i],hIndex,hb _ _ _ (by omega)]
      rw [List.getD_eq_getElem _ _ hLt,List.drop_eq_getElem_cons hLt]
      rfl
    change emit (tup [selector (read w),pair 1 w]) = _
    rw [hRead',hIndex,hs _ (by simp)]
    exact he i (tags.getD i false)
  rw [List.flatMap_congr hi]
  simp only [tup,List.map_flatMap,List.flatMap_assoc]

private theorem cvqcPrivate18_terminalRoundRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ), f (unary n) = tup ((List.range n).map (TargetReadRound.code ∘ TargetReadRound.terminalZ)) := by
  obtain ⟨index,hIndex,hi⟩ := tupField_polytime (1 : Fin 2)
  let row (w : Str) := selfDelim (tup [unary 2,index w,unary 0])
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp
    (tuple_polytime [(fun _ => unary 2),index,(fun _ => unary 0)] (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl
      all_goals first | exact hIndex | exact cvqcPrivate18_const_polytime _))
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨fun w => loop (tup [[],w]),hLoop.comp ((cvqcPrivate18_const_polytime []).tup2 cvqcPrivate18_keep_polytime),?_⟩
  intro n
  change loop (tup [[],unary n]) = _
  rw [hl]
  have hAt (i : ℕ) : index (tup [[],unary i]) = unary i := hi ![[],unary i]
  rw [show tup ((List.range n).map (TargetReadRound.code ∘ TargetReadRound.terminalZ)) =
    (List.range n).flatMap (fun i => selfDelim (TargetReadRound.code (.terminalZ i))) by
    simp only [tup,List.flatMap_map,Function.comp_def]]
  simp only [row,hAt,TargetReadRound.code]

/-- Emit the entire chronological target command schedule from the
original public input in uniform polynomial time. -/
theorem targetReadRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = tup ((targetReadRounds lam C).map TargetReadRound.code) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨gates,hGates,hg⟩ := cvqcPrivate18_gateRoundRecords_polytime
  obtain ⟨outputs,hOutputs,ho⟩ := targetTerminalWires_polytime
  obtain ⟨arity,hArity,ha⟩ := cvqcPrivate18_framedArity_polytime
  obtain ⟨reads,hReads,hr⟩ := cvqcPrivate18_terminalRoundRecords_polytime
  refine ⟨fun w => gates (tags (compile w)) ++ reads (arity (outputs w)),
    (hGates.comp (hTags.comp hCompile)).append (hReads.comp (hArity.comp hOutputs)),?_⟩
  intro lam C
  change gates (tags (compile (commonInput lam C))) ++ reads (arity (outputs (commonInput lam C))) = _
  rw [hc,ht,hg,ho,wireList,ha,List.length_map,hr]
  simp only [targetReadRounds,cvqcPrivate18_targetReadGatePrefix,List.map_append,tup,List.flatMap_append,List.map_map,List.length_map]

/-- Extract the next target stage after the same fixed chronological
prefix; the supplied index is relative to the first target round. -/
theorem targetReadRoundAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (targetReadRounds lam C).length),
      f (tup [commonInput lam C,unary i.val]) = (targetReadRounds lam C)[i].code := by
  obtain ⟨schedule,hSchedule,hs⟩ := targetReadRounds_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => lookup (tup [pair 1 w,schedule (pair 0 w)]),hLookup.comp ((hPair 1).tup2 (hSchedule.comp (hPair 0))),?_⟩
  intro lam C i
  let x := commonInput lam C
  let w := tup [x,unary i.val]
  change lookup (tup [pair 1 w,schedule (pair 0 w)]) = _
  rw [show pair 1 w = unary i.val from hP 1 ![x,unary i.val],show pair 0 w = x from hP 0 ![x,unary i.val],hs,
    hl _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
  rfl

/-- The public number of chronological rounds in this target suffix. -/
theorem targetReadRoundCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (targetReadRounds lam C).length := by
  obtain ⟨schedule,hSchedule,hs⟩ := targetReadRounds_polytime
  obtain ⟨arity,hArity,ha⟩ := cvqcPrivate18_framedArity_polytime
  refine ⟨arity ∘ schedule,hArity.comp hSchedule,?_⟩
  intro lam C
  change arity (schedule (commonInput lam C)) = _
  rw [hs,ha,List.length_map]

/-- Recover a gate's chronological start to replay its complete
feedback directly from the clipped verifier transcript. -/
theorem targetReadGateStart_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C i, i ≤ (compiledTargetWord lam C).length →
      f (tup [commonInput lam C,unary i]) = unary (targetReadGateStart lam C i) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  obtain ⟨gates,hGates,hg⟩ := cvqcPrivate18_gateRoundRecords_polytime
  obtain ⟨arity,hArity,ha⟩ := cvqcPrivate18_framedArity_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let compiledTags := tags ∘ compile ∘ pair 0
  have hCompiledTags : PolyTimeComputable compiledTags := hTags.comp (hCompile.comp (hPair 0))
  let args (w : Str) := tup [compiledTags w,unary 0,pair 1 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [compiledTags,(fun _ => unary 0),pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCompiledTags
    · exact cvqcPrivate18_const_polytime _
    · exact hPair 1
  refine ⟨arity ∘ gates ∘ slice ∘ args,hArity.comp (hGates.comp (hSlice.comp hArgs)),?_⟩
  intro lam C i hi
  let x := commonInput lam C
  let w := tup [x,unary i]
  let bits := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  have hBits : compiledTags w = bits := by
    change tags (compile (pair 0 w)) = _
    rw [show pair 0 w = x from hP 0 ![x,unary i],show compile x = PhysicalEmitter.encodeWord (compiledTargetWord lam C) from hc lam C,ht]
  have hI : i ≤ bits.length := by simpa only [bits,List.length_map] using hi
  change arity (gates (slice (tup [compiledTags w,unary 0,pair 1 w]))) = _
  rw [hBits,show pair 1 w = unary i from hP 1 ![x,unary i],hs bits 0 i (by simpa only [Nat.zero_add] using hI),
    List.drop_zero,hg,ha,List.length_map,List.length_take,Nat.min_eq_left hI]
  apply congrArg unary
  change ((List.range i).flatMap fun j => TargetReadRound.gateRounds ((bits.take i).getD j false) j).length =
    ((List.range i).flatMap fun j => TargetReadRound.gateRounds (bits.getD j false) j).length
  apply congrArg List.length
  apply List.flatMap_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  have hTake : j < (bits.take i).length := by rwa [List.length_take,Nat.min_eq_left hI]
  rw [List.getD_eq_getElem _ _ hTake,List.getD_eq_getElem _ _ (hj'.trans_le hI),List.getElem_take]

end QSampVerif

end


