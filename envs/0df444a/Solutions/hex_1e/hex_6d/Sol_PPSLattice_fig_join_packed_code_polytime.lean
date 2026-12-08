-- Prove2me | solution 1 for PPSLattice.fig_join_packed_code_polytime
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:34:19.030809+00:00
-- url     : https://prove2.me/submissions/2619e992-43a3-477d-940c-7bef46652d3e

import Definitions.hex_f0.hex_64.Def_PPSLattice_FigJoinPacked
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace BeyondDS
namespace ExactTupleProgram

private def stageField (w : Str) : Str := w.flatMap (fun b => [true, b])
private def stageTuple (ws : List Str) : Str := ws.flatMap (fun w => stageField w ++ [false, false])

private def stage : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => if a = b then (none, [true, b]) else if b then (none, [false, false]) else (none, [])
  finish _ := []

private def unfinished (cur : Str) : Str → Str
  | a :: b :: rest =>
    if a = b then unfinished (b :: cur) rest else if b then unfinished [] rest else unfinished cur rest
  | _ => cur.reverse

private theorem stage_run (cur w : Str) :
    stageField cur.reverse ++ stage.run none w =
      stageTuple (untupAux cur w) ++ stageField (unfinished cur w) := by
  match w with
  | [] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | [a] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | a :: b :: rest =>
    cases a <;> cases b
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (false :: cur) rest
    · have h := stage_run [] rest
      simp [stage, Transducer.run, untupAux, unfinished, stageTuple, List.append_assoc]
      simpa [stageField, stage, stageTuple] using h
    · simpa [stage, Transducer.run, untupAux, unfinished] using stage_run cur rest
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (true :: cur) rest
termination_by w.length

private def trim : Transducer where
  Q := Option (Option Bool)
  initial := some none
  next s b := match s with
    | none => (none, [b])
    | some none => (some (some b), [])
    | some (some a) => if b then (some none, []) else (none, [a, b])
  finish _ := []

private theorem trim_copy (w : Str) : trim.run none w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

private theorem trim_discard_field (w rest : Str) :
    trim.run (some none) ((stageField w).reverse ++ rest) = trim.run (some none) rest := by
  induction w generalizing rest with
  | nil => rfl
  | cons b w ih =>
    simp only [stageField, List.flatMap_cons, List.reverse_append, List.append_assoc] at ih ⊢
    rw [ih]
    rfl

private theorem trim_stageTuple (ws : List Str) :
    trim.run (some none) (stageTuple ws).reverse = (stageTuple ws).reverse := by
  induction ws using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws w _ =>
    simp only [stageTuple, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, List.append_assoc]
    change trim.run (some none) (false :: false :: _) = _
    change false :: false :: trim.run none _ = _
    rw [trim_copy]
    rfl

private def outputFields : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => (none, if a then [true, b] else [false])
  finish _ := []

private theorem outputFields_stage (w rest : Str) :
    outputFields.run none (stageField w ++ [false, false] ++ rest) = quote w ++ outputFields.run none rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: b :: outputFields.run none (stageField w ++ [false, false] ++ rest) = _
    rw [ih]
    rfl

private theorem outputFields_tuple (ws : List Str) :
    outputFields.run none (stageTuple ws) = encodeList id ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change outputFields.run none ((stageField w ++ [false,false]) ++ stageTuple ws) = _
    rw [outputFields_stage, ih]
    rfl

/-- A concrete finite-stack program implementing the published tuple parser on every raw word. -/
noncomputable def program : PolyProgram id (encodeList id) untup :=
  ((((stage.program.comp PolyProgram.reverse).comp trim.program).comp PolyProgram.reverse).comp
    outputFields.program).of_word (fun w => by
      have hs := stage_run [] w
      simp only [List.reverse_nil, stageField, List.flatMap_nil, List.nil_append] at hs
      change outputFields.run none
        (trim.run (some none) (stage.run none w).reverse).reverse = _
      rw [show stage.run none w = stageTuple (untup w) ++ stageField (unfinished [] w) from hs]
      rw [List.reverse_append, trim_discard_field, trim_stageTuple, List.reverse_reverse,
        outputFields_tuple])

end ExactTupleProgram

/-- The exact tuple parser in the published binary-machine list representation. -/
noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
  ExactTupleProgram.program

end BeyondDS

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace BeyondDS

private def tupleEncodeTransducer : Transducer where
  Q := Bool
  initial := false
  next pending b := if pending then (false, [b,b]) else if b then (true, []) else (false,[false,true])
  finish _ := []

private theorem run_tupleEncode_quote (w rest : Str) :
    tupleEncodeTransducer.run false (quote w ++ rest) =
      selfDelim w ++ tupleEncodeTransducer.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change [b,b] ++ tupleEncodeTransducer.run false (quote w ++ rest) = _
    rw [ih]
    rfl

private theorem run_tupleEncode (ws : List Str) :
    tupleEncodeTransducer.run false (encodeList id ws) = tup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change tupleEncodeTransducer.run false (quote w ++ encodeList id ws) = _
    exact (run_tupleEncode_quote w _).trans (congrArg (selfDelim w ++ ·) ih)

/-- The stock binary-machine encoder for the published tuple encoding. -/
noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
  ((BooleanLists.unpackProgram.listMap []).comp tupPolyProgram).congr _ (fun w => by simp)

private def unaryScan : Transducer where
  Q := Bool
  initial := true
  next active b := if active && b then (true, [true]) else (false, [])
  finish _ := []

private theorem run_unaryScan_false (w : Str) : unaryScan.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem run_unaryScan (w : Str) : unaryScan.run true w = w.takeWhile id := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact run_unaryScan_false w
    · exact congrArg (true :: ·) ih

noncomputable def decNatPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decNat :=
  (((BooleanLists.unpackProgram.comp unaryScan.program).comp BooleanLists.packProgram).comp
    (PolyProgram.listLength encodeBool false)).congr _ (fun w => by
      change (unaryScan.run true w).length = _
      rw [run_unaryScan]
      rfl)

@[fun_prop] theorem poly_decNat : Poly decNat := ⟨decNatPolyProgram⟩

end BeyondDS

namespace PPSLattice

private theorem decBin_eq_value (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change Nat.bit b (decBin w) = b.toNat + 2 * Word.value w
    rw [ih, Nat.bit_val, Nat.add_comm]

noncomputable def decBinPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decBin :=
  BooleanLists.valueProgram.congr _ (fun w => (decBin_eq_value w).symm)

@[fun_prop] theorem poly_decBin : Poly decBin := ⟨decBinPolyProgram⟩

theorem clog_two_eq_size_pred (q : ℕ) : Nat.clog 2 q = (q-1).size := by
  by_cases hq : q = 0
  · simp [hq]
  · apply Nat.le_antisymm
    · apply Nat.clog_le_of_le_pow
      have h := Nat.lt_size_self (q-1)
      omega
    · apply Nat.size_le.mpr
      have h := Nat.le_pow_clog (by decide : 1 < 2) q
      omega

@[fun_prop] theorem poly_clog_two : Poly (Nat.clog 2) := by
  refine ⟨(((PolyProgram.identity Nat.bits).fanout (PolyProgram.constant Nat.bits Nat.bits 1)).comp
    PolyProgram.natSub |>.comp PolyProgram.natSize).congr _ ?_⟩
  intro q
  exact (clog_two_eq_size_pred q).symm

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary Turing
set_option autoImplicit false

namespace PPSLattice

private abbrev unaryTransducer : Transducer where
  Q := Fin 3
  initial := 0
  next q _ := if q = 0 then (1, [true]) else if q = 1 then (2, []) else (0, [])
  finish _ := [false]

private theorem run_unaryTransducer (w : Str) :
    unaryTransducer.run 0 (encodeList encodeBool w) = encNat w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: unaryTransducer.run 0 (encodeList encodeBool w) = encNat (w.length + 1)
    rw [ih]
    rfl

/-- Render the length of an input list as unary, using the standard Boolean list encoding. -/
noncomputable def unaryListLength : PolyProgram (encodeList encodeBool) id
    (fun w : Str => encNat w.length) :=
  unaryTransducer.program.of_word run_unaryTransducer

private abbrev tallyTransducer : Transducer where
  Q := Bool
  initial := true
  next active b := let keep := active && b; (keep, if keep then [true] else [])
  finish _ := []

private theorem run_tally_false (w : Str) : tallyTransducer.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem run_tally_true (w : Str) : tallyTransducer.run true w = w.takeWhile id := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => exact run_tally_false w
    | true => exact congrArg (true :: ·) ih

/-- Recover the tally bits from a unary encoding, ignoring any suffix after its first zero. -/
noncomputable def unaryTally : PolyProgram id id (fun w : Str => w.takeWhile id) :=
  tallyTransducer.program.congr _ run_tally_true

/-- Serialize a natural number in unary, capped by an explicit word-length budget. -/
noncomputable def boundedUnary : PolyProgram (encodePair id Nat.bits) id
    (fun x : Str × ℕ => encNat (min x.2 x.1.length)) := by
  let input := PolyProgram.wordAsList.product (PolyProgram.identity Nat.bits)
  let select := PolyProgram.listTake (ea := encodeBool) false
  exact ((input.comp select).comp unaryListLength).congr _ (fun x => by simp [List.length_take])

private theorem repeatedLength (x y : Str) :
    (x.flatMap fun _ => y).length = x.length * y.length := by
  induction x with
  | nil => simp
  | cons a x ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Multiply two tally counts and emit the product in unary with one terminating zero. -/
noncomputable def unaryTallyMultiply : PolyProgram (encodePair id id) id
    (fun x : Str × Str => encNat (x.1.length * x.2.length)) := by
  let e := encodeList encodeBool
  let prepare := PolyProgram.wordAsList.product PolyProgram.wordAsList
  let step := PolyProgram.fst e encodeBool
  let repeatWord := step.listFlatMapWith false false
  exact ((prepare.comp repeatWord).comp unaryListLength).congr _ (fun x => by
    change encNat ((x.2.flatMap fun _ => x.1).length) = _
    rw [repeatedLength, Nat.mul_comm])


end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice
namespace PackedCircuit

abbrev CircData := List (ℕ × ℕ) × List ℕ

private def data (C : RestrictedDec.Circuit) : CircData := (C.gates, C.outs)

private abbrev CircuitInput := ℕ × CircData × CircData

private noncomputable def fieldProgram (i : ℕ) :
    PolyProgram id id (fun s : Str => (BeyondDS.untup s).getD i []) :=
  ((BeyondDS.untupPolyProgram.fanout (PolyProgram.constant id Nat.bits i)).comp
    (PolyProgram.listGetD id [])).congr _ (fun w => by simp [List.getD_eq_getElem?_getD])

private noncomputable def decNatWord : PolyProgram id Nat.bits BeyondDS.decNat :=
  (PolyProgram.wordAsList.comp BeyondDS.decNatPolyProgram).congr _ (fun _ => rfl)

private noncomputable def decBinWord : PolyProgram id Nat.bits decBin :=
  (PolyProgram.wordAsList.comp decBinPolyProgram).congr _ (fun _ => rfl)

private noncomputable def readWire (i : ℕ) :
    PolyProgram id Nat.bits (fun w : Str => BeyondDS.decNat ((BeyondDS.untup w).getD i [])) :=
  (fieldProgram i).comp decNatWord

private noncomputable def readGate : PolyProgram id (enc : ℕ × ℕ → Str)
    (fun w : Str => (BeyondDS.decNat ((BeyondDS.untup w).getD 0 []),
      BeyondDS.decNat ((BeyondDS.untup w).getD 1 []))) :=
  (readWire 0).fanout (readWire 1)

private noncomputable def parseCircuit : PolyProgram id (enc : CircData → Str)
    (fun w : Str => data (figReadCircuit w)) :=
  (((fieldProgram 0).comp BeyondDS.untupPolyProgram |>.comp (readGate.listMap [])).fanout
    ((fieldProgram 1).comp BeyondDS.untupPolyProgram |>.comp (decNatWord.listMap []))).congr _
      (fun _ => rfl)

/-- The Figure 1 circuit input length can be produced as a binary natural number. -/
noncomputable def figInputLenProgram : PolyProgram id Nat.bits figInputLen := by
  let n := readWire 2
  let logq := (fieldProgram 3).comp decBinWord |>.comp poly_clog_two.program
  let prod := (n.fanout logq).comp PolyProgram.natMul
  exact ((n.fanout prod).comp PolyProgram.natMul |>.fanout logq |>.comp PolyProgram.natMul).congr _
    (fun _ => rfl)

private noncomputable def parsePack : PolyProgram id (enc : CircuitInput → Str)
    (fun w : Str =>
      (figInputLen ((BeyondDS.untup w).getD 0 []),
        data (figReadCircuit ((BeyondDS.untup w).getD 1 [])),
        data (figReadCircuit ((BeyondDS.untup w).getD 2 [])))) :=
  ((fieldProgram 0).comp figInputLenProgram).fanout
    (((fieldProgram 1).comp parseCircuit).fanout ((fieldProgram 2).comp parseCircuit))

private def joinedData (x : CircuitInput) : CircData :=
  let (ell, (gatesC, outsC), (gatesD, outsD)) := x
  let shift := fun o : ℕ => if o < ell then o else o + gatesC.length
  (gatesC ++ gatesD.map (fun g => (shift g.1, shift g.2)),
    outsC.map (fun o => if o < ell + gatesC.length then o
      else ell + (gatesC.length + gatesD.length)) ++ outsD.map shift)

private theorem poly_joinedData : Poly joinedData := by
  unfold joinedData
  change Poly (fun x : CircuitInput =>
    let shift := fun o : ℕ => if o < x.1 then o else o + x.2.1.1.length
    (x.2.1.1 ++ x.2.2.1.map (fun g => (shift g.1, shift g.2)),
      x.2.1.2.map (fun o => if o < x.1 + x.2.1.1.length then o
        else x.1 + (x.2.1.1.length + x.2.2.1.length)) ++ x.2.2.2.map shift))
  dsimp only
  fun_prop

private theorem joinedData_correct (ell : ℕ) (C D : RestrictedDec.Circuit) :
    joinedData (ell, data C, data D) = data (appendCircuitTotal ell C D) := by
  cases C
  cases D
  simp [joinedData, data, appendCircuitTotal, appendCircuit, shiftCircuit, shiftWire]
  rfl

/-- The packed transform computes the new gates and outputs in a native binary representation. -/
noncomputable def joinedBinaryProgram : PolyProgram id (enc : CircData → Str)
    (fun w : Str =>
      let fs := BeyondDS.untup w
      data (appendCircuitTotal (figInputLen (fs.getD 0 []))
        (figReadCircuit (fs.getD 1 [])) (figReadCircuit (fs.getD 2 [])))) :=
  (parsePack.comp poly_joinedData.program).congr _ (fun _ => joinedData_correct _ _ _)


end PackedCircuit
end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice
namespace PackedCircuit

private noncomputable def twoRawFields : PolyProgram (encodePair id id) id
    (fun x : Str × Str => BeyondDS.tup [x.1, x.2]) := by
  let f := PolyProgram.fst (id : Str → Str) (id : Str → Str)
  let g := PolyProgram.snd (id : Str → Str) (id : Str → Str)
  let second := (g.fanout (PolyProgram.constant (encodePair id id) (encodeList id) [])).comp
    (PolyProgram.listCons id)
  exact ((f.fanout second).comp (PolyProgram.listCons id) |>.comp BeyondDS.tupPolyProgram).congr _
    (fun _ => rfl)

private noncomputable def serializeGate : PolyProgram (encodePair id (enc : ℕ × ℕ → Str)) id
    (fun x : Str × (ℕ × ℕ) =>
      BeyondDS.tup [encNat (min x.2.1 x.1.length), encNat (min x.2.2 x.1.length)]) := by
  let budget := PolyProgram.fst (id : Str → Str) (enc : ℕ × ℕ → Str)
  let gate := PolyProgram.snd (id : Str → Str) (enc : ℕ × ℕ → Str)
  let one := (budget.fanout (gate.comp (PolyProgram.fst Nat.bits Nat.bits))).comp boundedUnary
  let two := (budget.fanout (gate.comp (PolyProgram.snd Nat.bits Nat.bits))).comp boundedUnary
  exact ((one.fanout two).comp twoRawFields).congr _ (fun _ => rfl)

private def serialize (fuel : Str) (C : CircData) : Str :=
  BeyondDS.tup [BeyondDS.tup (C.1.map fun g =>
    BeyondDS.tup [encNat (min g.1 fuel.length), encNat (min g.2 fuel.length)]),
    BeyondDS.tup (C.2.map fun o => encNat (min o fuel.length))]

private noncomputable def serializeProgram : PolyProgram (encodePair id (enc : CircData → Str)) id
    (fun x : Str × CircData => serialize x.1 x.2) := by
  let fuel := PolyProgram.fst (id : Str → Str) (enc : CircData → Str)
  let data := PolyProgram.snd (id : Str → Str) (enc : CircData → Str)
  let gates := data.comp (PolyProgram.fst (enc : List (ℕ × ℕ) → Str) (enc : List ℕ → Str))
  let outs := data.comp (PolyProgram.snd (enc : List (ℕ × ℕ) → Str) (enc : List ℕ → Str))
  let gateStrings := (fuel.fanout gates).comp (serializeGate.listMapWith (0, 0) [])
  let outStrings := (fuel.fanout outs).comp (boundedUnary.listMapWith 0 [])
  let gCode := gateStrings.comp BeyondDS.tupPolyProgram
  let oCode := outStrings.comp BeyondDS.tupPolyProgram
  exact ((gCode.fanout oCode).comp twoRawFields).congr _ (fun _ => rfl)

private noncomputable def squareBudget : PolyProgram id id
    (fun w : Str => List.replicate (w.length ^ 2) true) :=
  ((PolyProgram.duplicate id).comp unaryTallyMultiply |>.comp unaryTally).congr _ (fun w => by
    simp [Function.comp_def, encNat, pow_two])

private noncomputable def fuelProgram : PolyProgram id id
    (fun w : Str => List.replicate ((w.length + 2) ^ 4) true) := by
  let pad := (((PolyProgram.identity id).fanout (PolyProgram.constant id id [true, true])).comp
    PolyProgram.append)
  exact ((pad.comp squareBudget).comp squareBudget).congr _ (fun w => by
    simp [Function.comp_def, ← pow_mul])

private theorem serialize_correct (fuel : Str) (C : RestrictedDec.Circuit)
    (hG : ∀ g ∈ C.gates, g.1 ≤ fuel.length ∧ g.2 ≤ fuel.length)
    (hO : ∀ o ∈ C.outs, o ≤ fuel.length) :
    serialize fuel (C.gates, C.outs) = C.code := by
  have hg : C.gates.map (fun g =>
      BeyondDS.tup [encNat (min g.1 fuel.length), encNat (min g.2 fuel.length)]) =
      C.gates.map (fun g => BeyondDS.tup [encNat g.1, encNat g.2]) := by
    apply List.map_congr_left
    intro g hg
    rw [Nat.min_eq_left (hG g hg).1, Nat.min_eq_left (hG g hg).2]
  have ho : C.outs.map (fun o => encNat (min o fuel.length)) = C.outs.map encNat := by
    apply List.map_congr_left
    intro o ho
    exact congrArg encNat (Nat.min_eq_left (hO o ho))
  simp only [serialize, RestrictedDec.Circuit.code, hg, ho]

def joined (w : Str) : RestrictedDec.Circuit :=
  let fs := BeyondDS.untup w
  appendCircuitTotal (figInputLen (fs.getD 0 []))
    (figReadCircuit (fs.getD 1 [])) (figReadCircuit (fs.getD 2 []))

/-- Compile the complete packed transform from any uniform wire-index bound for its output.
The native program computes the joined circuit in binary and uses an explicit polynomial-length
word to bound the unary serialization of every wire. -/
theorem polyTimeComputable_figJoinPackedCode_of_budget
    (hG : ∀ (w : Str) g, g ∈ (joined w).gates →
      g.1 ≤ (w.length + 2) ^ 4 ∧ g.2 ≤ (w.length + 2) ^ 4)
    (hO : ∀ (w : Str) o, o ∈ (joined w).outs → o ≤ (w.length + 2) ^ 4) :
    PolyTimeComputable figJoinPackedCode := by
  let P := (fuelProgram.fanout joinedBinaryProgram).comp serializeProgram
  have P' : PolyProgram id id figJoinPackedCode := P.congr _ (fun w => by
    change serialize (List.replicate ((w.length + 2) ^ 4) true) ((joined w).gates, (joined w).outs) =
      (joined w).code
    apply serialize_correct
    · simpa only [List.length_replicate] using hG w
    · simpa only [List.length_replicate] using hO w)
  exact ⟨P'.stock⟩


end PackedCircuit
end PPSLattice

open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice
namespace PackedCircuit

private theorem untupAux_length_bound (cur w field : Str) (hm : field ∈ BeyondDS.untupAux cur w) :
    field.length ≤ cur.length + w.length := by
  match w with
  | [] => simp [BeyondDS.untupAux] at hm
  | [_] => simp [BeyondDS.untupAux] at hm
  | a :: b :: bits =>
    simp only [List.length_cons]
    cases a <;> cases b
    · have h := untupAux_length_bound (false :: cur) bits field (by simpa [BeyondDS.untupAux] using hm)
      simp only [List.length_cons] at h
      omega
    · have hh : field = cur.reverse ∨ field ∈ BeyondDS.untupAux [] bits := by
        simpa [BeyondDS.untupAux] using hm
      rcases hh with rfl | ht
      · simp
      · have h := untupAux_length_bound [] bits field ht
        simp only [List.length_nil, Nat.zero_add] at h
        omega
    · have h := untupAux_length_bound cur bits field (by simpa [BeyondDS.untupAux] using hm)
      omega
    · have h := untupAux_length_bound (true :: cur) bits field (by simpa [BeyondDS.untupAux] using hm)
      simp only [List.length_cons] at h
      omega
termination_by w.length

private theorem field_length_bound (w : Str) (j : ℕ) :
    ((BeyondDS.untup w).getD j []).length ≤ w.length := by
  by_cases hj : j < (BeyondDS.untup w).length
  · rw [List.getD_eq_getElem _ _ hj]
    simpa using untupAux_length_bound [] w _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hj)]
    simp

private theorem untupAux_count_bound (cur w : Str) :
    (BeyondDS.untupAux cur w).length ≤ w.length := by
  match w with
  | [] => rfl
  | [_] => simp [BeyondDS.untupAux]
  | a :: b :: bits =>
    cases a <;> cases b
    · have h := untupAux_count_bound (false :: cur) bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound [] bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound cur bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound (true :: cur) bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
termination_by w.length

private theorem decNat_bound (w : Str) : BeyondDS.decNat w ≤ w.length := by
  unfold BeyondDS.decNat
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [List.takeWhile_cons, ih]

private theorem decBin_lt (w : Str) : decBin w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have h : decBin (b :: w) = 2 * decBin w + b.toNat := by cases b <;> rfl
    cases b <;> simp only [h, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ'] <;> omega

private theorem figInputLen_bound (w : Str) : figInputLen w ≤ w.length ^ 4 := by
  let fields := BeyondDS.untup w
  let n := BeyondDS.decNat (fields.getD 2 [])
  let l := Nat.clog 2 (decBin (fields.getD 3 []))
  have hn : n ≤ w.length := (decNat_bound _).trans (field_length_bound _ _)
  have hl : l ≤ w.length := by
    apply le_trans _ (field_length_bound w 3)
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (decBin_lt _).le
  calc
    figInputLen w = n * (n * l) * l := rfl
    _ ≤ w.length * (w.length * w.length) * w.length :=
      Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.mul_le_mul hn hl)) hl
    _ = w.length ^ 4 := by ring

private theorem figReadCircuit_gates_count (w : Str) : (figReadCircuit w).gates.length ≤ w.length := by
  unfold figReadCircuit
  simp only [List.length_map]
  exact (untupAux_count_bound [] _).trans (field_length_bound _ _)

private theorem figReadCircuit_gates_bound (w : Str) (g : ℕ × ℕ) (hg : g ∈ (figReadCircuit w).gates) :
    g.1 ≤ w.length ∧ g.2 ≤ w.length := by
  unfold figReadCircuit at hg
  obtain ⟨gate, hm, rfl⟩ := List.mem_map.mp hg
  have hgLen : gate.length ≤ w.length :=
    (by simpa using untupAux_length_bound [] _ gate hm : gate.length ≤ _).trans (field_length_bound _ _)
  exact ⟨(decNat_bound _).trans ((field_length_bound _ _).trans hgLen),
    (decNat_bound _).trans ((field_length_bound _ _).trans hgLen)⟩

private theorem figReadCircuit_outs_bound (w : Str) (o : ℕ) (ho : o ∈ (figReadCircuit w).outs) :
    o ≤ w.length := by
  unfold figReadCircuit at ho
  obtain ⟨wire, hm, rfl⟩ := List.mem_map.mp ho
  have hWire : wire.length ≤ w.length :=
    (by simpa using untupAux_length_bound [] _ wire hm : wire.length ≤ _).trans (field_length_bound _ _)
  exact (decNat_bound _).trans hWire

private theorem shiftWire_bound (ell offset o : ℕ) : shiftWire ell offset o ≤ o + offset := by
  unfold shiftWire
  split <;> omega

private theorem budget_mono (n : ℕ) : n ^ 4 + 2 * n ≤ (n + 2) ^ 4 := by
  calc
    n ^ 4 + 2 * n ≤ n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by omega
    _ = (n + 2) ^ 4 := by ring

private theorem packedBudget (w : Str) :
    let fs := BeyondDS.untup w
    let ell := figInputLen (fs.getD 0 [])
    let c₁ := fs.getD 1 []
    let c₂ := fs.getD 2 []
    let C := figReadCircuit c₁
    let D := figReadCircuit c₂
    let B := (w.length + 2) ^ 4
    (∀ g ∈ C.gates, g.1 ≤ B ∧ g.2 ≤ B) ∧
    (∀ g ∈ D.gates, shiftWire ell C.gates.length g.1 ≤ B ∧
      shiftWire ell C.gates.length g.2 ≤ B) ∧
    (∀ o ∈ C.outs, o ≤ B) ∧
    (∀ o ∈ D.outs, shiftWire ell C.gates.length o ≤ B) ∧
    ell + (appendCircuit ell C D).gates.length ≤ B := by
  dsimp only
  let fs := BeyondDS.untup w
  let ell := figInputLen (fs.getD 0 [])
  let c₁ := fs.getD 1 []
  let c₂ := fs.getD 2 []
  let C := figReadCircuit c₁
  let D := figReadCircuit c₂
  let B := (w.length + 2) ^ 4
  have h₁ : c₁.length ≤ w.length := field_length_bound _ _
  have h₂ : c₂.length ≤ w.length := field_length_bound _ _
  have hC : C.gates.length ≤ w.length := (figReadCircuit_gates_count _).trans h₁
  have hD : D.gates.length ≤ w.length := (figReadCircuit_gates_count _).trans h₂
  have hw : w.length + w.length ≤ B := by
    have h := budget_mono w.length
    dsimp [B]
    omega
  have shiftB (o : ℕ) (ho : o ≤ w.length) : shiftWire ell C.gates.length o ≤ B :=
    (shiftWire_bound _ _ _).trans ((Nat.add_le_add ho hC).trans hw)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    have h := figReadCircuit_gates_bound _ _ hg
    exact ⟨h.1.trans (h₁.trans (by omega)), h.2.trans (h₁.trans (by omega))⟩
  · intro g hg
    have h := figReadCircuit_gates_bound _ _ hg
    exact ⟨shiftB _ (h.1.trans h₂), shiftB _ (h.2.trans h₂)⟩
  · intro o ho
    exact (figReadCircuit_outs_bound _ _ ho).trans (h₁.trans (by omega))
  · intro o ho
    exact shiftB _ ((figReadCircuit_outs_bound _ _ ho).trans h₂)
  · have hEll : ell ≤ w.length ^ 4 :=
      (figInputLen_bound _).trans (Nat.pow_le_pow_left (field_length_bound w 0) _)
    have hGate : (appendCircuit ell C D).gates.length ≤ 2 * w.length := by
      simp only [appendCircuit, shiftCircuit, List.length_append, List.length_map]
      omega
    exact (Nat.add_le_add hEll hGate).trans (budget_mono _)

/-- The exact packed Figure 1 join code is computed by one polynomial-time TM2 machine. -/
theorem packedJoinPolyTime : PolyTimeComputable figJoinPackedCode := by
  apply polyTimeComputable_figJoinPackedCode_of_budget
  · intro w g hg
    obtain ⟨h₁, h₂, _, _, _⟩ := packedBudget w
    simp only [joined, appendCircuitTotal, appendCircuit, shiftCircuit, List.mem_append] at hg
    rcases hg with hg | hg
    · exact h₁ g hg
    · obtain ⟨gate, hm, rfl⟩ := List.mem_map.mp hg
      exact h₂ gate hm
  · intro w o ho
    obtain ⟨_, _, h₁, h₂, h₃⟩ := packedBudget w
    simp only [joined, appendCircuitTotal, shiftCircuit, List.mem_append] at ho
    rcases ho with ho | ho
    · obtain ⟨j, hm, rfl⟩ := List.mem_map.mp ho
      split
      · exact h₁ j hm
      · exact h₃
    · obtain ⟨j, hm, rfl⟩ := List.mem_map.mp ho
      exact h₂ j hm


end PackedCircuit
end PPSLattice

open QAlgorithms.Complexity

theorem solution : PolyTimeComputable PPSLattice.figJoinPackedCode :=
  PPSLattice.PackedCircuit.packedJoinPolyTime

#print axioms solution
