-- Prove2me | solution 1 for PPSLattice.FiniteCoins.sourcePreparedSkEnc_poly
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T00:48:36.529983+00:00
-- url     : https://prove2.me/submissions/60082608-48ee-422a-ab39-ad68f29cfbe1

import Definitions.hex_88.hex_6f.Def_PPSLattice_Construction46FiniteGSetup
import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
open QAlgorithms.Complexity
set_option autoImplicit false

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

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

@[fun_prop] theorem poly_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩

@[fun_prop] theorem poly_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩

@[fun_prop] theorem poly_getD {α : Type} [Coding α] (a : α) :
    Poly (fun x : List α × ℕ => x.1.getD x.2 a) := by
  simpa only [List.getD_eq_getElem?_getD] using Poly.list_getD a

@[fun_prop] theorem poly_nat_testBit : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  refine ⟨((PolyProgram.natAsList.product (PolyProgram.identity Nat.bits)).comp
    (PolyProgram.listGetD encodeBool false)).congr _ ?_⟩
  intro x
  change (x.1.bits[x.2]?).getD false = x.1.testBit x.2
  rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  rfl

/-- A clock can be used to request at most a specified number of list indices. -/
def boundedRange (clock : Str) (n : ℕ) : List ℕ := (List.range clock.length).take n

theorem boundedRange_of_le (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    boundedRange clock n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left h]

@[fun_prop] theorem poly_boundedRange : Poly (fun x : Str × ℕ => boundedRange x.1 x.2) := by
  exact Poly.comp poly_take (Poly.pair (Poly.comp Poly.list_indices Poly.fst) Poly.snd)

end PPSLattice
namespace PPSLattice.FiniteCoins

theorem stock_of_listPoly {f : Str → Str} (h : Poly f) : PolyTimeComputable f :=
  ⟨((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).stock⟩

@[fun_prop] theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

@[fun_prop] theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] theorem poly_cons_apply {α β : Type} [Coding α] [Coding β]
    {f : α → β} {as : α → List β} (hf : Poly f) (has : Poly as) : Poly (fun w => f w :: as w) :=
  Poly.comp Poly.list_cons (Poly.pair hf has)

@[fun_prop] theorem poly_getD_apply {α β : Type} [Coding α] [Coding β] {d : β}
    {f : α → List β} {n : α → ℕ} (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).getD (n w) d) :=
  Poly.comp (poly_getD d) (Poly.pair hf hn)

@[fun_prop] theorem poly_take_apply {α : Type} [Coding α] {f : α → Str} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).take (n w)) :=
  Poly.comp poly_take (Poly.pair hf hn)

@[fun_prop] theorem poly_drop_apply {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {f : α → List β} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).drop (n w)) :=
  Poly.comp poly_drop (Poly.pair hf hn)

end PPSLattice.FiniteCoins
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



namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS



namespace PPSLattice

@[simp] theorem decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]


end PPSLattice

namespace PPSLattice

private theorem decBin_lt_pow_length (w : Str) : decBin w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (decBin w) < 2^(w.length+1)
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

theorem clog_decBin_le_length (w : Str) : Nat.clog 2 (decBin w) ≤ w.length :=
  Nat.clog_le_of_le_pow (decBin_lt_pow_length w).le


end PPSLattice

namespace PPSLattice

@[fun_prop] theorem poly_nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem poly_nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

/-- Use the first `n` positions of a clock to write at most `n` copies of a bit. -/
def boundedReplicate (clock : Str) (n : ℕ) (b : Bool) : Str := (clock.take n).map fun _ => b

theorem boundedReplicate_of_le (clock : Str) (n : ℕ) (b : Bool) (h : n ≤ clock.length) :
    boundedReplicate clock n b = List.replicate n b := by
  simp [boundedReplicate, List.map_const', Nat.min_eq_left h]

@[fun_prop] theorem poly_boundedReplicate :
    Poly (fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2) := by
  unfold boundedReplicate
  refine Poly.list_map (f := fun (x : Str × ℕ × Bool) (_ : Bool) => x.2.2)
    (as := fun (x : Str × ℕ × Bool) => x.1.take x.2.1) ?_ ?_
  · exact Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst)
  · exact Poly.comp poly_take (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))

/-- Construct a clock with squared length, without any large binary-to-unary expansion. -/
def squareClock (w : Str) : Str := w.flatMap fun _ => w

@[simp] theorem length_squareClock (w : Str) : (squareClock w).length = w.length * w.length := by
  have he (xs : Str) : (xs.flatMap fun _ => w).length = xs.length*w.length := by
    induction xs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  exact he w

@[fun_prop] theorem poly_squareClock : Poly squareClock := by
  unfold squareClock
  fun_prop

def cubeClock (w : Str) : Str := w.flatMap fun _ => squareClock w

@[simp] theorem length_cubeClock (w : Str) : (cubeClock w).length = w.length^3 := by
  have he (xs : Str) : (xs.flatMap fun _ => squareClock w).length = xs.length*(squareClock w).length := by
    induction xs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  unfold cubeClock
  rw [he, length_squareClock]
  ring

@[fun_prop] theorem poly_cubeClock : Poly cubeClock := by
  unfold cubeClock
  fun_prop

/-- Write the first test bits of a number, using a clock as the output length bound. -/
def boundedFixedBits (clock : Str) (n x : ℕ) : Str :=
  (boundedRange clock n).map x.testBit

theorem boundedFixedBits_of_le (clock : Str) (n x : ℕ) (h : n ≤ clock.length) :
    boundedFixedBits clock n x = AvoidPlast.fixedBits n x := by
  simp only [boundedFixedBits, boundedRange_of_le _ _ h, AvoidPlast.fixedBits]

@[fun_prop] theorem poly_boundedFixedBits :
    Poly (fun x : Str × ℕ × ℕ => boundedFixedBits x.1 x.2.1 x.2.2) := by
  unfold boundedFixedBits
  fun_prop


end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace PPSLattice.FiniteCoins
private def cappedUnary (clock : Str) (n : ℕ) : Str := boundedReplicate clock n true ++ [false]
private def cappedPow2 (clock : Str) (n : ℕ) : ℕ := decBin (boundedReplicate clock n false ++ [true])

private theorem cappedUnary_exact (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    cappedUnary clock n = encNat n := by simp [cappedUnary,encNat,boundedReplicate_of_le _ _ _ h]

private theorem bitsPow2 (n : ℕ) : decBin (List.replicate n false ++ [true]) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.bit false (decBin (List.replicate n false ++ [true])) = 2^(n+1)
    rw [ih,Nat.bit_val,pow_succ,Nat.mul_comm]
    rfl

private theorem cappedPow2_exact (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    cappedPow2 clock n = 2^n := by simp [cappedPow2,boundedReplicate_of_le _ _ _ h,bitsPow2]

@[fun_prop] private theorem cappedUnary_poly : Poly (fun x : Str × ℕ => cappedUnary x.1 x.2) := by
  unfold cappedUnary
  have p : Poly (fun v : Str × ℕ => boundedReplicate v.1 v.2 true) :=
    Poly.comp (f := fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2)
      (g := fun v : Str × ℕ => (v.1,v.2,true))
      poly_boundedReplicate (Poly.pair Poly.fst (Poly.pair Poly.snd
        (OAI.MetricKMedian.Binary.Automatic.Poly.const true)))
  fun_prop

@[fun_prop] private theorem cappedPow2_poly : Poly (fun x : Str × ℕ => cappedPow2 x.1 x.2) := by
  unfold cappedPow2
  have p : Poly (fun v : Str × ℕ => boundedReplicate v.1 v.2 false) :=
    Poly.comp (f := fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2)
      (g := fun v : Str × ℕ => (v.1,v.2,false))
      poly_boundedReplicate (Poly.pair Poly.fst (Poly.pair Poly.snd
        (OAI.MetricKMedian.Binary.Automatic.Poly.const false)))
  fun_prop

private def wires (lam q n m d chi chit B T r tickets padding rawCount : Str) : Str :=
  BeyondDS.tup [
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,q],n],q],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [chi,T,r,tickets],d],q],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,q],lam],n],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,m,chit],lam],q],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,q,B],lam],q],
    BeyondDS.tup [BeyondDS.tup [lam,padding],rawCount],
    BeyondDS.tup [n,q]]

private def prepare (fN fQ fChi fChit fB clock : Str → Str) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let wlam := fs.getD 0 []
  let wN := fs.getD 1 []
  let raw := BeyondDS.tup [wlam,wN]
  let lam := BeyondDS.decNat wlam
  let N := decBin wN
  let qCode := fQ raw
  let q := decBin qCode
  let n := if N = 0 then 0 else decBin (fN raw)
  let chi := if N = 0 then 0 else decBin (fChi raw)
  let k := Nat.clog 2 q
  let m := n*k
  let d := Nat.clog 2 N*m
  let T := countCutoff lam chi
  let r := countPrecision lam T
  let c := clock w
  wires wlam qCode (cappedUnary c n) (encBin m) (cappedUnary c d) (encBin chi) (fChit raw) (fB raw)
    (cappedUnary c T) (cappedUnary c r) (cappedUnary c (countTickets lam r))
    (encBin (cappedPow2 c (k+lam)/q)) (cappedUnary c (d+n*lam+lam))

private theorem prepare_poly (fN fQ fChi fChit fB clock : Str → Str)
    (hN : PolyTimeComputable fN) (hQ : PolyTimeComputable fQ)
    (hChi : PolyTimeComputable fChi) (hChit : PolyTimeComputable fChit)
    (hB : PolyTimeComputable fB) (hClock : PolyTimeComputable clock) :
    PolyTimeComputable (prepare fN fQ fChi fChit fB clock) := by
  have hN' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hN
  have hQ' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hQ
  have hChi' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hChi
  have hChit' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hChit
  have hB' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hB
  have hClock' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hClock
  have hb : Poly encBin := ⟨PolyProgram.natAsList⟩
  apply stock_of_listPoly
  unfold prepare wires countCutoff countPrecision countTickets
  simp only [pow_two]
  fun_prop

private theorem all_counts_le (z lam n chi k lgN : ℕ) (hZ : 2 ≤ z)
    (hLam : lam ≤ z) (hn : n ≤ z) (hchi : chi ≤ z) (hk : k ≤ z) (hN : lgN ≤ z) :
    let d := lgN*(n*k)
    let T := countCutoff lam chi
    let r := countPrecision lam T
    n ≤ z^12 ∧ d ≤ z^12 ∧ T ≤ z^12 ∧ r ≤ z^12 ∧ countTickets lam r ≤ z^12 ∧
      k+lam ≤ z^12 ∧ d+n*lam+lam ≤ z^12 := by
  have grow {j k : ℕ} (h : j ≤ k) : z^j ≤ z^k := Nat.pow_le_pow_right (by omega) h
  have h1 {j : ℕ} (h : 1 ≤ j) : z ≤ z^j := by simpa only [pow_one] using grow h
  have h2 {j : ℕ} (h : 2 ≤ j) : 2 ≤ z^j := hZ.trans (h1 (by omega))
  have h3 : 3 ≤ z^2 := by nlinarith
  have h12 : 12 ≤ z^4 := by
    have h := Nat.pow_le_pow_left hZ 4
    exact (by decide : 12 ≤ 2^4).trans h
  have d : lgN*(n*k) ≤ z^3 := (Nat.mul_le_mul hN (Nat.mul_le_mul hn hk)).trans_eq (by ring)
  have t : countCutoff lam chi ≤ z^5 := by
    unfold countCutoff
    have hChi := Nat.pow_le_pow_left hchi 2
    have h := hChi.trans (grow (by decide : 2 ≤ 3))
    have hL := hLam.trans (h1 (by decide : 1 ≤ 3))
    calc
      _ ≤ 3*z^3 := by omega
      _ ≤ z^2*z^3 := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  have r : countPrecision lam (countCutoff lam chi) ≤ z^9 := by
    unfold countPrecision
    have hL := hLam.trans (h1 (by decide : 1 ≤ 5))
    have hP : 1 ≤ z^5 := by have := h2 (by decide : 2 ≤ 5); omega
    calc
      _ ≤ 12*z^5 := by omega
      _ ≤ z^4*z^5 := Nat.mul_le_mul_right _ h12
      _ = _ := by ring
  have b : countTickets lam (countPrecision lam (countCutoff lam chi)) ≤ z^11 := by
    unfold countTickets
    have hL := hLam.trans (h1 (by decide : 1 ≤ 9))
    calc
      _ ≤ 3*z^9 := by omega
      _ ≤ z^2*z^9 := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  have hkl : k+lam ≤ z^2 := by nlinarith
  have hraw : lgN*(n*k)+n*lam+lam ≤ z^5 := by
    have hP : n*lam ≤ z^3 := (Nat.mul_le_mul hn hLam).trans ((by rw [← pow_two]; exact grow (by decide)) : z*z ≤ z^3)
    have hL := hLam.trans (h1 (by decide : 1 ≤ 3))
    calc
      _ ≤ 3*z^3 := by omega
      _ ≤ z^2*z^3 := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  exact ⟨hn.trans (h1 (by decide)),d.trans (grow (by decide)),t.trans (grow (by decide)),
    r.trans (grow (by decide)),b.trans (grow (by decide)),hkl.trans (grow (by decide)),hraw.trans (grow (by decide))⟩

/-- Every numeric sampler parameter of the explicit finite skEnc can be assembled in
polynomial time directly from the mission's original secret-encryption argument code. -/
theorem sourcePreparedSkEnc_poly (P : Params) (c : ℕ) (hP : P.Valid c) :
    PolyTimeOn skEncInputCode (fun a => (sourcePreparedSkEnc P a).code) := by
  have hN : PolyTimeOn rawParams (fun a => encBin (P.n a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hQ : PolyTimeOn rawParams (fun a => encBin (P.q a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hChi : PolyTimeOn rawParams (fun a => encBin (P.chi a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hChit : PolyTimeOn rawParams (fun a => encBin (P.chit a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hB : PolyTimeOn rawParams (fun a => encBin (P.B a.1 a.2)) := hP.2.2.1 _ (by simp)
  obtain ⟨degree,hNSize⟩ := hP.2.1
  let base (a : ℕ × ℕ) := (rawParams a).length+2
  obtain ⟨cQ,hcQ⟩ := hQ.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun _ => by dsimp [base]; omega) (fun _ => by simp [base])
  obtain ⟨fN,hfN,eqN⟩ := hN
  obtain ⟨fQ,hfQ,eqQ⟩ := hQ
  obtain ⟨fChi,hfChi,eqChi⟩ := hChi
  obtain ⟨fChit,hfChit,eqChit⟩ := hChit
  obtain ⟨fB,hfB,eqB⟩ := hB
  let e := 1+degree+cQ+(degree+2)*degree
  let clock (w : Str) := encNat ((w.length+2)^(e*12))
  refine ⟨prepare fN fQ fChi fChit fB clock,prepare_poly _ _ _ _ _ _ hfN hfQ hfChi hfChit hfB
    (polyTimeComputable_encNat_padded_length_pow (e*12)),?_⟩
  rintro ⟨lam,N,crs,msk,i,mu⟩
  let a : SkEncInput := (lam,N,crs,msk,i,mu)
  let x := skEncInputCode a
  let t := base (lam,N)
  let z := t^e
  have ht : 2 ≤ t := by dsimp [t,base]; omega
  have htz : t ≤ z := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t) (by dsimp [e]; omega : 1 ≤ e)
  have htL : lam+Nat.clog 2 N+2 ≤ t := by
    have h : Nat.clog 2 N ≤ (encBin N).length := by simpa using clog_decBin_le_length (encBin N)
    simp only [t,base,rawParams,BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,encNat,List.length_append,List.length_replicate]
    omega
  have hX : t ≤ x.length+2 := by
    simp only [t,base,rawParams,x,a,skEncInputCode,BeyondDS.tup_length_eq,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega
  let n := if N=0 then 0 else P.n lam N
  let chi := if N=0 then 0 else P.chi lam N
  have hnb : n ≤ t^degree := by
    dsimp only [n]
    split
    · exact Nat.zero_le _
    · apply (hNSize _ _ (by omega)).1.trans
      exact Nat.pow_le_pow_left htL _
  have hchi : chi ≤ z := by
    dsimp only [chi]
    split
    · exact Nat.zero_le _
    · have hNPos : 1 ≤ N := by omega
      have hn' : P.n lam N ≤ t^degree := (hNSize _ _ hNPos).1.trans (Nat.pow_le_pow_left htL _)
      have hn2 : P.n lam N+2 ≤ t^(degree+2) := by
        have ho : 1 ≤ t^degree := Nat.one_le_pow _ _ (by omega)
        have ht2 : 3 ≤ t^2 := by nlinarith
        calc
          _ ≤ 3*t^degree := by omega
          _ ≤ t^2*t^degree := Nat.mul_le_mul_right _ ht2
          _ = _ := by ring
      calc
        _ ≤ (P.n lam N+2)^degree := (hNSize _ _ hNPos).2
        _ ≤ (t^(degree+2))^degree := Nat.pow_le_pow_left hn2 _
        _ ≤ z := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)
  have hq : Nat.clog 2 (P.q lam N) ≤ z := by
    have hp : Nat.clog 2 (P.q lam N) ≤ (encBin (P.q lam N)).length := by
      simpa using clog_decBin_le_length (encBin (P.q lam N))
    exact (hp.trans (hcQ (lam,N))).trans (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega))
  have hn : n ≤ z := hnb.trans (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega))
  have hzC : z^12 ≤ (clock x).length := by
    have h : (t^e)^12 ≤ (x.length+2)^(e*12) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_left hX _
    have hl : (clock x).length = (x.length+2)^(e*12)+1 := by simp [clock,encNat]
    rw [hl]
    exact h.trans (Nat.le_succ _)
  obtain ⟨hnC,hdC,hTC,hrC,hbC,hkc,hraw⟩ := all_counts_le z lam n chi
    (Nat.clog 2 (P.q lam N)) (Nat.clog 2 N) (by omega) (by omega) hn hchi hq (by omega)
  have eN : fN (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.n lam N) := eqN (lam,N)
  have eQ : fQ (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.q lam N) := eqQ (lam,N)
  have eChi : fChi (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.chi lam N) := eqChi (lam,N)
  have eChit : fChit (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.chit lam N) := eqChit (lam,N)
  have eB : fB (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.B lam N) := eqB (lam,N)
  change prepare fN fQ fChi fChit fB clock x = (sourcePreparedSkEnc P a).code
  simp only [prepare,show BeyondDS.untup x = [encNat lam,encBin N,crs,msk,encBin i,mu] by simp [x,a,skEncInputCode],
    List.getD_cons_zero,List.getD_cons_succ,BeyondDS.decNat_encNat_checked,decBin_encBin_checked,
    eN,eQ,eChi,eChit,eB]
  rw [cappedUnary_exact _ _ (hnC.trans hzC),cappedUnary_exact _ _ (hdC.trans hzC),
    cappedUnary_exact _ _ (hTC.trans hzC),cappedUnary_exact _ _ (hrC.trans hzC),
    cappedUnary_exact _ _ (hbC.trans hzC),cappedPow2_exact _ _ (hkc.trans hzC),
    cappedUnary_exact _ _ (hraw.trans hzC)]
  rfl
end PPSLattice.FiniteCoins

open PPSLattice PPSLattice.FiniteCoins
theorem solution (P : Params) (c : ℕ) (hP : P.Valid c) :
    PolyTimeOn skEncInputCode (fun a => (sourcePreparedSkEnc P a).code) := by
  exact sourcePreparedSkEnc_poly P c hP
