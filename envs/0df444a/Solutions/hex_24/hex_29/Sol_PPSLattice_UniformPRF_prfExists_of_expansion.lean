-- Prove2me | solution 1 for PPSLattice.UniformPRF.prfExists_of_expansion
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T02:04:53.386118+00:00
-- url     : https://prove2.me/submissions/01fb8c1b-9fdb-4fac-b8e0-cff3b06d9049

import Mathlib
import Definitions.hex_39.hex_2e.Def_PPSLattice_UniformPRF
import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable

section FILE_ExactTupleProgram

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

end FILE_ExactTupleProgram

section FILE_FigureBinaryPrograms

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

end FILE_FigureBinaryPrograms

section FILE_TimedLists

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

@[fun_prop] theorem poly_nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem poly_nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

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

end FILE_TimedLists

section FILE_StaticWireCode

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

@[fun_prop] theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩


end PPSLattice

end FILE_StaticWireCode

section FILE_FigureCodecs

set_option autoImplicit false
open QAlgorithms.Complexity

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

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n


end PPSLattice

end FILE_FigureCodecs

section FILE_StaticSize

set_option autoImplicit false
open QAlgorithms.Complexity

namespace BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

end BeyondDS

end FILE_StaticSize

section FILE_FigEncodingSize

set_option autoImplicit false

open QAlgorithms.Complexity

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

end FILE_FigEncodingSize

section FILE_SizeComposition

set_option autoImplicit false

namespace EncodedSize

/-- Compose a natural-coefficient polynomial bound with a power bound for the input size.
The lower bound on the base absorbs all fixed coefficients into one exponent. -/
theorem uniformPowBound_of_polynomial {ι : Type*}
    (p : Polynomial ℕ) (inputSize outputSize base : ι → ℕ) (d : ℕ)
    (hbase : ∀ a, 2 ≤ base a)
    (hinput : ∀ a, inputSize a ≤ base a ^ d)
    (houtput : ∀ a, outputSize a ≤ p.eval (inputSize a)) :
    ∃ c : ℕ, ∀ a, outputSize a ≤ base a ^ c := by
  classical
  refine ⟨p.eval 1 + d*p.natDegree, ?_⟩
  intro a
  have hcap (i : ℕ) (hi : i ∈ Finset.range (p.natDegree+1)) :
      inputSize a ^ i ≤ base a ^ (d*p.natDegree) := by
    calc
      _ ≤ (base a ^ d)^i := Nat.pow_le_pow_left (hinput a) i
      _ ≤ (base a ^ d)^p.natDegree :=
        Nat.pow_le_pow_right (Nat.pow_pos ((by decide : 0 < 2).trans_le (hbase a)))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := (pow_mul (base a) d p.natDegree).symm
  have hsum : (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i) = p.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  have hcoeff : p.eval 1 ≤ base a ^ p.eval 1 :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hbase a) _)
  calc
    outputSize a ≤ p.eval (inputSize a) := houtput a
    _ = ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * inputSize a ^ i :=
      Polynomial.eval_eq_sum_range _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * base a ^ (d*p.natDegree) :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hcap i hi)
    _ = p.eval 1 * base a ^ (d*p.natDegree) := by rw [←Finset.sum_mul,hsum]
    _ ≤ base a ^ p.eval 1 * base a ^ (d*p.natDegree) := Nat.mul_le_mul_right _ hcoeff
    _ = _ := (pow_add _ _ _).symm

end EncodedSize

end FILE_SizeComposition

section FILE_ResidueBitCodec

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace PPSLattice
theorem poly_binaryDigits : Poly (Nat.bits : ℕ → List Bool) :=
  ⟨PolyProgram.natAsList⟩


end PPSLattice

end FILE_ResidueBitCodec

section FILE_UniformCoinLaws

set_option autoImplicit false

namespace PPSLattice
namespace UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, ← Fintype.card_congr e]
  rw [tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply]
  · intro a ha
    have hb : b ≠ e a := by
      intro h
      exact ha ((e.eq_symm_apply).mpr h.symm)
    simp [hb]

/-- Two independent finite uniform samples are jointly uniform. -/
theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (a, ·)) =
      PMF.uniformOfFintype (α × β) := by
  classical
  ext p
  rw [PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]
    · intro b hb
      simp [Prod.ext_iff, Ne.symm hb]
  · intro a ha
    have hz : (PMF.map (a, ·) (PMF.uniformOfFintype β)) p = 0 := by
      rw [PMF.map_apply]
      simp [Prod.ext_iff, Ne.symm ha]
    simp [hz]

/-- A projection of a uniformly sampled finite product is uniform. -/
theorem map_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [← prod]
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.bind_pure]

/-- Restricting a uniformly sampled Boolean word to its first `a` positions is exactly uniform. -/
theorem map_prefix (a b : ℕ) :
    (PMF.uniformOfFintype (Fin (a+b) → Bool)).map (fun w (i : Fin a) => w (Fin.castAdd b i)) =
      PMF.uniformOfFintype (Fin a → Bool) := by
  let e₁ : (Fin (a+b) → Bool) ≃ (Fin a ⊕ Fin b → Bool) := Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)
  let e₂ : (Fin a ⊕ Fin b → Bool) ≃ ((Fin a → Bool) × (Fin b → Bool)) := Equiv.sumArrowEquivProdArrow _ _ _
  let e := e₁.trans e₂
  have he : (Prod.fst ∘ e) = (fun w (i : Fin a) => w (Fin.castAdd b i)) := rfl
  rw [← he, ← PMF.map_comp, map_equiv, map_fst]

end UniformCoins
end PPSLattice

end FILE_UniformCoinLaws

section FILE_NativeSamplerBridge

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace UniformCoins

theorem map_prefix_of_le {n m : ℕ} (h : n ≤ m) :
    (PMF.uniformOfFintype (Fin m → Bool)).map (fun c (i : Fin n) => c (Fin.castLE h i)) =
      PMF.uniformOfFintype (Fin n → Bool) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact map_prefix n k

theorem ofFn_take_prefix {n m : ℕ} (h : n ≤ m) (c : Fin m → Bool) :
    (List.ofFn c).take n = List.ofFn (fun i : Fin n => c (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp

end UniformCoins


end PPSLattice

end FILE_NativeSamplerBridge

section FILE_GarbBitEval

open QAlgorithms.Complexity
namespace PPSLattice.GarbRows
@[simp] theorem readLabel_ofFn_append {n : ℕ} (x : Label n) (rest : Str) :
    readLabel n (List.ofFn x ++ rest) = x := by
  funext i
  have hi : i.val < (List.ofFn x).length := by simp
  simp [readLabel, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]


end PPSLattice.GarbRows

end FILE_GarbBitEval

section FILE_GarbNativeRows

set_option autoImplicit false
set_option maxHeartbeats 900000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- An exact-width total bit-word slice, using a public clock and default-false reads. -/
def sliceWidth (clock data : Str) (off count : ℕ) : Str :=
  (boundedRange clock count).map fun i => data.getD (off+i) false

@[fun_prop] theorem poly_sliceWidth : Poly (fun p : Str × Str × ℕ × ℕ =>
    sliceWidth p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold sliceWidth
  exact Poly.list_map (f := fun (p : Str × Str × ℕ × ℕ) i => p.2.1.getD (p.2.2.1+i) false)
    (as := fun p => boundedRange p.1 p.2.2.2) (by fun_prop) (by fun_prop)

theorem sliceWidth_exact (clock data : Str) (off count : ℕ) (h : count ≤ clock.length) :
    sliceWidth clock data off count =
      List.ofFn (fun i : Fin count => data.getD (off+i.val) false) := by
  rw [sliceWidth, boundedRange_of_le _ _ h]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem sliceWidth_le (clock data : Str) (off count : ℕ) :
    (sliceWidth clock data off count).length ≤ count := by
  simp [sliceWidth, boundedRange]

/-- One uniform polynomial-time machine can evaluate the PRF family at unary width,
on a padded key and an arbitrary address word. -/
def prfWord (F : PRFFamily) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let n := BeyondDS.decNat (fs.getD 0 [])
  let k := readLabel n (fs.getD 1 [])
  let q := fs.getD 2 []
  List.ofFn (F n k q)

theorem prfWord_args (F : PRFFamily) (nField k q : Str) :
    prfWord F (BeyondDS.tup [nField,k,q]) =
      List.ofFn (F (BeyondDS.decNat nField) (readLabel (BeyondDS.decNat nField) k) q) := by
  unfold prfWord
  rw [BeyondDS.untup_tup_checked]
  rfl


end PPSLattice.GarbRows

end FILE_GarbNativeRows

section FILE_GarbCoinWords

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  classical
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [PMF.mem_support_iff] at ha
    simp [ha]

theorem uniform_length (n : ℕ) (w : Str) (h : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp


end PPSLattice.GarbRows

end FILE_GarbCoinWords

section FILE_GarbSerialization

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity PPSLattice.UniformCoins

namespace PPSLattice.GarbRows

private def splitWord (a b : ℕ) :
    Label (a+b) ≃ Label a × Label b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem uniformDist_bind_append (a b : ℕ) :
    ((AvgPHETH.uniformDist a).bind fun x => (AvgPHETH.uniformDist b).map (x ++ ·)) =
      AvgPHETH.uniformDist (a+b) := by
  let q := fun p : Label a × Label b => List.ofFn p.1 ++ List.ofFn p.2
  have he (w : Label (a+b)) : List.ofFn w = q (splitWord a b w) := List.ofFn_add
  simp only [AvgPHETH.uniformDist]
  conv_rhs => arg 1; ext w; rw [he]
  change _ = (PMF.uniformOfFintype (Label (a+b))).map (q ∘ splitWord a b)
  rw [← PMF.map_comp, UniformCoins.map_equiv, ← UniformCoins.prod, PMF.map_bind]
  simp [q, PMF.map, PMF.bind_bind]


end PPSLattice.GarbRows

end FILE_GarbSerialization

section FILE_HILLGuessCoins

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.HILLBridge

/-- A fixed-reserve machine guesses the intended number of coins from a binary prefix.
The guess itself is not given to the simulated adversary. -/
def guessedCoins (B : ℕ) (r : Str) : Str :=
  ((r.drop B.size).take B).take (decBin (r.take B.size))

@[fun_prop] theorem poly_natSize : Poly Nat.size := by
  have hb : Poly Nat.bits := ⟨PolyProgram.natAsList⟩
  have h : Poly (fun n : ℕ => n.bits.length) := Poly.comp Poly.list_length hb
  simpa only [Nat.size_eq_bits_len] using h

@[fun_prop] theorem poly_guessedCoins : Poly (fun p : ℕ × Str => guessedCoins p.1 p.2) := by
  unfold guessedCoins
  have hs : Poly (fun p : ℕ × Str => p.1.size) := Poly.comp poly_natSize Poly.fst
  have hg := Poly.comp poly_decBin (Poly.comp poly_take (Poly.pair Poly.snd hs))
  have hbody : Poly (fun p : ℕ × Str => (p.2.drop p.1.size).take p.1) :=
    Poly.comp poly_take (Poly.pair (Poly.comp poly_drop (Poly.pair Poly.snd hs)) Poly.fst)
  exact Poly.comp poly_take (Poly.pair hbody hg)

theorem guessedCoins_prefix (B : ℕ) (r : Str) :
    guessedCoins B (r.take (B.size+B)) = guessedCoins B r := by
  simp [guessedCoins,List.take_take,List.drop_take]

theorem two_pow_size_le (B : ℕ) : 2^B.size ≤ 2*(B+1) := by
  cases h : B.size with
  | zero => omega
  | succ k =>
    have hk : k < B.size := by rw [h]; omega
    have hb := Nat.lt_size.mp hk
    rw [pow_succ]
    omega

theorem size_le_budget (B : ℕ) : B.size ≤ B := Nat.size_le.mpr Nat.lt_two_pow_self

/-- Keeping the prefix of a uniformly random word gives the uniform law of the shorter
length, including an empty prefix. -/
theorem uniformDist_take {B k : ℕ} (h : k ≤ B) :
    (AvgPHETH.uniformDist B).map (List.take k) = AvgPHETH.uniformDist k := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  have hf : List.take k ∘ (List.ofFn : (Fin B → Bool) → Str) =
      List.ofFn ∘ (fun (r : Fin B → Bool) (i : Fin k) => r (Fin.castLE h i)) := by
    funext r
    exact UniformCoins.ofFn_take_prefix h r
  rw [hf,← PMF.map_comp,UniformCoins.map_prefix_of_le h]


end PPSLattice.HILLBridge

end FILE_HILLGuessCoins

section FILE_UniformBinaryIndex

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.HILLBridge

private theorem decBin_bound (w : Str) : decBin w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    change Nat.bit b (decBin bs) < 2^(bs.length+1)
    exact Nat.bit_lt_two_pow_succ_iff.mpr ih

private theorem fixedBits_as_ofFn (k d : ℕ) :
    List.ofFn (fun i : Fin d => k.testBit i.val) = AvoidPlast.fixedBits d k := by
  apply List.ext_getElem
  · simp [AvoidPlast.fixedBits]
  · intro i hi hj
    simp [AvoidPlast.fixedBits]

/-- Fixed-width little-endian decoding indexes exactly the fair coin sample space. -/
noncomputable def bitsIndex (d : ℕ) : (Fin d → Bool) ≃ Fin (2^d) := by
  let f : (Fin d → Bool) → Fin (2^d) := fun r =>
    ⟨decBin (List.ofFn r), by simpa using decBin_bound (List.ofFn r)⟩
  have hs : Function.Surjective f := by
    intro k
    refine ⟨fun i => k.val.testBit i.val,?_⟩
    apply Fin.ext
    exact (congrArg decBin (fixedBits_as_ofFn k.val d)).trans (decBin_fixedBits_of_lt d k.val k.isLt)
  apply Equiv.ofBijective f
  exact (Fintype.bijective_iff_surjective_and_card f).2 ⟨hs,by simp⟩

theorem bitsIndex_value (d : ℕ) (r : Fin d → Bool) :
    (bitsIndex d r).val = decBin (List.ofFn r) := rfl

theorem uniform_decBin (d : ℕ) :
    (AvgPHETH.uniformDist d).map decBin = (PMF.uniformOfFintype (Fin (2^d))).map Fin.val := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  have he : decBin ∘ List.ofFn = Fin.val ∘ bitsIndex d := by
    funext r
    exact (bitsIndex_value d r).symm
  rw [he,← PMF.map_comp,UniformCoins.map_equiv]

end PPSLattice.HILLBridge

end FILE_UniformBinaryIndex

section FILE_HybridAverages

set_option autoImplicit false
open scoped BigOperators

namespace PPSLattice
namespace HybridAverages

/-- A signed, uniformly averaged adjacent gap telescopes to the endpoint gap divided
by the number of hybrid positions. -/
theorem adjacent_average (L : ℕ) (A : ℕ → ℝ) :
    (∑ j ∈ Finset.range L, (A (j+1)-A j)) / (L : ℝ) = (A L-A 0) / (L : ℝ) := by
  congr 1
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; ring

/-- Round an arbitrary positive number of positions to a fair-bit sample space at most twice
as large. This supports exact hybrid-index selection with a bounded number of coins. -/
theorem fair_positions_bound (t : ℕ) :
    t+1 ≤ 2^(Nat.clog 2 (t+1)) ∧ 2^(Nat.clog 2 (t+1)) ≤ 2*(t+1) := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  cases he : Nat.clog 2 (t+1) with
  | zero => simp <;> omega
  | succ k =>
    have hk : k < Nat.clog 2 (t+1) := by rw [he]; omega
    have hi := Nat.pow_lt_of_lt_clog hk
    rw [pow_succ]
    omega

/-- Polynomial loss in the number of hybrid positions preserves negligibility. -/
theorem negligible_mul_of_polyBounded {a : ℕ → ℕ} {v : ℕ → ℝ}
    (ha : NoisyOWMPC.PolyBounded a) (hv : NoisyOWMPC.Negligible v) :
    NoisyOWMPC.Negligible (fun n => (a n : ℝ) * v n) := by
  obtain ⟨d,hd⟩ := ha
  refine ⟨fun n => mul_nonneg (Nat.cast_nonneg _) (hv.1 n), ?_⟩
  intro c hc
  obtain ⟨N, hN⟩ := hv.2 (c+2*d) (by positivity)
  refine ⟨max N 2, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq : n+2 ≤ n*n := by nlinarith
  have hda : a n ≤ n^(2*d) := by
    calc
      _ ≤ (n+2)^d := hd n
      _ ≤ (n*n)^d := Nat.pow_le_pow_left hsq d
      _ = _ := by rw [← pow_two, pow_mul]
  have hcast : (a n : ℝ) ≤ (n : ℝ)^(2*d : ℕ) := by exact_mod_cast hda
  calc
    _ ≤ (n : ℝ)^(2*d : ℕ) * (n : ℝ)^(-(c+2*d)) :=
      mul_le_mul hcast (hN n hnN) (hv.1 n) (by positivity)
    _ = (n : ℝ)^((2*d : ℕ) + (-(c+2*d))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hnpos]
    _ = _ := by push_cast; congr 1; ring

end HybridAverages
end PPSLattice

end FILE_HybridAverages

section FILE_HILLStretchAveraging

open scoped BigOperators
namespace PPSLattice.HILLBridge
theorem uniformFin_bind_mass (d : ℕ) (q : Fin (2^d) → PMF Bool) :
    (((PMF.uniformOfFintype (Fin (2^d))).bind q) true).toReal =
      (∑ i, ((q i) true).toReal)/((2^d : ℕ) : ℝ) := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,PMF.uniformOfFintype_apply,Fintype.card_fin,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro i hi
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)


end PPSLattice.HILLBridge

end FILE_HILLStretchAveraging

section FILE_PrefixFreeGGM

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.PrefixFreeGGM

open GarbRows TwoKeyTree

private theorem prefix_two (a b c d : Bool) (x y : Str)
    (h : (a::b::x) <+: (c::d::y)) : a = c ∧ b = d ∧ x <+: y := by
  rcases h with ⟨z,h⟩
  simp only [List.cons_append,List.cons.injEq] at h
  exact ⟨h.1,h.2.1,⟨z,h.2.2⟩⟩

/-- A distinct variable-length address cannot reach an ancestor of another address in
the prefix-free GGM evaluation tree. -/
theorem address_prefix_free (q q' : Str) (h : BeyondDS.selfDelim q <+: BeyondDS.selfDelim q') :
    q = q' := by
  induction q generalizing q' with
  | nil =>
    cases q' with
    | nil => rfl
    | cons b bs =>
      have k := prefix_two false true b b [] (BeyondDS.selfDelim bs) h
      simp [← k.1] at k
  | cons a as ih =>
    cases q' with
    | nil =>
      have k := prefix_two a a false true (BeyondDS.selfDelim as) [] h
      simp [k.1] at k
    | cons b bs =>
      have k := prefix_two a a b b (BeyondDS.selfDelim as) (BeyondDS.selfDelim bs) h
      rw [k.1,ih bs k.2.2]

/-- The tree uses the PRG seed children along the prefix-free encoding. One further
PRG expansion emits the full n+1-bit output including the child tag. -/
def follow (g : ExpansionFamily) (n : ℕ) (s : Label n) (path : Str) : Label n :=
  path.foldl (fun seed dir => (g n seed dir).1) s

def family (g : ExpansionFamily) : PRFFamily :=
  fun n seed q =>
    let leaf := follow g n seed (BeyondDS.selfDelim q)
    let node := g n leaf false
    Fin.lastCases node.2 node.1

private theorem ofFn_node {n : ℕ} (p : Node n) :
    List.ofFn (Fin.lastCases p.2 p.1) = nodeWord p := by
  rw [List.ofFn_add]
  have h (i : Fin n) : (i.castLE (Nat.le_add_right n 1) : Fin (n+1)) = i.castSucc := Fin.ext rfl
  simp only [h,Fin.lastCases_castSucc]
  have ht : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext rfl
  simp only [List.ofFn_succ, List.ofFn_zero, ht, Fin.lastCases_last]
  rfl

private theorem expansion_ofFn (g : ExpansionFamily) (n : ℕ) (s : Label n) :
    expansionWord g (List.ofFn s) = nodeWord (g n s false) ++ nodeWord (g n s true) := by
  let emit (k : ℕ) (w : Str) :=
    nodeWord (g k (readLabel k w) false) ++ nodeWord (g k (readLabel k w) true)
  change emit (List.ofFn s).length (List.ofFn s) = _
  rw [List.length_ofFn]
  have hs : readLabel n (List.ofFn s) = s := by
    simpa only [List.append_nil] using readLabel_ofFn_append s []
  simp only [emit,hs]

private def rawStep (M : Str → Str) (p : Str × Bool) : Str :=
  let both := M p.1
  let n := p.1.length
  (if p.2 then both.drop (n+1) else both).take n

private theorem poly_rawStep (M : Str → Str) (hm : Poly M) : Poly (rawStep M) := by
  unfold rawStep
  have hboth : Poly (fun p : Str × Bool => M p.1) := Poly.comp hm Poly.fst
  have hlen : Poly (fun p : Str × Bool => p.1.length) := Poly.comp Poly.list_length Poly.fst
  have hlen' : Poly (fun p : Str × Bool => p.1.length+1) :=
    Poly.comp (f := fun z : ℕ × ℕ => z.1+z.2) Poly.nat_add (Poly.pair hlen (OAI.MetricKMedian.Binary.Automatic.Poly.const 1))
  have htail := Poly.comp poly_drop (Poly.pair hboth hlen')
  exact Poly.comp poly_take (Poly.pair (Poly.ite Poly.snd htail hboth) hlen)

private theorem rawStep_exact (g : ExpansionFamily) (n : ℕ) (s : Label n) (dir : Bool) :
    rawStep (expansionWord g) (List.ofFn s,dir) = List.ofFn (g n s dir).1 := by
  let L := g n s false
  let R := g n s true
  have hl : (nodeWord L).length = n+1 := by simp [nodeWord]
  have hr : (nodeWord R).length = n+1 := by simp [nodeWord]
  have hfirst (p : Node n) (tail : Str) : (nodeWord p ++ tail).take n = List.ofFn p.1 := by
    change ((List.ofFn p.1 ++ [p.2]) ++ tail).take n = _
    rw [List.append_assoc]
    exact (congrArg (fun m => (List.ofFn p.1 ++ ([p.2] ++ tail)).take m)
      (show n = (List.ofFn p.1).length by simp)).trans List.take_left
  unfold rawStep
  dsimp only
  rw [expansion_ofFn]
  simp only [List.length_ofFn]
  change (if dir then (nodeWord L ++ nodeWord R).drop (n+1) else nodeWord L ++ nodeWord R).take n = _
  cases dir
  · exact hfirst L (nodeWord R)
  · have hdrop : (nodeWord L ++ nodeWord R).drop (n+1) = nodeWord R := hl ▸ List.drop_left
    simp only [if_true,hdrop]
    simpa only [List.append_nil] using hfirst R []

private theorem poly_rawFollow (M : Str → Str) (hM : Poly M) :
    Poly (fun p : Str × Str => p.1.foldl (fun s b => rawStep M (s,b)) p.2) := by
  have hstep : ∀ s : Str, ∀ b : Bool,
      (enc (rawStep M (s,b))).length ≤ (enc s).length + 0*(2*(enc b).length+1) := by
    intro s b
    change (encodeList encodeBool (rawStep M (s,b))).length ≤ (encodeList encodeBool s).length + _
    rw [BooleanLists.length,BooleanLists.length]
    have h : (rawStep M (s,b)).length ≤ s.length := by simp [rawStep]
    omega
  exact ⟨(poly_rawStep M hM).program.listFoldLinear false 0 hstep⟩

private theorem rawFollow_exact (g : ExpansionFamily) (n : ℕ) (s : Label n) (path : Str) :
    path.foldl (fun acc dir => rawStep (expansionWord g) (acc,dir)) (List.ofFn s) =
      List.ofFn (follow g n s path) := by
  induction path generalizing s with
  | nil => rfl
  | cons h tail ih =>
    rw [List.foldl_cons,rawStep_exact,ih]
    rfl

private def nativeWord (M : Str → Str) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let nField := fs.getD 0 []
  let n := BeyondDS.decNat nField
  let key := fs.getD 1 []
  let path := BeyondDS.selfDelim (fs.getD 2 [])
  let seed := sliceWidth nField key 0 n
  let leaf := path.foldl (fun s b => rawStep M (s,b)) seed
  (M leaf).take (n+1)

private theorem poly_nativeWord (M : Str → Str) (hM : Poly M) : Poly (nativeWord M) := by
  unfold nativeWord
  dsimp only
  let f (i : ℕ) (w : Str) := (BeyondDS.untup w).getD i []
  have hf (i : ℕ) : Poly (f i) := by unfold f; fun_prop
  have hN : Poly (fun w : Str => BeyondDS.decNat (f 0 w)) :=
    Poly.comp BeyondDS.poly_decNat (hf 0)
  have hseed : Poly (fun w : Str => sliceWidth (f 0 w) (f 1 w) 0 (BeyondDS.decNat (f 0 w))) :=
    Poly.comp poly_sliceWidth (Poly.pair (hf 0) (Poly.pair (hf 1)
      (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const 0) hN)))
  have henc : Poly BeyondDS.selfDelim := by
    have hp := Poly.comp poly_tup (Poly.comp Poly.list_cons (Poly.pair
      (Poly.identity : Poly (id : Str → Str)) (OAI.MetricKMedian.Binary.Automatic.Poly.const [])))
    simpa [BeyondDS.tup] using hp
  have hpath : Poly (fun w : Str => BeyondDS.selfDelim (f 2 w)) := Poly.comp henc (hf 2)
  have hleaf := Poly.comp (poly_rawFollow M hM) (Poly.pair hpath hseed)
  have hnum : Poly (fun w : Str => BeyondDS.decNat (f 0 w)+1) :=
    Poly.comp (f := fun z : ℕ × ℕ => z.1+z.2) Poly.nat_add (Poly.pair hN (OAI.MetricKMedian.Binary.Automatic.Poly.const 1))
  exact Poly.comp poly_take (Poly.pair (Poly.comp hM hleaf) hnum)

private theorem nativeWord_exact (g : ExpansionFamily) (w : Str) :
    nativeWord (expansionWord g) w = prfWord (family g) w := by
  unfold nativeWord prfWord
  dsimp only
  let nField := (BeyondDS.untup w).getD 0 []
  let n := BeyondDS.decNat nField
  let raw := (BeyondDS.untup w).getD 1 []
  let path := BeyondDS.selfDelim ((BeyondDS.untup w).getD 2 [])
  have hseed : sliceWidth nField raw 0 n = List.ofFn (readLabel n raw) := by
    rw [sliceWidth_exact nField raw 0 n (BeyondDS.decNat_le_length nField)]
    congr 1
    funext i
    simp only [Nat.zero_add,readLabel]
  rw [hseed,rawFollow_exact,expansion_ofFn]
  let leaf := follow g n (readLabel n raw) path
  have hl : (nodeWord (g n leaf false)).length = n+1 := by simp [nodeWord]
  change (nodeWord (g n leaf false) ++ nodeWord (g n leaf true)).take (n+1) =
    List.ofFn (Fin.lastCases (g n leaf false).2 (g n leaf false).1)
  exact (hl ▸ List.take_left).trans (ofFn_node _).symm

/-- A uniform two-child PRG machine implements the variable-input-length GGM family
in the garbling construction's exact bitstring interface. -/
theorem eval_runtime (g : ExpansionFamily) (hg : Poly (expansionWord g)) :
    Poly (prfWord (family g)) := by
  have he : nativeWord (expansionWord g) = prfWord (family g) := funext (nativeWord_exact g)
  exact he ▸ poly_nativeWord _ hg

end PPSLattice.PrefixFreeGGM

end FILE_PrefixFreeGGM

section FILE_UniformPRFGame

open QAlgorithms.Complexity
namespace PPSLattice.UniformPRF
theorem randomResponse_repeat (n : ℕ) (seen : Memo) (q w : Str)
    (h : seen.lookup q = some w) : randomResponse n seen q = PMF.pure (seen,w) := by
  simp [randomResponse,h]


end PPSLattice.UniformPRF

end FILE_UniformPRFGame

section FILE_ReactiveArithmetic

set_option autoImplicit false
open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace PPSLattice
theorem encNatLength_poly : Poly (fun xs : Str => encNat xs.length) := by
  have hm : Poly (fun xs : Str => xs.map fun _ => true) :=
    Poly.list_map (Automatic.Poly.const (α:=Str × Bool) true) Poly.identity
  have h := Poly.comp (f := fun p : Str × Str => p.1 ++ p.2) Poly.list_append
    (Poly.pair hm (Automatic.Poly.const ([false] : Str)))
  exact ⟨h.program.congr _ (by
    intro xs
    simp [encNat, List.map_const'])⟩

theorem takeBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).take (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.take p.2)
    (show Poly (fun p : Str × ℕ => p.1.take p.2) from ⟨PolyProgram.listTake encodeBool false⟩)
    (Poly.pair hf hg)

theorem dropBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).drop (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2)
    (show Poly (fun p : Str × ℕ => p.1.drop p.2) from ⟨PolyProgram.listDrop encodeBool false⟩)
    (Poly.pair hf hg)

private theorem poly_nat_pow {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) (n : ℕ) :
    Poly (fun a => (f a)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Automatic.Poly.const (α:=α) (1:ℕ)
  | succ n ih =>
    simp only [pow_succ]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair ih hf)

theorem poly_eval_polynomial (p : Polynomial ℕ) : Poly p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 + p.2) Poly.nat_add (Poly.pair hp hq)
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul
      (Poly.pair (Automatic.Poly.const (c : ℕ)) (poly_nat_pow Poly.identity n))


end PPSLattice

end FILE_ReactiveArithmetic

section FILE_LWEHardForReactive

set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

/-- A two-output reactive step on a supplied fair-coin tape; the prefix and
both retained output fields use the exact published budget. -/
def reactiveStep (D : RestrictedDec.Adversary) (lam : ℕ) (state input tape : Str) : Str × Str :=
  let budget := D.p.eval lam
  let out := BeyondDS.untup (D.f (BeyondDS.tup [encNat lam,state,input,tape.take budget]))
  ((out.getD 0 []).take budget,(out.getD 1 []).take budget)

theorem reactiveStep_uniform (D : RestrictedDec.Adversary) (lam r : ℕ)
    (state input : Str) (hr : D.p.eval lam ≤ r) :
    (AvgPHETH.uniformDist r).map (reactiveStep D lam state input) = D.activate lam state input := by
  let cap := D.p.eval lam
  let run : Str → Str × Str := fun tape =>
    let out := BeyondDS.untup (D.f (BeyondDS.tup [encNat lam,state,input,tape]))
    ((out.getD 0 []).take cap,(out.getD 1 []).take cap)
  change (AvgPHETH.uniformDist r).map (run ∘ List.take cap) = _
  rw [← PMF.map_comp, HILLBridge.uniformDist_take hr]
  unfold AvgPHETH.uniformDist RestrictedDec.Adversary.activate
  rw [PMF.map_comp]
  rfl

/-- Compile a reactive step with an explicit unary clock and arbitrary state. -/
theorem reactiveStep_poly (D : RestrictedDec.Adversary) (hD : Poly D.f) :
    Poly (fun a : Str × Str × Str × Str => reactiveStep D a.1.length a.2.1 a.2.2.1 a.2.2.2) := by
  let Budget : (Str × Str × Str × Str) → ℕ := fun a => D.p.eval a.1.length
  have hBudget : Poly Budget := Poly.comp (f := D.p.eval) (poly_eval_polynomial D.p) (by fun_prop)
  have hClock := Poly.comp (f := fun w : Str => encNat w.length) encNatLength_poly
    (Poly.fst (α:=Str) (β:=Str×Str×Str))
  have hTape := takeBits_poly (show Poly (fun a : Str × Str × Str × Str => a.2.2.2) by fun_prop) hBudget
  have hArgs : Poly (fun a : Str × Str × Str × Str =>
      [encNat a.1.length,a.2.1,a.2.2.1,a.2.2.2.take (Budget a)]) := by
    exact Poly.comp (f := fun a : Str × Str × Str × Str => [a.1,a.2.1,a.2.2.1,a.2.2.2])
      (by fun_prop) (Poly.pair hClock (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) hTape)))
  have hResult := Poly.comp (f := BeyondDS.untup) poly_untup
    (Poly.comp (f:=D.f) hD (Poly.comp (f := BeyondDS.tup) poly_tup hArgs))
  exact Poly.pair
    (takeBits_poly (Poly.list_getD_comp [] hResult (Automatic.Poly.const 0)) hBudget)
    (takeBits_poly (Poly.list_getD_comp [] hResult (Automatic.Poly.const 1)) hBudget)

private theorem poly_map_false {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {f : α → List β} (hf : Poly f) : Poly (fun a => List.replicate (f a).length false) := by
  have h : Poly (fun a => (f a).map fun _ => false) :=
    Poly.list_map (Automatic.Poly.const false) hf
  simpa only [List.map_const'] using h

private theorem falseClock_mul (a b : ℕ) :
    (List.replicate a false).flatMap (fun _ => List.replicate b false) = List.replicate (a*b) false := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ, List.flatMap_cons, ih, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]

/-- Any fixed polynomial in an input's unary clock can itself be emitted as
a unary clock by a deterministic polynomial-time machine. -/
theorem poly_falseClock_eval (p : ℕ[X]) :
    Poly (fun w : Str => List.replicate (p.eval w.length) false) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he (w : Str) : List.replicate ((p+q).eval w.length) false =
        List.replicate (p.eval w.length) false ++ List.replicate (q.eval w.length) false := by
      rw [Polynomial.eval_add, List.replicate_add]
    exact ⟨(Poly.comp (f:=fun p : Str × Str => p.1++p.2) Poly.list_append
      (Poly.pair hp hq)).program.congr _ (fun w => (he w).symm)⟩
  | monomial d c =>
    have hpow (d : ℕ) : Poly (fun w : Str => List.replicate (w.length^d) false) := by
      induction d with
      | zero => simpa using (Automatic.Poly.const (α:=Str) ([false] : Str))
      | succ d ih =>
        have hclock := poly_map_false (show Poly (fun x : Str × Bool => x.1) from Poly.fst)
        have hn := Poly.list_flatMap (f := fun (w : Str) (_ : Bool) => List.replicate w.length false) hclock ih
        exact ⟨hn.program.congr _ (fun w => by simp [falseClock_mul,pow_succ])⟩
    have hc := Poly.list_flatMap (f := fun (w : Str) (_ : Bool) => List.replicate (w.length^d) false)
      (Poly.comp (f := (fun w : Str => List.replicate (w.length^d) false)) (hpow d) Poly.fst)
      (Automatic.Poly.const (List.replicate c false))
    exact ⟨hc.program.congr _ (fun w => by simp [falseClock_mul])⟩


end PPSLattice

end FILE_LWEHardForReactive

section FILE_GGMDepthGames

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

abbrev ExpansionPair (n : ℕ) := Node n × Node n
abbrev ExpansionMemo (n : ℕ) := List (Str × ExpansionPair n)
abbrev DepthMemo (n : ℕ) := ExpansionMemo n × Memo

def expPair (g : ExpansionFamily) (n : ℕ) (r : Label n) : ExpansionPair n :=
  (g n r false,g n r true)

/-- Use a single expanded prefix to evaluate the unmodified suffix of a query.
At an exact leaf the left node supplies the complete output, including its tag. -/
def followPair (g : ExpansionFamily) (n : ℕ) (p : ExpansionPair n) : Str → Str
  | [] => nodeWord p.1
  | b::bs =>
    let seed := (if b then p.2 else p.1).1
    nodeWord (g n (PrefixFreeGGM.follow g n seed bs) false)

private theorem ofFn_node_word {n : ℕ} (p : Node n) :
    List.ofFn (Fin.lastCases p.2 p.1) = nodeWord p := by
  rw [List.ofFn_add]
  have h (i : Fin n) : (i.castLE (Nat.le_add_right n 1) : Fin (n+1)) = i.castSucc := Fin.ext rfl
  simp only [h,Fin.lastCases_castSucc]
  have ht : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext rfl
  simp only [List.ofFn_succ,List.ofFn_zero,ht,Fin.lastCases_last]
  rfl

theorem followPair_real (g : ExpansionFamily) (n : ℕ) (r : Label n) (path : Str) :
    followPair g n (expPair g n r) path = nodeWord (g n (PrefixFreeGGM.follow g n r path) false) := by
  cases path with
  | nil => rfl
  | cons b bs => cases b <;> rfl

theorem followPair_root (g : ExpansionFamily) (n : ℕ) (r : Label n) (q : Str) :
    followPair g n (expPair g n r) (BeyondDS.selfDelim q) =
      List.ofFn (PrefixFreeGGM.family g n r q) := by
  rw [followPair_real,PrefixFreeGGM.family,ofFn_node_word]

/-- An oracle evaluation with an arbitrary private memo representation. -/
noncomputable def oracleIter {σ : Type} (A : RestrictedDec.Adversary) (n : ℕ)
    (step : σ → Str → PMF (σ × Str)) : ℕ → σ → Str → Str → PMF Bool
  | 0, _, _, _ => PMF.pure false
  | k+1, seen, state, input =>
    (A.activate n state input).bind fun r =>
      match decodeMove r.2 with
      | .finish b => PMF.pure b
      | .query q => (step seen q).bind fun t => oracleIter A n step k t.1 r.1 t.2

private theorem iter_eq_run (A : RestrictedDec.Adversary) (n : ℕ)
    (step : Memo → Str → PMF (Memo × Str)) (fuel : ℕ) (seen : Memo) (state input : Str) :
    oracleIter A n step fuel seen state input = oracleRun A n step fuel seen state input := by
  induction fuel generalizing seen state input with
  | zero => rfl
  | succ k ih =>
    simp only [oracleIter,oracleRun,ih]
    rfl

/-- Sample a prefix expansion upon its first visit and store it for all
future queries. Shorter completed addresses use their own independent memo. -/
noncomputable def depthResponse (g : ExpansionFamily) (n depth : ℕ)
    (draw : ℕ → PMF (ExpansionPair n)) (memo : DepthMemo n) (q : Str) : PMF (DepthMemo n × Str) :=
  let path := BeyondDS.selfDelim q
  if path.length < depth then
    (randomResponse n memo.2 q).map fun out => ((memo.1,out.1),out.2)
  else
    let address := path.take depth
    let suffix := path.drop depth
    match memo.1.lookup address with
    | some p => PMF.pure (memo,followPair g n p suffix)
    | none => (draw memo.1.length).map fun p => (((address,p)::memo.1,memo.2),followPair g n p suffix)

noncomputable def thresholdDraw (g : ExpansionFamily) (n switches : ℕ)
    (index : ℕ) : PMF (ExpansionPair n) :=
  if index < switches then PMF.uniformOfFintype (ExpansionPair n)
  else (PMF.uniformOfFintype (Label n)).map (expPair g n)

noncomputable def depthGame (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n depth switches : ℕ) : PMF Bool :=
  oracleIter A n (depthResponse g n depth (thresholdDraw g n switches)) (A.p.eval n+1) ([],[]) [] []

private theorem depthResponse_length_mono (g : ExpansionFamily) (n d : ℕ)
    (draw : ℕ → PMF (ExpansionPair n)) (m : DepthMemo n) (q : Str)
    (o : DepthMemo n × Str) (ho : o ∈ (depthResponse g n d draw m q).support) :
    m.1.length ≤ o.1.1.length := by
  unfold depthResponse at ho
  dsimp only at ho
  split at ho
  · obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
    exact le_rfl
  · split at ho
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
      exact le_rfl
    · obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
      simp

private theorem bind_eq_on_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).2 ha,zero_mul,zero_mul]

private theorem depthResponse_draw_congr (g : ExpansionFamily) (n d : ℕ)
    (draw draw' : ℕ → PMF (ExpansionPair n)) (m : DepthMemo n) (q : Str)
    (h : draw m.1.length = draw' m.1.length) :
    depthResponse g n d draw m q = depthResponse g n d draw' m q := by
  simp only [depthResponse,h]

/-- An expansion slot with an index smaller than the memo size is never
consulted by any future query. -/
theorem depthGame_draw_congr_after (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n d : ℕ) (draw draw' : ℕ → PMF (ExpansionPair n)) (fuel : ℕ)
    (memo : DepthMemo n) (st input : Str)
    (h : ∀ j ≥ memo.1.length, draw j = draw' j) :
    oracleIter A n (depthResponse g n d draw) fuel memo st input =
      oracleIter A n (depthResponse g n d draw') fuel memo st input := by
  induction fuel generalizing memo st input with
  | zero => rfl
  | succ fuel ih =>
    simp only [oracleIter]
    apply congrArg (PMF.bind (A.activate n st input))
    funext r
    cases decodeMove r.2 with
    | finish => rfl
    | query q =>
      dsimp only
      rw [← depthResponse_draw_congr g n d draw draw' memo q (h _ le_rfl)]
      apply bind_eq_on_support
      intro o ho
      exact ih o.1 r.1 o.2 (fun j hj => h j ((depthResponse_length_mono g n d draw memo q o ho).trans hj))

/-- Change one chronological fresh-prefix expansion slot. -/
noncomputable def injectExpansion {n : ℕ} (draw : ℕ → PMF (ExpansionPair n))
    (j : ℕ) (law : PMF (ExpansionPair n)) (i : ℕ) : PMF (ExpansionPair n) :=
  if i = j then law else draw i

private theorem depthResponse_inject_irrelevant (g : ExpansionFamily) (n d j : ℕ)
    (draw : ℕ → PMF (ExpansionPair n)) (law : PMF (ExpansionPair n)) (memo : DepthMemo n) (q : Str)
    (h : ¬ (d ≤ (BeyondDS.selfDelim q).length ∧
      memo.1.lookup ((BeyondDS.selfDelim q).take d) = none ∧ memo.1.length = j)) :
    depthResponse g n d (injectExpansion draw j law) memo q = depthResponse g n d draw memo q := by
  unfold depthResponse
  dsimp only
  by_cases hshort : (BeyondDS.selfDelim q).length < d
  · simp only [if_pos hshort]
  · simp only [if_neg hshort]
    cases ha : memo.1.lookup ((BeyondDS.selfDelim q).take d) with
    | some p => rfl
    | none =>
      have hi : memo.1.length ≠ j := fun hj => h ⟨by omega,ha,hj⟩
      simp only [injectExpansion,if_neg hi]

/-- Only one step draws from a selected fresh-prefix expansion slot. It is
therefore exact to supply that expansion as the external PRG challenge. -/
theorem depthGame_hoist_expansion (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n d j : ℕ)
    (draw : ℕ → PMF (ExpansionPair n)) (law : PMF (ExpansionPair n))
    (fuel : ℕ) (memo : DepthMemo n) (st input : Str) :
    oracleIter A n (depthResponse g n d (injectExpansion draw j law)) fuel memo st input =
      law.bind fun p => oracleIter A n (depthResponse g n d (injectExpansion draw j (PMF.pure p))) fuel memo st input := by
  induction fuel generalizing memo st input with
  | zero => simp only [oracleIter,PMF.bind_const]
  | succ fuel ih =>
    simp only [oracleIter]
    rw [PMF.bind_comm law (A.activate n st input)]
    apply congrArg (PMF.bind (A.activate n st input))
    funext r
    cases decodeMove r.2 with
    | finish b => simp only [PMF.bind_const]
    | query q =>
      dsimp only
      by_cases h : d ≤ (BeyondDS.selfDelim q).length ∧
          memo.1.lookup ((BeyondDS.selfDelim q).take d) = none ∧ memo.1.length = j
      · let word := BeyondDS.selfDelim q
        let addPair (p : ExpansionPair n) : DepthMemo n := (((word.take d,p)::memo.1),memo.2)
        have hD : ¬word.length < d := not_lt_of_ge h.1
        have hw : memo.1.lookup (word.take d) = none := h.2.1
        have hNew (p : ExpansionPair n) : j < (addPair p).1.length := by
          simp only [addPair,List.length_cons,h.2.2,Nat.lt_add_one]
        simp only [depthResponse,show ¬(BeyondDS.selfDelim q).length < d from hD,h.2.1,
          injectExpansion,h.2.2,if_false,if_true,PMF.bind_map,Function.comp_def,PMF.pure_map,PMF.pure_bind]
        apply congrArg (PMF.bind law)
        funext p
        exact depthGame_draw_congr_after g A n d (injectExpansion draw j law)
          (injectExpansion draw j (PMF.pure p)) fuel (addPair p) r.1 (followPair g n p (word.drop d))
          (fun k hk => by simp only [injectExpansion,if_neg (ne_of_gt ((hNew p).trans_le hk))])
      · simp only [depthResponse_inject_irrelevant g n d j draw _ memo q h]
        rw [PMF.bind_comm law (depthResponse g n d draw memo q)]
        apply congrArg (PMF.bind (depthResponse g n d draw memo q))
        funext o
        exact ih o.1 r.1 o.2

end PPSLattice.UniformPRF

end FILE_GGMDepthGames

section FILE_FiniteOracleTable

open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PPSLattice.FiniteOracleTable

theorem map_uniform_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply,tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    have h : b ≠ e a := fun h => ha (e.injective (h.symm.trans (e.apply_symm_apply b).symm))
    simp [h]

theorem uniform_prod_eq_bind {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    PMF.uniformOfFintype (α × β) = (PMF.uniformOfFintype α).bind
      (fun a => (PMF.uniformOfFintype β).map (fun b => (a,b))) := by
  classical
  ext x
  rcases x with ⟨a,b⟩
  simp only [PMF.bind_apply,PMF.map_apply,tsum_fintype,PMF.uniformOfFintype_apply,
    Fintype.card_prod,Nat.cast_mul,Prod.mk.injEq]
  have hInner (a' : α) : (∑ j : β,
      if a = a' ∧ b = j then ((Fintype.card β : ℝ≥0∞)⁻¹) else 0) =
        if a = a' then (Fintype.card β : ℝ≥0∞)⁻¹ else 0 := by
    by_cases h : a = a' <;> simp [h]
  simp only [hInner,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))

/-- Resampling one cell independently from a uniform finite table preserves
its full uniform law, including the independently uniform other cells. -/
theorem uniform_table_resample {κ α : Type} [Fintype κ] [DecidableEq κ]
    [Fintype α] [Nonempty α] (index : κ) :
    (PMF.uniformOfFintype α).bind (fun v =>
      (PMF.uniformOfFintype (κ → α)).map fun table => Function.update table index v) =
      PMF.uniformOfFintype (κ → α) := by
  classical
  let Rem := {j : κ // j ≠ index}
  let e : (κ → α) ≃ α × (Rem → α) := Equiv.funSplitAt index α
  let all := PMF.uniformOfFintype (κ → α)
  let prior := PMF.uniformOfFintype α
  let rem := PMF.uniformOfFintype (Rem → α)
  have hTable : (prior.bind fun a => rem.map fun b => e.symm (a,b)) = all := by
    change _ = PMF.uniformOfFintype (κ → α)
    rw [← map_uniform_equiv e.symm,uniform_prod_eq_bind,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def,prior,rem]
  have hOff : ∀ a b v, Function.update (e.symm (a,b)) index v = e.symm (v,b) := by
    intro a b v
    funext j
    by_cases h : j = index
    · subst j
      simp [e,Equiv.funSplitAt,Equiv.piSplitAt]
    · simp [e,Equiv.funSplitAt,Equiv.piSplitAt,Function.update_of_ne,h]
  change (prior.bind fun v => all.map (fun table => Function.update table index v)) = all
  conv_lhs => rw [← hTable]
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,hOff,PMF.bind_const]
  exact hTable

/-- Fill all unread cells from a fresh independent uniform table. -/
def complete {κ α : Type} (read : κ → Option α) (table : κ → α) : κ → α :=
  fun k => (read k).getD (table k)

/-- Draws from a uniform completion of a partial table can be streamed one
unread cell at a time without changing the law of any subsequent computation. -/
theorem reveal_fresh {κ α β : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [Nonempty α]
    (read : κ → Option α) (index : κ) (hIndex : read index = none)
    (observe : α → (κ → α) → PMF β) :
    ((PMF.uniformOfFintype (κ → α)).bind fun table =>
      observe (table index) (complete read table)) =
    ((PMF.uniformOfFintype α).bind fun v => (PMF.uniformOfFintype (κ → α)).bind fun table =>
      observe v (complete (Function.update read index (some v)) table)) := by
  conv_lhs => rw [← uniform_table_resample index]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def,Function.update_self]
  apply congrArg (PMF.bind (PMF.uniformOfFintype α))
  funext v
  apply congrArg (PMF.bind (PMF.uniformOfFintype (κ → α)))
  funext table
  congr 1
  funext j
  by_cases h : j = index
  · subst j
    simp [complete,hIndex]
  · simp [complete,Function.update_of_ne,h]

/-- Reading an injective selection of cells from a random finite table yields
an independently uniform table on the smaller index type. -/
theorem uniform_table_injective_projection {κ ν α : Type} [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    [Fintype α] [Nonempty α] (pick : κ → ν) (hp : Function.Injective pick) :
    (PMF.uniformOfFintype (ν → α)).map (fun r k => r (pick k)) = PMF.uniformOfFintype (κ → α) := by
  classical
  let e₁ : κ ≃ Set.range pick := Equiv.ofInjective pick hp
  let e₂ : (ν → α) ≃ (Set.range pick → α) × ({j : ν // j ∉ Set.range pick} → α) :=
    Equiv.piEquivPiSubtypeProd (· ∈ Set.range pick) (fun _ => α)
  let e₃ : (Set.range pick → α) ≃ (κ → α) := Equiv.arrowCongr e₁.symm (Equiv.refl α)
  let e : (ν → α) ≃ (κ → α) × ({j : ν // j ∉ Set.range pick} → α) :=
    e₂.trans (Equiv.prodCongr e₃ (Equiv.refl _))
  have hMap : (fun (r : ν → α) k => r (pick k)) = Prod.fst ∘ e := by
    funext r k
    rfl
  rw [hMap,← PMF.map_comp,map_uniform_equiv e,uniform_prod_eq_bind,PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def]
  have hc (a : κ → α) : (PMF.uniformOfFintype ({j : ν // j ∉ Set.range pick} → α)).map (fun _ => a) =
      PMF.pure a := PMF.map_const _ _
  simp only [hc,PMF.bind_pure]

end PPSLattice.FiniteOracleTable

end FILE_FiniteOracleTable

section FILE_GGMLazyTable

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace PPSLattice.UniformPRF

open FiniteOracleTable

/-- A finite typed oracle table is random at each index on its first query
and returns the same value on further occurrences of the index. -/
noncomputable def lazyTableResponse {κ α : Type} [DecidableEq κ] [Fintype α] [Nonempty α]
    (index : Str → κ) (render : Str → α → Str) (seen : κ → Option α) (q : Str) :
    PMF ((κ → Option α) × Str) :=
  match seen (index q) with
  | some v => PMF.pure (seen,render q v)
  | none => (PMF.uniformOfFintype α).map fun v =>
      (Function.update seen (index q) (some v), render q v)

noncomputable def fixedTableRun {κ α : Type} (A : RestrictedDec.Adversary) (n : ℕ)
    (index : Str → κ) (render : Str → α → Str) (table : κ → α) : ℕ → Str → Str → PMF Bool
  | 0, _, _ => PMF.pure false
  | fuel+1, state, input =>
    (A.activate n state input).bind fun r =>
      match decodeMove r.2 with
      | .finish b => PMF.pure b
      | .query q => fixedTableRun A n index render table fuel r.1 (render q (table (index q)))

/-- Adaptive lazy sampling and pre-sampling the entire independent finite
table induce exactly the same transcript observable, even with duplicate reads. -/
theorem lazyTable_eq_fixedTable {κ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [Nonempty α]
    (A : RestrictedDec.Adversary) (n : ℕ) (index : Str → κ) (render : Str → α → Str)
    (fuel : ℕ) (seen : κ → Option α) (state input : Str) :
    oracleIter A n (lazyTableResponse index render) fuel seen state input =
      (PMF.uniformOfFintype (κ → α)).bind fun fresh =>
        fixedTableRun A n index render (complete seen fresh) fuel state input := by
  induction fuel generalizing seen state input with
  | zero => simp only [oracleIter,fixedTableRun,PMF.bind_const]
  | succ fuel ih =>
    simp only [oracleIter,fixedTableRun]
    rw [PMF.bind_comm (PMF.uniformOfFintype (κ → α)) (A.activate n state input)]
    apply congrArg (PMF.bind (A.activate n state input))
    funext r
    cases decodeMove r.2 with
    | finish b => simp only [PMF.bind_const]
    | query q =>
      dsimp only
      cases h : seen (index q) with
      | some v =>
        simp only [lazyTableResponse,h,PMF.pure_bind,
          show ∀ fresh : κ → α, complete seen fresh (index q) = v from fun x => by simp [complete,h]]
        exact ih seen r.1 (render q v)
      | none =>
        simp only [show ∀ fresh : κ → α, complete seen fresh (index q) = fresh (index q) from
          fun x => by simp [complete,h]]
        rw [reveal_fresh seen (index q) h (fun v table => fixedTableRun A n index render table fuel r.1 (render q v))]
        simp only [lazyTableResponse,h,PMF.bind_map,Function.comp_def]
        apply congrArg (PMF.bind (PMF.uniformOfFintype α))
        funext v
        exact ih (Function.update seen (index q) (some v)) r.1 (render q v)

end PPSLattice.UniformPRF

end FILE_GGMLazyTable

section FILE_GGMAddressSlots

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

/-- Choose a depth-d table index by taking a prefix, padding with zeros after
a completed prefix-free address. -/
def depthSlot (d : ℕ) (path : Str) : Fin d → Bool := fun i => path.getD i.val false

theorem slot_eq_imp_prefix (d : ℕ) (x y : Str) (h : x.length ≤ d) (hxy : x.length ≤ y.length)
    (heq : depthSlot d x = depthSlot d y) : x <+: y := by
  have ht : x = y.take x.length := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hxy]
    · intro i hx hy
      have hy' : i < y.length := hx.trans_le hxy
      have eq := congrFun heq (⟨i,hx.trans_le h⟩ : Fin d)
      simpa only [depthSlot,List.getD_eq_getElem _ _ hx,List.getD_eq_getElem _ _ hy',List.getElem_take] using eq
  refine ⟨y.drop x.length,?_⟩
  calc
    x ++ y.drop x.length = y.take x.length ++ y.drop x.length :=
      congrArg (fun pre => pre ++ y.drop x.length) ht
    _ = y := List.take_append_drop _ _

/-- Equal filled slots of two long paths are exactly equal d-bit prefixes. -/
theorem slot_eq_iff_take {d : ℕ} {x y : Str} (hx : d ≤ x.length) (hy : d ≤ y.length) :
    depthSlot d x = depthSlot d y ↔ x.take d = y.take d := by
  constructor
  · intro h
    apply List.ext_getElem
    · simp [Nat.min_eq_left hx,Nat.min_eq_left hy]
    · intro i hI hJ
      have hi : i < d := hI.trans_le (List.length_take_le _ _)
      have eq := congrFun h (⟨i,hi⟩ : Fin d)
      simpa only [depthSlot,List.getElem_take,List.getD_eq_getElem _ _ (hi.trans_le hx),
        List.getD_eq_getElem _ _ (hi.trans_le hy)] using eq
  · intro h
    funext i
    have hx' : i.val < x.length := i.isLt.trans_le hx
    have hy' : i.val < y.length := i.isLt.trans_le hy
    have ht : i.val < (x.take d).length := by simp [List.length_take,Nat.min_eq_left hx]
    have ht' : i.val < (y.take d).length := by simp [List.length_take,Nat.min_eq_left hy]
    have hElem : (x.take d)[i.val] = (y.take d)[i.val] := by simp [h]
    simpa only [depthSlot,List.getD_eq_getElem _ _ hx',List.getD_eq_getElem _ _ hy',List.getElem_take] using hElem

/-- A completed address whose length is at most d never shares its filled
slot with a distinct address. This is the prefix-free separation needed when
changing one entire tree depth to independent node labels. -/
theorem short_slot_eq_of_query (d : ℕ) (x y : Str) (hx : (BeyondDS.selfDelim x).length ≤ d)
    (h : depthSlot d (BeyondDS.selfDelim x) = depthSlot d (BeyondDS.selfDelim y)) : x = y := by
  by_cases hXY : (BeyondDS.selfDelim x).length ≤ (BeyondDS.selfDelim y).length
  · exact PrefixFreeGGM.address_prefix_free _ _ (slot_eq_imp_prefix _ _ _ hx hXY h)
  · have hyx : (BeyondDS.selfDelim y).length ≤ (BeyondDS.selfDelim x).length := by omega
    exact (PrefixFreeGGM.address_prefix_free _ _ (slot_eq_imp_prefix _ _ _ (hyx.trans hx) hyx h.symm)).symm

def stepSlotEquiv (d : ℕ) : (Fin (d+1) → Bool) ≃ ((Fin d → Bool) × Bool) where
  toFun r := (fun i => r i.castSucc,r (Fin.last d))
  invFun p := Fin.lastCases p.2 p.1
  left_inv r := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    apply Prod.ext
    · funext i
      simp
    · simp

theorem stepSlotEquiv_address (d : ℕ) (path : Str) :
    stepSlotEquiv d (depthSlot (d+1) path) = (depthSlot d path,path.getD d false) := by
  rfl

end PPSLattice.UniformPRF

end FILE_GGMAddressSlots

section FILE_GGMTableLevels

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree FiniteOracleTable

def slotFor (d : ℕ) (q : Str) := depthSlot d (BeyondDS.selfDelim q)

/-- A table entry at a random depth holds both independently sampled node labels. -/
def renderPairs (g : ExpansionFamily) (n d : ℕ) (q : Str) (p : ExpansionPair n) : Str :=
  let path := BeyondDS.selfDelim q
  if path.length < d then nodeWord p.1 else followPair g n p (path.drop d)

/-- At the next depth, the uniform child label supplies either a completed
query output or the seed for the remaining genuine expansions. -/
def renderNodes (g : ExpansionFamily) (n d : ℕ) (q : Str) (p : Node n) : Str :=
  let path := BeyondDS.selfDelim q
  if path.length < d then nodeWord p
  else followPair g n (expPair g n p.1) (path.drop d)

def pairNodeEquiv (n d : ℕ) :
    ((Fin d → Bool) → ExpansionPair n) ≃ ((Fin (d+1) → Bool) → Node n) where
  toFun table r :=
    let u := stepSlotEquiv d r
    if u.2 then (table u.1).2 else (table u.1).1
  invFun table a := (table ((stepSlotEquiv d).symm (a,false)),table ((stepSlotEquiv d).symm (a,true)))
  left_inv table := by
    funext a
    simp
  right_inv table := by
    funext r
    dsimp only
    let slot := (stepSlotEquiv d) r
    have hr : (stepSlotEquiv d).symm slot = r := (stepSlotEquiv d).symm_apply_apply r
    change (if slot.2 then table ((stepSlotEquiv d).symm (slot.1,true))
      else table ((stepSlotEquiv d).symm (slot.1,false))) = table r
    cases hs : slot.2 <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      exact congrArg table (by rw [← hs]; exact hr)

/-- Splitting a fresh pair table into child nodes preserves the response to
every possible prefix-free query at the next depth. -/
theorem renderPairs_eq_renderNodes (g : ExpansionFamily) (n d : ℕ)
    (table : (Fin d → Bool) → ExpansionPair n) (q : Str) :
    renderPairs g n d q (table (slotFor d q)) =
      renderNodes g n (d+1) q (pairNodeEquiv n d table (slotFor (d+1) q)) := by
  let path := BeyondDS.selfDelim q
  let p := table (depthSlot d path)
  have hChild : pairNodeEquiv n d table (slotFor (d+1) q) =
      if path.getD d false then p.2 else p.1 := by
    have h := stepSlotEquiv_address d path
    unfold pairNodeEquiv slotFor
    change (if (stepSlotEquiv d (depthSlot (d+1) path)).2 then
      (table ((stepSlotEquiv d (depthSlot (d+1) path)).1)).2 else
      (table ((stepSlotEquiv d (depthSlot (d+1) path)).1)).1) = _
    rw [h]
  rw [hChild]
  unfold renderPairs renderNodes slotFor
  dsimp only
  by_cases h : path.length ≤ d
  · have hx : (BeyondDS.selfDelim q).length ≤ d := h
    simp only [if_pos (Nat.lt_succ_of_le hx),List.getD_eq_default path false h,Bool.false_eq_true,if_false]
    by_cases hShort : (BeyondDS.selfDelim q).length < d
    · simp only [if_pos hShort,p,path]
    · simp only [if_neg hShort,List.drop_eq_nil_of_le hx,p,path,followPair]
  · have hx : d < (BeyondDS.selfDelim q).length := Nat.lt_of_not_ge h
    have ht : (BeyondDS.selfDelim q).drop d = path.getD d false :: path.drop (d+1) := by
      rw [List.drop_eq_getElem_cons hx,List.getD_eq_getElem _ _ hx]
    simp only [if_neg (by omega : ¬(BeyondDS.selfDelim q).length < d),
      if_neg (by omega : ¬(BeyondDS.selfDelim q).length < d+1)]
    rw [followPair_real,ht]
    rfl

theorem fixedPairRun_eq_fixedNodeRun (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n d : ℕ)
    (table : (Fin d → Bool) → ExpansionPair n) (fuel : ℕ) (st input : Str) :
    fixedTableRun A n (slotFor d) (renderPairs g n d) table fuel st input =
      fixedTableRun A n (slotFor (d+1)) (renderNodes g n (d+1)) (pairNodeEquiv n d table) fuel st input := by
  induction fuel generalizing st input with
  | zero => rfl
  | succ fuel ih =>
    simp only [fixedTableRun]
    apply congrArg (PMF.bind (A.activate n st input))
    funext r
    cases decodeMove r.2 with
    | finish => rfl
    | query q =>
      dsimp only
      rw [renderPairs_eq_renderNodes]
      exact ih r.1 _

end PPSLattice.UniformPRF

end FILE_GGMTableLevels

section FILE_GGMDepthMemo

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree FiniteOracleTable

private def isShort (d : ℕ) (q : Str) : Prop := (BeyondDS.selfDelim q).length < d
private instance (d : ℕ) (q : Str) : Decidable (isShort d q) := by unfold isShort; infer_instance
private def cutAddress (d : ℕ) (q : Str) : Str := (BeyondDS.selfDelim q).take d

private theorem short_slot_inj (d : ℕ) {q u : Str} (hq : isShort d q)
    (he : slotFor d q = slotFor d u) : q = u :=
  short_slot_eq_of_query d q u (Nat.le_of_lt hq) he

private theorem short_long_slot_ne (d : ℕ) {q u : Str} (hq : isShort d q) (hu : ¬isShort d u) :
    slotFor d q ≠ slotFor d u := fun h => hu (short_slot_inj d hq h ▸ hq)

private theorem long_slot_iff (d : ℕ) {q u : Str} (hq : ¬isShort d q) (hu : ¬isShort d u) :
    slotFor d q = slotFor d u ↔ cutAddress d q = cutAddress d u :=
  slot_eq_iff_take (Nat.le_of_not_lt hq) (Nat.le_of_not_lt hu)

private def memoAgrees {α : Type} (n d : ℕ) (asPair : α → ExpansionPair n) (asWord : α → Str)
    (memo : DepthMemo n) (seen : (Fin d → Bool) → Option α) : Prop :=
  (∀ q, isShort d q → memo.2.lookup q = (seen (slotFor d q)).map asWord) ∧
  (∀ q, ¬isShort d q → memo.1.lookup (cutAddress d q) = (seen (slotFor d q)).map asPair)

private theorem memoAgrees_add_short {α : Type} (n d : ℕ) (asPair : α → ExpansionPair n)
    (asWord : α → Str) (memo : DepthMemo n) (seen : (Fin d → Bool) → Option α)
    (q : Str) (v : α) (hq : isShort d q) (h : memoAgrees n d asPair asWord memo seen) :
    memoAgrees n d asPair asWord (memo.1,(q,asWord v)::memo.2) (Function.update seen (slotFor d q) (some v)) := by
  constructor
  · intro u hu
    by_cases he : u = q
    · subst u
      simp
    · have hne : slotFor d u ≠ slotFor d q := fun hs => he (short_slot_inj d hu hs)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr he,Function.update_of_ne hne,h.1 u hu]
  · intro u hu
    exact (h.2 u hu).trans (by rw [Function.update_of_ne (Ne.symm (short_long_slot_ne d hq hu))])

private theorem memoAgrees_add_long {α : Type} (n d : ℕ) (asPair : α → ExpansionPair n)
    (asWord : α → Str) (memo : DepthMemo n) (seen : (Fin d → Bool) → Option α)
    (q : Str) (v : α) (hq : ¬isShort d q) (h : memoAgrees n d asPair asWord memo seen) :
    memoAgrees n d asPair asWord ((cutAddress d q,asPair v)::memo.1,memo.2)
      (Function.update seen (slotFor d q) (some v)) := by
  constructor
  · intro u hu
    exact (h.1 u hu).trans (by rw [Function.update_of_ne (short_long_slot_ne d hu hq)])
  · intro u hu
    by_cases he : cutAddress d u = cutAddress d q
    · have hs := (long_slot_iff d hu hq).2 he
      simp [he,hs]
    · have hne : slotFor d u ≠ slotFor d q := fun hs => he ((long_slot_iff d hu hq).1 hs)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr he,Function.update_of_ne hne,h.2 u hu]

private def renderDepth {α : Type} (g : ExpansionFamily) (n d : ℕ)
    (asPair : α → ExpansionPair n) (asWord : α → Str) (q : Str) (v : α) : Str :=
  if isShort d q then asWord v else followPair g n (asPair v) ((BeyondDS.selfDelim q).drop d)

/-- Join the two chronological memo lists into one typed table. This covers
both the all-real and all-random draw policies at a depth. -/
theorem depthIter_eq_typed_lazyTable {α : Type} [Fintype α] [Nonempty α]
    (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n d : ℕ) (asPair : α → ExpansionPair n)
    (asWord : α → Str) (hWord : (PMF.uniformOfFintype α).map asWord = AvgPHETH.uniformDist (n+1))
    (fuel : ℕ) (memo : DepthMemo n) (seen : (Fin d → Bool) → Option α) (st input : Str)
    (hMemo : memoAgrees n d asPair asWord memo seen) :
    oracleIter A n (depthResponse g n d (fun _ => (PMF.uniformOfFintype α).map asPair)) fuel memo st input =
      oracleIter A n (lazyTableResponse (slotFor d) (renderDepth g n d asPair asWord)) fuel seen st input := by
  classical
  induction fuel generalizing memo seen st input with
  | zero => rfl
  | succ fuel ih =>
    simp only [oracleIter]
    apply congrArg (PMF.bind (A.activate n st input))
    funext r
    cases decodeMove r.2 with
    | finish => rfl
    | query q =>
      dsimp only
      by_cases hs : isShort d q
      · have hs' : (BeyondDS.selfDelim q).length < d := hs
        simp only [depthResponse,if_pos hs',renderDepth,if_pos hs,randomResponse,hMemo.1 q hs,lazyTableResponse]
        cases hc : seen (slotFor d q) with
        | none =>
          simp only [Option.map_none,← hWord,PMF.map_comp,Function.comp_def,PMF.bind_map]
          apply congrArg (PMF.bind (PMF.uniformOfFintype α))
          funext v
          exact ih _ _ r.1 _ (memoAgrees_add_short n d asPair asWord memo seen q v hs hMemo)
        | some v =>
          simp only [Option.map_some,PMF.pure_map,PMF.pure_bind]
          exact ih _ _ r.1 _ hMemo
      · have hs' : ¬(BeyondDS.selfDelim q).length < d := hs
        simp only [depthResponse,if_neg hs',renderDepth,if_neg hs,lazyTableResponse]
        rw [show memo.1.lookup ((BeyondDS.selfDelim q).take d) = (seen (slotFor d q)).map asPair from hMemo.2 q hs]
        cases hc : seen (slotFor d q) with
        | none =>
          simp only [Option.map_none,PMF.map_comp,Function.comp_def,PMF.bind_map]
          apply congrArg (PMF.bind (PMF.uniformOfFintype α))
          funext v
          exact ih _ _ r.1 _ (memoAgrees_add_long n d asPair asWord memo seen q v hs hMemo)
        | some v =>
          simp only [Option.map_some,PMF.pure_bind]
          exact ih _ _ r.1 _ hMemo

private theorem depthIter_eq_fullTable {α : Type} [Fintype α] [Nonempty α]
    (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n d : ℕ) (asPair : α → ExpansionPair n)
    (asWord : α → Str) (hWord : (PMF.uniformOfFintype α).map asWord = AvgPHETH.uniformDist (n+1))
    (fuel : ℕ) (st input : Str) :
    oracleIter A n (depthResponse g n d (fun _ => (PMF.uniformOfFintype α).map asPair)) fuel ([],[]) st input =
      (PMF.uniformOfFintype ((Fin d → Bool) → α)).bind fun v =>
        fixedTableRun A n (slotFor d) (renderDepth g n d asPair asWord) v fuel st input := by
  classical
  rw [depthIter_eq_typed_lazyTable g A n d asPair asWord hWord fuel ([],[]) (fun _ => none) st input
    (by constructor <;> intro q h <;> rfl)]
  rw [lazyTable_eq_fixedTable]
  rfl

private theorem randomNode_word (n : ℕ) :
    (PMF.uniformOfFintype (Node n)).map nodeWord = AvgPHETH.uniformDist (n+1) := by
  let e : Node n ≃ (Fin (n+1) → Bool) := (stepSlotEquiv n).symm
  have h (p : Node n) : nodeWord p = List.ofFn (e p) := by
    symm
    change List.ofFn (Fin.lastCases p.2 p.1) = nodeWord p
    rw [List.ofFn_add]
    have hLeft (i : Fin n) : (i.castLE (Nat.le_add_right n 1) : Fin (n+1)) = i.castSucc := Fin.ext rfl
    have hRight : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext rfl
    simp only [hLeft,hRight,Fin.lastCases_castSucc,Fin.lastCases_last,List.ofFn_succ,List.ofFn_zero]
    rfl
  rw [show (nodeWord : Node n → Str) = List.ofFn ∘ e from funext h,← PMF.map_comp,map_uniform_equiv e]
  rfl

private theorem uniform_pair_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [uniform_prod_eq_bind,PMF.map_bind]
  have hc (v : α) : (PMF.uniformOfFintype β).map (fun _ => v) = PMF.pure v := PMF.map_const _ _
  simp only [PMF.map_comp,Function.comp_def,hc,PMF.bind_pure]

/-- Replacing a full depth by independent expansion pairs advances the
adaptive random-prefix hybrid by exactly one tree level. -/
theorem depthIter_uniform_eq_next_real (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n d fuel : ℕ) (st input : Str) :
    oracleIter A n (depthResponse g n d (fun _ => PMF.uniformOfFintype (ExpansionPair n))) fuel ([],[]) st input =
      oracleIter A n (depthResponse g n (d+1) (fun _ => (PMF.uniformOfFintype (Label n)).map (expPair g n)))
        fuel ([],[]) st input := by
  let asWord : ExpansionPair n → Str := nodeWord ∘ Prod.fst
  let asPair : Node n → ExpansionPair n := expPair g n ∘ Prod.fst
  have hWord : (PMF.uniformOfFintype (ExpansionPair n)).map asWord = AvgPHETH.uniformDist (n+1) := by
    dsimp only [asWord]
    rw [← PMF.map_comp,uniform_pair_fst,randomNode_word]
  have hPair : (PMF.uniformOfFintype (Node n)).map asPair =
      (PMF.uniformOfFintype (Label n)).map (expPair g n) := by
    dsimp only [asPair]
    rw [← PMF.map_comp,uniform_pair_fst]
  have a := depthIter_eq_fullTable g A n d id asWord hWord fuel st input
  have b := depthIter_eq_fullTable g A n (d+1) asPair nodeWord (randomNode_word n) fuel st input
  simp only [PMF.map_id] at a
  rw [hPair] at b
  rw [a,b,← map_uniform_equiv (pairNodeEquiv n d),PMF.bind_map]
  apply congrArg (PMF.bind (PMF.uniformOfFintype ((Fin d → Bool) → ExpansionPair n)))
  funext table
  exact fixedPairRun_eq_fixedNodeRun g A n d table fuel st input

end PPSLattice.UniformPRF

end FILE_GGMDepthMemo

section FILE_GGMDepthEndpoints

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

private noncomputable def fixedResponse (g : ExpansionFamily) (n : ℕ) (seed : Label n)
    (seen : Memo) (q : Str) : PMF (Memo × Str) := PMF.pure (seen,List.ofFn (PrefixFreeGGM.family g n seed q))

private theorem fixedRoot_depthIter (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n : ℕ) (draw : ℕ → PMF (ExpansionPair n)) (seed : Label n)
    (fuel : ℕ) (seen : Memo) (st input : Str) :
    oracleIter A n (depthResponse g n 0 draw) fuel ([( [],expPair g n seed)],seen) st input =
      oracleRun A n (fixedResponse g n seed) fuel seen st input := by
  induction fuel generalizing seen st input with
  | zero => rfl
  | succ fuel ih =>
    simp only [oracleIter,oracleRun]
    apply congrArg (PMF.bind (A.activate n st input))
    funext r
    cases decodeMove r.2 with
    | finish => rfl
    | query q =>
      simp only [depthResponse,Nat.not_lt_zero,if_false,List.take_zero,List.drop_zero,
        List.lookup_cons,BEq.rfl,PMF.pure_bind,fixedResponse,followPair_root]
      exact ih seen r.1 _

/-- At depth zero the memo expands only the one root seed; the result is the
exact joint adaptive real PRF experiment. -/
theorem depthGame_zero_eq_real (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n : ℕ) :
    depthGame g A n 0 0 = realGame (PrefixFreeGGM.family g) A n := by
  unfold depthGame realGame
  simp only [oracleIter,oracleRun]
  rw [PMF.bind_comm (PMF.uniformOfFintype (Label n)) (A.activate n [] [])]
  apply congrArg (PMF.bind (A.activate n [] []))
  funext r
  cases decodeMove r.2 with
  | finish => simp only [PMF.bind_const]
  | query q =>
    simp only [depthResponse,Nat.not_lt_zero,if_false,List.take_zero,List.drop_zero,
      List.lookup_nil,List.length_nil,thresholdDraw,PMF.bind_map,Function.comp_def,followPair_root,PMF.pure_bind]
    apply congrArg (PMF.bind (PMF.uniformOfFintype (Label n)))
    funext seed
    exact fixedRoot_depthIter g A n (thresholdDraw g n 0) seed _ [] r.1 _

private theorem support_bind_eq {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).2 ha,zero_mul,zero_mul]

/-- Above all supported query addresses, the depth game is the exact lazy
random-function experiment, including repeated adaptive queries. -/
theorem depthGame_eq_ideal_of_query_bound (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n d k : ℕ)
    (hBound : ∀ st input r, r ∈ (A.activate n st input).support → ∀ q,
      decodeMove r.2 = .query q → (BeyondDS.selfDelim q).length < d) :
    depthGame g A n d k = idealGame A n := by
  have hRun (fuel : ℕ) (memo : DepthMemo n) (st input : Str) :
      oracleIter A n (depthResponse g n d (thresholdDraw g n k)) fuel memo st input =
        oracleRun A n (randomResponse n) fuel memo.2 st input := by
    induction fuel generalizing memo st input with
    | zero => rfl
    | succ fuel ih =>
      simp only [oracleIter,oracleRun]
      apply support_bind_eq
      intro r hr
      cases hMove : decodeMove r.2 with
      | finish => rfl
      | query q =>
        simp only [depthResponse,if_pos (hBound st input r hr q hMove),PMF.bind_map,Function.comp_def]
        apply congrArg (PMF.bind (randomResponse n memo.2 q))
        funext o
        exact ih (memo.1,o.1) r.1 o.2
  exact hRun _ ([],[]) [] []

private theorem selfDelim_len (w : Str) : (BeyondDS.selfDelim w).length = 2*w.length+2 := by
  have doubled (w : Str) : (w.flatMap fun b => [b,b]).length = 2*w.length := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  simp [BeyondDS.selfDelim,doubled]

private theorem untupField_aux {cur w word : Str} (h : word ∈ BeyondDS.untupAux cur w) :
    word.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [BeyondDS.untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [BeyondDS.untupAux] at h
    | cons c rem =>
      rw [BeyondDS.untupAux] at h
      split at h
      · have t := untupField_aux h
        simp only [List.length_cons] at t ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | h
          · simp
          · have t := untupField_aux h
            simp only [List.length_nil,List.length_cons] at t ⊢
            omega
        · have t := untupField_aux h
          simp only [List.length_cons] at t ⊢
          omega
termination_by w.length

private theorem untupField_len (w : Str) (i : ℕ) : ((BeyondDS.untup w).getD i []).length ≤ w.length := by
  by_cases hi : i < (BeyondDS.untup w).length
  · rw [List.getD_eq_getElem _ _ hi]
    simpa only [List.length_nil,Nat.zero_add] using untupField_aux (cur := []) (w := w) (List.getElem_mem hi)
  · simp [Nat.le_of_not_lt hi]

/-- The public polynomial activation cap bounds every actual encoded query. -/
theorem queryBound_le_depth (A : RestrictedDec.Adversary) (n d : ℕ)
    (hd : 2*A.p.eval n+3 ≤ d) : ∀ st input r, r ∈ (A.activate n st input).support → ∀ q,
      decodeMove r.2 = .query q → (BeyondDS.selfDelim q).length < d := by
  intro state input r hr q hq
  have hrLen : r.2.length ≤ A.p.eval n := by
    unfold RestrictedDec.Adversary.activate at hr
    obtain ⟨coins,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact List.length_take_le _ _
  unfold decodeMove at hq
  dsimp only at hq
  split at hq
  · cases hq
    rw [selfDelim_len]
    have hl := (untupField_len r.2 1).trans hrLen
    omega
  · contradiction

/-- This explicit depth already gives the ideal uniform random function. -/
theorem depthGame_large_eq_ideal (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n k : ℕ) :
    depthGame g A n (2*(A.p.eval n)+3) k = idealGame A n :=
  depthGame_eq_ideal_of_query_bound g A _ _ _ (queryBound_le_depth A n _ le_rfl)

end PPSLattice.UniformPRF

end FILE_GGMDepthEndpoints

section FILE_GGMAdjacent

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

private theorem depthResponse_length_bounds (g : ExpansionFamily) (n d : ℕ)
    (draw : ℕ → PMF (ExpansionPair n)) (m : DepthMemo n) (q : Str)
    (o : DepthMemo n × Str) (ho : o ∈ (depthResponse g n d draw m q).support) :
    m.1.length ≤ o.1.1.length ∧ o.1.1.length ≤ m.1.length+1 := by
  unfold depthResponse at ho
  dsimp only at ho
  split at ho
  · obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
    exact ⟨le_rfl,Nat.le_succ _⟩
  · split at ho
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
      exact ⟨le_rfl,Nat.le_succ _⟩
    · obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
      exact ⟨Nat.le_succ _,le_rfl⟩

private theorem adj_bind_eq_on_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).2 ha,zero_mul,zero_mul]

private theorem depthIter_draw_congr (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n d : ℕ) (draw draw' : ℕ → PMF (ExpansionPair n)) (fuel : ℕ) (m : DepthMemo n) (st input : Str)
    (h : ∀ k, m.1.length ≤ k → k < m.1.length + fuel → draw k = draw' k) :
    oracleIter A n (depthResponse g n d draw) fuel m st input =
      oracleIter A n (depthResponse g n d draw') fuel m st input := by
  induction fuel generalizing m st input with
  | zero => rfl
  | succ fuel ih =>
    simp only [oracleIter]
    apply congrArg (PMF.bind (A.activate n st input))
    funext r
    cases decodeMove r.2 with
    | finish => rfl
    | query q =>
      dsimp only
      have hDraw := h m.1.length le_rfl (by omega)
      have hResp : depthResponse g n d draw m q = depthResponse g n d draw' m q := by
        simp only [depthResponse,hDraw]
      rw [← hResp]
      apply adj_bind_eq_on_support
      intro o ho
      exact ih o.1 r.1 o.2 (fun k hl hh =>
        let b := depthResponse_length_bounds g n d draw m q o ho
        h k (b.1.trans hl) (by omega))

/-- After at least one available switch slot per activation, the current
depth has entirely random pairs and the next depth has entirely real pairs. -/
theorem depthGame_finish_depth (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n d k : ℕ)
    (hK : A.p.eval n+1 ≤ k) : depthGame g A n d k = depthGame g A n (d+1) 0 := by
  unfold depthGame
  have h1 : oracleIter A n (depthResponse g n d (thresholdDraw g n k)) (A.p.eval n+1) ([],[]) [] [] =
      oracleIter A n (depthResponse g n d (fun _ => PMF.uniformOfFintype (ExpansionPair n))) (A.p.eval n+1) ([],[]) [] [] := by
    apply depthIter_draw_congr
    intro j _ hj
    have hj' : j < A.p.eval n+1 := by simpa only [List.length_nil,zero_add] using hj
    have h : j < k := hj'.trans_le hK
    simp only [thresholdDraw,if_pos h]
  rw [h1,depthIter_uniform_eq_next_real]
  rfl

/-- With a supplied expansion challenge the reduction responds to the
chosen-input experiment by switching exactly one newly visited prefix. -/
noncomputable def testExpansion (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n d k : ℕ) (p : ExpansionPair n) : PMF Bool :=
  oracleIter A n (depthResponse g n d (injectExpansion (thresholdDraw g n k) k (PMF.pure p)))
    (A.p.eval n+1) ([],[]) [] []

/-- For a fixed depth and chronological prefix, the two challenge laws give
the two exact adjacent adaptive games. -/
theorem testExpansion_endpoints (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n d k : ℕ) :
    (((PMF.uniformOfFintype (Label n)).map (expPair g n)).bind (testExpansion g A n d k) = depthGame g A n d k) ∧
    ((PMF.uniformOfFintype (ExpansionPair n)).bind (testExpansion g A n d k) = depthGame g A n d (k+1)) := by
  constructor
  · unfold testExpansion depthGame
    rw [← depthGame_hoist_expansion]
    have h : injectExpansion (thresholdDraw g n k) k ((PMF.uniformOfFintype (Label n)).map (expPair g n)) =
        thresholdDraw g n k := by
      funext j
      by_cases hj : j = k
      · subst j
        simp [injectExpansion,thresholdDraw]
      · simp [injectExpansion,hj]
    rw [h]
  · unfold testExpansion depthGame
    rw [← depthGame_hoist_expansion]
    have h : injectExpansion (thresholdDraw g n k) k (PMF.uniformOfFintype (ExpansionPair n)) =
        thresholdDraw g n (k+1) := by
      funext j
      by_cases hj : j = k
      · subst j
        simp [injectExpansion,thresholdDraw]
      · have he : j < k+1 ↔ j < k := by omega
        simp [injectExpansion,thresholdDraw,hj,he]
    rw [h]

end PPSLattice.UniformPRF

end FILE_GGMAdjacent

section FILE_GGMAverage

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

/-- Select one depth and one chronological switch by independent fair indices.
Extra depths and switches are permitted and simply contribute zero gap. -/
noncomputable def averageExpansion (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n depthBits switchBits : ℕ) (law : PMF (ExpansionPair n)) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2^depthBits))).bind fun d =>
    (PMF.uniformOfFintype (Fin (2^switchBits))).bind fun k =>
      law.bind (testExpansion g A n d.val k.val)

private theorem sum_telescope (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (f j-f (j+1))) = f 0-f m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih]; ring

/-- The signed adaptive GGM endpoint gap is exactly the one-challenge gap
multiplied by the number of possible depth and switch indices. -/
theorem averageExpansion_gap (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n depthBits switchBits : ℕ) (hd : 2*A.p.eval n+3 ≤ 2^depthBits)
    (hk : A.p.eval n+1 ≤ 2^switchBits) :
    let real := (PMF.uniformOfFintype (Label n)).map (expPair g n)
    let ideal := PMF.uniformOfFintype (ExpansionPair n)
    (((averageExpansion g A n depthBits switchBits real) true).toReal -
      ((averageExpansion g A n depthBits switchBits ideal) true).toReal) =
      (((realGame (PrefixFreeGGM.family g) A n) true).toReal - ((idealGame A n) true).toReal) /
        (((2^depthBits : ℕ) : ℝ) * ((2^switchBits : ℕ) : ℝ)) := by
  dsimp only
  let f (d k : ℕ) := ((depthGame g A n d k) true).toReal
  let R := ((2^depthBits : ℕ) : ℝ)
  let S := ((2^switchBits : ℕ) : ℝ)
  have hR (d k : ℕ) := (testExpansion_endpoints g A n d k).1
  have hI (d k : ℕ) := (testExpansion_endpoints g A n d k).2
  simp only [averageExpansion,PPSLattice.HILLBridge.uniformFin_bind_mass,hR,hI]
  change ((∑ d : Fin (2^depthBits), (∑ k : Fin (2^switchBits), f d.val k.val) / S) / R -
    (∑ d : Fin (2^depthBits), (∑ k : Fin (2^switchBits), f d.val (k.val+1)) / S) / R) = _
  rw [← sub_div,← Finset.sum_sub_distrib]
  have hInner (d : Fin (2^depthBits)) :
      (∑ k : Fin (2^switchBits), f d.val k.val) / S - (∑ k : Fin (2^switchBits), f d.val (k.val+1)) / S =
        (f d.val 0-f (d.val+1) 0)/S := by
    rw [← sub_div,← Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range (fun k => f d.val k-f d.val (k+1)),sum_telescope]
    rw [show f d.val (2^switchBits) = f (d.val+1) 0 from
      congrArg (fun p : PMF Bool => (p true).toReal) (depthGame_finish_depth g A n d.val _ hk)]
  simp_rw [hInner, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun d => f d 0-f (d+1) 0),sum_telescope]
  have hFirst : f 0 0 = ((realGame (PrefixFreeGGM.family g) A n) true).toReal :=
    congrArg (fun p : PMF Bool => (p true).toReal) (depthGame_zero_eq_real g A n)
  have hLast : f (2^depthBits) 0 = ((idealGame A n) true).toReal := by
    unfold f
    congr 2
    apply depthGame_eq_ideal_of_query_bound
    exact queryBound_le_depth A n _ hd
  rw [hFirst,hLast]
  simp only [mul_inv_rev]
  ring

end PPSLattice.UniformPRF

end FILE_GGMAverage

section FILE_GGMLoss

open QAlgorithms.Complexity Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

def depthBits (A : RestrictedDec.Adversary) (n : ℕ) : ℕ := (2*A.p.eval n+3).size

def switchBits (A : RestrictedDec.Adversary) (n : ℕ) : ℕ := (A.p.eval n+1).size

def averageLoss (A : RestrictedDec.Adversary) (n : ℕ) : ℕ :=
  2^(depthBits A n)*2^(switchBits A n)

theorem averageLoss_polyBounded (A : RestrictedDec.Adversary) :
    NoisyOWMPC.PolyBounded (averageLoss A) := by
  let B : ℕ[X] := (2*(2*A.p+4))*(2*(A.p+2))
  obtain ⟨d,hd⟩ := EncodedSize.uniformPowBound_of_polynomial B (fun n : ℕ => n)
    (fun n => B.eval n) (fun n => n+2) 1 (fun _ => by omega) (fun _ => by simp) (fun _ => le_rfl)
  refine ⟨d, fun n => le_trans ?_ (hd n)⟩
  have h₁ := PPSLattice.HILLBridge.two_pow_size_le (2*A.p.eval n+3)
  have h₂ := PPSLattice.HILLBridge.two_pow_size_le (A.p.eval n+1)
  simpa [B, averageLoss, depthBits, switchBits, Nat.add_assoc] using Nat.mul_le_mul h₁ h₂

noncomputable def averageAdvantage (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n : ℕ) : ℝ :=
  |((averageExpansion g A n (depthBits A n) (switchBits A n)
    ((PMF.uniformOfFintype (Label n)).map (expPair g n))) true).toReal -
    ((averageExpansion g A n (depthBits A n) (switchBits A n)
      (PMF.uniformOfFintype (ExpansionPair n))) true).toReal|

/-- A single uniform averaged replay suffices. The total loss across adaptive
queries and depth levels is polynomial, including the dyadic padding. -/
theorem negligible_of_average (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (h : NoisyOWMPC.Negligible (averageAdvantage g A)) :
    NoisyOWMPC.Negligible fun n =>
      |((realGame (PrefixFreeGGM.family g) A n) true).toReal-((idealGame A n) true).toReal| := by
  have he := PPSLattice.HybridAverages.negligible_mul_of_polyBounded (averageLoss_polyBounded A) h
  convert he using 2 with n
  have hr := averageExpansion_gap g A n (depthBits A n) (switchBits A n)
    (Nat.lt_size_self (2*A.p.eval n+3)).le (Nat.lt_size_self (A.p.eval n+1)).le
  simp only [averageAdvantage, hr, abs_div]
  have hp : 0 < (2^(depthBits A n) : ℕ) * 2^(switchBits A n) := by positivity
  simp only [averageLoss, Nat.cast_mul, abs_of_nonneg (show
    0 ≤ ((2^depthBits A n : ℕ) : ℝ) * ((2^switchBits A n : ℕ) : ℝ) by positivity)]
  field_simp

end PPSLattice.UniformPRF

end FILE_GGMLoss

section FILE_GGMRawFollower

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

theorem expansion_ofFn (g : ExpansionFamily) (n : ℕ) (s : Label n) :
    expansionWord g (List.ofFn s) = nodeWord (g n s false) ++ nodeWord (g n s true) := by
  let emit (k : ℕ) (w : Str) :=
    nodeWord (g k (readLabel k w) false) ++ nodeWord (g k (readLabel k w) true)
  change emit (List.ofFn s).length (List.ofFn s) = _
  rw [List.length_ofFn]
  have hs : readLabel n (List.ofFn s) = s := by
    simpa only [List.append_nil] using readLabel_ofFn_append s []
  simp only [emit,hs]

private def rawStep (M : Str → Str) (p : Str × Bool) : Str :=
  let both := M p.1
  let n := p.1.length
  (if p.2 then both.drop (n+1) else both).take n

private theorem poly_rawStep (M : Str → Str) (hm : Poly M) : Poly (rawStep M) := by
  unfold rawStep
  have hboth : Poly (fun p : Str × Bool => M p.1) := Poly.comp hm Poly.fst
  have hlen : Poly (fun p : Str × Bool => p.1.length) := Poly.comp Poly.list_length Poly.fst
  have hlen' : Poly (fun p : Str × Bool => p.1.length+1) :=
    Poly.comp (f := fun z : ℕ × ℕ => z.1+z.2) Poly.nat_add (Poly.pair hlen (OAI.MetricKMedian.Binary.Automatic.Poly.const 1))
  have htail := Poly.comp poly_drop (Poly.pair hboth hlen')
  exact Poly.comp poly_take (Poly.pair (Poly.ite Poly.snd htail hboth) hlen)

private theorem rawStep_exact (g : ExpansionFamily) (n : ℕ) (s : Label n) (dir : Bool) :
    rawStep (expansionWord g) (List.ofFn s,dir) = List.ofFn (g n s dir).1 := by
  let L := g n s false
  let R := g n s true
  have hl : (nodeWord L).length = n+1 := by simp [nodeWord]
  have hr : (nodeWord R).length = n+1 := by simp [nodeWord]
  have hfirst (p : Node n) (tail : Str) : (nodeWord p ++ tail).take n = List.ofFn p.1 := by
    change ((List.ofFn p.1 ++ [p.2]) ++ tail).take n = _
    rw [List.append_assoc]
    exact (congrArg (fun m => (List.ofFn p.1 ++ ([p.2] ++ tail)).take m)
      (show n = (List.ofFn p.1).length by simp)).trans List.take_left
  unfold rawStep
  dsimp only
  rw [expansion_ofFn]
  simp only [List.length_ofFn]
  change (if dir then (nodeWord L ++ nodeWord R).drop (n+1) else nodeWord L ++ nodeWord R).take n = _
  cases dir
  · exact hfirst L (nodeWord R)
  · have hdrop : (nodeWord L ++ nodeWord R).drop (n+1) = nodeWord R := hl ▸ List.drop_left
    simp only [if_true,hdrop]
    simpa only [List.append_nil] using hfirst R []

private theorem poly_rawFollow (M : Str → Str) (hM : Poly M) :
    Poly (fun p : Str × Str => p.1.foldl (fun s b => rawStep M (s,b)) p.2) := by
  have hstep : ∀ s : Str, ∀ b : Bool,
      (enc (rawStep M (s,b))).length ≤ (enc s).length + 0*(2*(enc b).length+1) := by
    intro s b
    change (encodeList encodeBool (rawStep M (s,b))).length ≤ (encodeList encodeBool s).length + _
    rw [BooleanLists.length,BooleanLists.length]
    have h : (rawStep M (s,b)).length ≤ s.length := by simp [rawStep]
    omega
  exact ⟨(poly_rawStep M hM).program.listFoldLinear false 0 hstep⟩

private theorem rawFollow_exact (g : ExpansionFamily) (n : ℕ) (s : Label n) (path : Str) :
    path.foldl (fun acc dir => rawStep (expansionWord g) (acc,dir)) (List.ofFn s) =
      List.ofFn (PrefixFreeGGM.follow g n s path) := by
  induction path generalizing s with
  | nil => rfl
  | cons h tail ih =>
    rw [List.foldl_cons,rawStep_exact,ih]
    rfl


def packExpansion {n : ℕ} (p : ExpansionPair n) : Str := nodeWord p.1 ++ nodeWord p.2

/-- The native replay stores one complete expansion per visited prefix. It
processes the remaining path without an oracle at the deeper levels. -/
def followRawPair (M : Str → Str) (n : ℕ) (word path : Str) : Str :=
  match path with
  | [] => word.take (n+1)
  | b::bs =>
    let seed := (if b then word.drop (n+1) else word).take n
    (M (bs.foldl (fun x t => rawStep M (x,t)) seed)).take (n+1)

private theorem selectPackedNode {n : ℕ} (p : ExpansionPair n) (b : Bool) :
    (if b then (packExpansion p).drop (n+1) else packExpansion p).take n =
      List.ofFn (if b then p.2 else p.1).1 := by
  have hfirst (v : Node n) (tail : Str) : (nodeWord v ++ tail).take n = List.ofFn v.1 := by
    change ((List.ofFn v.1 ++ [v.2]) ++ tail).take n = _
    rw [List.append_assoc]
    exact List.take_left' List.length_ofFn
  cases b
  · exact hfirst p.1 (nodeWord p.2)
  · have hL : (nodeWord p.1).length = n+1 := by simp [nodeWord]
    simp only [packExpansion,if_true,List.drop_left' hL]
    simpa only [List.append_nil] using hfirst p.2 []

theorem followRawPair_exact (g : ExpansionFamily) (n : ℕ) (p : ExpansionPair n) (path : Str) :
    followRawPair (expansionWord g) n (packExpansion p) path = followPair g n p path := by
  have hHead (l r : Node n) : (nodeWord l ++ nodeWord r).take (n+1) = nodeWord l :=
    List.take_left' (by simp [nodeWord])
  cases path with
  | nil => exact hHead _ _
  | cons b bs =>
    simp only [followPair,followRawPair, selectPackedNode,rawFollow_exact,expansion_ofFn,hHead]

theorem poly_followRawPair (M : Str → Str) (hM : Poly M) :
    Poly (fun a : ℕ × Str × Str => followRawPair M a.1 a.2.1 a.2.2) := by
  let n₁ (a : ℕ × Str × Str) := a.1 + 1
  let empty (a : ℕ × Str × Str) := a.2.2.isEmpty
  let b (a : ℕ × Str × Str) := a.2.2.headD false
  let path (a : ℕ × Str × Str) := a.2.2.drop 1
  let word (a : ℕ × Str × Str) := a.2.1
  have hn : Poly n₁ := by unfold n₁; fun_prop
  have hw : Poly word := by unfold word; fun_prop
  have tail : Poly (fun a : ℕ × Str × Str => a.2.2) := by fun_prop
  have hEmpty : Poly empty := Poly.comp Poly.list_empty tail
  have hb : Poly b := ⟨(Poly.list_getD_comp false tail (Automatic.Poly.const 0)).program.congr _
    (fun a => by unfold b; cases a.2.2 <;> rfl)⟩
  have hPath : Poly path := Poly.comp (f := fun w : Str × ℕ => w.1.drop w.2) poly_drop
    (Poly.pair tail (Automatic.Poly.const 1))
  have hTail := Poly.comp poly_drop (Poly.pair hw hn)
  have hSeed := Poly.comp poly_take (Poly.pair (Poly.ite hb hTail hw) (Poly.fst (α:=ℕ) (β:=Str×Str)))
  have hLeaf := Poly.comp (poly_rawFollow M hM) (Poly.pair hPath hSeed)
  have hDone := Poly.comp poly_take (Poly.pair (Poly.comp hM hLeaf) hn)
  have hWhole := Poly.ite hEmpty (Poly.comp poly_take (Poly.pair hw hn)) hDone
  exact ⟨hWhole.program.congr _ (fun a => by
    rcases a with ⟨n,w,p⟩
    cases p <;> rfl)⟩

end PPSLattice.UniformPRF

end FILE_GGMRawFollower

section FILE_GGMRawMemo

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace PPSLattice.UniformPRF

private def bitPairEq (p : Bool × Bool) : Bool := if p.1 then p.2 else !p.2

private theorem bitPairEq_eq (p : Bool × Bool) : bitPairEq p = decide (p.1 = p.2) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private def agreeStep (z : Bool × (Bool × Bool)) : Bool := z.1 && bitPairEq z.2

private theorem agreeStep_poly : Poly agreeStep := by
  have hb : Poly bitPairEq := Poly.ite Poly.fst Poly.snd (Poly.comp Poly.bool_not Poly.snd)
  unfold agreeStep
  exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and
    (Poly.pair Poly.fst (Poly.comp (f := bitPairEq) hb Poly.snd))

private def agree (ps : List (Bool × Bool)) : Bool := ps.foldl (fun a p => agreeStep (a,p)) true

private theorem agree_poly : Poly agree := by
  let fold := agreeStep_poly.program.listFoldLinear ((false,false) : Bool × Bool) 0 (fun a p => by
    change (encodeBool (agreeStep (a,p))).length ≤ (encodeBool a).length + _
    simp [encodeBool])
  have start : Poly (fun ps : List (Bool × Bool) => (ps,true)) := by fun_prop
  exact ⟨start.program.comp fold⟩

private theorem agree_eq_all (ps : List (Bool × Bool)) (b : Bool) :
    ps.foldl (fun a p => agreeStep (a,p)) b = (b && ps.all bitPairEq) := by
  induction ps generalizing b with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,ih]
    simp only [agreeStep,List.all_cons,Bool.and_assoc]

private theorem allZip_eq {x y : Str} (h : x.length = y.length) :
    (x.zip y).all bitPairEq = decide (x = y) := by
  induction x generalizing y with
  | nil =>
    have : y = [] := by simpa using h.symm
    subst y
    rfl
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have he : x.length = y.length := by simpa using h
      simp [bitPairEq_eq,ih he]

/-- Exact equality of bit strings with a native polynomial-time program. -/
def nativeBitEquality (p : Str × Str) : Bool :=
  decide (p.1.length = p.2.length) && agree (p.1.zip p.2)

theorem nativeBitEquality_eq (x y : Str) : nativeBitEquality (x,y) = decide (x = y) := by
  unfold nativeBitEquality agree
  rw [agree_eq_all]
  by_cases hl : x.length = y.length
  · simp [hl,allZip_eq hl]
  · have hn : x ≠ y := fun he => hl (congrArg List.length he)
    simp [hl,hn]

theorem nativeBitEquality_poly : Poly nativeBitEquality := by
  have hLen : Poly (fun p : Str × Str => decide (p.1.length = p.2.length)) := by fun_prop
  unfold nativeBitEquality
  exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and
    (Poly.pair hLen (Poly.comp (f := agree) agree_poly Poly.list_zip))


/-- The first entry with an exact address match, with a validity flag to
distinguish absent entries from a stored empty word. -/
def findMemo (seen : Memo) (q : Str) : Bool × Str :=
  let entries := seen.filter (fun p => nativeBitEquality (q,p.1))
  (!entries.isEmpty,(entries.headD ([],[])).2)

private def revealMemo : Option Str → Bool × Str
  | none => (false,[])
  | some w => (true,w)

private theorem findMemo_cons (e : Str × Str) (seen : Memo) (q : Str) :
    findMemo (e::seen) q = if q = e.1 then (true,e.2) else findMemo seen q := by
  unfold findMemo
  by_cases h : q = e.1 <;> simp [h,nativeBitEquality_eq]

theorem findMemo_exact (seen : Memo) (q : Str) : findMemo seen q = revealMemo (seen.lookup q) := by
  induction seen with
  | nil => rfl
  | cons e seen ih =>
    rw [findMemo_cons,ih]
    by_cases h : q = e.1
    · simp [List.lookup,h,revealMemo]
    · simp [List.lookup,h,revealMemo,beq_eq_false_iff_ne.mpr h]

theorem findMemo_some (seen : Memo) (q w : Str) (h : seen.lookup q = some w) :
    findMemo seen q = (true,w) := by rw [findMemo_exact,h]; rfl

theorem findMemo_none (seen : Memo) (q : Str) (h : seen.lookup q = none) :
    findMemo seen q = (false,[]) := by rw [findMemo_exact,h]; rfl

theorem poly_findMemo : Poly (fun a : Memo × Str => findMemo a.1 a.2) := by
  let entries (a : Memo × Str) := a.1.filter (fun p => nativeBitEquality (a.2,p.1))
  have eq : Poly (fun a : (Memo × Str) × (Str × Str) => nativeBitEquality (a.1.2,a.2.1)) :=
    Poly.comp nativeBitEquality_poly (by fun_prop)
  have hEntries : Poly entries := Poly.list_filter
    (f := fun (a : Memo × Str) (p : Str × Str) => nativeBitEquality (a.2,p.1)) eq Poly.fst
  have hEmpty := Poly.comp Poly.bool_not (Poly.comp Poly.list_empty hEntries)
  have hVal := Poly.comp (Poly.snd (α:=Str) (β:=Str)) (Poly.list_getD_comp ([],[]) hEntries (Automatic.Poly.const 0))
  exact ⟨(Poly.pair hEmpty hVal).program.congr _ (fun a => by
    unfold findMemo
    change (!((entries a).isEmpty),((entries a)[0]?.getD ([],[])).2) =
      (!((entries a).isEmpty),((entries a).headD ([],[])).2)
    cases entries a <;> rfl)⟩

end PPSLattice.UniformPRF

end FILE_GGMRawMemo

section FILE_GGMRawResponse

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

abbrev RawDepthMemo := Memo × Memo

def packDepthMemo {n : ℕ} (m : DepthMemo n) : RawDepthMemo :=
  (m.1.map fun p => (p.1,packExpansion p.2),m.2)

def packDepthReply {n : ℕ} (r : DepthMemo n × Str) : RawDepthMemo × Str :=
  (packDepthMemo r.1,r.2)

private def rawShort (m : RawDepthMemo) (q short : Str) : RawDepthMemo × Str :=
  let seen := findMemo m.2 q
  if seen.1 then (m,seen.2) else ((m.1,(q,short)::m.2),short)

private def rawLong (M : Str → Str) (n d : ℕ) (m : RawDepthMemo) (path fresh : Str) :
    RawDepthMemo × Str :=
  let address := path.take d
  let seen := findMemo m.1 address
  let suffix := path.drop d
  if seen.1 then (m,followRawPair M n seen.2 suffix)
  else (((address,fresh)::m.1,m.2),followRawPair M n fresh suffix)

/-- One native chosen-input oracle response. A fresh long address receives the
external expansion only at the designated chronological slot. -/
def rawDepthResponse (M : Str → Str) (n d k : ℕ) (challenge : Str)
    (m : RawDepthMemo) (q coin : Str) : RawDepthMemo × Str :=
  let path := BeyondDS.selfDelim q
  if path.length < d then rawShort m q (coin.take (n+1))
  else
    let fresh := if m.1.length = k then challenge
      else if m.1.length < k then coin.take (2*(n+1)) else M (coin.take n)
    rawLong M n d m path fresh

private theorem mapped_lookup {α β : Type} (f : α → β) (m : List (Str × α)) (q : Str) :
    ((m.map fun p => (p.1,f p.2)).lookup q) = (m.lookup q).map f := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨x,w⟩ := e
    simp only [List.map_cons,List.lookup]
    cases hx : q == x
    · exact ih
    · rfl

private theorem rawShort_exact {n : ℕ} (m : DepthMemo n) (q short : Str) :
    rawShort (packDepthMemo m) q short = packDepthReply
      (match m.2.lookup q with | some w => (m,w) | none => ((m.1,(q,short)::m.2),short)) := by
  unfold rawShort
  change (if (findMemo m.2 q).1 then (packDepthMemo m,(findMemo m.2 q).2)
    else ((packDepthMemo m |>.1,(q,short)::m.2),short)) = _
  cases h : m.2.lookup q with
  | none => rw [findMemo_none _ _ h]; rfl
  | some w => rw [findMemo_some _ _ _ h]; rfl

private theorem rawLong_exact (g : ExpansionFamily) (n d : ℕ) (m : DepthMemo n)
    (path : Str) (fresh : ExpansionPair n) :
    rawLong (expansionWord g) n d (packDepthMemo m) path (packExpansion fresh) =
    packDepthReply (match m.1.lookup (path.take d) with
      | some p => (m,followPair g n p (path.drop d))
      | none => (((path.take d,fresh)::m.1,m.2),followPair g n fresh (path.drop d))) := by
  unfold rawLong
  dsimp only
  have hx := mapped_lookup (@packExpansion n) m.1 (path.take d)
  change (packDepthMemo m).1.lookup (path.take d) = _ at hx
  cases h : m.1.lookup (path.take d) with
  | none =>
    simp only [h,Option.map_none] at hx
    rw [findMemo_none _ _ hx]
    simp only [Bool.false_eq_true,if_false,followRawPair_exact,packDepthReply,packDepthMemo,List.map_cons]
  | some p =>
    simp only [h,Option.map_some] at hx
    rw [findMemo_some _ _ _ hx]
    simp only [if_true,followRawPair_exact,packDepthReply]

theorem packExpansion_real (g : ExpansionFamily) (n : ℕ) :
    ((PMF.uniformOfFintype (Label n)).map (expPair g n)).map packExpansion =
      (AvgPHETH.uniformDist n).map (expansionWord g) := by
  rw [PMF.map_comp]
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  congr 1
  funext seed
  exact (expansion_ofFn g n seed).symm

theorem packExpansion_uniform (n : ℕ) :
    (PMF.uniformOfFintype (ExpansionPair n)).map packExpansion = AvgPHETH.uniformDist (2*(n+1)) := by
  rw [← PPSLattice.UniformCoins.prod,PMF.map_bind]
  have hNode (p : PMF Str) : ((PMF.uniformOfFintype (Node n)).map nodeWord).bind
      (fun x => p.map (x ++ ·)) =
      (PMF.uniformOfFintype (Node n)).bind (fun x => p.map (nodeWord x ++ ·)) := PMF.bind_map _ _ _
  have hUniform : (PMF.uniformOfFintype (Node n)).map nodeWord = AvgPHETH.uniformDist (n+1) := by
    have he (x : Node n) : nodeWord x = List.ofFn ((stepSlotEquiv n).symm x) := by
      symm
      change List.ofFn (Fin.lastCases x.2 x.1) = _
      rw [List.ofFn_add]
      have hl (i : Fin n) : (i.castLE (Nat.le_add_right n 1) : Fin (n+1)) = i.castSucc := Fin.ext rfl
      have hr : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext rfl
      simp only [hl,Fin.lastCases_castSucc,List.ofFn_succ,List.ofFn_zero,hr,Fin.lastCases_last]
      rfl
    rw [show (nodeWord : Node n → Str) = List.ofFn ∘ (stepSlotEquiv n).symm from funext he,
      ← PMF.map_comp,PPSLattice.UniformCoins.map_equiv]
    rfl
  have hWrap (a : Node n) :
      (PMF.uniformOfFintype (Node n)).map (fun b => packExpansion (a,b)) =
      (AvgPHETH.uniformDist (n+1)).map (nodeWord a ++ ·) := by
    rw [← hUniform, PMF.map_comp]
    rfl
  simp only [PMF.map_comp,Function.comp_def,hWrap]
  rw [← hNode, hUniform, uniformDist_bind_append, two_mul]

/-- One bounded fair tape implements the exact hybrid response, including
both memo lookups and all three possible expansion sources. -/
theorem rawDepthResponse_law (g : ExpansionFamily) (n d k : ℕ) (p : ExpansionPair n)
    (m : DepthMemo n) (q : Str) :
    (AvgPHETH.uniformDist (2*(n+1))).map (rawDepthResponse (expansionWord g) n d k (packExpansion p) (packDepthMemo m) q) =
      (depthResponse g n d (injectExpansion (thresholdDraw g n k) k (PMF.pure p)) m q).map packDepthReply := by
  unfold rawDepthResponse depthResponse
  dsimp only
  by_cases hs : (BeyondDS.selfDelim q).length < d
  · simp only [if_pos hs,randomResponse,PMF.map_comp,Function.comp_def,rawShort_exact]
    simp only [← HILLBridge.uniformDist_take (B := 2*(n+1)) (k := n+1) (by omega),
      PMF.map_comp,Function.comp_def]
    cases m.2.lookup q with
    | none => rw [PMF.map_comp]; rfl
    | some word =>
      change (AvgPHETH.uniformDist (2*(n+1))).map (Function.const Str (packDepthReply (m,word))) = _
      rw [PMF.map_const]
      simp only [PMF.pure_map]
  · simp only [if_neg hs]
    let f := rawLong (expansionWord g) n d (packDepthMemo m) (BeyondDS.selfDelim q)
    let j := m.1.length
    let Q := injectExpansion (thresholdDraw g n k) k (PMF.pure p) j
    have hJ : (packDepthMemo m).1.length = j := List.length_map _
    have hWord : (AvgPHETH.uniformDist (2*(n+1))).map
        (fun coin => if j = k then packExpansion p
          else if j < k then coin.take (2*(n+1)) else expansionWord g (coin.take n)) =
        Q.map packExpansion := by
      by_cases he : j = k
      · simp only [he,if_true,Q,injectExpansion,PMF.pure_map]
        exact PMF.map_const _ _
      · by_cases hl : j < k
        · simp only [if_neg he,if_pos hl,Q,injectExpansion,thresholdDraw,packExpansion_uniform]
          exact HILLBridge.uniformDist_take le_rfl
        · simp only [if_neg he,if_neg hl,Q,injectExpansion,thresholdDraw,packExpansion_real]
          change (AvgPHETH.uniformDist (2*(n+1))).map (expansionWord g ∘ List.take n) = _
          rw [← PMF.map_comp, HILLBridge.uniformDist_take (B := 2*(n+1)) (k := n) (by omega)]
    rw [hJ]
    change (AvgPHETH.uniformDist (2*(n+1))).map (f ∘ _) = _
    rw [← PMF.map_comp,hWord,PMF.map_comp]
    simp only [f,Function.comp_def,rawLong_exact]
    cases m.1.lookup ((BeyondDS.selfDelim q).take d) with
    | none => rw [PMF.map_comp]; rfl
    | some p =>
      change Q.map (Function.const (ExpansionPair n) (packDepthReply (m,followPair g n p ((BeyondDS.selfDelim q).drop d)))) = _
      rw [PMF.map_const]
      exact (PMF.pure_map _ _).symm

end PPSLattice.UniformPRF

namespace PPSLattice.UniformPRF

open GarbRows

theorem poly_selfDelim_ggm : Poly BeyondDS.selfDelim := by
  have h := Poly.comp poly_tup (show Poly (fun q : Str => [q]) by fun_prop)
  simpa [BeyondDS.tup] using h

private theorem rawShort_poly :
    Poly (fun x : RawDepthMemo × Str × Str => rawShort x.1 x.2.1 x.2.2) := by
  unfold rawShort
  dsimp only
  have h := Poly.comp poly_findMemo
    (show Poly (fun x : RawDepthMemo × Str × Str => (x.1.2,x.2.1)) by fun_prop)
  have hb := Poly.comp Poly.fst h
  have hw := Poly.comp Poly.snd h
  exact Poly.ite hb (Poly.pair (by fun_prop) hw) (by fun_prop)

private theorem rawLong_poly (M : Str → Str) (hM : Poly M) :
    Poly (fun x : ℕ × ℕ × RawDepthMemo × Str × Str => rawLong M x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let ξ := ℕ × ℕ × RawDepthMemo × Str × Str
  let n (x : ℕ × ℕ × RawDepthMemo × Str × Str) := x.1
  let d (x : ℕ × ℕ × RawDepthMemo × Str × Str) := x.2.1
  let m (x : ℕ × ℕ × RawDepthMemo × Str × Str) := x.2.2.1
  let path (x : ℕ × ℕ × RawDepthMemo × Str × Str) := x.2.2.2.1
  let fresh (x : ℕ × ℕ × RawDepthMemo × Str × Str) := x.2.2.2.2
  let addr (x : ξ) := (path x).take (d x)
  let suffix (x : ξ) := (path x).drop (d x)
  let found (x : ξ) := findMemo (m x).1 (addr x)
  change Poly (fun x : ξ => if (found x).1
    then (m x,followRawPair M (n x) (found x).2 (suffix x))
    else (((addr x,fresh x)::(m x).1,(m x).2),followRawPair M (n x) (fresh x) (suffix x)))
  have hn : Poly n := by unfold n; fun_prop
  have hd : Poly d := by unfold d; fun_prop
  have hm : Poly m := by unfold m; fun_prop
  have hPath : Poly path := by unfold path; fun_prop
  have hFresh : Poly fresh := by unfold fresh; fun_prop
  have hAddr : Poly addr := Poly.comp poly_take (Poly.pair hPath hd)
  have hSuffix : Poly suffix := Poly.comp poly_drop (Poly.pair hPath hd)
  have hFound : Poly found := Poly.comp poly_findMemo (Poly.pair (Poly.comp Poly.fst hm) hAddr)
  have hFollow (word : ξ → Str) (hw : Poly word) :
      Poly (fun x => followRawPair M (n x) (word x) (suffix x)) :=
    Poly.comp (poly_followRawPair M hM) (Poly.pair hn (Poly.pair hw hSuffix))
  exact Poly.ite (Poly.comp Poly.fst hFound)
    (Poly.pair hm (hFollow _ (Poly.comp Poly.snd hFound))) (Poly.pair (by fun_prop) (hFollow _ hFresh))

theorem rawDepthResponse_poly (M : Str → Str) (hM : Poly M) :
    Poly (fun z : ℕ × ℕ × ℕ × Str × RawDepthMemo × Str × Str =>
      rawDepthResponse M z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2) := by
  let ξ := ℕ × ℕ × ℕ × Str × RawDepthMemo × Str × Str
  let n (a : ℕ × ℕ × ℕ × Str × RawDepthMemo × Str × Str) := a.1
  let d (a : ℕ × ℕ × ℕ × Str × RawDepthMemo × Str × Str) := a.2.1
  let k (a : ℕ × ℕ × ℕ × Str × RawDepthMemo × Str × Str) := a.2.2.1
  let challenge (a : ℕ × ℕ × ℕ × Str × RawDepthMemo × Str × Str) := a.2.2.2.1
  let memo (a : ℕ × ℕ × ℕ × Str × RawDepthMemo × Str × Str) := a.2.2.2.2.1
  let q (a : ℕ × ℕ × ℕ × Str × RawDepthMemo × Str × Str) := a.2.2.2.2.2.1
  let coin (a : ℕ × ℕ × ℕ × Str × RawDepthMemo × Str × Str) := a.2.2.2.2.2.2
  let path (a : ξ) := BeyondDS.selfDelim (q a)
  let N (a : ξ) := (memo a).1.length
  have hn : Poly n := by unfold n; fun_prop
  have hd : Poly d := by unfold d; fun_prop
  have hk : Poly k := by unfold k; fun_prop
  have hc : Poly challenge := by unfold challenge; fun_prop
  have hm : Poly memo := by unfold memo; fun_prop
  have hq : Poly q := by unfold q; fun_prop
  have hr : Poly coin := by unfold coin; fun_prop
  have hpath : Poly path := Poly.comp poly_selfDelim_ggm hq
  have hN : Poly N := Poly.comp Poly.list_length (Poly.comp Poly.fst hm)
  have hShort : Poly (fun a : ξ => decide ((path a).length < d a)) := by fun_prop
  have hEq : Poly (fun a : ξ => decide (N a = k a)) := by fun_prop
  have hLess : Poly (fun a : ξ => decide (N a < k a)) := by fun_prop
  have hOne : Poly (fun a : ξ => n a+1) := by fun_prop
  have hTwo : Poly (fun a : ξ => 2*(n a+1)) := by fun_prop
  have hSmall := Poly.comp poly_take (Poly.pair hr hOne)
  have hFlat := Poly.comp poly_take (Poly.pair hr hTwo)
  have hReal := Poly.comp hM (Poly.comp poly_take (Poly.pair hr hn))
  have hDraw := Poly.ite_prop hEq hc (Poly.ite_prop hLess hFlat hReal)
  exact Poly.ite_prop hShort
    (Poly.comp rawShort_poly (Poly.pair hm (Poly.pair hq hSmall)))
    (Poly.comp (rawLong_poly M hM) (Poly.pair hn (Poly.pair hd (Poly.pair hm (Poly.pair hpath hDraw)))))

end PPSLattice.UniformPRF

end FILE_GGMRawResponse

section FILE_GGMReplayRunner

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PPSLattice.UniformPRF.Replay

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial GarbRows

/-- A fixed step context, a unary state bound, and a unary number of fresh
coins allocated per step. -/
abbrev Config := Str × Str × Str

/-- Terminal flag, terminal response, current reactive frame. -/
abbrev Frame := Bool × Bool × Str

abbrev State := Config × Frame × Str
abbrev Step := (Str × Str × Str) → Frame

/-- Consume one disjoint block from the remaining tape. The frame cap is
only a runtime guard and can be discharged separately for a typed game. -/
def step (f : Step) (p : State × Bool) : State :=
  let s := p.1
  let block := s.2.2.take s.1.2.2.length
  let next := if s.2.1.1 then s.2.1 else f (s.1.1,s.2.1.2.2,block)
  (s.1,(next.1,next.2.1,next.2.2.take s.1.2.1.length),s.2.2.drop s.1.2.2.length)

theorem step_poly (f : Step) (hf : Poly f) : Poly (step f) := by
  let request (p : State × Bool) := p.1
  have hTape : Poly (fun p : State × Bool => p.1.2.2) := by fun_prop
  have hSlots : Poly (fun p : State × Bool => p.1.1.2.2.length) := by fun_prop
  have hFrame : Poly (fun p : State × Bool => p.1.2.1) := by fun_prop
  let fromStep (p : State × Bool) :=
    f (p.1.1.1,p.1.2.1.2.2,p.1.2.2.take p.1.1.2.2.length)
  have hr : Poly fromStep := Poly.comp (f := f) hf
    (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (Poly.comp poly_take (Poly.pair hTape hSlots))))
  let out (p : State × Bool) := if p.1.2.1.1 then p.1.2.1 else fromStep p
  have hDone : Poly (fun p : State × Bool => decide (p.1.2.1.1 = true)) := by
    simpa using (show Poly (fun p : State × Bool => p.1.2.1.1) by fun_prop)
  have hOut : Poly out := Poly.ite_prop hDone hFrame hr
  have hFlag := Poly.comp Poly.fst hOut
  have hBit := Poly.comp (Poly.comp Poly.fst Poly.snd) hOut
  have hData := Poly.comp poly_take (Poly.pair (Poly.comp (Poly.comp Poly.snd Poly.snd) hOut)
    (show Poly (fun p : State × Bool => p.1.1.2.1.length) by fun_prop))
  exact Poly.pair (by fun_prop) (Poly.pair (Poly.pair hFlag (Poly.pair hBit hData)) (Poly.comp poly_drop (Poly.pair hTape hSlots)))

private theorem step_bounds (f : Step) (s : State) (u : Bool) :
    (step f (s,u)).1 = s.1 ∧
      (step f (s,u)).2.1.2.2.length ≤ s.1.2.1.length ∧
      (step f (s,u)).2.2.length ≤ s.2.2.length := by
  dsimp [step]
  exact ⟨rfl,List.length_take_le _ _,by simp⟩

private theorem fold_bounds (f : Step) (as : Str) (s : State) :
    let r := as.foldl (fun s b => step f (s,b)) s
    r.1 = s.1 ∧ r.2.1.2.2.length ≤ max s.2.1.2.2.length s.1.2.1.length ∧
      r.2.2.length ≤ s.2.2.length := by
  induction as generalizing s with
  | nil => exact ⟨rfl,le_max_left _ _,le_refl _⟩
  | cons b as ih =>
    obtain ⟨hr,hm,ht⟩ := ih (step f (s,b))
    obtain ⟨hc,hm',ht'⟩ := step_bounds f s b
    refine ⟨hr.trans hc,hm.trans ?_,ht.trans ht'⟩
    rw [hc,max_eq_right hm']
    exact le_max_right _ _

private theorem frame_enc_length (s : Frame) : (enc s).length = 3*s.2.2.length+6 := by
  change (encodePair encodeBool (encodePair encodeBool (encodeList encodeBool)) s).length = _
  simp [encodePair_length, encodeBool, BooleanLists.length]
  omega

private theorem fold_size_bound (f : Step) (as : Str) (s : State) (pre suf : Str)
    (_ : as = pre++suf) :
    (enc (pre.foldl (fun s b => step f (s,b)) s)).length ≤
      ((4 : Polynomial ℕ)*X+4).eval (enc (as,s)).length := by
  let r := pre.foldl (fun s b => step f (s,b)) s
  obtain ⟨hCfg,hFrame,hTape⟩ := fold_bounds f pre s
  have hGuard : s.1.2.1.length ≤ (enc s.1).length := by
    change s.1.2.1.length ≤ (encodePair (encodeList encodeBool)
      (encodePair (encodeList encodeBool) (encodeList encodeBool)) s.1).length
    simp only [encodePair_length, BooleanLists.length]
    omega
  change (enc r).length ≤ _
  have hSize (t : State) : (enc t).length = 2*(enc t.1).length+1+
      (2*(enc t.2.1).length+1+(enc t.2.2).length) := by
    have h₁ : (enc t).length = 2*(enc t.1).length+1+(enc t.2).length :=
      encodePair_length (α:=Config) (β:=Frame × Str) enc enc t
    have h₂ : (enc t.2).length = 2*(enc t.2.1).length+1+(enc t.2.2).length :=
      encodePair_length (α:=Frame) (β:=Str) enc enc t.2
    rw [h₁,h₂]
  have hA : (enc (as,s)).length = 2*(enc as).length+1+(enc s).length := encodePair_length _ _ _
  change r.1 = s.1 at hCfg
  change r.2.2.length ≤ s.2.2.length at hTape
  rw [hSize r,hA,hSize s,hCfg,frame_enc_length,frame_enc_length]
  change _ ≤ _
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  have ht : (enc r.2.2).length ≤ (enc s.2.2).length := by
    change (encodeList encodeBool r.2.2).length ≤ (encodeList encodeBool s.2.2).length
    simp only [BooleanLists.length]
    omega
  change r.2.1.2.2.length ≤ max _ _ at hFrame
  omega

theorem fold_poly (f : Step) (hf : Poly f) :
    Poly (fun p : Str × State => p.1.foldl (fun s b => step f (s,b)) p.2) :=
  ⟨(step_poly f hf).program.listFold false ((4 : Polynomial ℕ)*X+4) (fold_size_bound f)⟩

/-- Evaluate at most one reactive step per unary fuel element and return a
false if the game reaches its fuel bound without a terminal reply. -/
def run (f : Step) (input : Str × State) : Bool :=
  let done := input.1.foldl (fun s b => step f (s,b)) input.2
  done.2.1.1 && done.2.1.2.1

theorem run_poly (f : Step) (hf : Poly f) : Poly (run f) := by
  have hFold := fold_poly f hf
  have hPair : Poly (fun s : State => (s.2.1.1,s.2.1.2.1)) := by fun_prop
  exact Poly.comp (f := fun s : State => s.2.1.1 && s.2.1.2.1)
    (Poly.comp Poly.bool_and hPair) hFold


/-- This oracle game rejects on exhaustion, including after a final query. -/
noncomputable def law (f : Step) (cfg : Config) : ℕ → Str → PMF Bool
  | 0, _ => PMF.pure false
  | n+1, frame =>
      (AvgPHETH.uniformDist cfg.2.2.length).bind fun coins =>
        let result := f (cfg.1,frame,coins)
        if result.1 then PMF.pure result.2.1
        else law f cfg n (result.2.2.take cfg.2.1.length)

private theorem fold_terminal (f : Step) (as : Str) (s : State)
    (h : s.2.1.1 = true) :
    (as.foldl (fun s b => step f (s,b)) s).2.1.1 = true ∧
    (as.foldl (fun s b => step f (s,b)) s).2.1.2.1 = s.2.1.2.1 := by
  induction as generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons b as ih =>
    have hs : (step f (s,b)).2.1.1 = true := by simp [step,h]
    have hb : (step f (s,b)).2.1.2.1 = s.2.1.2.1 := by simp [step,h]
    obtain ⟨h₁,h₂⟩ := ih (step f (s,b)) hs
    exact ⟨h₁,h₂.trans hb⟩

theorem run_terminal (f : Step) (as : Str) (s : State)
    (h : s.2.1.1 = true) : run f (as,s) = s.2.1.2.1 := by
  obtain ⟨h₁,h₂⟩ := fold_terminal f as s h
  simp only [run,h₁,Bool.true_and,h₂]

/-- Combine disjoint per-activation fair blocks into one native tape. -/
theorem run_uniform (f : Step) (cfg : Config) (fuel frame : Str) (bit : Bool) :
    (AvgPHETH.uniformDist (fuel.length*cfg.2.2.length)).map
      (fun tape => run f (fuel,cfg,(false,bit,frame),tape)) = law f cfg fuel.length frame := by
  induction fuel generalizing frame bit with
  | nil =>
    change (AvgPHETH.uniformDist (0*cfg.2.2.length)).map (Function.const Str false) = PMF.pure false
    exact PMF.map_const _ _
  | cons head fuel ih =>
    let w := cfg.2.2.length
    let k := fuel.length*w
    have hl : (head :: fuel).length*w = w+k := by simp [k,Nat.succ_mul,Nat.add_comm]
    rw [hl, ← uniformDist_bind_append, PMF.map_bind]
    change ((AvgPHETH.uniformDist w).bind (fun pref => _)) = _
    rw [show (head :: fuel).length = fuel.length+1 from rfl, law]
    apply GarbRows.bind_congr_support
    intro pref hp
    have hlen := GarbRows.uniform_length w pref hp
    let next := f (cfg.1,frame,pref)
    have hs (suff : Str) : step f ((cfg,(false,bit,frame),pref++suff),head) =
        (cfg,(next.1,next.2.1,next.2.2.take cfg.2.1.length),suff) := by
      unfold step
      dsimp only [Prod.fst,Prod.snd]
      simp only [Bool.false_eq_true, if_false]
      rw [List.take_left' hlen,List.drop_left' hlen]
    rw [PMF.map_comp]
    have hfun : ((fun tape => run f (head :: fuel,cfg,(false,bit,frame),tape)) ∘ (pref ++ ·)) =
        fun suff => run f (fuel,cfg,(next.1,next.2.1,next.2.2.take cfg.2.1.length),suff) := by
      funext suff
      unfold Function.comp run
      dsimp only [Prod.fst,Prod.snd,List.foldl_cons]
      rw [hs]
    rw [hfun]
    change _ = (if next.1 then PMF.pure next.2.1 else law f cfg fuel.length (next.2.2.take cfg.2.1.length))
    cases he : next.1 with
    | true =>
      simp only [if_true]
      have heq : (fun suff => run f (fuel,cfg,(true,next.2.1,next.2.2.take cfg.2.1.length),suff)) =
          Function.const Str next.2.1 := funext fun suff => run_terminal f fuel (cfg,(true,next.2.1,next.2.2.take cfg.2.1.length),suff) rfl
      rw [heq, PMF.map_const]
    | false => exact ih (next.2.2.take cfg.2.1.length) next.2.1

end PPSLattice.UniformPRF.Replay

end FILE_GGMReplayRunner

section FILE_GGMFrame

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.UniformPRF

def frameField (w : Str) (i : ℕ) : Str := (BeyondDS.untup w).getD i []

theorem frameField_poly (i : ℕ) : Poly (fun w : Str => frameField w i) :=
  Poly.list_getD_comp [] poly_untup (Automatic.Poly.const i)

def encodeMemo (m : Memo) : Str := BeyondDS.tup (m.map fun p => BeyondDS.tup [p.1,p.2])

def decodeMemo (w : Str) : Memo := (BeyondDS.untup w).map fun p => (frameField p 0,frameField p 1)

def encodeFrame (m : RawDepthMemo) (st input : Str) : Str :=
  BeyondDS.tup [encodeMemo m.1,encodeMemo m.2,st,input]

def decodeFrame (w : Str) : RawDepthMemo × Str × Str :=
  ((decodeMemo (frameField w 0),decodeMemo (frameField w 1)),frameField w 2,frameField w 3)

theorem field_tuple (ws : List Str) (i : ℕ) : frameField (BeyondDS.tup ws) i = ws.getD i [] := by
  unfold frameField
  rw [BeyondDS.untup_tup_checked]

theorem decodeMemo_encode (m : Memo) : decodeMemo (encodeMemo m) = m := by
  simp only [decodeMemo,encodeMemo,BeyondDS.untup_tup_checked,List.map_map,Function.comp_def,field_tuple,
    List.getD_cons_zero,List.getD_cons_succ,Prod.eta,List.map_id']

theorem decodeFrame_encode (m : RawDepthMemo) (st input : Str) :
    decodeFrame (encodeFrame m st input) = (m,st,input) := by
  simp only [decodeFrame,encodeFrame,field_tuple,List.getD_cons_zero,List.getD_cons_succ,decodeMemo_encode,Prod.eta]

private theorem encodeMemo_poly : Poly encodeMemo := by
  unfold encodeMemo
  have item : Poly (fun p : Str × Str => BeyondDS.tup [p.1,p.2]) :=
    Poly.comp poly_tup (by fun_prop)
  exact Poly.comp poly_tup (Poly.list_map (f := fun (_ : Memo) (p : Str × Str) => BeyondDS.tup [p.1,p.2])
    (Poly.comp (f := fun p : Str × Str => BeyondDS.tup [p.1,p.2]) item Poly.snd) Poly.identity)

private theorem decodeMemo_poly : Poly decodeMemo := by
  unfold decodeMemo
  have item : Poly (fun p : Str => (frameField p 0,frameField p 1)) :=
    Poly.pair (frameField_poly 0) (frameField_poly 1)
  exact Poly.list_map (Poly.comp item Poly.snd) poly_untup

attribute [local fun_prop] encodeMemo_poly decodeMemo_poly frameField_poly poly_tup

theorem encodeFrame_poly : Poly (fun x : RawDepthMemo × Str × Str => encodeFrame x.1 x.2.1 x.2.2) := by
  unfold encodeFrame
  fun_prop

theorem decodeFrame_poly : Poly decodeFrame := by
  unfold decodeFrame
  fun_prop

end PPSLattice.UniformPRF

end FILE_GGMFrame

section FILE_GGMNativeStep

open QAlgorithms.Complexity Polynomial OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

def oracleContext (clock : Str) (d k : ℕ) (challenge : Str) : Str :=
  BeyondDS.tup [clock,encBin d,encBin k,challenge]

def oracleAfter (M : Str → Str) (n d k : ℕ) (challenge : Str) (m : RawDepthMemo)
    (r : Str × Str) (coins : Str) : Replay.Frame :=
  let mark := frameField r.2 0
  let word := frameField r.2 1
  if nativeBitEquality (mark,[false]) then
    let response := rawDepthResponse M n d k challenge m word coins
    (false,false,encodeFrame response.1 r.1 response.2)
  else (true,word.headD false,[])

def oracleNativeStep (A : RestrictedDec.Adversary) (M : Str → Str) : Replay.Step :=
  fun x =>
    let clock := frameField x.1 0
    let depth := decBin (frameField x.1 1)
    let switch := decBin (frameField x.1 2)
    let challenge := frameField x.1 3
    let frame := decodeFrame x.2.1
    let r := PPSLattice.reactiveStep A clock.length frame.2.1 frame.2.2 x.2.2
    oracleAfter M clock.length depth switch challenge frame.1 r (x.2.2.drop (A.p.eval clock.length))

attribute [local fun_prop] frameField_poly decodeFrame_poly

private abbrev AfterInput := ℕ × ℕ × ℕ × Str × RawDepthMemo × (Str × Str) × Str

private theorem oracleAfter_poly (M : Str → Str) (hM : Poly M) :
    Poly (fun x : ℕ × ℕ × ℕ × Str × RawDepthMemo × (Str × Str) × Str =>
      oracleAfter M x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  unfold oracleAfter
  dsimp only
  have hMark : Poly (fun x : AfterInput => frameField x.2.2.2.2.2.1.2 0) :=
    Poly.comp (frameField_poly 0) (by fun_prop)
  have hWord : Poly (fun x : AfterInput => frameField x.2.2.2.2.2.1.2 1) :=
    Poly.comp (frameField_poly 1) (by fun_prop)
  have hQuery := Poly.comp nativeBitEquality_poly (Poly.pair hMark (Automatic.Poly.const [false]))
  have responseInputs : Poly (fun x : AfterInput =>
    (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,frameField x.2.2.2.2.2.1.2 1,x.2.2.2.2.2.2)) := by fun_prop
  have hr := Poly.comp (rawDepthResponse_poly M hM) responseInputs
  have wire := Poly.comp encodeFrame_poly (Poly.pair (Poly.comp Poly.fst hr)
    (Poly.pair (show Poly (fun x : AfterInput => x.2.2.2.2.2.1.1) by fun_prop) (Poly.comp Poly.snd hr)))
  have hBit := Poly.list_head_comp false hWord
  have hHead : Poly (fun x : AfterInput => (frameField x.2.2.2.2.2.1.2 1).headD false) :=
    ⟨hBit.program.congr _ (fun _ => by simp)⟩
  exact Poly.ite hQuery (Poly.pair (Automatic.Poly.const false) (Poly.pair (Automatic.Poly.const false) wire))
    (Poly.pair (Automatic.Poly.const true) (Poly.pair hHead (Automatic.Poly.const [])))

theorem oracleNativeStep_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (M : Str → Str) (hM : Poly M) : Poly (oracleNativeStep A M) := by
  let frame (p : Str × Str × Str) := decodeFrame p.2.1
  let clock (p : Str × Str × Str) := frameField p.1 0
  have hF : Poly frame := by unfold frame; fun_prop
  have hC : Poly clock := by unfold clock; fun_prop
  have hN := Poly.comp Poly.list_length hC
  have hD := Poly.comp poly_decBin (show Poly (fun p : Str × Str × Str => frameField p.1 1) by fun_prop)
  have hK := Poly.comp poly_decBin (show Poly (fun p : Str × Str × Str => frameField p.1 2) by fun_prop)
  have hA' := Poly.comp (reactiveStep_poly A hA) (Poly.pair hC
    (Poly.pair (Poly.comp (Poly.comp Poly.fst Poly.snd) hF)
      (Poly.pair (Poly.comp (Poly.comp Poly.snd Poly.snd) hF) (show Poly (fun p : Str × Str × Str => p.2.2) by fun_prop))))
  have hCoin := Poly.comp poly_drop (Poly.pair (show Poly (fun p : Str × Str × Str => p.2.2) by fun_prop)
    (Poly.comp (poly_eval_polynomial A.p) hN))
  unfold oracleNativeStep
  exact Poly.comp (oracleAfter_poly M hM) (Poly.pair hN (Poly.pair hD (Poly.pair hK
    (Poly.pair (show Poly (fun p : Str × Str × Str => frameField p.1 3) by fun_prop)
      (Poly.pair (Poly.comp Poly.fst hF) (Poly.pair hA' hCoin))))))

end PPSLattice.UniformPRF

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

noncomputable def oracleRound (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n d k : ℕ) (p : ExpansionPair n) (m : DepthMemo n) (st input : Str) : PMF Replay.Frame :=
  (A.activate n st input).bind fun r =>
    match decodeMove r.2 with
    | .finish b => PMF.pure (true,b,[])
    | .query q =>
      (depthResponse g n d (injectExpansion (thresholdDraw g n k) k (PMF.pure p)) m q).map
        (fun t => (false,false,encodeFrame (packDepthMemo t.1) r.1 t.2))

private theorem oracleAfter_law (g : ExpansionFamily) (n d k : ℕ) (p : ExpansionPair n)
    (m : DepthMemo n) (r : Str × Str) :
    (AvgPHETH.uniformDist (2*(n+1))).map
      (oracleAfter (expansionWord g) n d k (packExpansion p) (packDepthMemo m) r) =
    match decodeMove r.2 with
    | .finish b => PMF.pure (true,b,[])
    | .query q =>
      (depthResponse g n d (injectExpansion (thresholdDraw g n k) k (PMF.pure p)) m q).map
        (fun t => (false,false,encodeFrame (packDepthMemo t.1) r.1 t.2)) := by
  change (AvgPHETH.uniformDist (2*(n+1))).map (fun coin =>
    oracleAfter (expansionWord g) n d k (packExpansion p) (packDepthMemo m) r coin) = _
  let yes := frameField r.2 0 = [false]
  have he : (nativeBitEquality (frameField r.2 0,[false]) = true) ↔ yes := by
    rw [nativeBitEquality_eq,decide_eq_true_eq]
  by_cases h : yes
  · have hMove : decodeMove r.2 = .query (frameField r.2 1) := by
      unfold decodeMove
      exact if_pos h
    simp only [hMove,oracleAfter,if_pos (he.mpr h)]
    let g₀ := fun out : RawDepthMemo × Str => (false,false,encodeFrame out.1 r.1 out.2)
    change (AvgPHETH.uniformDist (2*(n+1))).map
      (g₀ ∘ rawDepthResponse (expansionWord g) n d k (packExpansion p) (packDepthMemo m) (frameField r.2 1)) = _
    rw [← PMF.map_comp,rawDepthResponse_law,PMF.map_comp]
    rfl
  · have hMove : decodeMove r.2 = .finish ((frameField r.2 1).headD false) := by
      unfold decodeMove
      exact if_neg h
    simp only [hMove,oracleAfter,if_neg (fun ht => h (he.mp ht))]
    change (AvgPHETH.uniformDist (2*(n+1))).map (Function.const Str (true, (frameField r.2 1).headD false, [])) = _
    exact PMF.map_const _ _

private theorem ggm_decBin_encBin (n : ℕ) : decBin (encBin n) = n := by
  have h (w : Str) : decBin w = Word.value w := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      change Nat.bit b (decBin w) = b.toNat+2*Word.value w
      rw [ih]
      cases b <;> simp [Nat.bit,Nat.add_comm]
  rw [h]
  exact Word.value_bits n

end PPSLattice.UniformPRF

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

theorem oracleNativeStep_law (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (clock : Str) (d k : ℕ) (p : ExpansionPair clock.length)
    (m : DepthMemo clock.length) (st input : Str) :
    (AvgPHETH.uniformDist (A.p.eval clock.length+2*(clock.length+1))).map
      (fun tape => oracleNativeStep A (expansionWord g)
        (oracleContext clock d k (packExpansion p),encodeFrame (packDepthMemo m) st input,tape)) =
    oracleRound g A clock.length d k p m st input := by
  let n := clock.length
  let b := A.p.eval n
  let u := 2*(n+1)
  unfold oracleNativeStep oracleContext
  simp only [field_tuple,List.getD_cons_zero,List.getD_cons_succ,decodeFrame_encode,ggm_decBin_encBin]
  change (AvgPHETH.uniformDist (b+u)).map (fun tape =>
    oracleAfter (expansionWord g) n d k (packExpansion p) (packDepthMemo m)
      (PPSLattice.reactiveStep A n st input tape) (tape.drop b)) = _
  rw [← GarbRows.uniformDist_bind_append,PMF.map_bind]
  unfold oracleRound
  rw [← PPSLattice.reactiveStep_uniform A n b st input (le_rfl : A.p.eval n ≤ b),PMF.bind_map]
  apply GarbRows.bind_congr_support
  intro pref hPref
  have hL := GarbRows.uniform_length b pref hPref
  rw [PMF.map_comp]
  have h (tail : Str) : PPSLattice.reactiveStep A n st input (pref++tail) =
      PPSLattice.reactiveStep A n st input pref := by
    have hb : pref.length = A.p.eval n := hL
    simp only [PPSLattice.reactiveStep,List.take_left' hb,List.take_of_length_le hb.le]
  simp only [Function.comp_def,h,List.drop_left' hL]
  exact oracleAfter_law g n d k p m (PPSLattice.reactiveStep A n st input pref)

end PPSLattice.UniformPRF

end FILE_GGMNativeStep

section FILE_GGMNativeReplay

open QAlgorithms.Complexity Polynomial OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1850000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

/-- A sufficient frame invariant for exact native replay. The remaining
activation count may participate in the growth bound. -/
theorem replayLaw_eq_oracleIter (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (clock : Str) (d k : ℕ) (p : ExpansionPair clock.length) (cap block : Str)
    (hBlock : block.length = A.p.eval clock.length + 2*(clock.length+1))
    (inv : ℕ → DepthMemo clock.length → Str → Str → Prop)
    (hInv : ∀ fuel m st input, inv (fuel+1) m st input →
      ∀ r ∈ (A.activate clock.length st input).support, ∀ q, decodeMove r.2 = .query q →
      ∀ t ∈ (depthResponse g clock.length d
        (injectExpansion (thresholdDraw g clock.length k) k (PMF.pure p)) m q).support,
      (encodeFrame (packDepthMemo t.1) r.1 t.2).length ≤ cap.length ∧ inv fuel t.1 r.1 t.2) :
    let cfg : Replay.Config := (oracleContext clock d k (packExpansion p),cap,block)
    ∀ fuel m st input, inv fuel m st input →
      Replay.law (oracleNativeStep A (expansionWord g)) cfg fuel (encodeFrame (packDepthMemo m) st input) =
      oracleIter A clock.length
        (depthResponse g clock.length d (injectExpansion (thresholdDraw g clock.length k) k (PMF.pure p)))
        fuel m st input := by
  let cfg : Replay.Config := (oracleContext clock d k (packExpansion p),cap,block)
  change ∀ fuel m st input, inv fuel m st input →
      Replay.law (oracleNativeStep A (expansionWord g)) cfg fuel (encodeFrame (packDepthMemo m) st input) = _
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro m st input hi
    have hOne := oracleNativeStep_law g A clock d k p m st input
    let post (r : Replay.Frame) := if r.1 then PMF.pure r.2.1
      else Replay.law (oracleNativeStep A (expansionWord g)) cfg fuel (r.2.2.take cap.length)
    change (AvgPHETH.uniformDist block.length).bind
      (post ∘ fun tape => oracleNativeStep A (expansionWord g)
        (oracleContext clock d k (packExpansion p),encodeFrame (packDepthMemo m) st input,tape)) = _
    rw [hBlock,← PMF.bind_map,hOne]
    simp only [oracleRound,oracleIter,PMF.bind_bind]
    apply GarbRows.bind_congr_support
    intro r hr
    cases hMove : decodeMove r.2 with
    | finish b => simp only [PMF.pure_bind,post,if_true]
    | query q =>
      rw [PMF.bind_map]
      apply GarbRows.bind_congr_support
      intro t ht
      obtain ⟨hCap,hNext⟩ := hInv fuel m st input hi r hr q hMove t ht
      simp only [Function.comp_def,post,Bool.false_eq_true,if_false,List.take_of_length_le hCap]
      exact ih t.1 r.1 t.2 hNext

end PPSLattice.UniformPRF

end FILE_GGMNativeReplay

section FILE_GGMNativeController

open QAlgorithms.Complexity Polynomial OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

noncomputable def oracleFuel (A : RestrictedDec.Adversary) : ℕ[X] := A.p+1

noncomputable def oracleSlot (A : RestrictedDec.Adversary) : ℕ[X] := A.p+2*(X+1)

noncomputable def replayTapes (A : RestrictedDec.Adversary) (frameCap : ℕ[X])
    (clock input : Str) (d k : ℕ) (tape : Str) : Str × Replay.State :=
  let n := clock.length
  let fuel := List.replicate ((oracleFuel A).eval n) false
  let slot := List.replicate ((oracleSlot A).eval n) false
  let cfg : Replay.Config := (oracleContext clock d k input,List.replicate (frameCap.eval n) false,slot)
  (fuel,cfg,(false,false,encodeFrame ([],[]) [] []),tape.take (fuel.length*slot.length))

/-- Split the fair index prefix, then run the adaptive cached-oracle experiment
on the remaining independently allocated tape. -/
noncomputable def oracleTest (A : RestrictedDec.Adversary) (M : Str → Str) (frameCap : ℕ[X])
    (x : Str × Str × Str) : Bool :=
  let n := x.1.length
  let d := depthBits A n
  let k := switchBits A n
  let depth := decBin (x.2.2.take d)
  let switch := decBin ((x.2.2.drop d).take k)
  Replay.run (oracleNativeStep A M) (replayTapes A frameCap x.1 x.2.1 depth switch (x.2.2.drop (d+k)))

private theorem oracleContext_poly :
    Poly (fun x : Str × Str × ℕ × ℕ => oracleContext x.1 x.2.2.1 x.2.2.2 x.2.1) := by
  have hCode : Poly encBin := poly_binaryDigits
  have d := Poly.comp (f := encBin) hCode (show Poly (fun x : Str × Str × ℕ × ℕ => x.2.2.1) by fun_prop)
  have k := Poly.comp (f := encBin) hCode (show Poly (fun x : Str × Str × ℕ × ℕ => x.2.2.2) by fun_prop)
  unfold oracleContext
  exact Poly.comp poly_tup (by fun_prop)

private theorem replayTapes_poly (A : RestrictedDec.Adversary) (frameCap : ℕ[X]) :
    Poly (fun x : Str × Str × ℕ × ℕ × Str => replayTapes A frameCap x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let clock : Str × Str × ℕ × ℕ × Str → Str := Prod.fst
  let h := Poly.fst (α:=Str) (β:=Str × ℕ × ℕ × Str)
  have hFuel := Poly.comp (poly_falseClock_eval (oracleFuel A)) h
  have hSlot := Poly.comp (poly_falseClock_eval (oracleSlot A)) h
  have hCap := Poly.comp (poly_falseClock_eval frameCap) h
  have hCtx := Poly.comp oracleContext_poly
    (show Poly (fun x : Str × Str × ℕ × ℕ × Str => (x.1,x.2.1,x.2.2.1,x.2.2.2.1)) by fun_prop)
  have hTotal := Poly.comp Poly.nat_mul (Poly.pair (Poly.comp Poly.list_length hFuel) (Poly.comp Poly.list_length hSlot))
  have hTape := Poly.comp poly_take (Poly.pair
    (show Poly (fun x : Str × Str × ℕ × ℕ × Str => x.2.2.2.2) by fun_prop) hTotal)
  exact Poly.pair hFuel (Poly.pair (Poly.pair hCtx (Poly.pair hCap hSlot))
    (Poly.pair (Automatic.Poly.const (false,false,encodeFrame ([],[]) [] [])) hTape))

theorem oracleTest_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (M : Str → Str) (hM : Poly M) (frameCap : ℕ[X]) : Poly (oracleTest A M frameCap) := by
  have hn : Poly (fun x : Str × Str × Str => x.1.length) := by fun_prop
  have hp := Poly.comp (poly_eval_polynomial A.p) hn
  have hdN : Poly (fun x : Str × Str × Str => 2*A.p.eval x.1.length+3) := by fun_prop
  have hkN : Poly (fun x : Str × Str × Str => A.p.eval x.1.length+1) := by fun_prop
  have hd := Poly.comp HILLBridge.poly_natSize hdN
  have hk := Poly.comp HILLBridge.poly_natSize hkN
  have ht : Poly (fun x : Str × Str × Str => x.2.2) := by fun_prop
  have d := Poly.comp poly_decBin (Poly.comp poly_take (Poly.pair ht hd))
  have k := Poly.comp poly_decBin (Poly.comp poly_take (Poly.pair (Poly.comp poly_drop (Poly.pair ht hd)) hk))
  have hSum := Poly.comp Poly.nat_add (Poly.pair hd hk)
  have hTail := Poly.comp poly_drop (Poly.pair ht hSum)
  unfold oracleTest
  exact Poly.comp (Replay.run_poly _ (oracleNativeStep_poly A hA M hM))
    (Poly.comp (replayTapes_poly A frameCap) (Poly.pair Poly.fst (Poly.pair (show Poly (fun x : Str × Str × Str => x.2.1) by fun_prop)
      (Poly.pair d (Poly.pair k hTail)))))

end PPSLattice.UniformPRF

end FILE_GGMNativeController

section FILE_GGMFrameBounds

open QAlgorithms.Complexity Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

/-- Every stored address comes from an adversary word of width at most p.
Only the short-query memo stores untyped responses, which have the oracle's fixed width. -/
def DepthMemo.WellSized {n : ℕ} (m : DepthMemo n) (p : ℕ) : Prop :=
  (∀ x ∈ m.1, x.1.length ≤ 2*p+2) ∧
  (∀ x ∈ m.2, x.1.length ≤ p ∧ x.2.length = n+1)

def DepthMemo.entries {n : ℕ} (m : DepthMemo n) : ℕ := m.1.length+m.2.length

theorem emptyDepthMemo_wellSized (n p : ℕ) : (show DepthMemo n from ([],[])).WellSized p := by
  simp [DepthMemo.WellSized]

private theorem ggmDelimLength (w : Str) : (BeyondDS.selfDelim w).length = 2*w.length+2 := by
  unfold BeyondDS.selfDelim
  induction w with
  | nil => decide
  | cons b w ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

private theorem ggm_lookup_member {α : Type} {q : Str} {v : α} {xs : List (Str × α)}
    (h : xs.lookup q = some v) : (q,v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons a xs ih =>
    obtain ⟨a,b⟩ := a
    simp only [List.lookup] at h
    split at h
    · rename_i he
      rw [beq_iff_eq] at he
      simp only [Option.some.injEq] at h
      subst a
      subst b
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private theorem ggmFairWidth (n : ℕ) (w : Str) (hw : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  obtain ⟨c,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
  exact List.length_ofFn

private theorem followPair_length (g : ExpansionFamily) (n : ℕ) (p : ExpansionPair n) (path : Str) :
    (followPair g n p path).length = n+1 := by
  cases path <;> simp [followPair,nodeWord]

/-- A supported depth response preserves the address/response invariant, adds at most
one combined memo entry, and returns the fixed-width output word. -/
theorem depthResponse_supported_sizes (g : ExpansionFamily) (n d p : ℕ)
    (draw : ℕ → PMF (ExpansionPair n)) (m : DepthMemo n) (q : Str)
    (hM : m.WellSized p) (hq : q.length ≤ p) (r : DepthMemo n × Str)
    (hr : r ∈ (depthResponse g n d draw m q).support) :
    r.1.WellSized p ∧ r.1.entries ≤ m.entries+1 ∧ r.2.length = n+1 := by
  unfold depthResponse at hr
  dsimp only at hr
  split at hr
  · obtain ⟨x,hX,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    unfold randomResponse at hX
    cases hL : m.2.lookup q with
    | some v =>
      rw [hL] at hX
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hX
      exact ⟨hM,Nat.le_succ _,(hM.2 (q,v) (ggm_lookup_member hL)).2⟩
    | none =>
      rw [hL] at hX
      obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hX
      have hl := ggmFairWidth _ _ hv
      refine ⟨⟨hM.1,?_⟩,?_,hl⟩
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl|ha
        · exact ⟨hq,hl⟩
        · exact hM.2 a ha
      · simp [DepthMemo.entries,Nat.add_assoc]
  · split at hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact ⟨hM,Nat.le_succ _,followPair_length _ _ _ _⟩
    · obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨⟨?_,hM.2⟩,?_,followPair_length _ _ _ _⟩
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl|ha
        · have hAll : ((BeyondDS.selfDelim q).take d).length ≤ (BeyondDS.selfDelim q).length := by simp
          rw [ggmDelimLength] at hAll
          exact hAll.trans (by omega)
        · exact hM.1 a ha
      · simp [DepthMemo.entries,Nat.add_right_comm]

private theorem encodeMemo_bound (m : Memo) (p n : ℕ)
    (hm : ∀ x ∈ m, x.1.length ≤ 2*p+2 ∧ x.2.length ≤ 2*(n+1)) :
    (encodeMemo m).length ≤ m.length * (8*p+8*n+26) := by
  have hTuple (x : Str × Str) (hx : x ∈ m) :
      (BeyondDS.tup [x.1,x.2]).length ≤ 4*p+4*n+12 := by
    obtain ⟨hk,hw⟩ := hm x hx
    simp only [BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,add_zero]
    omega
  have hSum :
      (m.map (fun x => (BeyondDS.tup [x.1,x.2]).length)).sum ≤ m.length * (4*p+4*n+12) := by
    clear hm
    induction m with
    | nil => simp
    | cons a m ih =>
      have ha := hTuple a (List.mem_cons_self ..)
      have ht := ih (fun x hx => hTuple x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,one_mul]
      omega
  rw [encodeMemo,BeyondDS.tup_length_eq,List.map_map,List.length_map]
  change 2*((m.map (fun x => (BeyondDS.tup [x.1,x.2]).length)).sum+m.length) ≤ _
  calc
    _ ≤ 2*(m.length*(4*p+4*n+12)+m.length) := by omega
    _ = _ := by ring

/-- A single polynomial suffices for the serialized frame after any supported
transcript containing at most the game's prescribed number of replies. -/
noncomputable def oracleFrameBudget (A : RestrictedDec.Adversary) : Polynomial ℕ :=
  (A.p+1)*(16*A.p+16*X+52)+2*A.p+2*X+10

theorem encodeDepthFrame_bound (A : RestrictedDec.Adversary) (n : ℕ)
    (m : DepthMemo n) (st input : Str) (hM : m.WellSized (A.p.eval n))
    (hCount : m.entries ≤ A.p.eval n+1) (hState : st.length ≤ A.p.eval n)
    (hInput : input.length ≤ n+1) :
    (encodeFrame (packDepthMemo m) st input).length ≤ (oracleFrameBudget A).eval n := by
  let p := A.p.eval n
  have hLong := encodeMemo_bound (packDepthMemo m).1 p n
    (fun x hx => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      refine ⟨hM.1 a ha,?_⟩
      simp [packExpansion,nodeWord]
      omega)
  have hShort := encodeMemo_bound (packDepthMemo m).2 p n
    (fun x hx => by
      obtain ⟨hKey,hVal⟩ := hM.2 x hx
      change x.1.length ≤ p at hKey
      exact ⟨by omega,by rw [hVal]; omega⟩)
  change (encodeMemo (packDepthMemo m).1).length ≤ _ at hLong
  rw [show (packDepthMemo m).1.length = m.1.length by simp [packDepthMemo]] at hLong
  change (encodeMemo (packDepthMemo m).2).length ≤ m.2.length * _ at hShort
  have hMemo := Nat.add_le_add hLong hShort
  rw [← Nat.add_mul] at hMemo
  change m.entries ≤ p+1 at hCount
  have hCap := Nat.mul_le_mul_right (8*p+8*n+26) hCount
  have hMemo' := hMemo.trans hCap
  simp only [encodeFrame,BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,add_zero]
  rw [oracleFrameBudget]
  simp only [eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
  change _ ≤ (p+1)*(16*p+16*n+52)+2*p+2*n+10
  change st.length ≤ p at hState
  calc
    _ ≤ 2*((p+1)*(8*p+8*n+26)+p+(n+1)+4) := by omega
    _ = _ := by ring

theorem emptyOracleFrame_bound (A : RestrictedDec.Adversary) (n : ℕ) :
    (encodeFrame ([],[]) [] []).length ≤ (oracleFrameBudget A).eval n := by
  exact encodeDepthFrame_bound A n ([],[]) [] []
    (emptyDepthMemo_wellSized _ _) (by simp [DepthMemo.entries]) (Nat.zero_le _) (Nat.zero_le _)

/-- A supported oracle round either stops with an empty frame or retains only bounded
state and a valid updated memo. The remaining fuel certifies the accumulated entry count. -/
theorem oracleRound_supported_frame (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n d k remaining : ℕ) (challenge : ExpansionPair n) (m : DepthMemo n) (st input : Str)
    (hM : m.WellSized (A.p.eval n)) (hCount : m.entries+(remaining+1) ≤ A.p.eval n+1)
    (out : Replay.Frame) (ho : out ∈ (oracleRound g A n d k challenge m st input).support) :
    out.2.2.length ≤ (oracleFrameBudget A).eval n ∧
      (out.1 = true ∧ out.2.2 = [] ∨
        ∃ m' : DepthMemo n, ∃ st' input' : Str, out = (false,false,encodeFrame (packDepthMemo m') st' input') ∧
          m'.WellSized (A.p.eval n) ∧ m'.entries+remaining ≤ A.p.eval n+1 ∧
          st'.length ≤ A.p.eval n ∧ input'.length = n+1) := by
  obtain ⟨r,hr,h⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
  have hWidths : r.1.length ≤ A.p.eval n ∧ r.2.length ≤ A.p.eval n := by
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨List.length_take_le _ _,List.length_take_le _ _⟩
  cases hm : decodeMove r.2 with
  | finish bit =>
    simp only [hm,PMF.mem_support_pure_iff] at h
    subst out
    exact ⟨Nat.zero_le _,Or.inl ⟨rfl,rfl⟩⟩
  | query q =>
    have hQ : q = (BeyondDS.untup r.2).getD 1 [] := by
      unfold decodeMove at hm
      dsimp only at hm
      split at hm <;> simp_all
    have hB : q.length ≤ A.p.eval n := hQ ▸ (BeyondDS.untup_field_length_le r.2 1).trans hWidths.2
    simp only [hm] at h
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    obtain ⟨hw,hc,hv⟩ := depthResponse_supported_sizes g n d (A.p.eval n) _ m q hM hB x hx
    have hTotal : x.1.entries+remaining ≤ A.p.eval n+1 := by omega
    exact ⟨encodeDepthFrame_bound A n x.1 r.1 x.2 hw (by omega) hWidths.1 hv.le,
      Or.inr ⟨x.1,r.1,x.2,rfl,hw,hTotal,hWidths.1,hv⟩⟩

end PPSLattice.UniformPRF

end FILE_GGMFrameBounds

section FILE_GGMSecurity

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

noncomputable def averageGiven (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n : ℕ) (p : ExpansionPair n) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2^depthBits A n))).bind fun d =>
    (PMF.uniformOfFintype (Fin (2^switchBits A n))).bind fun k =>
      testExpansion g A n d.val k.val p

theorem averageGiven_comm (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n : ℕ) (law : PMF (ExpansionPair n)) :
    law.bind (averageGiven g A n) = averageExpansion g A n (depthBits A n) (switchBits A n) law := by
  unfold averageGiven averageExpansion
  rw [PMF.bind_comm]
  congr 1
  funext d
  rw [PMF.bind_comm]

/-- When the exact averaged trial compiles into one valid mission adversary,
pseudorandom expansion implies adaptive GGM pseudorandomness. -/
theorem secure_of_exact_average (g : ExpansionFamily) (hg : ExpansionPseudorandom g)
    (hReplay : ∀ A : RestrictedDec.Adversary, A.Valid → ∃ D : RestrictedDec.Adversary, D.Valid ∧
      ∀ n (p : ExpansionPair n),
        ((D.activate n [] (packExpansion p)).map (fun a => a.2.headD false)) = averageGiven g A n p) :
    Secure (PrefixFreeGGM.family g) := by
  intro A hA
  obtain ⟨D,hD,hTrial⟩ := hReplay A hA
  apply negligible_of_average
  have hHard := hg D hD
  convert hHard using 2 with n
  have hComp (law : PMF (ExpansionPair n)) :
      (law.map packExpansion).bind (fun x => (D.activate n [] x).map (fun a => a.2.headD false)) =
      averageExpansion g A n (depthBits A n) (switchBits A n) law := by
    rw [PMF.bind_map,← averageGiven_comm]
    congr 1
    funext p
    exact hTrial n p
  have hReal := hComp ((PMF.uniformOfFintype (Label n)).map (expPair g n))
  have hIdeal := hComp (PMF.uniformOfFintype (ExpansionPair n))
  rw [packExpansion_real] at hReal
  rw [packExpansion_uniform] at hIdeal
  unfold averageAdvantage
  rw [← hReal, ← hIdeal, PMF.bind_map]
  rfl

end PPSLattice.UniformPRF

end FILE_GGMSecurity

section FILE_GGMNativeTrial

open QAlgorithms.Complexity Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

private theorem fixedReplay_law (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (clock : Str) (d k : ℕ) (p : ExpansionPair clock.length) :
    let n := clock.length
    (AvgPHETH.uniformDist ((oracleFuel A).eval n*(oracleSlot A).eval n)).map
      (fun coins => Replay.run (oracleNativeStep A (expansionWord g))
        (replayTapes A (oracleFrameBudget A) clock (packExpansion p) d k coins)) =
    testExpansion g A n d k p := by
  let n := clock.length
  let fuel := List.replicate ((oracleFuel A).eval n) false
  let cap := List.replicate ((oracleFrameBudget A).eval n) false
  let block := List.replicate ((oracleSlot A).eval n) false
  let cfg : Replay.Config := (oracleContext clock d k (packExpansion p),cap,block)
  let f := oracleNativeStep A (expansionWord g)
  let b := encodeFrame ([],[]) [] []
  let kf (coins : Str) := Replay.run f (fuel,cfg,(false,false,b),coins)
  have hTape : fuel.length*block.length = (oracleFuel A).eval n*(oracleSlot A).eval n := by
    simp [fuel,block]
  change (AvgPHETH.uniformDist ((oracleFuel A).eval n*(oracleSlot A).eval n)).map
    (kf ∘ List.take (fuel.length*block.length)) = _
  rw [← PMF.map_comp,← hTape,HILLBridge.uniformDist_take le_rfl]
  change (AvgPHETH.uniformDist (fuel.length*cfg.2.2.length)).map kf = _
  rw [Replay.run_uniform]
  have hBlock : block.length = A.p.eval n+2*(n+1) := by simp [block,oracleSlot]
  let inv (remaining : ℕ) (memo : DepthMemo n) (_st _input : Str) : Prop :=
    memo.WellSized (A.p.eval n) ∧ memo.entries+remaining ≤ A.p.eval n+1
  have hInv (remaining : ℕ) (memo : DepthMemo n) (st input : Str)
      (hm : inv (remaining+1) memo st input)
      (r : Str × Str) (hr : r ∈ (A.activate n st input).support)
      (q : Str) (hq : decodeMove r.2 = .query q)
      (t : DepthMemo n × Str)
      (ht : t ∈ (depthResponse g n d (injectExpansion (thresholdDraw g n k) k (PMF.pure p)) memo q).support) :
      (encodeFrame (packDepthMemo t.1) r.1 t.2).length ≤ cap.length ∧ inv remaining t.1 r.1 t.2 := by
    have hrLen : r.1.length ≤ A.p.eval n ∧ r.2.length ≤ A.p.eval n := by
      obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      exact ⟨List.length_take_le _ _,List.length_take_le _ _⟩
    have hCanonical : q = (BeyondDS.untup r.2).getD 1 [] := by
      unfold decodeMove at hq
      dsimp only at hq
      split at hq <;> simp_all
    have hQ : q.length ≤ A.p.eval n :=
      hCanonical ▸ (BeyondDS.untup_field_length_le r.2 1).trans hrLen.2
    obtain ⟨hw,hc,hv⟩ := depthResponse_supported_sizes g n d (A.p.eval n) _ memo q hm.1 hQ t ht
    have hTotal : t.1.entries+remaining ≤ A.p.eval n+1 := by
      have := hm.2
      omega
    exact ⟨by simpa only [cap,List.length_replicate] using
      encodeDepthFrame_bound A n t.1 r.1 t.2 hw (by omega) hrLen.1 hv.le,hw,hTotal⟩
  have hStart : inv fuel.length ([],[]) [] [] :=
    ⟨emptyDepthMemo_wellSized _ _,by simp [DepthMemo.entries,fuel,oracleFuel]⟩
  have hFull := replayLaw_eq_oracleIter g A clock d k p cap block hBlock inv hInv fuel.length ([],[]) [] [] hStart
  simpa only [cfg,f,b,fuel,List.length_replicate,oracleFuel,eval_add,eval_one,testExpansion,n,packDepthMemo,List.map_nil] using hFull

end PPSLattice.UniformPRF

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

private theorem mapThreeTape {α : Type} (a b c : ℕ) (f : Str → α) :
    (AvgPHETH.uniformDist (a+b+c)).map f =
      (AvgPHETH.uniformDist a).bind (fun u =>
        (AvgPHETH.uniformDist b).bind (fun v => (AvgPHETH.uniformDist c).map (fun w => f (u++v++w)))) := by
  rw [← GarbRows.uniformDist_bind_append (a+b) c,PMF.map_bind,← GarbRows.uniformDist_bind_append a b,PMF.bind_bind]
  simp only [PMF.bind_map,PMF.map_comp,Function.comp_def]

/-- The concrete averaged distinguisher has exactly the prescribed law on
any independently allocated tape large enough for the two indices and replay. -/
theorem oracleTest_averaged_law (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (clock : Str) (p : ExpansionPair clock.length) (B : ℕ)
    (hB : depthBits A clock.length+switchBits A clock.length+
      (oracleFuel A).eval clock.length*(oracleSlot A).eval clock.length ≤ B) :
    (AvgPHETH.uniformDist B).map (fun tape => oracleTest A (expansionWord g) (oracleFrameBudget A)
      (clock,packExpansion p,tape)) = averageGiven g A clock.length p := by
  let n := clock.length
  let d := depthBits A n
  let k := switchBits A n
  let R := (oracleFuel A).eval n*(oracleSlot A).eval n
  let native := fun tape => oracleTest A (expansionWord g) (oracleFrameBudget A) (clock,packExpansion p,tape)
  obtain ⟨extra,hB'⟩ := Nat.exists_eq_add_of_le hB
  have hSize : B = d+k+(R+extra) := by simp [hB',d,k,R,n,Nat.add_assoc]
  rw [hSize,mapThreeTape]
  let law (i j : ℕ) := testExpansion g A n i j p
  let avg (i : ℕ) := (AvgPHETH.uniformDist k).bind (law i ∘ decBin)
  trans (AvgPHETH.uniformDist d).bind (avg ∘ decBin)
  · apply GarbRows.bind_congr_support
    intro a ha
    apply GarbRows.bind_congr_support
    intro b hb
    have hA := GarbRows.uniform_length d a ha
    have hK := GarbRows.uniform_length k b hb
    have hEq (u : Str) : native (a++b++u) =
        Replay.run (oracleNativeStep A (expansionWord g))
          (replayTapes A (oracleFrameBudget A) clock (packExpansion p) (decBin a) (decBin b) u) := by
      have hFirst : (a++b++u).take d = a := by rw [List.append_assoc,List.take_left' hA]
      have hSecond : ((a++b++u).drop d).take k = b := by
        rw [List.append_assoc,List.drop_left' hA,List.take_left' hK]
      have hRest : (a++b++u).drop (d+k) = u := by
        rw [← List.drop_drop,List.append_assoc,List.drop_left' hA,List.drop_left' hK]
      change Replay.run (oracleNativeStep A (expansionWord g))
        (replayTapes A (oracleFrameBudget A) clock (packExpansion p)
          (decBin ((a++b++u).take d)) (decBin (((a++b++u).drop d).take k)) ((a++b++u).drop (d+k))) = _
      rw [hFirst,hSecond,hRest]
    rw [show (fun w => oracleTest A (expansionWord g) (oracleFrameBudget A) (clock,packExpansion p,a++b++w)) =
      fun u => Replay.run (oracleNativeStep A (expansionWord g))
          (replayTapes A (oracleFrameBudget A) clock (packExpansion p) (decBin a) (decBin b) u) from funext hEq]
    let run := fun u => Replay.run (oracleNativeStep A (expansionWord g))
      (replayTapes A (oracleFrameBudget A) clock (packExpansion p) (decBin a) (decBin b) u)
    have hTrim (u : Str) : run (u.take R) = run u := by
      simp only [run,replayTapes,List.length_replicate,List.take_take,R,n,Nat.min_self]
    have hLong : (AvgPHETH.uniformDist (R+extra)).map run = (AvgPHETH.uniformDist R).map run := by
      rw [← HILLBridge.uniformDist_take (show R ≤ R+extra by omega),PMF.map_comp]
      exact congrArg (fun f => (AvgPHETH.uniformDist (R+extra)).map f) (funext hTrim).symm
    rw [hLong]
    exact fixedReplay_law g A clock (decBin a) (decBin b) p
  · unfold avg averageGiven
    rw [← PMF.bind_map,HILLBridge.uniform_decBin,PMF.bind_map]
    congr 1
    funext i
    change (AvgPHETH.uniformDist k).bind (law i.val ∘ decBin) = _
    rw [← PMF.bind_map,HILLBridge.uniform_decBin,PMF.bind_map]
    rfl

end PPSLattice.UniformPRF

end FILE_GGMNativeTrial

section FILE_GGMNativeDistinguisher

open QAlgorithms.Complexity Polynomial OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace PPSLattice.UniformPRF

open GarbRows

/-- A public polynomial dominating the two index draws and every replay block.
One extra bit also certifies that the singleton output survives activation. -/
noncomputable def oracleDistinguisherBudget (A : RestrictedDec.Adversary) : ℕ[X] :=
  3*A.p+5+oracleFuel A*oracleSlot A

theorem oracleDistinguisherBudget_ge (A : RestrictedDec.Adversary) (n : ℕ) :
    depthBits A n+switchBits A n+(oracleFuel A).eval n*(oracleSlot A).eval n ≤
      (oracleDistinguisherBudget A).eval n := by
  have hd : depthBits A n ≤ 2*A.p.eval n+3 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hk : switchBits A n ≤ A.p.eval n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [oracleDistinguisherBudget,eval_add,eval_mul,eval_ofNat]
  omega

theorem oracleDistinguisherBudget_pos (A : RestrictedDec.Adversary) (n : ℕ) :
    1 ≤ (oracleDistinguisherBudget A).eval n := by
  simp only [oracleDistinguisherBudget,eval_add,eval_mul,eval_ofNat]
  omega

/-- Read the public unary clock and raw expansion challenge in the stock
adversary activation format. The private state is unused in this one activation. -/
noncomputable def oracleDistinguisherStep (A : RestrictedDec.Adversary) (M : Str → Str) (w : Str) : Str :=
  let fields := ((frameField w 0).drop 1,frameField w 2,frameField w 3)
  BeyondDS.tup [[],[oracleTest A M (oracleFrameBudget A) fields]]

private theorem oracleDistinguisherStep_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (M : Str → Str) (hM : Poly M) : Poly (oracleDistinguisherStep A M) := by
  have hClock : Poly (fun w : Str => (frameField w 0).drop 1) :=
    Poly.comp (f := fun x : Str × ℕ => x.1.drop x.2) poly_drop
      (Poly.pair (frameField_poly 0) (Automatic.Poly.const 1))
  have hFields : Poly (fun w : Str => ((frameField w 0).drop 1,frameField w 2,frameField w 3)) :=
    Poly.pair hClock (Poly.pair (frameField_poly 2) (frameField_poly 3))
  have hBit := Poly.comp (oracleTest_poly A hA M hM (oracleFrameBudget A)) hFields
  have hMove : Poly (fun w : Str => [oracleTest A M (oracleFrameBudget A)
      ((frameField w 0).drop 1,frameField w 2,frameField w 3)]) :=
    Poly.comp Poly.list_cons (Poly.pair hBit (Automatic.Poly.const []))
  have hOut : Poly (fun w : Str => [[],[oracleTest A M (oracleFrameBudget A)
      ((frameField w 0).drop 1,frameField w 2,frameField w 3)]]) := by
    let cons := fun x : Str × List Str => x.1 :: x.2
    exact Poly.comp (f := cons) Poly.list_cons (Poly.pair (Automatic.Poly.const [])
      (Poly.comp (f := cons) Poly.list_cons (Poly.pair hMove (Automatic.Poly.const []))))
  exact Poly.comp (f := BeyondDS.tup) poly_tup hOut

noncomputable def oracleDistinguisher (A : RestrictedDec.Adversary) (M : Str → Str) :
    RestrictedDec.Adversary :=
  ⟨oracleDistinguisherStep A M,oracleDistinguisherBudget A⟩

theorem oracleDistinguisher_valid (A : RestrictedDec.Adversary) (hA : A.Valid)
    (M : Str → Str) (hM : PolyTimeComputable M) : (oracleDistinguisher A M).Valid := by
  have hA' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hA
  have hM' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  have h := oracleDistinguisherStep_poly A hA' M hM'
  exact ⟨((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).stock⟩

theorem oracleDistinguisher_guess_law (A : RestrictedDec.Adversary) (M : Str → Str)
    (n : ℕ) (challenge : Str) :
    (((oracleDistinguisher A M).activate n [] challenge).map (fun r => r.2.headD false)) =
      (AvgPHETH.uniformDist ((oracleDistinguisherBudget A).eval n)).map (fun tape =>
        oracleTest A M (oracleFrameBudget A) ((encNat n).drop 1,challenge,tape)) := by
  unfold RestrictedDec.Adversary.activate AvgPHETH.uniformDist oracleDistinguisher
  simp only [PMF.map_comp]
  congr 1
  funext coins
  simp only [Function.comp_apply,oracleDistinguisherStep,frameField,BeyondDS.untup_tup_checked,
    List.getD_cons_zero,List.getD_cons_succ]
  rw [List.take_of_length_le (by simpa only [List.length_cons,List.length_nil,Nat.zero_add] using
    oracleDistinguisherBudget_pos A n)]
  rfl

theorem oracleDistinguisher_clock_length (n : ℕ) : ((encNat n).drop 1).length = n := by
  simp [encNat]

end PPSLattice.UniformPRF

end FILE_GGMNativeDistinguisher

section FILE_GGMComplete

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.UniformPRF

open GarbRows TwoKeyTree

/-- A pseudorandom two-child expansion gives a uniform PRF secure against
the mission's adaptive chosen-input oracle experiments. -/
theorem ggm_of_expansion (g : ExpansionFamily) (hTime : PolyTimeComputable (expansionWord g))
    (hSecure : ExpansionPseudorandom g) : Secure (PrefixFreeGGM.family g) := by
  apply secure_of_exact_average g hSecure
  intro A hA
  refine ⟨oracleDistinguisher A (expansionWord g),oracleDistinguisher_valid A hA _ hTime,?_⟩
  intro n p
  rw [oracleDistinguisher_guess_law]
  generalize hclk : (encNat n).drop 1 = clock
  have hc : clock.length = n := by rw [← hclk]; exact oracleDistinguisher_clock_length n
  clear hclk
  subst n
  exact oracleTest_averaged_law g A clock p _ (oracleDistinguisherBudget_ge A _)

/-- The construction offers a deterministic native evaluator together with
the adaptive security guarantee, using a uniform expansion alone. -/
private theorem provePRFExists (g : ExpansionFamily) (hTime : PolyTimeComputable (expansionWord g))
    (hSecure : ExpansionPseudorandom g) :
    ∃ F : PRFFamily, OAI.MetricKMedian.Binary.Automatic.Poly (prfWord F) ∧ Secure F :=
  ⟨PrefixFreeGGM.family g,
    PrefixFreeGGM.eval_runtime g (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hTime),
    ggm_of_expansion g hTime hSecure⟩

end PPSLattice.UniformPRF

end FILE_GGMComplete

set_option autoImplicit false
open QAlgorithms.Complexity PPSLattice PPSLattice.UniformPRF PPSLattice.GarbRows
open PPSLattice.TwoKeyTree OAI.MetricKMedian.Binary.Automatic

theorem solution (g : ExpansionFamily)
    (hTime : PolyTimeComputable (expansionWord g))
    (hSecure : ExpansionPseudorandom g) :
    ∃ F : PRFFamily, Poly (fun w : Str => List.ofFn
      (F (BeyondDS.decNat ((BeyondDS.untup w).getD 0 []))
        (readLabel (BeyondDS.decNat ((BeyondDS.untup w).getD 0 []))
          ((BeyondDS.untup w).getD 1 []))
        ((BeyondDS.untup w).getD 2 []))) ∧ Secure F := by
  exact PPSLattice.UniformPRF.provePRFExists g hTime hSecure
