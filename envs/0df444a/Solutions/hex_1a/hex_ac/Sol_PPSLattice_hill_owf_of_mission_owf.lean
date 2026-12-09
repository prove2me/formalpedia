-- Prove2me | solution 1 for PPSLattice.hill_owf_of_mission_owf
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:47:02.704145+00:00
-- url     : https://prove2.me/submissions/ad5ca257-aea1-437b-9c4e-23dafec6b8ba

import Definitions.hex_e0.hex_9c.Def_PPSLattice_OWFExists
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable

set_option autoImplicit false
set_option maxHeartbeats 4500000
open Polynomial QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPSLattice

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] private theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] private theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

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
private noncomputable def program : PolyProgram id (encodeList id) untup :=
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
private noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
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
private noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
private noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
private noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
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

private noncomputable def decNatPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decNat :=
  (((BooleanLists.unpackProgram.comp unaryScan.program).comp BooleanLists.packProgram).comp
    (PolyProgram.listLength encodeBool false)).congr _ (fun w => by
      change (unaryScan.run true w).length = _
      rw [run_unaryScan]
      rfl)

@[fun_prop] private theorem poly_decNat : Poly decNat := ⟨decNatPolyProgram⟩

end BeyondDS

namespace BeyondDS

private theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

end BeyondDS

namespace PPSLattice

@[fun_prop] private theorem poly_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩

@[fun_prop] private theorem poly_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩

@[fun_prop] private theorem poly_getD {α : Type} [Coding α] (a : α) :
    Poly (fun x : List α × ℕ => x.1.getD x.2 a) := by
  simpa only [List.getD_eq_getElem?_getD] using Poly.list_getD a

@[fun_prop] private theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] private theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

/-- Use the first `n` positions of a clock to write at most `n` copies of a bit. -/
private def boundedReplicate (clock : Str) (n : ℕ) (b : Bool) : Str := (clock.take n).map fun _ => b

private theorem boundedReplicate_of_le (clock : Str) (n : ℕ) (b : Bool) (h : n ≤ clock.length) :
    boundedReplicate clock n b = List.replicate n b := by
  simp [boundedReplicate, List.map_const', Nat.min_eq_left h]

@[fun_prop] private theorem poly_boundedReplicate :
    Poly (fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2) := by
  unfold boundedReplicate
  refine Poly.list_map (f := fun (x : Str × ℕ × Bool) (_ : Bool) => x.2.2)
    (as := fun (x : Str × ℕ × Bool) => x.1.take x.2.1) ?_ ?_
  · exact Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst)
  · exact Poly.comp poly_take (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))

namespace NativeTupleMachines

private def decodePair (w : Str) : Str × Str :=
  ((BeyondDS.untup w).getD 0 [], (BeyondDS.untup w).getD 1 [])

@[fun_prop] private theorem poly_decodePair : Poly decodePair := by
  unfold decodePair
  fun_prop

@[simp] private theorem decodePair_tup (x : Str × Str) : decodePair (BeyondDS.tup [x.1,x.2]) = x := by
  simp [decodePair]

private theorem raw_of_poly {f : Str → Str} (hf : Poly f) : PolyTimeComputable f := by
  obtain ⟨M⟩ := hf
  let P : PolyProgram (id : Str → Str) (id : Str → Str) f :=
    ((BooleanLists.packProgram.comp M).comp BooleanLists.unpackProgram).congr f (fun _ => rfl)
  exact ⟨P.stock⟩

end NativeTupleMachines
end PPSLattice

namespace PPSLattice
namespace UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
private theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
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
private theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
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
private theorem map_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [← prod]
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.bind_pure]

/-- Restricting a uniformly sampled Boolean word to its first `a` positions is exactly uniform. -/
private theorem map_prefix (a b : ℕ) :
    (PMF.uniformOfFintype (Fin (a+b) → Bool)).map (fun w (i : Fin a) => w (Fin.castAdd b i)) =
      PMF.uniformOfFintype (Fin a → Bool) := by
  let e₁ : (Fin (a+b) → Bool) ≃ (Fin a ⊕ Fin b → Bool) := Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)
  let e₂ : (Fin a ⊕ Fin b → Bool) ≃ ((Fin a → Bool) × (Fin b → Bool)) := Equiv.sumArrowEquivProdArrow _ _ _
  let e := e₁.trans e₂
  have he : (Prod.fst ∘ e) = (fun w (i : Fin a) => w (Fin.castAdd b i)) := rfl
  rw [← he, ← PMF.map_comp, map_equiv, map_fst]

end UniformCoins
end PPSLattice

namespace PPSLattice
namespace UniformCoins

private theorem map_prefix_of_le {n m : ℕ} (h : n ≤ m) :
    (PMF.uniformOfFintype (Fin m → Bool)).map (fun c (i : Fin n) => c (Fin.castLE h i)) =
      PMF.uniformOfFintype (Fin n → Bool) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact map_prefix n k

private theorem ofFn_take_prefix {n m : ℕ} (h : n ≤ m) (c : Fin m → Bool) :
    (List.ofFn c).take n = List.ofFn (fun i : Fin n => c (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp

end UniformCoins

/-- A uniform sampler may reserve a polynomial upper bound on its fair-coin budget, provided
its native program uses only the stated number of coins on each coded input. -/
private theorem PPTSampler.of_native_prefix {ι : Type} (code : ι → Str) (need : ι → ℕ) (law : ι → PMF Str)
    (f : Str × Str → Str) (hf : Poly f) (p : Polynomial ℕ)
    (hbound : ∀ a, need a ≤ p.eval (code a).length)
    (hprefix : ∀ a r, f (code a, r.take (need a)) = f (code a,r))
    (hlaw : ∀ a, law a = (PMF.uniformOfFintype (Fin (need a) → Bool)).map (fun r => f (code a,List.ofFn r))) :
    PPTSampler code law := by
  refine ⟨fun w => f (NativeTupleMachines.decodePair w), p,
    NativeTupleMachines.raw_of_poly (Poly.comp hf NativeTupleMachines.poly_decodePair), ?_⟩
  intro a
  change law a = (PMF.uniformOfFintype (Fin (p.eval (code a).length) → Bool)).map
    (fun c => f (NativeTupleMachines.decodePair (BeyondDS.tup [code a,List.ofFn c])))
  simp only [show ∀ w, NativeTupleMachines.decodePair (BeyondDS.tup [code a,w]) = (code a,w) from
    fun w => NativeTupleMachines.decodePair_tup (code a,w)]
  rw [hlaw, ← UniformCoins.map_prefix_of_le (hbound a), PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype (Fin (p.eval (code a).length) → Bool)).map)
  funext c
  change f (code a,List.ofFn (fun i : Fin (need a) => c (Fin.castLE (hbound a) i))) = f (code a,List.ofFn c)
  rw [← UniformCoins.ofFn_take_prefix (hbound a), hprefix]

end PPSLattice

namespace PPSLattice

/-- A fixed polynomial with natural coefficients is a polynomial-time binary operation. -/
private theorem poly_eval_fixed (p : ℕ[X]) : Poly (fun n : ℕ => p.eval n) := by
  have hpow (k : ℕ) : Poly (fun n : ℕ => n ^ k) := by
    induction k with
    | zero => simpa only [pow_zero] using (OAI.MetricKMedian.Binary.Automatic.Poly.const (α := ℕ) (1 : ℕ))
    | succ k ih =>
      simp only [pow_succ]
      exact Poly.comp (show Poly (fun x : ℕ × ℕ => x.1 * x.2) from ⟨PolyProgram.natMul⟩)
        (Poly.pair ih Poly.identity)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp (show Poly (fun x : ℕ × ℕ => x.1 + x.2) from ⟨PolyProgram.natAdd⟩)
      (Poly.pair hp hq)
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    change Poly (fun n : ℕ => a * n ^ k)
    exact Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) ⟨PolyProgram.natMul⟩
      (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const a) (hpow k))

private theorem natPolynomial_eval_mono (p : ℕ[X]) {n m : ℕ} (h : n ≤ m) :
    p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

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

private theorem decBin_eq_value (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change Nat.bit b (decBin w) = b.toNat + 2 * Word.value w
    rw [ih, Nat.bit_val, Nat.add_comm]

noncomputable def decBinPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decBin :=
  BooleanLists.valueProgram.congr _ (fun w => (decBin_eq_value w).symm)

@[fun_prop] theorem poly_decBin : Poly decBin := ⟨decBinPolyProgram⟩

end PPSLattice

namespace PPSLattice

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

namespace HILLPowerBounds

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

end HILLPowerBounds

namespace PPSLattice.GarbRows
abbrev Label (n : ℕ) := Fin n → Bool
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

namespace PPSLattice
namespace FixedWidthOWF

private theorem untupAux_prefixed (w cur rest : Str) :
    BeyondDS.untupAux cur (BeyondDS.selfDelim w ++ rest) =
      (cur.reverse ++ w) :: BeyondDS.untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [BeyondDS.selfDelim, BeyondDS.untupAux]
  | cons b w ih =>
    change BeyondDS.untupAux cur (b :: b :: (BeyondDS.selfDelim w ++ rest)) = _
    simpa [BeyondDS.untupAux, List.append_assoc] using ih (b :: cur)

private theorem prefix_left_inverse (w rest : Str) :
    ((BeyondDS.untup (BeyondDS.tup [w] ++ rest)).getD 0 []) = w := by
  simp only [BeyondDS.untup, BeyondDS.tup, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [untupAux_prefixed]
  rfl

private def clockPower : ℕ → Str → Str
  | 0, _ => [false]
  | d+1, w => w.flatMap fun _ => clockPower d w

@[simp] private theorem length_clockPower (d : ℕ) (w : Str) :
    (clockPower d w).length = w.length^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hl (w' : Str) : (w'.flatMap fun _ => clockPower d w).length = w'.length * w.length^d := by
      induction w' with
      | nil => simp
      | cons b ws h => simp [List.flatMap_cons, Nat.add_mul,Nat.add_comm,h,ih]
    rw [clockPower, hl, pow_succ']

@[fun_prop] private theorem poly_clockPower (d : ℕ) : Poly (clockPower d) := by
  induction d with
  | zero => exact OAI.MetricKMedian.Binary.Automatic.Poly.const [false]
  | succ d ih =>
    exact Poly.list_flatMap (f := fun (x : Str) (_ : Bool) => clockPower d x)
      (Poly.comp ih Poly.fst) Poly.identity

def clockCode (d : ℕ) (w : Str) : Str := clockPower d (false :: false :: w)

@[fun_prop] theorem poly_clockCode (d : ℕ) : Poly (clockCode d) := by
  unfold clockCode
  exact Poly.comp (poly_clockPower d) (by fun_prop)

@[simp] private theorem clockCode_length (d : ℕ) (w : Str) :
    (clockCode d w).length = (w.length+2)^d := by
  simp [clockCode, Nat.add_assoc]

def framedPad (clock data : Str) : Str :=
  let frame := BeyondDS.tup [data]
  frame ++ boundedReplicate clock (clock.length-frame.length) false

@[fun_prop] theorem poly_framedPad : Poly (fun p : Str × Str => framedPad p.1 p.2) := by
  unfold framedPad
  dsimp only
  fun_prop

private theorem framedPad_length (clock data : Str) (h : (BeyondDS.tup [data]).length ≤ clock.length) :
    (framedPad clock data).length = clock.length := by
  unfold framedPad
  dsimp only
  rw [boundedReplicate_of_le _ _ _ (Nat.sub_le _ _)]
  simp [Nat.add_sub_of_le h]

private theorem framedPad_read (clock data : Str) : ((BeyondDS.untup (framedPad clock data)).getD 0 []) = data :=
  prefix_left_inverse _ _

/-- Pad the output of a variable-output polynomial-time function to a length determined by
its input length. Equal outputs on any fixed input length are preserved in both directions. -/
theorem fixed_width_of_polytime_exposed (f : Str → Str) (hf : PolyTimeComputable f) :
    ∃ d : ℕ, ∃ F : Str → Str, PolyTimeComputable F ∧
      (∀ x, (F x).length = (x.length+2)^d) ∧
      (∀ x y, x.length = y.length → (F x = F y ↔ f x = f y)) ∧
      (∀ x, F x = framedPad (clockCode d x) (f x)) := by
  have hOn : PolyTimeOn (id : Str → Str) f := ⟨f,hf,fun _ => rfl⟩
  obtain ⟨c,hc⟩ := PolyTimeOn.outputLength_le_pow_of_inputLength_le_pow hOn
    (fun x => x.length+2) 1 (fun _ => by omega) (fun _ => by simp)
  let d := c+2
  let F (x : Str) := framedPad (clockCode d x) (f x)
  have hNative := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hf
  have hF : Poly F := Poly.comp poly_framedPad (Poly.pair (poly_clockCode d) hNative)
  refine ⟨d,F,NativeTupleMachines.raw_of_poly hF,?_,?_,fun _ => rfl⟩
  · intro x
    have hx : (BeyondDS.tup [f x]).length ≤ (clockCode d x).length := by
      rw [BeyondDS.tup_length_eq, clockCode_length]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
      let B := x.length+2
      change 2*((f x).length+0+(0+1)) ≤ B^(c+2)
      have hB : 2 ≤ B := by omega
      have hC : 1 ≤ B^c := Nat.one_le_pow _ _ (by omega)
      have hc' := hc x
      change (f x).length ≤ B^c at hc'
      have hsq : 4 ≤ B^2 := Nat.pow_le_pow_left hB 2
      rw [pow_add]
      calc
        _ ≤ 4*B^c := by omega
        _ ≤ _ := by rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ hsq
    exact (framedPad_length _ _ hx).trans (clockCode_length _ _)
  · intro x y hxy
    constructor
    · intro h
      exact (framedPad_read _ _).symm.trans ((congrArg (fun w => (BeyondDS.untup w).getD 0 []) h).trans
        (framedPad_read _ _))
    · intro h
      have hclock : clockCode d x = clockCode d y := by
        have hp (z : Str) : clockCode d z = List.replicate ((z.length+2)^d) false := by
          have hrep (i : ℕ) (w : Str) : clockPower i w = List.replicate (w.length^i) false := by
            induction i with
            | zero => rfl
            | succ i ih =>
              rw [clockPower]
              have hflat (ws : Str) : (ws.flatMap fun _ => clockPower i w) =
                  List.replicate (ws.length*w.length^i) false := by
                induction ws with
                | nil => simp
                | cons b ws hws =>
                  rw [List.flatMap_cons, hws, ih, ← List.replicate_add]
                  congr 1
                  simp [Nat.add_mul,Nat.add_comm]
              rw [hflat, pow_succ']
          simpa [clockCode, Nat.add_assoc] using hrep d (false :: false :: z)
        rw [hp x, hp y, hxy]
      exact congrArg₂ framedPad hclock h

theorem fixed_width_of_polytime (f : Str → Str) (hf : PolyTimeComputable f) :
    ∃ d : ℕ, ∃ F : Str → Str, PolyTimeComputable F ∧ (∀ x, (F x).length = (x.length+2)^d) ∧
      ∀ x y, x.length = y.length → (F x = F y ↔ f x = f y) := by
  obtain ⟨d,F,hF,hl,he,_⟩ := fixed_width_of_polytime_exposed f hf
  exact ⟨d,F,hF,hl,he⟩

theorem clockCode_eq_of_length (d : ℕ) (x y : Str) (h : x.length = y.length) :
    clockCode d x = clockCode d y := by
  have hp (i : ℕ) (w : Str) : clockPower i w = List.replicate (w.length^i) false := by
    induction i generalizing w with
    | zero => rfl
    | succ i ih =>
      rw [clockPower]
      have hflat (look : Str) : (look.flatMap fun _ => clockPower i w) =
          List.replicate (look.length*w.length^i) false := by
        induction look with
        | nil => simp
        | cons b ws hws =>
          rw [List.flatMap_cons, hws, ih, ← List.replicate_add]
          congr 1
          simp [Nat.add_mul,Nat.add_comm]
      rw [hflat,pow_succ']
  simp [clockCode,hp,h]

private def extractPayload : Transducer where
  Q := Option Bool
  initial := some false
  next s b := match s with
    | none => (none,[b])
    | some false => (some (!b),[])
    | some true => (if b then some true else none,[])
  finish _ := []

private theorem extractPayload_copy (w : Str) : extractPayload.run none w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

private theorem extractPayload_encAdvice (n : ℕ) (w : Str) :
    extractPayload.run (some false) (HILL.PRG.encAdvice n 0 w) = w := by
  unfold HILL.PRG.encAdvice HILL.PRG.enc
  induction n with
  | zero => exact extractPayload_copy w
  | succ n ih => exact ih

private theorem tally_linear : Poly (fun w : Str => List.replicate w.length true) := by
  have h : Poly (fun w : Str => w.map fun _ => true) :=
    Poly.list_map (f := fun (_ : Str) (_ : Bool) => true)
      (OAI.MetricKMedian.Binary.Automatic.Poly.const true) Poly.identity
  simpa [List.map_const'] using h

private theorem ptimeParam_identity : HILL.PRG.PTimeParam id := by
  refine ⟨?_, ?_⟩
  · refine ⟨1,by decide,?_⟩
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [id_eq,Nat.cast_one,pow_one,one_mul]
    exact ⟨(div_le_one (by linarith)).mpr hn' |>.trans hn', le_rfl⟩
  · exact NativeTupleMachines.raw_of_poly tally_linear

private theorem ptimeParam_width (d : ℕ) : HILL.PRG.PTimeParam (fun n => (n+2)^d) := by
  refine ⟨?_, ?_⟩
  · let C := 3^d+d+1
    have hd : d ≤ C := (Nat.le_add_left d (3^d)).trans (Nat.le_succ _)
    have hC : 0 < C := Nat.succ_pos _
    refine ⟨C,hC,?_⟩
    intro n hn
    have hnC : 1 ≤ C*n^C := Nat.one_le_iff_ne_zero.mpr
      (Nat.ne_of_gt (Nat.mul_pos hC (Nat.pow_pos hn)))
    have hnP : 1 ≤ (n+2)^d := Nat.one_le_pow _ _ (by omega)
    have hnR : 1 ≤ ((C*n^C : ℕ) : ℝ) := by exact_mod_cast hnC
    have hpR : 1 ≤ (((n+2)^d : ℕ) : ℝ) := by exact_mod_cast hnP
    have hcap : (n+2)^d ≤ C*n^C := by
      calc
        _ ≤ (3*n)^d := Nat.pow_le_pow_left (by omega) _
        _ = 3^d*n^d := by rw [mul_pow]
        _ ≤ _ := Nat.mul_le_mul (by unfold C; omega) (Nat.pow_le_pow_right hn hd)
    constructor
    · have hD : 1 / (((C*n^C : ℕ) : ℝ)) ≤ (((n+2)^d : ℕ) : ℝ) :=
        ((div_le_one (by linarith)).mpr hnR).trans hpR
      simpa only [Nat.cast_mul, Nat.cast_pow, Real.rpow_natCast] using hD
    · have hD : (((n+2)^d : ℕ) : ℝ) ≤ ((C*n^C : ℕ) : ℝ) := by exact_mod_cast hcap
      simpa only [Nat.cast_mul, Nat.cast_pow, Real.rpow_natCast] using hD
  · have h : Poly (fun w : Str => List.replicate ((clockCode d w).length) true) :=
      Poly.comp tally_linear (poly_clockCode d)
    exact NativeTupleMachines.raw_of_poly (by simpa using h)

/-- The padded function gives a HILL ensemble with the same input-length parameter and a
uniformly computable exact-width output. No hardness implication is used in this bridge. -/
theorem hill_ensemble_of_polytime_exposed (f : Str → Str) (hf : PolyTimeComputable f) :
    ∃ (d : ℕ) (E : HILL.PRG.FunEns), E.PTime (fun _ => 0) ∧ E.t = id ∧
      (∀ n x y, x.length = n → y.length = n → (E.f 0 n x = E.f 0 n y ↔ f x = f y)) ∧
      ∀ n x, E.f 0 n x = framedPad (clockCode d x) (f x) := by
  obtain ⟨d,F,hF,hlen,hEq,hE⟩ := fixed_width_of_polytime_exposed f hf
  let E : HILL.PRG.FunEns := ⟨id, fun n => (n+2)^d, fun _ _ w => F w⟩
  refine ⟨d,E,⟨ptimeParam_identity,ptimeParam_width d,⟨0,by simp⟩,?_⟩,rfl,?_,fun n x => hE x⟩
  · have hFNative := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hF
    let M : PolyProgram id id (fun w : Str => F (extractPayload.run (some false) w)) :=
      (((extractPayload.program.comp BooleanLists.packProgram).comp hFNative.program).comp
        BooleanLists.unpackProgram).congr _ (fun _ => rfl)
    refine ⟨_,⟨M.stock⟩,?_⟩
    intro n x hx
    have hxlen : x.length = n := by
      change x ∈ Levin2003.cube n at hx
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
      exact List.length_ofFn
    change F (extractPayload.run (some false) (HILL.PRG.encAdvice n 0 x)) = F x ∧
      (F x).length = (n+2)^d
    rw [extractPayload_encAdvice, hlen, hxlen]
    simp
  · intro n x y hx hy
    exact hEq x y (hx.trans hy.symm)

theorem hill_ensemble_of_polytime (f : Str → Str) (hf : PolyTimeComputable f) :
    ∃ E : HILL.PRG.FunEns, E.PTime (fun _ => 0) ∧ E.t = id ∧
      ∀ n x y, x.length = n → y.length = n → (E.f 0 n x = E.f 0 n y ↔ f x = f y) := by
  obtain ⟨_,E,hE,hT,hEq,_⟩ := hill_ensemble_of_polytime_exposed f hf
  exact ⟨E,hE,hT,hEq⟩

end FixedWidthOWF
end PPSLattice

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

private theorem fixedBits_to_ofFn (w k : ℕ) :
    AvoidPlast.fixedBits w k = List.ofFn (fun i : Fin w => k.testBit i.val) := by
  apply List.ext_getElem
  · simp [AvoidPlast.fixedBits]
  · intro i hi hj
    simp [AvoidPlast.fixedBits]

theorem mass_fixedBits_ge (w k : ℕ) :
    ((2^w : ℕ) : ENNReal)⁻¹ ≤ (AvgPHETH.uniformDist w) (AvoidPlast.fixedBits w k) := by
  classical
  let f : (Fin w → Bool) → Str := List.ofFn
  let z : Fin w → Bool := fun i => k.testBit i.val
  rw [fixedBits_to_ofFn]
  change _ ≤ ((PMF.uniformOfFintype (Fin w → Bool)).map f) (f z)
  rw [PMF.map_apply]
  refine le_trans ?_ (ENNReal.le_tsum z)
  simp [PMF.uniformOfFintype_apply]

/-- A polynomial-size range of guessed coin counts costs only a polynomial factor in
success probability. This is independent of whether the original count is efficiently
computable, and uses the nonnegativity of a success probability. -/
theorem guess_success_bound (B k : ℕ) (hk : k ≤ B) (K : Str → PMF Bool) :
    let fixed := (AvgPHETH.uniformDist k).bind K
    let guessed := (AvgPHETH.uniformDist (B.size+B)).bind (fun r => K (guessedCoins B r))
    (fixed true).toReal ≤ (2*(B+1) : ℝ)*(guessed true).toReal := by
  let fixed := (AvgPHETH.uniformDist k).bind K
  let G := fun guess =>
    (AvgPHETH.uniformDist B).bind (fun coins => K (coins.take (decBin guess)))
  let guessed := (AvgPHETH.uniformDist B.size).bind G
  have hguess : ((AvgPHETH.uniformDist (B.size+B)).bind (fun r => K (guessedCoins B r))) = guessed := by
    rw [← GarbRows.uniformDist_bind_append B.size B,PMF.bind_bind]
    apply GarbRows.bind_congr_support
    intro a ha
    rw [PMF.bind_map]
    apply GarbRows.bind_congr_support
    intro b hb
    have hal := GarbRows.uniform_length B.size a ha
    have hbl := GarbRows.uniform_length B b hb
    have hAt : (a++b).take B.size = a := hal ▸ List.take_left
    have hAd : (a++b).drop B.size = b := hal ▸ List.drop_left
    simp [Function.comp_apply,guessedCoins,hAt,hAd,List.take_of_length_le hbl.le]
  let code := AvoidPlast.fixedBits B.size k
  have hbin : decBin code = k :=
    decBin_fixedBits_of_lt _ _ (hk.trans_lt (Nat.lt_size_self B))
  have hG : G code = fixed := by
    unfold G fixed
    rw [hbin]
    change (AvgPHETH.uniformDist B).bind (K ∘ List.take k) = _
    rw [← PMF.bind_map, uniformDist_take hk]
  have hmass : (((2^B.size : ℕ) : ENNReal)⁻¹)*(fixed true) ≤ guessed true := by
    have hle := mass_fixedBits_ge B.size k
    change (((2^B.size : ℕ) : ENNReal)⁻¹)*(fixed true) ≤ ((AvgPHETH.uniformDist B.size).bind G) true
    rw [PMF.bind_apply]
    calc
      _ ≤ (AvgPHETH.uniformDist B.size) code * (G code) true := by rw [hG]; exact mul_le_mul' hle le_rfl
      _ ≤ _ := ENNReal.le_tsum code
  have hr := ENNReal.toReal_mono (PMF.apply_ne_top guessed true) hmass
  have hpow : 0 < ((2^B.size : ℕ) : ℝ) := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hr
  have ht : (fixed true).toReal ≤ ((2^B.size : ℕ) : ℝ)*(guessed true).toReal := by
    rw [← div_eq_inv_mul] at hr
    simpa only [mul_comm] using (div_le_iff₀ hpow).mp hr
  change (fixed true).toReal ≤ _
  rw [hguess]
  exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast two_pow_size_le B) ENNReal.toReal_nonneg)

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

/-- Rewrite the HILL finite counting law as the mission's PMF success event. -/
theorem uniformProb_image {α β : Type} [Fintype α] [Nonempty α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (P : β → Prop) [DecidablePred P] :
    HILL.PRG.uniformProb (Finset.univ.image f) P =
      (((PMF.uniformOfFintype α).map (fun r => decide (P (f r)))) true).toReal := by
  classical
  unfold HILL.PRG.uniformProb
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hf,Finset.card_univ,
    PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · calc
      _ = ∑ a : α, if P (f a) then ((Fintype.card α : ℝ)⁻¹) else 0 := by
        rw [← Finset.sum_filter,Finset.sum_const]
        simp [div_eq_mul_inv]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hp : P (f a) <;> simp [hp,PMF.uniformOfFintype_apply,ENNReal.toReal_inv]
  · intro r hr
    split
    · exact PMF.apply_ne_top _ _
    · simp

theorem uniformProb_cube_prod (n m : ℕ) (P : Str × Str → Prop) [DecidablePred P] :
    HILL.PRG.uniformProb (Levin2003.cube n ×ˢ Levin2003.cube m) P =
      (((AvgPHETH.uniformDist n).bind fun x =>
        (AvgPHETH.uniformDist m).map fun r => decide (P (x,r))) true).toReal := by
  classical
  let f := fun p : (Fin n → Bool) × (Fin m → Bool) => (List.ofFn p.1, List.ofFn p.2)
  have hf : Function.Injective f := by
    intro x y he
    exact Prod.ext (List.ofFn_injective (congrArg Prod.fst he)) (List.ofFn_injective (congrArg Prod.snd he))
  have hg : (Finset.univ.image f) = Levin2003.cube n ×ˢ Levin2003.cube m := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, Levin2003.cube]
    constructor
    · rintro ⟨⟨x,r⟩,rfl⟩
      exact ⟨⟨x,rfl⟩,⟨r,rfl⟩⟩
    · rintro ⟨⟨x,hx⟩,⟨r,hr⟩⟩
      exact ⟨(x,r),Prod.ext hx hr⟩
  rw [← hg,uniformProb_image f hf P]
  unfold AvgPHETH.uniformDist
  rw [← UniformCoins.prod,PMF.map_bind, PMF.bind_map]
  simp [PMF.map_comp,Function.comp_def,f]

/-- The specific HILL inverter probability in a uniform bit-word PMF form. -/
theorem invSucc_as_pmf (E : HILL.PRG.FunEns) (A : HILL.PRG.Adv) (n : ℕ) :
    HILL.PRG.invSucc E A n =
      (((AvgPHETH.uniformDist (E.t n)).bind fun x =>
        (AvgPHETH.uniformDist (A.coins n)).map fun r =>
          let out := A.run (HILL.PRG.enc n (E.f 0 n x ++ r))
          decide (out ∈ Levin2003.cube (E.t n) ∧ E.f 0 n out = E.f 0 n x)) true).toReal := by
  unfold HILL.PRG.invSucc
  exact uniformProb_cube_prod _ _ _

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open FixedWidthOWF

private def hillInput (d : ℕ) (budget : ℕ[X]) (nField raw tape : Str) : Str :=
  let n := BeyondDS.decNat nField
  nField ++ framedPad (clockCode d (nField.take n)) raw ++ guessedCoins (budget.eval n) tape

private def hillStep (A : Str → Str) (d : ℕ) (budget : ℕ[X]) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  BeyondDS.tup [[],A (hillInput d budget (fs.getD 0 []) (fs.getD 2 []) (fs.getD 3 []))]

private theorem poly_hillInput (d : ℕ) (B : ℕ[X]) :
    Poly (fun p : Str × Str × Str => hillInput d B p.1 p.2.1 p.2.2) := by
  unfold hillInput
  dsimp only
  let n (p : Str × Str × Str) := BeyondDS.decNat p.1
  have hn : Poly n := Poly.comp BeyondDS.poly_decNat Poly.fst
  have hpref : Poly (fun p : Str × Str × Str => p.1.take (n p)) :=
    Poly.comp poly_take (Poly.pair Poly.fst hn)
  have hclk := Poly.comp (poly_clockCode d) hpref
  have hY : Poly (fun p : Str × Str × Str => p.2.1) := Poly.comp Poly.fst Poly.snd
  have hR : Poly (fun p : Str × Str × Str => p.2.2) := Poly.comp Poly.snd Poly.snd
  have hp : Poly (fun p : Str × Str × Str => framedPad (clockCode d (p.1.take (n p))) p.2.1) :=
    Poly.comp poly_framedPad (Poly.pair hclk hY)
  have hcoin := Poly.comp poly_guessedCoins (Poly.pair (Poly.comp (poly_eval_fixed B) hn) hR)
  exact Poly.comp Poly.list_append (Poly.pair (Poly.comp Poly.list_append (Poly.pair Poly.fst hp)) hcoin)

private theorem poly_hillStep (A : Str → Str) (hA : Poly A) (d : ℕ) (budget : ℕ[X]) :
    Poly (hillStep A d budget) := by
  unfold hillStep
  dsimp only
  let f (j : ℕ) (w : Str) := (BeyondDS.untup w).getD j []
  have hf (j : ℕ) : Poly (f j) := by unfold f; fun_prop
  have hin := Poly.comp (poly_hillInput d budget) (Poly.pair (hf 0) (Poly.pair (hf 2) (hf 3)))
  have hout := Poly.comp hA hin
  have hlist : Poly (fun w : Str => [[],A (hillInput d budget (f 0 w) (f 2 w) (f 3 w))]) :=
    Poly.comp (f := fun p : Str × List Str => p.1::p.2) Poly.list_cons
      (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const [])
      (Poly.comp Poly.list_cons (Poly.pair hout (OAI.MetricKMedian.Binary.Automatic.Poly.const []))))
  exact Poly.comp poly_tup hlist

/-- Simulate the HILL inverter under a fair polynomial-sized reserve. The step machine
feeds it a guessed coin count and the fixed-width encoding of the mission challenge. -/
noncomputable def hillInverter (A : HILL.PRG.Adv) (d : ℕ) (B : ℕ[X]) :
    RestrictedDec.Adversary :=
  ⟨hillStep A.run d B,2*B+X⟩

theorem hillInverter_valid (A : HILL.PRG.Adv) (d : ℕ) (B : ℕ[X]) :
    (hillInverter A d B).Valid := by
  exact NativeTupleMachines.raw_of_poly (poly_hillStep A.run
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable A.polyTime) d B)

theorem hillInverter_p (A : HILL.PRG.Adv) (d : ℕ) (B : ℕ[X]) (n : ℕ) :
    (hillInverter A d B).p.eval n = 2*B.eval n+n := by simp [hillInverter]

theorem hillInverter_f (A : HILL.PRG.Adv) (d : ℕ) (B : ℕ[X]) (n : ℕ)
    (raw coins clock : Str) (h : clock.length = n) :
    (hillInverter A d B).f (BeyondDS.tup [encNat n,[],raw,coins]) =
      BeyondDS.tup [[],A.run (HILL.PRG.enc n
        (framedPad (clockCode d clock) raw ++ guessedCoins (B.eval n) coins))] := by
  unfold hillInverter hillStep
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ]
  unfold hillInput
  simp only [BeyondDS.decNat_encNat_checked]
  have hl : ((encNat n).take n).length = clock.length := by
    rw [h,List.length_take, Nat.min_eq_left]
    simp [encNat]
  rw [clockCode_eq_of_length d _ _ hl]
  simp [HILL.PRG.enc, encNat, List.append_assoc]

end PPSLattice.HILLBridge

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

namespace PPSLattice.HILLBridge

open FixedWidthOWF

private theorem cube_length (n : ℕ) (x : Str) (hx : x ∈ Levin2003.cube n) :
    x.length = n := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  simp

private theorem true_bind_mono {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (h : ∀ a ∈ p.support, f a true ≤ g a true) : (p.bind f) true ≤ (p.bind g) true := by
  classical
  simp only [PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases hm : a ∈ p.support
  · gcongr
    exact h a hm
  · simp [PMF.mem_support_iff] at hm
    simp [hm]

private theorem pure_true_imp (b c : Bool) (h : b = true → c = true) :
    (PMF.pure b) true ≤ (PMF.pure c) true := by
  cases b <;> cases c <;> simp_all [PMF.pure_apply]

private noncomputable def missionSuccess (f : Str → Str) (I : RestrictedDec.Adversary) (n : ℕ) : ℝ :=
  (((AvgPHETH.uniformDist n).bind fun x =>
      (I.activate n [] (f x)).map fun r => decide (f r.2 = f x)) true).toReal

/-- A concrete HILL inverter yields a uniform mission inverter with at most polynomial
loss. The only advice potentially carried by the HILL coin count is guessed. -/
theorem hill_success_le_mission (f : Str → Str) (d : ℕ) (E : HILL.PRG.FunEns)
    (hT : E.t = id)
    (hEq : ∀ n x y, x.length = n → y.length = n → (E.f 0 n x = E.f 0 n y ↔ f x = f y))
    (hPad : ∀ n x, E.f 0 n x = framedPad (clockCode d x) (f x))
    (A : HILL.PRG.Adv) (B : ℕ[X]) (n : ℕ) (hbound : A.coins n ≤ B.eval n) :
    HILL.PRG.invSucc E A n ≤
      (2*(B.eval n+1) : ℝ) * missionSuccess f (hillInverter A d B) n := by
  classical
  let K (coins : Str) := (AvgPHETH.uniformDist n).bind fun x =>
    let out := A.run (HILL.PRG.enc n (E.f 0 n x ++ coins))
    PMF.pure (decide (out ∈ Levin2003.cube n ∧ E.f 0 n out = E.f 0 n x))
  let b := B.eval n
  let I := hillInverter A d B
  let U := (AvgPHETH.uniformDist (A.coins n)).bind K
  let J := (AvgPHETH.uniformDist (b.size+b)).bind (fun r => K (guessedCoins b r))
  have hU : HILL.PRG.invSucc E A n = (U true).toReal := by
    rw [invSucc_as_pmf,hT]
    unfold U K
    change (((AvgPHETH.uniformDist n).bind fun x =>
      (AvgPHETH.uniformDist (A.coins n)).map fun r =>
        let out := A.run (HILL.PRG.enc n (E.f 0 n x ++ r))
        decide (out ∈ Levin2003.cube n ∧ E.f 0 n out = E.f 0 n x)) true).toReal = _
    congr 2
    exact PMF.bind_comm _ _ _
  have hJ : (U true).toReal ≤ (2*(b+1) : ℝ)*(J true).toReal :=
    guess_success_bound b (A.coins n) hbound K
  have hp : I.p.eval n = 2*b+n := hillInverter_p A d B n
  have hpref : b.size+b ≤ I.p.eval n := by
    rw [hp]
    have hb := size_le_budget b
    omega
  have hJlong : J = (AvgPHETH.uniformDist (I.p.eval n)).bind (fun r => K (guessedCoins b r)) := by
    have h := uniformDist_take hpref
    unfold J
    rw [← h, PMF.bind_map]
    simp only [Function.comp_def,guessedCoins_prefix]
  have hM : (J true).toReal ≤ missionSuccess f I n := by
    rw [hJlong]
    unfold K missionSuccess
    rw [PMF.bind_comm (AvgPHETH.uniformDist (I.p.eval n)) (AvgPHETH.uniformDist n)]
    apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    apply true_bind_mono
    intro x hx
    have hlen : x.length = n := GarbRows.uniform_length n x hx
    unfold RestrictedDec.Adversary.activate
    rw [PMF.map_comp]
    let event (r : Str) := decide
      (f (((BeyondDS.untup (I.f (BeyondDS.tup [encNat n,[],f x,r]))).getD 1 []).take (I.p.eval n)) = f x)
    have he : ((fun r : Str × Str => decide (f r.2 = f x)) ∘
      (fun c : Fin (I.p.eval n) → Bool =>
        let out := BeyondDS.untup (I.f (BeyondDS.tup [encNat n,[],f x,List.ofFn c]))
        ((out.getD 0 []).take (I.p.eval n),(out.getD 1 []).take (I.p.eval n)))) =
      event ∘ List.ofFn := rfl
    rw [he, ← PMF.map_comp]
    change ((AvgPHETH.uniformDist (I.p.eval n)).bind _ ) true ≤
      ((AvgPHETH.uniformDist (I.p.eval n)).bind (fun r => PMF.pure (event r))) true
    apply true_bind_mono
    intro r hr
    let original := A.run (HILL.PRG.enc n (E.f 0 n x ++ guessedCoins b r))
    let keep := (BeyondDS.untup (I.f (BeyondDS.tup [encNat n,[],f x,r]))).getD 1 []
    change (PMF.pure (decide (original ∈ Levin2003.cube n ∧ E.f 0 n original = E.f 0 n x))) true ≤
      (PMF.pure (decide (f (keep.take (I.p.eval n)) = f x))) true
    apply pure_true_imp
    intro hsucc
    obtain ⟨hCube,hE⟩ := of_decide_eq_true hsucc
    have ho : original.length = n := cube_length n original hCube
    have hk : keep = original := by
      unfold keep
      rw [hillInverter_f A d B n (f x) r x hlen, BeyondDS.untup_tup_checked]
      simp [original,b,hPad]
    apply decide_eq_true
    rw [hk,List.take_of_length_le (by rw [ho,hp]; omega)]
    exact (hEq n original x ho hlen).mp hE
  rw [hU]
  exact hJ.trans (mul_le_mul_of_nonneg_left hM (by positivity))

private theorem polyBounded_budget (B : ℕ[X]) : NoisyOWMPC.PolyBounded
    (fun n => 2*(B.eval n+1)) := by
  obtain ⟨d,hd⟩ := HILLPowerBounds.uniformPowBound_of_polynomial (2*(B+1))
    (fun n => n) (fun n => 2*(B.eval n+1)) (fun n => n+2) 1
    (fun _ => by omega) (fun _ => by simp) (fun _ => by simp)
  exact ⟨d,hd⟩

private theorem hill_negligible_of_bound {μ ν : ℕ → ℝ}
    (hv : NoisyOWMPC.Negligible ν) (hb : ∀ n, μ n ≤ ν n) :
    HILL.PRG.Negligible μ := by
  intro k
  obtain ⟨N,hN⟩ := hv.2 ((k+1 : ℕ) : ℝ) (by positivity)
  refine ⟨max N 2,?_⟩
  intro n hn
  have h2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hpos : 0 < (n:ℝ) := by positivity
  have hlt : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hgap : 1 / (n:ℝ)^(k+1) < 1/(n:ℝ)^k := by
    have hp : 0 < (n:ℝ)^k := by positivity
    have hmul : (n:ℝ)^k*1 < (n:ℝ)^k*n := mul_lt_mul_of_pos_left hlt hp
    exact one_div_lt_one_div_of_lt hp (by simpa [pow_succ] using hmul)
  have hcurr := hN n ((le_max_left _ _).trans hn)
  rw [Real.rpow_neg hpos.le,Real.rpow_natCast] at hcurr
  exact ((hb n).trans (by simpa only [one_div] using hcurr)).trans_lt hgap

/-- The mission's OWF gives an honest, fixed-parameter HILL one-way ensemble. This handles
HILL's merely polynomially bounded coin counts without giving the mission adversary advice. -/
theorem hill_owf_exists (h : OWFExists) : ∃ E : HILL.PRG.FunEns, E.t = id ∧ HILL.PRG.IsOWF E := by
  obtain ⟨f,hf,hhard⟩ := h
  obtain ⟨d,E,hTime,hT,hEq,hPad⟩ := hill_ensemble_of_polytime_exposed f hf
  refine ⟨E,hT,hTime,?_⟩
  intro A
  obtain ⟨c,hc⟩ := A.coinsPoly
  let B : ℕ[X] := Polynomial.C c*X^c+Polynomial.C c
  have hb (n : ℕ) : A.coins n ≤ B.eval n := by simpa [B] using hc n
  have hs : NoisyOWMPC.Negligible (missionSuccess f (hillInverter A d B)) :=
    hhard (hillInverter A d B) (hillInverter_valid A d B)
  apply hill_negligible_of_bound
    (HybridAverages.negligible_mul_of_polyBounded (polyBounded_budget B) hs)
  intro n
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
    hill_success_le_mission f d E hT hEq hPad A B n (hb n)

end PPSLattice.HILLBridge

theorem solution (h : OWFExists) :
    ∃ E : HILL.PRG.FunEns, E.t = id ∧ HILL.PRG.IsOWF E :=
  HILLBridge.hill_owf_exists h
