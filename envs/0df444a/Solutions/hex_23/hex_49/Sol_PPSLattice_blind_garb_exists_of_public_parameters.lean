-- Prove2me | solution 1 for PPSLattice.blind_garb_exists_of_public_parameters
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:44:40.653718+00:00
-- url     : https://prove2.me/submissions/255bce27-8878-4610-b9bb-f10793c6352a

import Definitions.hex_b3.hex_fa.Def_PPSLattice_PublicGarb
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow

set_option autoImplicit false
set_option maxHeartbeats 900000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Polynomial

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

/-- Deterministic algorithms can use any exact polynomial-time change of input code. -/
private theorem PolyTimeOn.recode_native {ι : Type} {oldCode newCode out : ι → Str}
    (h : PolyTimeOn oldCode out) (recode : Str → Str) (hr : Poly recode)
    (hcode : ∀ a, recode (newCode a) = oldCode a) : PolyTimeOn newCode out := by
  obtain ⟨machine, hm, hresult⟩ := h
  have hf : Poly (fun w => machine (recode w)) := Poly.comp (f := machine) (g := recode)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable (f := machine) hm) hr
  refine ⟨fun w => machine (recode w), NativeTupleMachines.raw_of_poly hf, ?_⟩
  intro a
  change machine (recode (newCode a)) = out a
  rw [hcode, hresult]

/-- An exact fair-coin sampler can use a polynomial-time change of input code. Use a
polynomial upper bound on the reserve, and use precisely the old code's coin count. -/
private theorem PPTSampler.recode_native {ι : Type} {oldCode newCode : ι → Str} {law : ι → PMF Str}
    (h : PPTSampler oldCode law) (recode : Str → Str) (hr : Poly recode)
    (hcode : ∀ a, recode (newCode a) = oldCode a)
    (q : ℕ[X]) (hlen : ∀ a, (oldCode a).length ≤ q.eval (newCode a).length) :
    PPTSampler newCode law := by
  obtain ⟨machine, p, hm, hresult⟩ := h
  let need := fun a => p.eval (oldCode a).length
  let f := fun w : Str × Str =>
    let input := recode w.1
    machine (BeyondDS.tup [input, w.2.take (p.eval input.length)])
  have hinput : Poly (fun w : Str × Str => recode w.1) := Poly.comp hr Poly.fst
  have htake : Poly (fun w : Str × Str => w.2.take (p.eval (recode w.1).length)) :=
    Poly.comp poly_take (Poly.pair Poly.snd (Poly.comp (poly_eval_fixed p)
      (Poly.comp Poly.list_length hinput)))
  have hfields : Poly (fun w : Str × Str => [recode w.1, w.2.take (p.eval (recode w.1).length)]) :=
    Poly.comp Poly.list_cons (Poly.pair hinput
      (Poly.comp Poly.list_cons (Poly.pair htake (OAI.MetricKMedian.Binary.Automatic.Poly.const []))))
  have hf : Poly f := Poly.comp (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hm)
    (Poly.comp poly_tup hfields)
  refine PPTSampler.of_native_prefix newCode need law f hf (p.comp q) ?_ ?_ ?_
  · intro a
    exact (natPolynomial_eval_mono p (hlen a)).trans_eq Polynomial.eval_comp.symm
  · intro a r
    simp [f, need, hcode, List.take_take]
  · intro a
    rw [hresult a]
    congr 1
    funext c
    have hl : (List.ofFn c).length = p.eval (oldCode a).length := List.length_ofFn
    simp [f, hcode, List.take_of_length_le hl.le]

/-- The time bound of the code map supplies the polynomial reserve automatically. -/
private theorem PPTSampler.recode_native_auto {ι : Type} {oldCode newCode : ι → Str}
    {law : ι → PMF Str} (h : PPTSampler oldCode law) (recode : Str → Str) (hr : Poly recode)
    (hcode : ∀ a, recode (newCode a) = oldCode a) : PPTSampler newCode law := by
  have hPT : PolyTimeOn newCode oldCode :=
    ⟨recode, NativeTupleMachines.raw_of_poly hr, hcode⟩
  let base := fun a => (newCode a).length + 2
  obtain ⟨d, hd⟩ := hPT.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun _ => by simp [base]) (fun _ => by simp [base])
  apply h.recode_native recode hr hcode ((Polynomial.X + 2)^d)
  intro a
  simpa [base] using hd a

/-- Map the output of a sampler and allow the map to read the original input code. The
original fair-coin budget is preserved. -/
private theorem PPTSampler.map_native {ι : Type} {code : ι → Str} {law : ι → PMF Str}
    (h : PPTSampler code law) (attach : Str × Str → Str) (ha : Poly attach) :
    PPTSampler code (fun a => (law a).map (fun y => attach (code a, y))) := by
  obtain ⟨machine,p,hm,hresult⟩ := h
  let f := fun w : Str => attach ((NativeTupleMachines.decodePair w).1, machine w)
  have hfirst : Poly (fun w => (NativeTupleMachines.decodePair w).1) :=
    Poly.comp Poly.fst NativeTupleMachines.poly_decodePair
  have hf : Poly f := Poly.comp ha (Poly.pair hfirst (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hm))
  refine ⟨f, p, NativeTupleMachines.raw_of_poly hf, ?_⟩
  intro a
  dsimp only
  rw [hresult a, PMF.map_comp]
  congr 1
  funext c
  have hdecode := NativeTupleMachines.decodePair_tup (code a, List.ofFn c)
  change attach (code a, machine (BeyondDS.tup [code a, List.ofFn c])) = f _
  simp only [f, hdecode]

end PPSLattice

namespace PPSLattice.PublicGarb

/-- Serialize the public context alongside the raw cryptographic key. -/
private def pack (lam s ell : ℕ) (raw : Str) : Str :=
  BeyondDS.tup [encNat lam, encNat s, encNat ell, raw]

/-- Decode the public context and raw key from a mission key carrier. Malformed fields use
the same total unary/tuple decoding conventions as the mission. -/
private def unpack (w : Str) : ℕ × ℕ × ℕ × Str :=
  let fs := BeyondDS.untup w
  (BeyondDS.decNat (fs.getD 0 []), BeyondDS.decNat (fs.getD 1 []),
    BeyondDS.decNat (fs.getD 2 []), fs.getD 3 [])

@[simp] private theorem unpack_pack (lam s ell : ℕ) (raw : Str) :
    unpack (pack lam s ell raw) = (lam,s,ell,raw) := by
  simp [unpack, pack]

/-- Attach the public parameters to the setup word. The circuit, input, and simulation
algorithms decode them before calling the source algorithms. -/
private noncomputable def toGarb (G : PublicGarb) : Garb where
  setup lam s ell := (G.setup lam s ell).map (pack lam s ell)
  inpGarb key x :=
    let k := unpack key
    G.inpGarb k.1 k.2.1 k.2.2.1 k.2.2.2 x
  circGarb key C :=
    let k := unpack key
    G.circGarb k.1 k.2.1 k.2.2.1 k.2.2.2 C
  eval := G.eval
  sim key x y :=
    let k := unpack key
    G.sim k.1 k.2.1 k.2.2.1 k.2.2.2 x y
  glen := G.glen

@[simp] private theorem toGarb_setup (G : PublicGarb) (lam s ell : ℕ) :
    G.toGarb.setup lam s ell = (G.setup lam s ell).map (pack lam s ell) := rfl

@[simp] private theorem toGarb_inpGarb (G : PublicGarb) (lam s ell : ℕ) (k x : Str) :
    G.toGarb.inpGarb (pack lam s ell k) x =
      G.inpGarb lam s ell k x := by simp [toGarb]

@[simp] private theorem toGarb_circGarb (G : PublicGarb) (lam s ell : ℕ) (k : Str)
    (C : RestrictedDec.Circuit) :
    G.toGarb.circGarb (pack lam s ell k) C =
      G.circGarb lam s ell k C := by simp [toGarb]

@[simp] private theorem toGarb_sim (G : PublicGarb) (lam s ell : ℕ) (k x y : Str) :
    G.toGarb.sim (pack lam s ell k) x y =
      G.sim lam s ell k x y := by simp [toGarb]

private theorem garbRun_toGarb (G : PublicGarb) (A : RestrictedDec.Adversary)
    (lam s ell : ℕ) (k : Str) (b : Bool) (fuel ph : ℕ) (x st input : Str) :
    garbRun G.toGarb A lam s ell (pack lam s ell k) b fuel ph x st input =
      G.run A lam s ell k b fuel ph x st input := by
  induction fuel generalizing ph x st input with
  | zero => rfl
  | succ fuel ih =>
    rw [garbRun, run]
    congr 1
    funext r
    cases h : decGMove r.2 with
    | query C => cases C <;> simp [ih]
    | input x' => simp [ih]
    | circ C => cases C <;> simp [ih]
    | guess b' => rfl

/-- Attaching the public size parameters changes neither the sequence of adversary
messages nor the distribution of the final success bit. -/
private theorem garbGame_toGarb (G : PublicGarb) (A : RestrictedDec.Adversary) (lam : ℕ) :
    garbGame G.toGarb A lam = G.game A lam := by
  simp [garbGame, game, Function.comp_def, garbRun_toGarb]

private theorem key_support (G : PublicGarb) (lam s ell : ℕ) (w : Str)
    (hw : w ∈ (G.toGarb.setup lam s ell).support) :
    ∃ k ∈ (G.setup lam s ell).support, pack lam s ell k = w :=
  PMF.mem_support_map_iff _ _ _ |>.mp hw

private theorem isBlindGarb_toGarb (G : PublicGarb) (h : G.IsBlind) : G.toGarb.IsBlindGarb := by
  obtain ⟨hlen, hcorrect, hsecurity, hsim⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam s ell hlam hs hell w hw C hC Ct hCt
    obtain ⟨k, hk, rfl⟩ := G.key_support lam s ell w hw
    simpa [toGarb] using hlen lam s ell hlam hs hell k hk C hC Ct (by simpa using hCt)
  · intro lam s ell hlam hs hell w hw C hC x hx Ct hCt
    obtain ⟨k, hk, rfl⟩ := G.key_support lam s ell w hw
    simpa [toGarb] using hcorrect lam s ell hlam hs hell k hk C hC x hx Ct (by simpa using hCt)
  · intro A hA
    simpa only [garbGame_toGarb] using hsecurity A hA
  · intro lam s ell hlam hs hell w hw C hC x hx
    obtain ⟨k, hk, rfl⟩ := G.key_support lam s ell w hw
    simpa [toGarb] using hsim lam s ell hlam hs hell k hk C hC x hx

private def canonUnary (w : Str) : Str := boundedReplicate w (BeyondDS.decNat w) true ++ [false]

private theorem canonUnary_eq (w : Str) : canonUnary w = encNat (BeyondDS.decNat w) := by
  rw [canonUnary, boundedReplicate_of_le _ _ _ (BeyondDS.decNat_le_length w)]
  rfl

@[fun_prop] private theorem poly_canonUnary : Poly canonUnary := by
  unfold canonUnary
  fun_prop

private def unaryHeader (w : Str) : List Str :=
  let fs := BeyondDS.untup w
  [canonUnary (fs.getD 0 []), canonUnary (fs.getD 1 []),
    canonUnary (fs.getD 2 []), fs.getD 3 []]

@[fun_prop] private theorem poly_unaryHeader : Poly unaryHeader := by
  unfold unaryHeader
  fun_prop

private theorem unaryHeader_eq (w : Str) :
    unaryHeader w = [encNat (unpack w).1, encNat (unpack w).2.1,
      encNat (unpack w).2.2.1, (unpack w).2.2.2] := by
  simp [unaryHeader, unpack, canonUnary_eq]

private def flatten (w : Str) : Str :=
  let fs := BeyondDS.untup w
  BeyondDS.tup (unaryHeader (fs.getD 0 []) ++ fs.tail)

private theorem poly_flatten : Poly flatten := by
  unfold flatten
  fun_prop

private theorem flatten_eq (key : Str) (args : List Str) :
    flatten (BeyondDS.tup (key :: args)) = argsCode (unpack key) args := by
  simp [flatten, argsCode, unaryHeader_eq]

private def attachSetup (a : Str × Str) : Str :=
  BeyondDS.tup (BeyondDS.untup a.1 ++ [a.2])

private theorem poly_attachSetup : Poly attachSetup := by
  unfold attachSetup
  fun_prop

private theorem point_reindex {ι κ : Type} {code out : κ → Str}
    (h : PolyTimeOn code out) (i : ι → κ) :
    PolyTimeOn (code ∘ i) (out ∘ i) := by
  obtain ⟨M, hM, hrun⟩ := h
  exact ⟨M, hM, fun a => hrun (i a)⟩

private theorem sampler_reindex {ι κ : Type} {code : κ → Str} {out : κ → PMF Str}
    (h : PPTSampler code out) (i : ι → κ) :
    PPTSampler (code ∘ i) (out ∘ i) := by
  obtain ⟨M, p, hM, hrun⟩ := h
  exact ⟨M, p, hM, fun a => hrun (i a)⟩

/-- Encoding the public context in the key preserves the mission's exact polynomial-time
interfaces. The two samplers that read the key drop unused fair coins after recoding. -/
private theorem efficient_toGarb (G : PublicGarb) (h : G.Efficient) : G.toGarb.Efficient := by
  obtain ⟨hs, hi, hc, he, hm⟩ := h
  refine ⟨?_, ?_, ?_, he, ?_⟩
  · change PPTSampler (fun a : ℕ × ℕ × ℕ => BeyondDS.tup [encNat a.1, encNat a.2.1, encNat a.2.2])
      (fun a => (G.setup a.1 a.2.1 a.2.2).map
        (fun k => BeyondDS.tup [encNat a.1, encNat a.2.1, encNat a.2.2, k]))
    simpa [attachSetup] using hs.map_native attachSetup poly_attachSetup
  · let i := fun a : Str × Str => (unpack a.1,a.2)
    exact (point_reindex hi i).recode_native flatten poly_flatten (fun a => flatten_eq a.1 [a.2])
  · let i := fun a : Str × RestrictedDec.Circuit => (unpack a.1,a.2)
    exact (sampler_reindex hc i).recode_native_auto flatten poly_flatten
      (fun a => flatten_eq a.1 [a.2.code])
  · let i := fun a : Str × Str × Str => (unpack a.1,a.2)
    exact (sampler_reindex hm i).recode_native_auto flatten poly_flatten
      (fun a => flatten_eq a.1 [a.2.1,a.2.2])

end PPSLattice.PublicGarb

open PPSLattice

theorem solution (h : ∃ G : PublicGarb, G.Efficient ∧ G.IsBlind) :
    ∃ G : Garb, G.Efficient ∧ G.IsBlindGarb := by
  obtain ⟨G, he, hb⟩ := h
  exact ⟨G.toGarb, G.efficient_toGarb he, G.isBlindGarb_toGarb hb⟩
