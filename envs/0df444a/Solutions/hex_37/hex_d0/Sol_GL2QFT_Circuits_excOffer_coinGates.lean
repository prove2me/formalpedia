-- Prove2me | solution 1 for GL2QFT.Circuits.excOffer_coinGates
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T04:05:19.045178+00:00
-- url     : https://prove2.me/submissions/343f7abe-015d-4503-aa18-d936d70c9f60

import Definitions.hex_91.hex_8a.Def_GL2QFT_Circuits_ExceptionalCoins
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_0c.hex_f8.Thm_GL2QFT_Circuits_sk_uniform_u2

/-! Integer certificates for every exceptional coin. The polynomial-time
field parser and integer-square-root printer adapt the mission proofs of
fieldWidths_poly, sk_uniform_u2 and rfixLocalGate_uniform (Apache-2.0). -/
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
namespace FixingGateSynthesis
namespace Width
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

inductive ParseState
  | pStart | pBit | pEnd | rStart | rBit | done
  deriving DecidableEq

instance : Fintype ParseState :=
  ⟨{.pStart, .pBit, .pEnd, .rStart, .rBit, .done}, by intro s; cases s <;> simp⟩

def parsePR : Transducer where
  Q := ParseState
  initial := .pStart
  next q b := match q with
    | .pStart => if b then (.pBit, []) else (.pEnd, [false])
    | .pBit => (.pStart, [true, b])
    | .pEnd => (.rStart, [])
    | .rStart => if b then (.rBit, []) else (.done, [])
    | .rBit => (.rStart, [b])
    | .done => (.done, [])
  finish q := match q with
    | .pStart => [false]
    | .pBit => [false]
    | _ => []

def parseP : List Bool → List Bool × List Bool
  | true :: b :: xs => let res := parseP xs; (b :: res.1, res.2)
  | false :: _ :: xs => ([], xs)
  | _ => ([], [])

def parseR : List Bool → List Bool
  | true :: b :: xs => b :: parseR xs
  | _ => []

lemma parsePR_done (xs : List Bool) : parsePR.run .done xs = [] := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      change (parsePR.next .done b).2 ++ parsePR.run (parsePR.next .done b).1 xs = []
      simpa [parsePR] using ih

lemma parsePR_rStart (xs : List Bool) : parsePR.run .rStart xs = parseR xs := by
  match xs with
  | [] => rfl
  | [false] =>
      change [] ++ parsePR.run .done [] = []
      rw [parsePR_done]
      rfl
  | [true] => rfl
  | false :: b :: xs' =>
      change [] ++ parsePR.run .done (b :: xs') = []
      rw [parsePR_done]
      rfl
  | true :: b :: xs' =>
      change [] ++ ([b] ++ parsePR.run .rStart xs') = b :: parseR xs'
      rw [parsePR_rStart xs']
      rfl
termination_by xs.length

lemma parsePR_pStart (xs : List Bool) :
    parsePR.run .pStart xs = encodePair id id ((parseP xs).1, parseR (parseP xs).2) := by
  match xs with
  | [] => rfl
  | [false] => rfl
  | [true] => rfl
  | false :: b :: xs' =>
      change [false] ++ ([] ++ parsePR.run .rStart xs') = quote [] ++ parseR xs'
      rw [parsePR_rStart xs']
      rfl
  | true :: b :: xs' =>
      change [] ++ ([true, b] ++ parsePR.run .pStart xs') =
        quote (b :: (parseP xs').1) ++ parseR (parseP xs').2
      rw [parsePR_pStart xs']
      rfl
termination_by xs.length

lemma parseP_fst_length (xs : List Bool) : (parseP xs).1.length ≤ xs.length := by
  match xs with
  | [] => simp [parseP]
  | [_] => simp [parseP]
  | false :: _ :: _ => simp [parseP]
  | true :: b :: xs' =>
      have ih := parseP_fst_length xs'
      simp only [parseP, List.length_cons]
      omega
termination_by xs.length

lemma parseP_encBin_bits (bs tail : List Bool) :
    parseP ((bs.flatMap (fun β => [true, β]) ++ [false, false]) ++ tail) = (bs, tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simpa [List.flatMap_cons, List.append_assoc, parseP] using
        congrArg (fun p => (b :: p.1, p.2)) ih

lemma parseR_encBin_bits (bs tail : List Bool) :
    parseR ((bs.flatMap (fun β => [true, β]) ++ [false, false]) ++ tail) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simpa [List.flatMap_cons, List.append_assoc, parseR] using congrArg (List.cons b) ih

lemma parseP_encBin (m : ℕ) (tail : List Bool) :
    parseP (LocalHamiltonian.encBin m ++ tail) = (m.bits, tail) :=
  parseP_encBin_bits m.bits tail

lemma parseR_encBin (m : ℕ) (tail : List Bool) :
    parseR (LocalHamiltonian.encBin m ++ tail) = m.bits :=
  parseR_encBin_bits m.bits tail

def pVal (xs : List Bool) : ℕ := Word.value (parseP xs).1
def rVal (xs : List Bool) : ℕ := Word.value (parseR (parseP xs).2)

lemma pVal_encData (D : FieldData) : pVal D.encData = D.p := by
  unfold pVal FieldData.encData
  simp only [List.append_assoc]
  rw [parseP_encBin, Word.value_bits]

lemma rVal_encData (D : FieldData) : rVal D.encData = D.r := by
  unfold rVal FieldData.encData
  simp only [List.append_assoc]
  rw [parseP_encBin, parseR_encBin, Word.value_bits]

lemma flatMap_encBin_length (ls : List ℕ) (g : ℕ → ℕ) :
    ls.length ≤ (ls.flatMap fun j => LocalHamiltonian.encBin (g j)).length := by
  induction ls with
  | nil => simp
  | cons x ls ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        LocalHamiltonian.encBin] at ih ⊢
      omega

lemma r_le_encData_length (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h := flatMap_encBin_length (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  rw [List.length_range] at h
  simp only [List.length_append]
  omega

lemma pVal_bits_length (xs : List Bool) : (pVal xs).bits.length ≤ xs.length :=
  (Word.bits_value_length (parseP xs).1).trans (parseP_fst_length xs)

noncomputable def parseNatPairProg :
    PolyProgram id (encodePair Nat.bits Nat.bits) (fun xs => (pVal xs, rVal xs)) :=
  (parsePR.program.recode id (fun _ => rfl) parsePR_pStart).comp
    (PolyProgram.product PolyProgram.toBits PolyProgram.toBits)

@[fun_prop] theorem parseNatPair_poly : Automatic.Poly (fun xs : List Bool => (pVal xs, rVal xs)) :=
  ⟨(BooleanLists.unpackProgram.comp parseNatPairProg).congr _ (fun _ => rfl)⟩

@[fun_prop] theorem pVal_poly : Automatic.Poly pVal :=
  Automatic.Poly.comp (f := Prod.fst) Automatic.Poly.fst parseNatPair_poly

@[fun_prop] theorem rVal_poly : Automatic.Poly rVal :=
  Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd parseNatPair_poly

@[fun_prop] theorem nat_size_poly : Automatic.Poly Nat.size := ⟨PolyProgram.natSize⟩

def powStep (st : ℕ × (ℕ × ℕ)) (_ : Bool) : ℕ × (ℕ × ℕ) :=
  if st.2.1 = 0 then st else (st.1, (st.2.1 - 1, st.2.2 * st.1))

@[fun_prop] theorem powStep_poly :
    Automatic.Poly (fun x : (ℕ × (ℕ × ℕ)) × Bool => powStep x.1 x.2) := by
  unfold powStep
  exact Automatic.Poly.ite_prop
    (Automatic.Poly.nat_eq_comp
      (Automatic.Poly.comp (f := Prod.fst) Automatic.Poly.fst
        (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd Automatic.Poly.fst))
      (Automatic.Poly.const 0))
    (by fun_prop) (by fun_prop)

lemma powStep_fold_eq (ls : List Bool) (p2 r acc : ℕ) :
    ls.foldl (fun st a => powStep st a) (p2, r, acc) =
      (p2, r - ls.length, acc * p2 ^ min r ls.length) := by
  induction ls generalizing r acc with
  | nil => simp
  | cons a ls ih =>
      simp only [List.foldl_cons, List.length_cons]
      cases r with
      | zero =>
          have h0 : powStep (p2, 0, acc) a = (p2, 0, acc) := rfl
          rw [h0]
          simpa using ih 0 acc
      | succ r' =>
          have h1 : powStep (p2, r' + 1, acc) a = (p2, r', acc * p2) := by simp [powStep]
          rw [h1, ih r' (acc * p2)]
          have hmin : min (r' + 1) (ls.length + 1) = min r' ls.length + 1 := by omega
          rw [hmin, pow_succ']
          simp [mul_assoc]

lemma powStep_fold_bound (pre : List Bool) (st : ℕ × (ℕ × ℕ)) :
    let res := pre.foldl (fun s a => powStep s a) st
    res.1 = st.1 ∧ res.2.1 ≤ st.2.1 ∧
      res.2.2.bits.length ≤ st.2.2.bits.length + pre.length * st.1.bits.length := by
  induction pre generalizing st with
  | nil => simp
  | cons a pre ih =>
      simp only [List.foldl_cons, List.length_cons]
      by_cases hz : st.2.1 = 0
      · have h0 : powStep st a = st := by simp [powStep, hz]
        rw [h0]
        have h := ih st
        exact ⟨h.1, h.2.1, h.2.2.trans (by nlinarith)⟩
      · have h1 : powStep st a = (st.1, (st.2.1 - 1, st.2.2 * st.1)) := by simp [powStep, hz]
        rw [h1]
        have h := ih (st.1, (st.2.1 - 1, st.2.2 * st.1))
        have hm := NatBinary.mul_length st.2.2 st.1
        refine ⟨h.1, h.2.1.trans (Nat.sub_le _ _), ?_⟩
        calc
          (pre.foldl (fun s a => powStep s a) (st.1, st.2.1 - 1, st.2.2 * st.1)).2.2.bits.length
              ≤ (st.2.2 * st.1).bits.length + pre.length * st.1.bits.length := h.2.2
          _ ≤ (st.2.2.bits.length + st.1.bits.length) + pre.length * st.1.bits.length :=
              Nat.add_le_add_right hm _
          _ = st.2.2.bits.length + (pre.length + 1) * st.1.bits.length := by
              rw [Nat.add_mul, one_mul]; omega

noncomputable def powFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (encodePair Nat.bits (encodePair Nat.bits Nat.bits)))
      (encodePair Nat.bits (encodePair Nat.bits Nat.bits))
      (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl (fun s a => powStep s a) x.2) := by
  refine PolyProgram.listFold powStep_poly.program false (X + X ^ 2) (fun as st pre suf he => ?_)
  have hb := powStep_fold_bound pre st
  have hlen := NatBinary.length_mono hb.2.1
  have hpre : pre.length ≤ (encodeList encodeBool as).length := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans (EncodedList.length_le encodeBool as)
  let N := (encodePair (encodeList encodeBool) (encodePair Nat.bits (encodePair Nat.bits Nat.bits)) (as, st)).length
  have hN_list : (encodeList encodeBool as).length ≤ N := by
    simp only [N, encodePair_length]; omega
  have hN_st : (encodePair Nat.bits (encodePair Nat.bits Nat.bits) st).length ≤ N := by
    simp only [N, encodePair_length]; omega
  have hst1 : st.1.bits.length ≤ N := by
    have h0 : st.1.bits.length ≤ (encodePair Nat.bits (encodePair Nat.bits Nat.bits) st).length := by
      simp only [encodePair_length]; omega
    exact h0.trans hN_st
  have hmul : pre.length * st.1.bits.length ≤ N ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (hpre.trans hN_list) hst1
  change (encodePair Nat.bits (encodePair Nat.bits Nat.bits) (pre.foldl (fun s a => powStep s a) st)).length ≤
    (X + X ^ 2).eval N
  simp only [eval_add, eval_X, eval_pow]
  simp only [encodePair_length, hb.1]
  have h_res22 := hb.2.2
  simp only [encodePair_length] at hN_st
  omega

@[fun_prop] theorem powFold_poly :
    Automatic.Poly (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl (fun s a => powStep s a) x.2) :=
  ⟨powFoldProg⟩

def q2Raw (xs : List Bool) : ℕ :=
  (xs.foldl (fun s a => powStep s a) (pVal xs * pVal xs, rVal xs, 1)).2.2

@[fun_prop] theorem q2Raw_poly : Automatic.Poly q2Raw := by
  unfold q2Raw
  exact Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
    (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
      (Automatic.Poly.comp powFold_poly
        (Automatic.Poly.pair Automatic.Poly.identity
          (Automatic.Poly.pair
            (Automatic.Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Automatic.Poly.nat_mul
              (Automatic.Poly.pair pVal_poly pVal_poly))
            (Automatic.Poly.pair rVal_poly (Automatic.Poly.const 1))))))

lemma q2Raw_eq (xs : List Bool) : q2Raw xs = (pVal xs * pVal xs) ^ min (rVal xs) xs.length := by
  unfold q2Raw
  rw [powStep_fold_eq, one_mul]

lemma q2Raw_encData (D : FieldData) : q2Raw D.encData = D.q ^ 2 := by
  rw [q2Raw_eq, pVal_encData, rVal_encData, min_eq_left (r_le_encData_length D)]
  unfold FieldData.q
  ring
end Width
namespace Num
open scoped BigOperators
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic OAI.MetricKMedian.Binary.Automatic.Poly
open Polynomial

@[fun_prop] theorem int_add : Poly (fun x : ℤ × ℤ => x.1 + x.2) := ⟨PolyProgram.intAdd⟩
@[fun_prop] theorem int_sub : Poly (fun x : ℤ × ℤ => x.1 - x.2) := ⟨PolyProgram.intSub⟩
@[fun_prop] theorem int_mul : Poly (fun x : ℤ × ℤ => x.1 * x.2) := ⟨PolyProgram.intMul⟩
@[fun_prop] theorem int_neg : Poly (fun x : ℤ => -x) := ⟨PolyProgram.intNeg⟩
@[fun_prop] theorem int_abs : Poly Int.natAbs := ⟨PolyProgram.intAbs⟩
@[fun_prop] theorem int_ofNat : Poly (fun n : ℕ => (n : ℤ)) := ⟨PolyProgram.intOfNat⟩
@[fun_prop] theorem int_lt : Poly (fun x : ℤ × ℤ => decide (x.1 < x.2)) := ⟨PolyProgram.intLT⟩
@[fun_prop] theorem int_eq : Poly (fun x : ℤ × ℤ => decide (x.1 = x.2)) := ⟨PolyProgram.intEQ⟩
@[fun_prop] theorem int_lt_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Poly.comp int_lt (Poly.pair hf hg)
@[fun_prop] theorem int_le_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have h : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x; by_cases hlt : f x ≤ g x
    · simp [hlt, not_lt.mpr hlt]
    · simp [hlt, not_le.mp hlt]
  rw [h]; exact Poly.comp Poly.bool_not (int_lt_comp hg hf)
@[fun_prop] theorem int_eq_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Poly.comp int_eq (Poly.pair hf hg)
@[fun_prop] theorem nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩
@[fun_prop] theorem list_reverse {α : Type} [Coding α] [Inhabited α] :
    Poly (List.reverse : List α → List α) := ⟨PolyProgram.listReverse enc default⟩
@[fun_prop] theorem list_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem list_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem word_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩
@[fun_prop] theorem nat_asList_poly : Poly Nat.bits := ⟨PolyProgram.natAsList⟩

lemma enc_pair_len {α β : Type} [Coding α] [Coding β] (a : α) (b : β) :
    (enc (a, b)).length = 2 * (enc a).length + 1 + (enc b).length :=
  encodePair_length enc enc (a, b)

lemma enc_bool_len (b : Bool) : (enc b).length = 1 := rfl

lemma enc_nat_len (n : ℕ) : (enc n).length = n.bits.length := rfl

lemma enc_int_len (z : ℤ) : (enc z).length = 3 + z.natAbs.bits.length :=
  Signed.encode_length z

/-! ### splitFun -/

def splitStep (st : ℕ × (List Bool × List Bool)) (b : Bool) : ℕ × (List Bool × List Bool) :=
  if st.1 = 0 then (if b then 3 else 1, st.2)
  else if st.1 = 1 then (if b then (1, (true :: st.2.1, st.2.2)) else (2, (st.2.1, false :: st.2.2)))
  else if st.1 = 2 then (2, (st.2.1, b :: st.2.2))
  else st

@[fun_prop] theorem splitStep_poly :
    Poly (fun x : (ℕ × (List Bool × List Bool)) × Bool => splitStep x.1 x.2) := by
  unfold splitStep
  fun_prop

noncomputable def splitFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (List Bool × List Bool))))
      (enc (α := ℕ × (List Bool × List Bool)))
      (fun x : List Bool × (ℕ × (List Bool × List Bool)) => x.1.foldl splitStep x.2) := by
  refine PolyProgram.listFoldLinear splitStep_poly.program false 10 (fun st a => ?_)
  have henc : ∀ (n : ℕ) (p : List Bool × List Bool),
      (enc (n, p)).length = 2 * n.bits.length + 1 + (2 * (enc p.1).length + 1 + (enc p.2).length) := by
    intro n p; simp only [enc, Coding.encode, encodePair_length]
  rcases st with ⟨ph, ⟨xs, ys⟩⟩
  change (enc (splitStep (ph, (xs, ys)) a)).length ≤
    (enc (ph, (xs, ys))).length + 10 * (2 * (enc a).length + 1)
  have hb : (enc a).length = 1 := rfl
  have h0 : (0 : ℕ).bits.length = 0 := rfl
  have h1 : (1 : ℕ).bits.length = 1 := rfl
  have h2 : (2 : ℕ).bits.length = 2 := rfl
  have h3 : (3 : ℕ).bits.length = 2 := rfl
  have hcon : ∀ (x : Bool) (zs : List Bool), (enc (x :: zs)).length = 2 * 1 + 1 + (enc zs).length :=
    fun x zs => EncodedList.cons_length encodeBool x zs
  by_cases c0 : ph = 0
  · cases a <;> simp [splitStep, c0, henc, h3, hb] <;> try omega
  · by_cases c1 : ph = 1
    · cases a <;> simp [splitStep, c1, henc, h2, hcon, hb] <;> try omega
    · by_cases c2 : ph = 2
      · simp [splitStep, c2, henc, h2, hcon, hb]; omega
      · simp [splitStep, c0, c1, c2]

@[fun_prop] theorem splitFold_poly :
    Poly (fun x : List Bool × (ℕ × (List Bool × List Bool)) => x.1.foldl splitStep x.2) :=
  ⟨splitFoldProg⟩

@[fun_prop] theorem splitFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (List Bool × List Bool)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl splitStep (init x)) :=
  Poly.comp splitFold_poly (Poly.pair hxs hinit)

def splitFun (s : List Bool) : List Bool × List Bool :=
  (s.reverse.foldl splitStep (0, ([], []))).2

@[fun_prop] theorem splitFun_poly : Poly splitFun := by
  unfold splitFun; fun_prop

lemma splitStep_rep_true (k : ℕ) (xs ys : List Bool) :
    (List.replicate k true).foldl splitStep (1, (xs, ys)) = (1, (List.replicate k true ++ xs, ys)) := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
      calc (List.replicate (k + 1) true).foldl splitStep (1, (xs, ys))
          = (List.replicate k true).foldl splitStep (1, (true :: xs, ys)) := by
            simp [List.replicate_succ, List.foldl_cons, splitStep]
        _ = (1, (List.replicate k true ++ (true :: xs), ys)) := ih (true :: xs)
        _ = (1, (List.replicate (k + 1) true ++ xs, ys)) := by
            rw [List.replicate_succ', List.append_assoc, List.singleton_append]

lemma splitStep_phase2 (ps xs ys : List Bool) :
    ps.foldl splitStep (2, (xs, ys)) = (2, (xs, ps.reverse ++ ys)) := by
  induction ps generalizing ys with
  | nil => simp
  | cons b ps ih =>
      simp only [List.foldl_cons, splitStep, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
        ih, List.reverse_cons, List.append_assoc, List.singleton_append]

lemma encBin_ends_false (m : ℕ) : ∃ p : List Bool, LocalHamiltonian.encBin m = p ++ [false] :=
  ⟨(Nat.bits m).flatMap (fun β => [true, β]) ++ [false], by simp [LocalHamiltonian.encBin, List.append_assoc]⟩

lemma fieldData_encData_ends_false (D : FieldData) : ∃ p : List Bool, D.encData = p ++ [false] := by
  have hr : 0 < D.r := D.hr
  obtain ⟨u, hd⟩ : ∃ u, List.range D.r = u ++ [D.r - 1] :=
    ⟨List.range (D.r - 1), by rw [show D.r = (D.r - 1) + 1 by omega, List.range_succ]; simp⟩
  unfold FieldData.encData
  rw [show List.range 2 = [0, 1] by rfl, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hd]
  simp only [List.flatMap_append, List.flatMap_singleton]
  obtain ⟨q, hq⟩ := encBin_ends_false (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) (D.r - 1))
  rw [hq]
  simp only [← List.append_assoc]
  exact ⟨_, rfl⟩

lemma splitFun_spec (D : FieldData) (k : ℕ) :
    splitFun (D.encData ++ encNat k) = (List.replicate k true, D.encData) := by
  obtain ⟨p, hp⟩ := fieldData_encData_ends_false D
  have hrev : (D.encData ++ encNat k).reverse =
      false :: (List.replicate k true ++ [false] ++ p.reverse) := by
    rw [hp, encNat]
    simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
  unfold splitFun
  rw [hrev, List.foldl_cons]
  have h0 : splitStep (0, ([], [])) false = (1, ([], [])) := by simp [splitStep]
  rw [h0, List.append_assoc, List.foldl_append, splitStep_rep_true, List.append_nil,
    List.singleton_append, List.foldl_cons]
  have h1 : splitStep (1, (List.replicate k true, [])) false = (2, (List.replicate k true, [false])) := by
    simp [splitStep]
  rw [h1, splitStep_phase2, List.reverse_reverse, ← hp]

/-! ### sqrtNat -/

def sqrtStep (st : ℕ × (ℕ × ℕ)) (_ : Bool) : ℕ × (ℕ × ℕ) :=
  if st.2.1 + 1 < st.2.2 then
    let mid := (st.2.1 + st.2.2) / 2
    if mid * mid ≤ st.1 then (st.1, (mid, st.2.2)) else (st.1, (st.2.1, mid))
  else st

@[fun_prop] theorem sqrtStep_poly :
    Poly (fun x : (ℕ × (ℕ × ℕ)) × Bool => sqrtStep x.1 x.2) := by
  unfold sqrtStep
  fun_prop

noncomputable def sqrtFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (ℕ × ℕ))))
      (enc (α := ℕ × (ℕ × ℕ)))
      (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl sqrtStep x.2) := by
  refine PolyProgram.listFold sqrtStep_poly.program false (10 * X + 20) (fun as st pre suf _ => ?_)
  have hinv : ∀ (ls : List Bool) (s : ℕ × (ℕ × ℕ)),
      (ls.foldl sqrtStep s).1 = s.1 ∧
      (ls.foldl sqrtStep s).2.1 ≤ max s.2.1 s.2.2 ∧
      (ls.foldl sqrtStep s).2.2 ≤ max s.2.1 s.2.2 := by
    intro ls
    induction ls with
    | nil => intro s; simp
    | cons b ls ih =>
        intro s
        simp only [List.foldl_cons]
        have hstep : (sqrtStep s b).1 = s.1 ∧
            (sqrtStep s b).2.1 ≤ max s.2.1 s.2.2 ∧
            (sqrtStep s b).2.2 ≤ max s.2.1 s.2.2 := by
          dsimp only [sqrtStep]
          split_ifs with h1 h2
          · exact ⟨rfl, le_trans (Nat.div_le_of_le_mul (by omega)) (le_max_right _ _), le_max_right _ _⟩
          · exact ⟨rfl, le_max_left _ _, le_trans (Nat.div_le_of_le_mul (by omega)) (le_max_right _ _)⟩
          · exact ⟨rfl, le_max_left _ _, le_max_right _ _⟩
        have hrec := ih (sqrtStep s b)
        refine ⟨hrec.1.trans hstep.1, hrec.2.1.trans (max_le hstep.2.1 hstep.2.2),
          hrec.2.2.trans (max_le hstep.2.1 hstep.2.2)⟩
  rcases st with ⟨k, ⟨lo, hi⟩⟩
  obtain ⟨h1, h2, h3⟩ := hinv pre (k, (lo, hi))
  dsimp only at h1 h2 h3
  change (enc (pre.foldl sqrtStep (k, (lo, hi)))).length ≤
    (10 * X + 20).eval (enc (as, (k, (lo, hi)))).length
  have henc_st : ∀ s : ℕ × (ℕ × ℕ),
      (enc s).length = 2 * s.1.bits.length + 1 + (2 * s.2.1.bits.length + 1 + s.2.2.bits.length) := by
    intro s; simp only [enc, Coding.encode, encodePair_length]
  have hm1 := NatBinary.length_mono h2
  have hm2 := NatBinary.length_mono h3
  have hmmax : (max lo hi).bits.length ≤ lo.bits.length + hi.bits.length := by
    rcases le_total lo hi with h | h <;> simp [h]
  rw [henc_st (pre.foldl sqrtStep (k, (lo, hi))), enc_pair_len, henc_st (k, (lo, hi)), h1]
  simp only [eval_add, eval_mul, eval_ofNat, eval_X]
  omega

@[fun_prop] theorem sqrtFold_poly :
    Poly (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl sqrtStep x.2) :=
  ⟨sqrtFoldProg⟩

@[fun_prop] theorem sqrtFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (ℕ × ℕ)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl sqrtStep (init x)) :=
  Poly.comp sqrtFold_poly (Poly.pair hxs hinit)

def sqrtNat (K : ℕ) : ℕ :=
  ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1

@[fun_prop] theorem sqrtNat_poly : Poly sqrtNat := by
  unfold sqrtNat; fun_prop

lemma sqrtNat_eq (K : ℕ) : sqrtNat K = Nat.sqrt K := by
  have hinv : ∀ (ls : List Bool) (lo hi : ℕ),
      lo ^ 2 ≤ K → K < hi ^ 2 → lo < hi →
      let res := ls.foldl sqrtStep (K, (lo, hi))
      res.1 = K ∧ res.2.1 ^ 2 ≤ K ∧ K < res.2.2 ^ 2 ∧ res.2.1 < res.2.2 ∧
        res.2.2 - res.2.1 - 1 ≤ (hi - lo - 1) / 2 ^ ls.length := by
    intro ls
    induction ls with
    | nil => intro lo hi h1 h2 h3; simp [h1, h2, h3]
    | cons b ls ih =>
        intro lo hi h1 h2 h3
        simp only [List.foldl_cons, List.length_cons]
        by_cases hgap : lo + 1 < hi
        · set mid := (lo + hi) / 2
          have hlo_lt_mid : lo < mid := by omega
          have hmid_lt_hi : mid < hi := by omega
          by_cases hsq : mid * mid ≤ K
          · have hs : sqrtStep (K, (lo, hi)) b = (K, (mid, hi)) := by
              simp [sqrtStep, hgap, mid, hsq]
            rw [hs]
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih mid hi (by simpa [sq] using hsq) h2 hmid_lt_hi
            refine ⟨r1, r2, r3, r4, r5.trans ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right (by omega)
          · have hs : sqrtStep (K, (lo, hi)) b = (K, (lo, mid)) := by
              simp [sqrtStep, hgap, mid, hsq]
            rw [hs]
            have hmid_gt : K < mid ^ 2 := by rw [sq]; omega
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih lo mid h1 hmid_gt hlo_lt_mid
            refine ⟨r1, r2, r3, r4, r5.trans ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right (by omega)
        · have heq : hi = lo + 1 := by omega
          have hs : sqrtStep (K, (lo, hi)) b = (K, (lo, hi)) := by simp [sqrtStep, hgap]
          rw [hs]
          obtain ⟨r1, r2, r3, r4, r5⟩ := ih lo hi h1 h2 h3
          refine ⟨r1, r2, r3, r4, ?_⟩
          have : hi - lo - 1 = 0 := by omega
          rw [this, Nat.zero_div] at r5 ⊢
          exact r5
  obtain ⟨_, h1, h2, h3, h4⟩ := hinv (true :: K.bits) 0 (K + 1) (by simp) (by nlinarith) (by omega)
  simp only [List.length_cons, Nat.sub_zero, Nat.add_sub_cancel] at h4
  have hpow : K < 2 ^ (K.size + 1) := (Nat.lt_size_self K).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hzero : K / 2 ^ (K.bits.length + 1) = 0 :=
    Nat.div_eq_of_lt (by simpa only [Nat.size_eq_bits_len] using hpow)
  rw [hzero] at h4
  have hgap : ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.2 =
      ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1 := by omega
  rw [Nat.eq_sqrt]
  change ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 *
      ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 ≤ K ∧
    K < (((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1) *
      (((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1)
  refine ⟨by simpa only [sq] using h1, ?_⟩
  rw [← hgap]
  simpa only [sq] using h2
end Num

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def precisionScale (u : List Bool) : ℕ := Word.value (u.map (fun _ => false) ++ [true])

lemma scale_eq (u : List Bool) : precisionScale u = 2 ^ u.length := by
  have hz : Word.value (u.map (fun _ => false)) = 0 := Word.value_zero _ |>.2 (by simp)
  rw [precisionScale, Word.value_append, hz, List.length_map]
  simp [Word.value]

@[fun_prop] theorem scale_poly : Poly precisionScale := by
  unfold precisionScale
  apply Poly.comp Num.word_value_poly
  fun_prop

def fieldOrder (x : List Bool) : ℕ := Num.sqrtNat (Width.q2Raw (Num.splitFun x).2)

lemma fieldOrder_eq (D : FieldData) (b : ℕ) : fieldOrder (D.encData ++ encNat b) = D.q := by
  rw [fieldOrder, Num.splitFun_spec, Width.q2Raw_encData, Num.sqrtNat_eq, sq, Nat.sqrt_eq]

@[fun_prop] lemma fieldOrder_poly : Poly fieldOrder := by
  unfold fieldOrder
  exact Poly.comp Num.sqrtNat_poly (Poly.comp Width.q2Raw_poly (Poly.comp Poly.snd Num.splitFun_poly))

@[fun_prop] lemma encBinP : Poly LocalHamiltonian.encBin := by
  unfold LocalHamiltonian.encBin
  fun_prop

@[fun_prop] lemma signedP : Poly encSignedNat := by
  unfold encSignedNat
  fun_prop

end FixingGateSynthesis
end

namespace SortToolbox.Fields
lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => exact Nat.two_pow_pos k
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; exact Nat.two_pow_pos k
      · have hb_ne : ¬ (n = 0 ∧ b = false) := by rintro ⟨rfl, rfl⟩; simp [Nat.bit] at hn0
        have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        rw [hbits, List.length_cons] at h
        cases k with
        | zero => omega
        | succ k =>
          have hn : n < 2 ^ k := ih (by omega)
          rw [Nat.pow_succ', Nat.bit_val]
          cases b <;> simp <;> omega
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => simp
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; simp
      · have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        cases k with
        | zero => rw [Nat.pow_zero] at h; exact absurd (Nat.lt_one_iff.mp h) hn0
        | succ k =>
          rw [hbits, List.length_cons]
          have hn : n < 2 ^ k := by
            rw [Nat.pow_succ', Nat.bit_val] at h
            cases b <;> simp at h <;> omega
          have := ih hn
          omega
end SortToolbox.Fields
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
namespace OfferBounds
lemma count_bounds (D : FieldData) (hd : 2<D.q) :
    0<rankCount D ∧ rankCount D≤D.q-2 ∧ D.q/2≤rankCount D := by
  have h0 : D.q-2≠0 := by omega
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1<2) (D.q-2)
  rw [pow_succ] at h2
  simp only [rankCount,rankBits,Nat.log2_eq_log_two]
  exact ⟨by positivity,h1,by omega⟩
end OfferBounds
end
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
open scoped Matrix
namespace CoinReal

lemma coeff_bound (q L : ℕ) (hq : 2<q) (hL : L≤q-2) (k : ℕ) :
    0<coeffB q k ∧ 8*coeffA q L k≤5*coeffB q k := by
  have h : q-1+1=q := by omega
  have h' : q-2+2=q := by omega
  have hmin : 2≤q-1 := by omega
  have hs : 8*q*q ≤ 5*((q-1)*(q-1)*(q+1)) := by
    zify [show 1≤q by omega]
    nlinarith [mul_nonneg (sq_nonneg ((q:ℤ)-3)) (by omega : 0≤(q:ℤ)-3)]
  have hp : L*q ≤ (q-1)*(q-1) := by
    have ht := Nat.mul_le_mul_right q hL
    zify [show 1≤q by omega,show 2≤q by omega] at ht ⊢; nlinarith
  have hc : L*q ≤ q*q-1 := by
    have ht := Nat.mul_le_mul_right q hL
    zify [show 2≤q by omega,show 1≤q*q by nlinarith] at ht ⊢; nlinarith
  have hsquare : 1<q*q := by nlinarith
  unfold coeffB coeffA; split_ifs <;> (constructor <;> first | omega | nlinarith)

lemma signed_nonneg {q A B : ℕ} (hq : 2<q) (hB : 0<B) (hab : 8*A≤5*B) (neg t : Bool) :
    0 ≤ signedRatio q A (legBase A B t) B neg := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hh := Real.sq_sqrt (show (0:ℝ)≤q by positivity)
  have hh' := Real.sqrt_nonneg (q:ℝ)
  have hs : 5/3≤Real.sqrt (q:ℝ) := by nlinarith
  have hpos : 0<Real.sqrt (q:ℝ) := by linarith
  have h8 : 8*(A:ℝ)≤5*(B:ℝ) := by exact_mod_cast hab
  have hAB : A≤B := by omega
  have hA : (0:ℝ)≤A := by positivity
  have hlim : (A:ℝ)/Real.sqrt q ≤ (3/5)*(A:ℝ) := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hs hA]
  have hleg : (A:ℝ)/Real.sqrt q≤(legBase A B t:ℝ) := by
    cases t <;> simp only [legBase,Bool.false_eq_true,if_false,if_true,Nat.cast_sub hAB] <;> linarith
  unfold signedRatio; apply div_nonneg _ (by positivity)
  cases neg <;> simp only [Bool.false_eq_true,if_false,if_true]
  · positivity
  · linarith

lemma complementary {q A B : ℕ} (hAB : A≤B) (hB : 0<B) (n : Bool) :
    signedRatio q A (legBase A B false) B n + signedRatio q A (legBase A B true) B (!n)=1 := by
  have hb : (B:ℝ)≠0 := by positivity
  cases n <;> simp only [signedRatio,legBase,Bool.false_eq_true,if_false,if_true,
    Bool.not_true,Bool.not_false,Nat.cast_sub hAB] <;> field_simp <;> ring

lemma leg_sq (D : FieldData) (hd : 2<D.q) (k : Fin 5) (neg t : Bool) :
    (leg D k neg t)^2 =
      signedRatio D.q (coeffA D.q (rankCount D) k.val)
        (legBase (coeffA D.q (rankCount D) k.val) (coeffB D.q k.val) t)
        (coeffB D.q k.val) (neg ^^ decide (k.val=0) ^^ t) := by
  have h := coeff_bound _ _ hd (OfferBounds.count_bounds D hd).2.1 k.val
  exact Real.sq_sqrt (signed_nonneg hd h.1 h.2 _ _)

lemma unit_circle (D : FieldData) (hd : 2<D.q) (k : Fin 5) (neg : Bool) :
    (leg D k neg false)^2+(leg D k neg true)^2=1 := by
  have h := coeff_bound _ _ hd (OfferBounds.count_bounds D hd).2.1 k.val
  have ho := h.2
  rw [leg_sq D hd,leg_sq D hd]
  simpa only [Bool.xor_false,Bool.xor_true] using complementary (by omega : coeffA D.q (rankCount D) k.val≤coeffB D.q k.val) h.1 (neg ^^ decide (k.val=0)) (q := D.q)

def bitVectors : Bool ≃ Qubits 1 where
  toFun b := fun _ => b
  invFun u := u 0
  left_inv _ := rfl
  right_inv u := funext fun i => congrArg u (Subsingleton.elim 0 i)

lemma unitary (D : FieldData) (hd : 2<D.q) (k : Fin 5) (neg : Bool) :
    coinGate D k neg ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  have hh : (leg D k neg false:ℂ)^2+(leg D k neg true:ℂ)^2=1 := by exact_mod_cast unit_circle D hd k neg
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply,←bitVectors.sum_comp,Fintype.sum_bool,Matrix.one_apply]
  have heq : i=j ↔ i 0=j 0 := ⟨fun h => congrFun h 0,fun h => funext fun k => by rw [Subsingleton.elim k 0]; exact h⟩
  rw [if_congr heq rfl rfl]
  cases hi : i 0 <;> cases hj : j 0 <;>
    simp [coinGate,Matrix.conjTranspose_apply,bitVectors,hi,hj,Complex.star_def] <;>
    first | linear_combination hh | ring

end CoinReal
end

set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
namespace CoinInteger

def lower (q M : ℕ) := Nat.sqrt (M*M/q)
def upper (q M : ℕ) := let f := lower q M; if f*f*q=M*M then f else f+1
def scaled (q A K T : ℕ) (neg : Bool) :=
  let S := T*T
  if neg then K*S-upper q (A*S) else K*S+lower q (A*S)
def approx (q A K B T : ℕ) (neg : Bool) := Nat.sqrt (scaled q A K T neg / B)

lemma bounds (q M : ℕ) (hq : 0<q) :
    (lower q M:ℝ)≤(M:ℝ)/Real.sqrt q ∧ (M:ℝ)/Real.sqrt q<(lower q M:ℝ)+1 ∧
    (M:ℝ)/Real.sqrt q≤(upper q M:ℝ) ∧ (upper q M:ℝ)<(M:ℝ)/Real.sqrt q+1 := by
  let f := lower q M
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hr := Real.sq_sqrt hqR.le
  have hroot := Real.sqrt_pos.mpr hqR
  have hfl : f^2*q≤M*M := (Nat.le_div_iff_mul_le hq).mp (Nat.sqrt_le' _)
  have hfu : M*M<(f+1)^2*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_sqrt' _)
  have product_sq (x : ℝ) : (x*Real.sqrt q)^2=x^2*q := by rw [mul_pow,hr]
  have hLo : (f:ℝ)*Real.sqrt q≤M := by
    have hh : ((f:ℝ)*Real.sqrt q)^2≤(M:ℝ)^2 := by rw [product_sq]; exact_mod_cast (by simpa [sq] using hfl : f^2*q≤M^2)
    nlinarith only [hh,show 0≤(M:ℝ) by positivity]
  have hHi : (M:ℝ)<((f:ℝ)+1)*Real.sqrt q := by
    have hh : (M:ℝ)^2 < (((f:ℝ)+1)*Real.sqrt q)^2 := by
      rw [product_sq]; exact_mod_cast (by simpa [sq] using hfu : M^2<(f+1)^2*q)
    nlinarith only [hh,show 0≤((f:ℝ)+1)*Real.sqrt q by positivity]
  have le1 := (le_div_iff₀ hroot).mpr hLo
  have lt1 := (div_lt_iff₀ hroot).mpr hHi
  refine ⟨le1,lt1,?_⟩
  by_cases he : f*f*q=M*M
  · have hrEq : (f:ℝ)*Real.sqrt q=M := by
      have hh : ((f:ℝ)*Real.sqrt q)^2=(M:ℝ)^2 := by rw [product_sq]; exact_mod_cast (by simpa [sq] using he : f^2*q=M^2)
      nlinarith only [hh,show 0≤(f:ℝ)*Real.sqrt q by positivity,show 0≤(M:ℝ) by positivity]
    have h : (M:ℝ)/Real.sqrt q=f := (div_eq_iff hroot.ne').mpr hrEq.symm
    change (M:ℝ)/Real.sqrt q≤((if f*f*q=M*M then f else f+1:ℕ):ℝ) ∧ _
    simp [upper,show lower q M=f from rfl,he,h]
  · have hstrict : f^2*q<M*M := lt_of_le_of_ne hfl (by simpa [sq] using he)
    have hlt : (f:ℝ)*Real.sqrt q<M := by
      have hh : ((f:ℝ)*Real.sqrt q)^2<(M:ℝ)^2 := by rw [product_sq]; exact_mod_cast (by simpa [sq] using hstrict : f^2*q<M^2)
      nlinarith only [hh,show 0≤(M:ℝ) by positivity]
    have ht := (lt_div_iff₀ hroot).mpr hlt
    simp only [upper,show lower q M=f from rfl,if_neg he,Nat.cast_add,Nat.cast_one]
    exact ⟨lt1.le,by linarith⟩

lemma scaled_bounds (q A K B T : ℕ) (neg : Bool) (hq : 0<q) (hB : 0<B)
    (hp : 0 ≤ signedRatio q A K B neg) :
    let v := (signedRatio q A K B neg)*(B:ℝ)*(T:ℝ)^2
    (scaled q A K T neg:ℝ)≤v ∧ v<(scaled q A K T neg:ℝ)+1 := by
  let S := T*T
  let M := A*S
  have hbr : (0:ℝ)<B := by exact_mod_cast hB
  have hh := bounds q M hq
  have hKM : (K*S:ℕ)=K*(T*T) := rfl
  have hK : ((K*S:ℕ):ℝ)=(K:ℝ)*(T:ℝ)^2 := by simp [S,sq,mul_assoc]
  have hM : (M:ℝ)/Real.sqrt q=((A:ℝ)/Real.sqrt q)*(T:ℝ)^2 := by push_cast [M,S]; ring
  cases neg
  · have he : signedRatio q A K B false*(B:ℝ)*(T:ℝ)^2=(K*S:ℕ)+(M:ℝ)/Real.sqrt q := by
      simp only [signedRatio,Bool.false_eq_true,if_false,div_mul_cancel₀ _ hbr.ne',hK,hM]; ring
    dsimp only; rw [he]
    change ((K*S+lower q M:ℕ):ℝ)≤_ ∧ _ < ((K*S+lower q M:ℕ):ℝ)+1
    simp only [Nat.cast_add]; exact ⟨by linarith [hh.1],by linarith [hh.2.1]⟩
  · have he : signedRatio q A K B true*(B:ℝ)*(T:ℝ)^2=(K*S:ℕ)-(M:ℝ)/Real.sqrt q := by
      simp only [signedRatio,if_true,div_mul_cancel₀ _ hbr.ne',hK,hM]; ring
    dsimp only; rw [he]
    have hx : (0:ℝ)≤(K*S:ℕ)-(M:ℝ)/Real.sqrt q := he ▸ mul_nonneg (mul_nonneg hp hbr.le) (sq_nonneg _)
    have hU : (upper q M:ℝ)<(K*S:ℕ)+1 := by linarith [hh.2.2.2]
    have hU' : upper q M<K*S+1 := by exact_mod_cast hU
    change ((K*S-upper q M:ℕ):ℝ)≤_ ∧ _ < ((K*S-upper q M:ℕ):ℝ)+1
    rw [Nat.cast_sub (show upper q M≤K*S by omega)]
    exact ⟨by linarith [hh.2.2.1],by linarith [hh.2.2.2]⟩

lemma error (q A K B T : ℕ) (neg : Bool) (hq : 0<q) (hb : 0<B) (ht : 0<T)
    (hp : 0 ≤ signedRatio q A K B neg) :
    |Real.sqrt (signedRatio q A K B neg)-(approx q A K B T neg:ℝ)/T|≤1/T := by
  let y := scaled q A K T neg
  let p := signedRatio q A K B neg
  let n := approx q A K B T neg
  have hlo : n^2*B≤y := (Nat.le_div_iff_mul_le hb).mp (Nat.sqrt_le' _)
  have hhi : y+1≤(n+1)^2*B := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_sqrt' _)
  have hbr : (0:ℝ)<B := by exact_mod_cast hb
  have htr : (0:ℝ)<T := by exact_mod_cast ht
  have hl : (n:ℝ)^2*B≤y := by exact_mod_cast hlo
  have hu : (y:ℝ)+1≤((n:ℝ)+1)^2*B := by exact_mod_cast hhi
  have hy : (y:ℝ)≤p*(B:ℝ)*(T:ℝ)^2 ∧ p*(B:ℝ)*(T:ℝ)^2<(y:ℝ)+1 := scaled_bounds q A K B T neg hq hb hp
  have hL : (n:ℝ)^2≤p*(T:ℝ)^2 := by
    apply (mul_le_mul_iff_left₀ hbr).mp
    calc (n:ℝ)^2*B≤_ := hl.trans hy.1
         _ = _ := by ring
  have hU : p*(T:ℝ)^2≤((n:ℝ)+1)^2 := by
    apply (mul_le_mul_iff_left₀ hbr).mp
    calc p*(T:ℝ)^2*B = _ := by ring
         _ ≤ _ := hy.2.le.trans hu
  have hl' : (n:ℝ)/T≤Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le; rw [div_pow]; exact (div_le_iff₀ (sq_pos_of_pos htr)).mpr hL
  have hu' : Real.sqrt p≤((n:ℝ)+1)/T := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by positivity,?_⟩
    rw [div_pow]; exact (le_div_iff₀ (sq_pos_of_pos htr)).mpr hU
  change |Real.sqrt p-(n:ℝ)/T|≤1/T
  rw [abs_of_nonneg (sub_nonneg.mpr hl'),add_div] at *; linarith

end CoinInteger
end

set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers OAI.MetricKMedian.Binary Automatic FixingGateSynthesis
namespace CoinPrint

def rankRaw (q : ℕ) := precisionScale (q-2).bits.tail

lemma rankRaw_eq (D : FieldData) (hd : 2<D.q) : rankRaw D.q=rankCount D := by
  let m := D.q-2
  have hm : m≠0 := by dsimp [m]; omega
  have h0 := Nat.pow_log_le_self 2 hm
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1<2) m
  have hlen : m.bits.length=(Nat.log 2 m)+1 := by
    apply Nat.le_antisymm
    · exact SortToolbox.Fields.natBits_length_le_iff.mpr h1
    · by_contra hbad
      have he := SortToolbox.Fields.natBits_length_le_iff.mp (show m.bits.length≤Nat.log 2 m by omega)
      omega
  simp only [rankRaw,scale_eq,List.length_tail,rankCount,rankBits,Nat.log2_eq_log_two]
  change 2^(m.bits.length-1)=2^Nat.log 2 m
  rw [hlen]; simp

@[fun_prop] lemma rankRaw_poly : Poly rankRaw := by unfold rankRaw; fun_prop

@[fun_prop] lemma sqrt_poly : Poly Nat.sqrt := by
  have he : Nat.sqrt=Num.sqrtNat := funext fun n => (Num.sqrtNat_eq n).symm
  rw [he]; exact Num.sqrtNat_poly

def integerEntry (k : Fin 5) (negative fail : Bool) (x : List Bool) : ℕ :=
  let q := fieldOrder x
  let A := coeffA q (rankRaw q) k.val
  let B := coeffB q k.val
  let T := precisionScale (Num.splitFun x).1
  CoinInteger.approx q A (legBase A B fail) B T (negative ^^ decide (k.val=0) ^^ fail)

lemma integer_poly (k : Fin 5) (negative fail : Bool) : Poly (integerEntry k negative fail) := by
  have ht : Poly (fun x => precisionScale (Num.splitFun x).1) :=
    Poly.comp scale_poly (Poly.comp Poly.fst Num.splitFun_poly)
  let q := fieldOrder
  let A := fun x => coeffA (q x) (rankRaw (q x)) k.val
  let B := fun x => coeffB (q x) k.val
  have hq : Poly q := fieldOrder_poly
  have hA : Poly A := by dsimp [A,coeffA]; split_ifs <;> fun_prop
  have hB : Poly B := by dsimp [B,coeffB]; split_ifs <;> fun_prop
  have hK : Poly (fun x => legBase (A x) (B x) fail) := by cases fail <;> simp [legBase] <;> fun_prop
  let T := fun x => precisionScale (Num.splitFun x).1
  let M := fun x => A x*(T x*T x)
  have hT : Poly T := ht
  have hM : Poly M := by unfold M; fun_prop
  have hf : Poly (fun x => CoinInteger.lower (q x) (M x)) := by unfold CoinInteger.lower; fun_prop
  have hc : Poly (fun x => CoinInteger.upper (q x) (M x)) := by unfold CoinInteger.upper; fun_prop
  change Poly (fun x => CoinInteger.approx (q x) (A x) (legBase (A x) (B x) fail) (B x) (T x) _)
  unfold CoinInteger.approx CoinInteger.scaled
  change Poly (fun x => Nat.sqrt ((if negative ^^ decide (k.val=0) ^^ fail then
    legBase (A x) (B x) fail*(T x*T x)-CoinInteger.upper (q x) (M x)
    else legBase (A x) (B x) fail*(T x*T x)+CoinInteger.lower (q x) (M x))/(B x)))
  split_ifs <;> fun_prop

lemma integer_error (D : FieldData) (hd : 2<D.q) (k : Fin 5) (negative fail : Bool) (b : ℕ) :
    |leg D k negative fail-(integerEntry k negative fail (D.encData++encNat b):ℝ)/2^b|≤(1/2:ℝ)^b := by
  have hb := CoinReal.coeff_bound _ _ hd (OfferBounds.count_bounds D hd).2.1 k.val
  have he := CoinInteger.error D.q (coeffA D.q (rankCount D) k.val)
    (legBase (coeffA D.q (rankCount D) k.val) (coeffB D.q k.val) fail) (coeffB D.q k.val)
    (2^b) (negative ^^ decide (k.val=0) ^^ fail) (by omega) hb.1 (by positivity)
    (CoinReal.signed_nonneg hd hb.1 hb.2 _ _)
  simpa only [leg,integerEntry,fieldOrder_eq,rankRaw_eq D hd,Num.splitFun_spec,scale_eq,
    List.length_replicate,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow] using he

def entries (c s : ℕ) : List Bool := encU2Approx ((c:ℤ),0) (-(s:ℤ),0) ((s:ℤ),0) ((c:ℤ),0)
@[fun_prop] lemma entries_poly : Poly (fun p : ℕ × ℕ => entries p.1 p.2) := by
  unfold entries encU2Approx encDyadicC; fun_prop

def printer (k : Fin 5) (neg : Bool) (xs : List Bool) : List Bool :=
  entries (integerEntry k neg false xs) (integerEntry k neg true xs)

lemma printer_pt (k : Fin 5) (neg : Bool) : PolyTimeComputable (printer k neg) := by
  have hf := Poly.comp entries_poly (Poly.pair (integer_poly k neg false) (integer_poly k neg true))
  rcases hf with ⟨p⟩
  exact ⟨((BooleanLists.packProgram.comp p).comp BooleanLists.unpackProgram).stock⟩

def entry {R : Type} [Neg R] (c s : R) (o i : Bool) : R :=
  match o,i with
  | false,false => c
  | false,true => -s
  | true,false => s
  | true,true => c

lemma dyadic_real (b : ℕ) (z : ℤ) : dyadicC b (z,0)=(((z:ℝ)/2^b:ℝ):ℂ) := by simp [dyadicC]

lemma approx (k : Fin 5) (neg : Bool) : IsPolyApproxU2 (fun D => 2<D.q) (fun D => coinGate D k neg) := by
  refine ⟨printer k neg,printer_pt k neg,fun D hd b => ?_⟩
  let c := integerEntry k neg false (D.encData++encNat b)
  let s := integerEntry k neg true (D.encData++encNat b)
  refine ⟨fun o i => (entry (c:ℤ) (s:ℤ) (o 0) (i 0),0),rfl,?_⟩
  intro o i
  have hc := integer_error D hd k neg false b
  have hs := integer_error D hd k neg true b
  change ‖coinGate D k neg o i-dyadicC b (entry (c:ℤ) (s:ℤ) (o 0) (i 0),0)‖≤_
  rw [dyadic_real]
  cases ho : o 0 <;> cases hi : i 0 <;>
    simp only [coinGate,Matrix.of_apply,ho,hi,entry,Int.cast_natCast,Int.cast_neg,neg_div,
      ←Complex.ofReal_neg,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,neg_sub_neg] <;>
    first | exact hc | exact hs | simpa only [abs_sub_comm] using hs

theorem uniform (k : Fin 5) (neg : Bool) :
    UniformlyImplementsOn (fun D => 2<D.q) (fun _ => (id : Qubits 1 → Qubits 1))
      (fun _ => (id : Qubits 1 → Qubits 1)) (fun D => coinGate D k neg) :=
  sk_uniform_u2 _ (fun D hd => CoinReal.unitary D hd k neg) (approx k neg)

end CoinPrint
end

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
theorem solution (k : Fin 5) (negative : Bool) :
    UniformlyImplementsOn (fun D => 2<D.q) (fun _ => (id : Qubits 1 → Qubits 1))
      (fun _ => (id : Qubits 1 → Qubits 1)) (fun D => Offers.coinGate D k negative) := CoinPrint.uniform k negative
