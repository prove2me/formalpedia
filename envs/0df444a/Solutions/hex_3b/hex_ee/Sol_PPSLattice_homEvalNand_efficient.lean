-- Prove2me | solution 1 for PPSLattice.homEvalNand_efficient
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:46:41.535173+00:00
-- url     : https://prove2.me/submissions/1016d6de-bc82-449e-9302-3836d6544ca7

import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Definitions.hex_a4.hex_ba.Def_PPSLattice_encMat
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_89.hex_d7.Def_RestrictedDec_Circuit
import Definitions.hex_0c.hex_a9.Def_PPSLattice_gadget
import Definitions.hex_92.hex_9f.Def_PPSLattice_gadgetInv
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_c9.hex_42.Def_PPSLattice_HomEvalNand
import Definitions.hex_25.hex_85.Def_PPSLattice_HomEval_Efficient

set_option autoImplicit false

open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary

namespace PPSLattice

/-- Binary modular reduction has a uniform polynomial-time implementation. -/
@[fun_prop] theorem poly_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) :=
  ⟨PolyProgram.natMod⟩

/-- Binary modular addition in the order modulus, left operand, right operand. -/
theorem poly_mod_add : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.2.2) % x.1) := by
  fun_prop

/-- Binary modular multiplication in the order modulus, left operand, right operand. -/
theorem poly_mod_mul : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 * x.2.2) % x.1) := by
  fun_prop

/-- Binary modular subtraction for residue inputs smaller than the modulus. -/
theorem poly_mod_sub : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.1 - x.2.2) % x.1) := by
  fun_prop

end PPSLattice

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators

private def dotStep (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (x.1.1, if x.1.1 = 0 then 0 else (x.1.2 + x.2.1 * x.2.2) % x.1.1)

private theorem dotStep_le (b a : ℕ × ℕ) : (dotStep (b, a)).2 ≤ b.1 := by
  unfold dotStep
  split
  · omega
  · exact (Nat.mod_lt _ (by omega)).le

private theorem dotFold_invariant (xs : List (ℕ × ℕ)) (b : ℕ × ℕ) :
    let r := xs.foldl (fun b a => dotStep (b, a)) b
    r.1 = b.1 ∧ r.2 ≤ max b.1 b.2 := by
  induction xs generalizing b with
  | nil => exact ⟨rfl, le_max_right _ _⟩
  | cons a xs ih =>
    change
      (xs.foldl (fun b a => dotStep (b, a)) (dotStep (b, a))).1 = b.1 ∧
      (xs.foldl (fun b a => dotStep (b, a)) (dotStep (b, a))).2 ≤ max b.1 b.2
    refine ⟨(ih (dotStep (b, a))).1, ((ih (dotStep (b, a))).2).trans ?_⟩
    exact max_le (le_max_left _ _) ((dotStep_le b a).trans (le_max_left _ _))

/-- Evaluate a dot product while reducing each partial sum modulo the modulus.
The total machine returns zero when the modulus is zero. -/
def modularDot (x : ℕ × List (ℕ × ℕ)) : ℕ :=
  (x.2.foldl (fun b a => dotStep (b, a)) (x.1, 0)).2

/-- Row-by-column modular multiplication has a uniform binary polynomial-time implementation. -/
theorem poly_modularDot : Poly modularDot := by
  have hstep : Poly dotStep := by
    unfold dotStep
    fun_prop
  have hfold : Poly (fun p : List (ℕ × ℕ) × (ℕ × ℕ) =>
      p.1.foldl (fun b a => dotStep (b, a)) p.2) := by
    refine ⟨hstep.program.listFold (0,0) (2 * Polynomial.X) ?_⟩
    intro as b pre suf _
    let r := pre.foldl (fun b a => dotStep (b, a)) b
    obtain ⟨hrq, hra⟩ := dotFold_invariant pre b
    change r.1 = b.1 at hrq
    change r.2 ≤ max b.1 b.2 at hra
    have hlength :
        r.2.bits.length ≤ b.1.bits.length + b.2.bits.length := by
      cases le_total b.1 b.2 with
      | inl h =>
        rw [max_eq_right h] at hra
        have hl : r.2.bits.length ≤ b.2.bits.length := by
          simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hra
        omega
      | inr h =>
        rw [max_eq_left h] at hra
        have hl : r.2.bits.length ≤ b.1.bits.length := by
          simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hra
        omega
    change (encodePair Nat.bits Nat.bits r).length ≤
      (2 * Polynomial.X : Polynomial ℕ).eval
        (encodePair (encodeList (encodePair Nat.bits Nat.bits))
          (encodePair Nat.bits Nat.bits) (as, b)).length
    simp only [encodePair_length, hrq, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega
  have hin : Poly (fun x : ℕ × List (ℕ × ℕ) => (x.2, (x.1, (0 : ℕ)))) := by
    fun_prop
  unfold modularDot
  exact Poly.comp Poly.snd (Poly.comp hfold hin)

private theorem dotFold_eq {q : ℕ} [NeZero q] (xs : List (ZMod q × ZMod q))
    (acc : ZMod q) :
    ((xs.map (fun p => (p.1.val, p.2.val))).foldl (fun b a => dotStep (b, a))
        (q, acc.val)).2 =
      (xs.foldl (fun b a => b + a.1 * a.2) acc).val := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p xs ih =>
    have hstep : dotStep ((q, acc.val), (p.1.val, p.2.val)) =
        (q, (acc + p.1 * p.2).val) := by
      simp [dotStep, NeZero.ne q, ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]
    simp only [List.map_cons, List.foldl_cons, hstep, ih]

/-- Decoding residues after a modular dot product agrees with taking the
canonical representative of the dot product in the finite ring. -/
theorem modularDot_val {q : ℕ} [NeZero q] (xs : List (ZMod q × ZMod q)) :
    modularDot (q, xs.map (fun p => (p.1.val, p.2.val))) =
      (xs.foldl (fun b (a : ZMod q × ZMod q) => b + a.1 * a.2) 0).val := by
  simpa [modularDot] using dotFold_eq xs 0

end PPSLattice

namespace PPSLattice

open OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators

/-- Entries of a matrix product, with the left matrix supplied by rows and
the right matrix supplied by columns. The modulus is binary. -/
def modularMatrixMul (x : ℕ × List (List ℕ) × List (List ℕ)) : List (List ℕ) :=
  x.2.1.map fun a => x.2.2.map fun b => modularDot (x.1, a.zip b)

/-- The binary row/column matrix product compiles to a polynomial-time machine. -/
theorem poly_modularMatrixMul : Poly modularMatrixMul := by
  unfold modularMatrixMul
  apply Poly.list_map _ (by fun_prop)
  apply Poly.list_map _ (by fun_prop)
  apply Poly.comp poly_modularDot
  fun_prop

private theorem zip_ofFn {α β : Type} {n : ℕ}
    (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem <;> simp

private theorem foldl_prod_sum {q n : ℕ} (f : Fin n → ZMod q × ZMod q) :
    (List.ofFn f).foldl (fun b a => b + a.1 * a.2) 0 = ∑ i, (f i).1 * (f i).2 := by
  let g : ZMod q × ZMod q → ZMod q := fun a => a.1 * a.2
  change (List.ofFn f).foldl (fun b a => b + g a) 0 = _
  rw [← List.foldl_map (f := g), ← List.sum_eq_foldl, List.map_ofFn]
  exact Fin.sum_ofFn _

/-- The binary row/column program agrees with finite-ring matrix multiplication. -/
theorem modularMatrixMul_val {q a b c : ℕ} [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) (B : Matrix (Fin b) (Fin c) (ZMod q)) :
    modularMatrixMul
        (q, List.ofFn (fun i : Fin a => List.ofFn (fun j : Fin b => (A i j).val)),
            List.ofFn (fun j : Fin c => List.ofFn (fun i : Fin b => (B i j).val))) =
      List.ofFn (fun i : Fin a => List.ofFn (fun j : Fin c => ((A * B) i j).val)) := by
  simp only [modularMatrixMul, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [zip_ofFn]
  have hl : (List.ofFn fun k : Fin b => ((A i k).val, (B k j).val)) =
      (List.ofFn fun k : Fin b => (A i k, B k j)).map (fun z => (z.1.val, z.2.val)) := by
    rw [List.map_ofFn]
    rfl
  rw [hl, modularDot_val, foldl_prod_sum]
  rfl

end PPSLattice

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

theorem clog_two_eq_size_pred (q : ℕ) : Nat.clog 2 q = (q - 1).size := by
  by_cases hq : q = 0
  · simp [hq]
  · apply le_antisymm
    · apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      have h := Nat.lt_size_self (q - 1)
      omega
    · apply Nat.size_le.mpr
      have h := Nat.le_pow_clog (show 1 < 2 by decide) q
      omega

theorem poly_binaryDigits : Poly (Nat.bits : ℕ → List Bool) :=
  ⟨PolyProgram.natAsList⟩

theorem poly_wordValue : Poly (Word.value : List Bool → ℕ) :=
  ⟨BooleanLists.valueProgram⟩

theorem poly_testBit : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  have h : Poly (fun x : ℕ × ℕ => (x.1.bits[x.2]?).getD false) := by
    exact Poly.list_getD_comp false (Poly.comp poly_binaryDigits Poly.fst) Poly.snd
  exact ⟨h.program.congr _ (fun x => by rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]; rfl)⟩

/-- The fixed-width little-endian encoding of residues has a uniform
polynomial-time binary-machine implementation. -/
theorem poly_residueBits : Poly (fun x : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 x.1) x.2) := by
  let code : ℕ × ℕ → List Bool := fun x =>
    (List.range (x.1 - 1).bits.length).map (x.2.testBit)
  have h : Poly code := by
    unfold code
    have hbit : Poly (fun x : (ℕ × ℕ) × ℕ => x.1.2.testBit x.2) :=
      Poly.comp (f := fun a : ℕ × ℕ => a.1.testBit a.2)
        (g := fun x : (ℕ × ℕ) × ℕ => (x.1.2, x.2)) poly_testBit (by fun_prop)
    have hbs : Poly (fun x : ℕ × ℕ => (x.1 - 1).bits) :=
      Poly.comp (f := Nat.bits) (g := fun x : ℕ × ℕ => x.1 - 1)
        poly_binaryDigits (by fun_prop)
    have hi : Poly (fun x : ℕ × ℕ => List.range (x.1 - 1).bits.length) :=
      Poly.comp (f := fun xs : List Bool => List.range xs.length) Poly.list_indices hbs
    exact Poly.list_map hbit hi
  exact ⟨h.program.congr _ (fun x => by simp [code, AvoidPlast.fixedBits, clog_two_eq_size_pred,
    Nat.size_eq_bits_len])⟩

theorem wordValue_testBit (xs : List Bool) (i : ℕ) :
    (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    have hvalue : Word.value (b :: xs) = Nat.bit b (Word.value xs) := by
      rw [Word.value_cons, Nat.bit_val]
      omega
    rw [hvalue]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]

/-- Decoding a fixed-width bit string recovers the original number whenever
it fits in the encoded width. -/
theorem wordValue_fixedBits (w v : ℕ) (hfit : v < 2 ^ w) :
    Word.value (AvoidPlast.fixedBits w v) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [wordValue_testBit]
  by_cases hi : i < w
  · simp [AvoidPlast.fixedBits, hi]
  · have hlt : v < 2 ^ i := hfit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [AvoidPlast.fixedBits, hi, Nat.testBit_eq_false_of_lt hlt]

end PPSLattice

namespace PPSLattice
namespace MatrixResidueCodec

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Request := ℕ × Str × Str × Str

private theorem poly_clog_two : Poly (Nat.clog 2) := by
  have h : Poly (fun q : ℕ => ((q - 1).bits).length) :=
    Poly.comp (f := List.length) Poly.list_length
      (Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop))
  exact ⟨h.program.congr _ (fun q => by rw [clog_two_eq_size_pred, Nat.size_eq_bits_len])⟩

private theorem poly_take : Poly (fun x : Str × ℕ => x.1.take x.2) :=
  ⟨PolyProgram.listTake encodeBool false⟩

private theorem poly_drop : Poly (fun x : Str × ℕ => x.1.drop x.2) :=
  ⟨PolyProgram.listDrop encodeBool false⟩

attribute [local fun_prop] poly_clog_two poly_take poly_drop poly_wordValue poly_residueBits

/-- Read a cell in the row-major fixed-width code. Requests carry the row and
column counts as lengths of unary clock lists. Missing bits read as zero. -/
def readCell (p : (Request × ℕ) × ℕ) : ℕ :=
  let width := Nat.clog 2 p.1.1.1
  let colCount := p.1.1.2.2.1.length
  let data := p.1.1.2.2.2
  let row := (data.drop (p.1.2 * (colCount * width))).take (colCount * width)
  Word.value ((row.drop (p.2 * width)).take width)

theorem poly_readCell : Poly readCell := by
  let width : (Request × ℕ) × ℕ → ℕ := fun p => Nat.clog 2 p.1.1.1
  let cols : (Request × ℕ) × ℕ → ℕ := fun p => p.1.1.2.2.1.length
  have hw : Poly width :=
    Poly.comp (f := Nat.clog 2) (g := fun p : (Request × ℕ) × ℕ => p.1.1.1)
      poly_clog_two (by fun_prop)
  have hc : Poly cols := by
    unfold cols
    fun_prop
  have hd : Poly (fun p : (Request × ℕ) × ℕ => p.1.1.2.2.2) := by fun_prop
  have hi : Poly (fun p : (Request × ℕ) × ℕ => p.1.2) := by fun_prop
  have hj : Poly (fun p : (Request × ℕ) × ℕ => p.2) := Poly.snd
  have hlen : Poly (fun p => cols p * width p) :=
    Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hc hw)
  have hoff : Poly (fun p => p.1.2 * (cols p * width p)) :=
    Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hi hlen)
  have hrow := Poly.comp (f := fun x : Str × ℕ => x.1.take x.2) poly_take
    (Poly.pair (Poly.comp (f := fun x : Str × ℕ => x.1.drop x.2) poly_drop (Poly.pair hd hoff)) hlen)
  have hcell := Poly.comp (f := fun x : Str × ℕ => x.1.drop x.2) poly_drop
    (Poly.pair hrow (Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hj hw)))
  exact Poly.comp (f := Word.value) poly_wordValue
    (Poly.comp (f := fun x : Str × ℕ => x.1.take x.2) poly_take (Poly.pair hcell hw))

/-- Decode all cells, producing the residue matrix as a list of rows. -/
def decode (p : Request) : List (List ℕ) :=
  (List.range p.2.1.length).map fun i =>
    (List.range p.2.2.1.length).map fun j => readCell ((p, i), j)

theorem poly_decode : Poly decode := by
  unfold decode
  apply Poly.list_map
  · apply Poly.list_map
    · exact poly_readCell
    · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)
  · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)

/-- Encode a list of rows as a packed fixed-width bit string. -/
def encode (p : ℕ × List (List ℕ)) : Str :=
  p.2.flatMap fun row => row.flatMap fun x => AvoidPlast.fixedBits (Nat.clog 2 p.1) x

theorem poly_encode : Poly encode := by
  unfold encode
  apply Poly.list_flatMap
  · apply Poly.list_flatMap
    · exact Poly.comp (f := fun x : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 x.1) x.2)
        (g := fun x : ((ℕ × List (List ℕ)) × List ℕ) × ℕ => (x.1.1.1, x.2))
        poly_residueBits (by fun_prop)
    · fun_prop
  · fun_prop

private theorem flatten_length_fixed {α : Type} {a : ℕ}
    (f : Fin a → List α) (w : ℕ) (hf : ∀ i, (f i).length = w) :
    (List.ofFn f).flatten.length = a * w := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf, ih _ (fun _ => hf _)]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem flatten_read_fixed {α : Type} {a : ℕ}
    (f : Fin a → List α) (w : ℕ) (hf : ∀ i, (f i).length = w) (i : Fin a) :
    ((List.ofFn f).flatten.drop (i.val * w)).take w = f i := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [← hf 0]
    · rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← hf 0,
        List.drop_left, hf 0]
      exact ih _ (fun k => hf k.succ) j

private theorem length_fixedBits (w v : ℕ) : (AvoidPlast.fixedBits w v).length = w := by
  simp [AvoidPlast.fixedBits]

private theorem length_encVec (q b : ℕ) (v : Fin b → ZMod q) :
    (encVec q v).length = b * Nat.clog 2 q := by
  exact flatten_length_fixed _ _ (fun _ => length_fixedBits _ _)

theorem encode_matrix {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encode (q, List.ofFn (fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val)) =
      encMat q A := by
  unfold encode encMat encVec
  simp [List.flatMap, List.map_ofFn, Function.comp_def]

theorem readCell_matrix {q a b : ℕ} [NeZero q] (A : Matrix (Fin a) (Fin b) (ZMod q))
    (rs cs : Str) (_hrs : rs.length = a) (hcs : cs.length = b) (i : Fin a) (j : Fin b) :
    readCell (((q,rs,cs,encMat q A), i.val), j.val) = (A i j).val := by
  simp only [readCell, hcs, encMat]
  rw [flatten_read_fixed (fun i : Fin a => encVec q (A i)) _ (fun _ => length_encVec q b _) i]
  unfold encVec
  rw [flatten_read_fixed (fun j : Fin b => AvoidPlast.fixedBits (Nat.clog 2 q) (A i j).val)
    _ (fun _ => length_fixedBits _ _) j]
  exact wordValue_fixedBits _ _ ((ZMod.val_lt _).trans_le (Nat.le_pow_clog (show 1 < 2 by decide) q))

/-- Decoding a packed matrix returns its canonical residue representatives. -/
theorem decode_matrix {q a b : ℕ} [NeZero q] (A : Matrix (Fin a) (Fin b) (ZMod q))
    (rs cs : Str) (hrs : rs.length = a) (hcs : cs.length = b) :
    decode (q, rs, cs, encMat q A) =
      List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val := by
  have hRange {α : Type} (n : ℕ) (f : ℕ → α) :
      (List.range n).map f = List.ofFn fun i : Fin n => f i := by
    apply List.ext_getElem <;> simp
  unfold decode
  simp only [hrs, hcs, hRange]
  congr 1
  funext i
  congr 1
  funext j
  exact readCell_matrix A rs cs hrs hcs i j

end MatrixResidueCodec
end PPSLattice

namespace PPSLattice
namespace TupleMachine

open OAI.MetricKMedian.Binary
open QAlgorithms.Complexity

/-- A total tuple decoder that flushes a final nonempty field on malformed input.
Its behavior agrees with the mission decoder on tuple encodings. -/
def decodeAux (cur : Str) : Str → List Str
  | b :: c :: rest =>
    if b = c then decodeAux (b :: cur) rest
    else if c then cur.reverse :: decodeAux [] rest
    else decodeAux cur rest
  | _ => if cur.isEmpty then [] else [cur.reverse]

def decode (raw : Str) : List Str := decodeAux [] raw

private def transducer : Transducer where
  Q := Bool × Option Bool
  initial := (false, none)
  next s b :=
    match s.2 with
    | none => ((s.1, some b), [])
    | some a =>
      if a = b then ((true, none), [true, b])
      else if b then ((false, none), [false]) else ((s.1, none), [])
  finish s := if s.1 then [false] else []

private def fieldPrefix (w : Str) : Str := w.flatMap (fun b => [true, b])

private theorem quote_eq (w : Str) : quote w = fieldPrefix w ++ [false] := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [quote, fieldPrefix, List.flatMap_cons, ih]

private theorem run_correct (cur raw : Str) :
    fieldPrefix cur.reverse ++ transducer.run (!cur.isEmpty, none) raw =
      encodeList id (decodeAux cur raw) := by
  match raw with
  | [] =>
    cases cur <;> simp [decodeAux, encodeList, transducer, Transducer.run, fieldPrefix, quote_eq]
  | [b] =>
    cases cur <;> simp [decodeAux, encodeList, transducer, Transducer.run, fieldPrefix, quote_eq]
  | a :: b :: rest =>
    cases a <;> cases b
    · simpa [decodeAux, transducer, Transducer.run, fieldPrefix,
        List.reverse_cons, List.flatMap_append, List.append_assoc] using
        run_correct (false :: cur) rest
    · have h := run_correct [] rest
      simp [decodeAux, transducer, Transducer.run, encodeList, quote_eq, List.append_assoc]
      simpa [fieldPrefix, transducer] using h
    · simpa [decodeAux, transducer, Transducer.run] using run_correct cur rest
    · simpa [decodeAux, transducer, Transducer.run, fieldPrefix,
        List.reverse_cons, List.flatMap_append, List.append_assoc] using
        run_correct (true :: cur) rest
termination_by raw.length

private theorem decodeAux_selfDelim (cur w rest : Str) :
    decodeAux cur (BeyondDS.selfDelim w ++ rest) =
      (cur.reverse ++ w) :: decodeAux [] rest := by
  induction w generalizing cur with
  | nil => simp [BeyondDS.selfDelim, decodeAux]
  | cons b bs ih =>
    change decodeAux cur (b :: b :: (BeyondDS.selfDelim bs ++ rest)) = _
    simpa [decodeAux, List.reverse_cons, List.append_assoc] using ih (b :: cur)

theorem decode_tup (ws : List Str) : decode (BeyondDS.tup ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change decodeAux [] (BeyondDS.selfDelim w ++ BeyondDS.tup ws) = w :: ws
    rw [decodeAux_selfDelim]
    simpa [decode] using congrArg (w :: ·) ih

/-- Compile the tuple decoder from raw bits to the library's typed list representation. -/
noncomputable def decodeProgram : PolyProgram id (encodeList id) decode :=
  transducer.program.recode id (fun _ => rfl) (fun w => run_correct [] w)

theorem decode_polynomialTime :
    Nonempty (Turing.TM2ComputableInPolyTime (id : Str → Str) (encodeList id) decode) :=
  ⟨decodeProgram.stock⟩

/-- Compile the tuple decoder using the stock typed input and output codecs. -/
noncomputable def decodeTypedProgram : PolyProgram
    (encodeList encodeBool) (encodeList (encodeList encodeBool)) decode :=
  ((BooleanLists.unpackProgram.comp decodeProgram).comp
    (BooleanLists.packProgram.listMap [])).congr _ (fun _ => by simp)

end TupleMachine
end PPSLattice

namespace PPSLattice
namespace NativeNandMachine

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

private theorem decodeTyped_poly : Poly TupleMachine.decode :=
  ⟨TupleMachine.decodeTypedProgram⟩

/-- Parse a unary field as a natural number. -/
def unaryValue (w : Str) : ℕ := w.findIdx Bool.not

theorem poly_unaryValue : Poly unaryValue := by
  unfold unaryValue
  apply Poly.list_findIdx _ Poly.identity
  exact Poly.comp (f := Bool.not) Poly.bool_not Poly.snd

theorem unaryValue_encNat (n : ℕ) : unaryValue (encNat n) = n := by
  exact QMCNumericRuntime.inputWidth_prefix n []

def firstField (w : Str) : Str := (TupleMachine.decode w)[0]?.getD []

def secondField (w : Str) : Str := (TupleMachine.decode w)[1]?.getD []

theorem poly_firstField : Poly firstField := by
  unfold firstField
  exact Poly.list_getD_comp [] decodeTyped_poly (Automatic.Poly.const (0 : ℕ))

theorem poly_secondField : Poly secondField := by
  unfold secondField
  exact Poly.list_getD_comp [] decodeTyped_poly (Automatic.Poly.const (1 : ℕ))

def parseGate (w : Str) : ℕ × ℕ :=
  (unaryValue (firstField w), unaryValue (secondField w))

theorem poly_parseGate : Poly parseGate :=
  Poly.pair (Poly.comp (f := unaryValue) poly_unaryValue poly_firstField)
    (Poly.comp (f := unaryValue) poly_unaryValue poly_secondField)

theorem parseGate_code (a b : ℕ) :
    parseGate (BeyondDS.tup [encNat a, encNat b]) = (a,b) := by
  simp [parseGate, firstField, secondField, TupleMachine.decode_tup, unaryValue_encNat]

/-- Decode the circuit's gate pairs and chosen output wires. -/
def parseCircuit (w : Str) : List (ℕ × ℕ) × List ℕ :=
  ((TupleMachine.decode (firstField w)).map parseGate,
    (TupleMachine.decode (secondField w)).map unaryValue)

theorem poly_parseCircuit : Poly parseCircuit := by
  unfold parseCircuit
  apply Poly.pair <;> apply Poly.list_map
  · exact Poly.comp (f := parseGate) poly_parseGate Poly.snd
  · exact Poly.comp (f := TupleMachine.decode) decodeTyped_poly poly_firstField
  · exact Poly.comp (f := unaryValue) poly_unaryValue Poly.snd
  · exact Poly.comp (f := TupleMachine.decode) decodeTyped_poly poly_secondField

theorem parseCircuit_code (f : RestrictedDec.Circuit) :
    parseCircuit f.code = (f.gates, f.outs) := by
  simp only [parseCircuit, RestrictedDec.Circuit.code, firstField, secondField,
    TupleMachine.decode_tup, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  congr 1
  · rw [List.map_map]
    induction f.gates with
    | nil => rfl
    | cons g gs ih => simp [Function.comp_apply, parseGate_code, ih]
  · rw [List.map_map]
    induction f.outs with
    | nil => rfl
    | cons z zs ih => simp [Function.comp_apply, unaryValue_encNat, ih]

end NativeNandMachine
end PPSLattice

namespace PPSLattice
namespace GadgetMatrixMachine

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QAlgorithms.Complexity

abbrev Grid α := α × Str × Str

/-- Map a function across a rectangular grid whose dimensions are given as
lengths of two lists. -/
def cells {α β : Type} (f : (Grid α × ℕ) × ℕ → β) (x : Grid α) : List (List β) :=
  (List.range x.2.1.length).map fun i =>
    (List.range x.2.2.length).map fun j => f ((x, i), j)

theorem poly_cells {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {f : (Grid α × ℕ) × ℕ → β} (hf : Poly f) : Poly (cells f) := by
  unfold cells
  apply Poly.list_map
  · apply Poly.list_map
    · exact hf
    · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)
  · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)

private theorem poly_clog_two : Poly (Nat.clog 2) := by
  have h : Poly (fun q : ℕ => ((q - 1).bits).length) :=
    Poly.comp (f := List.length) Poly.list_length
      (Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop))
  exact ⟨h.program.congr _ (fun q => by rw [clog_two_eq_size_pred, Nat.size_eq_bits_len])⟩

private theorem poly_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩

private def widthClock (q : ℕ) : Str := (q - 1).bits

private theorem widthClock_length (q : ℕ) : (widthClock q).length = Nat.clog 2 q := by
  simp [widthClock, Nat.size_eq_bits_len, clog_two_eq_size_pred]

private theorem poly_widthClock : Poly widthClock := by
  unfold widthClock
  exact Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop)

/-- Generate the indicated power of two when its position fits in the modulus
width. The input is binary and the output is capped by that width. -/
private def positionPower (p : ℕ × ℕ) : ℕ :=
  Word.value ((List.range (widthClock p.1).length).map (fun i => decide (i = p.2)))

private theorem poly_positionPower : Poly positionPower := by
  have hw : Poly (fun x : ℕ × ℕ => widthClock x.1) :=
    Poly.comp (f := widthClock) poly_widthClock Poly.fst
  have hidx : Poly (fun x : ℕ × ℕ => List.range (widthClock x.1).length) :=
    Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices hw
  have hbit : Poly (fun x : (ℕ × ℕ) × ℕ => decide (x.2 = x.1.2)) := by fun_prop
  exact Poly.comp (f := Word.value) poly_wordValue (Poly.list_map hbit hidx)

private theorem positionPower_eq {q t : ℕ} (ht : t < Nat.clog 2 q) :
    positionPower (q,t) = 2 ^ t := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (Word.value ((List.range (widthClock q).length).map (fun k => decide (k = t)))).testBit i = _
  rw [wordValue_testBit, widthClock_length, Nat.testBit_two_pow]
  by_cases hi : i < Nat.clog 2 q
  · simp [hi, eq_comm]
  · simp [hi, show t ≠ i by omega]

attribute [local fun_prop] poly_clog_two poly_div poly_positionPower poly_testBit

private def gadgetCell (x : (Grid ℕ × ℕ) × ℕ) : ℕ :=
  let k := Nat.clog 2 x.1.1.1
  if x.2 < k * x.1.1.2.1.length ∧ x.2 / k = x.1.2 then
    positionPower (x.1.1.1, x.2 % k)
  else 0

private theorem poly_gadgetCell : Poly gadgetCell := by
  unfold gadgetCell
  let k : (Grid ℕ × ℕ) × ℕ → ℕ := fun x => Nat.clog 2 x.1.1.1
  have hk : Poly k := Poly.comp (f := Nat.clog 2)
    (g := fun x : (Grid ℕ × ℕ) × ℕ => x.1.1.1) poly_clog_two (by fun_prop)
  have hrow : Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.1.2) := by fun_prop
  have hcol : Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.2) := Poly.snd
  have hdiv : Poly (fun x => x.2 / k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2) poly_div (Poly.pair hcol hk)
  have hmod : Poly (fun x => x.2 % k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair hcol hk)
  have hbound : Poly (fun x => k x * x.1.1.2.1.length) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair hk (by fun_prop))
  have hcondition := Poly.comp (f := fun x : Bool × Bool => x.1 && x.2) Poly.bool_and
    (Poly.pair (Poly.nat_lt_comp hcol hbound) (Poly.nat_eq_comp hdiv hrow))
  have hpow := Poly.comp (f := positionPower) poly_positionPower
    (Poly.pair (show Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.1.1.1) by fun_prop) hmod)
  simpa using (Poly.ite_prop (p := fun x => x.2 < k x * x.1.1.2.1.length ∧ x.2 / k x = x.1.2)
    (by simpa using hcondition) hpow (OAI.MetricKMedian.Binary.Automatic.Poly.const (0 : ℕ)))

/-- Generate the gadget matrix by rows in its canonical residue representation. -/
def gadgetRows : Grid ℕ → List (List ℕ) := cells gadgetCell

theorem poly_gadgetRows : Poly gadgetRows := poly_cells poly_gadgetCell

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

theorem gadgetRows_eq {q n m : ℕ} [NeZero q] (rs cs : Str)
    (hrs : rs.length = n) (hcs : cs.length = m) :
    gadgetRows (q,rs,cs) =
      List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin m => (gadget q n m i j).val)) := by
  unfold gadgetRows cells
  simp only [hrs, hcs, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  unfold gadgetCell gadget
  change (if j.val < Nat.clog 2 q * rs.length ∧ j.val / Nat.clog 2 q = i.val then
    positionPower (q, j.val % Nat.clog 2 q) else 0) =
      (if j.val < Nat.clog 2 q * n ∧ j.val / Nat.clog 2 q = i.val
        then (2 : ZMod q) ^ (j.val % Nat.clog 2 q) else 0).val
  rw [hrs]
  split
  · rename_i h
    have hk : 0 < Nat.clog 2 q := by
      have hpos := h.1
      by_contra hz
      have hz' : Nat.clog 2 q = 0 := by omega
      simp [hz'] at hpos
    have ht := Nat.mod_lt j.val hk
    rw [positionPower_eq ht]
    have hcast : (2 : ZMod q) ^ (j.val % Nat.clog 2 q) =
        ((2 ^ (j.val % Nat.clog 2 q) : ℕ) : ZMod q) := by simp
    rw [hcast, ZMod.val_natCast_of_lt (Nat.pow_lt_of_lt_clog ht)]
  · simp

abbrev NativeMatrix := List (List ℕ)

def entry (p : NativeMatrix × ℕ × ℕ) : ℕ :=
  ((p.1[p.2.1]?).getD [])[p.2.2]?.getD 0

theorem poly_entry : Poly entry := by
  unfold entry
  exact Poly.list_getD_comp 0
    (Poly.list_getD_comp [] (by fun_prop) (by fun_prop)) (by fun_prop)

abbrev InvInput := Grid (ℕ × Str × NativeMatrix)

private def inverseCell (x : (InvInput × ℕ) × ℕ) : ℕ :=
  let k := Nat.clog 2 x.1.1.1.1
  if x.1.2 < k * x.1.1.1.2.1.length then
    if (entry (x.1.1.1.2.2, x.1.2 / k, x.2)).testBit (x.1.2 % k) then 1 else 0
  else 0

private theorem poly_inverseCell : Poly inverseCell := by
  unfold inverseCell
  let k : (InvInput × ℕ) × ℕ → ℕ := fun x => Nat.clog 2 x.1.1.1.1
  have hk : Poly k := Poly.comp (f := Nat.clog 2)
    (g := fun x : (InvInput × ℕ) × ℕ => x.1.1.1.1) poly_clog_two (by fun_prop)
  have hrow : Poly (fun x : (InvInput × ℕ) × ℕ => x.1.2) := by fun_prop
  have hdiv : Poly (fun x => x.1.2 / k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2) poly_div (Poly.pair hrow hk)
  have hmod : Poly (fun x => x.1.2 % k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair hrow hk)
  have hbound : Poly (fun x => k x * x.1.1.1.2.1.length) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair hk (by fun_prop))
  have hentry : Poly (fun x => entry (x.1.1.1.2.2, x.1.2 / k x, x.2)) :=
    Poly.comp (f := entry) poly_entry (Poly.pair (by fun_prop) (Poly.pair hdiv Poly.snd))
  have hbit : Poly (fun x => (entry (x.1.1.1.2.2, x.1.2 / k x, x.2)).testBit (x.1.2 % k x)) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1.testBit p.2) poly_testBit (Poly.pair hentry hmod)
  have hz := OAI.MetricKMedian.Binary.Automatic.Poly.const (α := (InvInput × ℕ) × ℕ) (0 : ℕ)
  have ho := OAI.MetricKMedian.Binary.Automatic.Poly.const (α := (InvInput × ℕ) × ℕ) (1 : ℕ)
  simpa using Poly.ite_prop (Poly.nat_lt_comp hrow hbound) (Poly.ite hbit ho hz) hz

/-- Compute gadget-digit decompositions in the canonical residue representation. -/
def inverseRows : InvInput → NativeMatrix := cells inverseCell

theorem poly_inverseRows : Poly inverseRows := poly_cells poly_inverseCell

theorem inverseRows_eq {q n m c : ℕ} (hq : 1 < q) (A : Matrix (Fin n) (Fin c) (ZMod q))
    (ns ms cs : Str) (hns : ns.length = n) (hms : ms.length = m) (hcs : cs.length = c) :
    inverseRows ((q, ns, List.ofFn (fun i : Fin n => List.ofFn fun j : Fin c => (A i j).val)), ms, cs) =
      List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin c => (gadgetInv q n m A i j).val)) := by
  let : Fact (1 < q) := ⟨hq⟩
  unfold inverseRows cells
  simp only [hms, hcs, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  unfold inverseCell gadgetInv
  simp only [hns, Matrix.of_apply]
  split
  · rename_i h
    have hi : i.val / Nat.clog 2 q < n := Nat.div_lt_of_lt_mul h
    simp only [entry, List.getElem?_ofFn, hi, j.isLt, dite_true, Option.getD_some]
    split <;> simp [ZMod.val_one]
  · simp

end GadgetMatrixMachine
end PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine
open scoped BigOperators

namespace PPSLattice
namespace NativeNandMachine

/-- Make the columns of a row-encoded matrix explicit. -/
def columns (p : Grid NativeMatrix) : NativeMatrix :=
  cells (fun x => entry (x.1.1.1, x.2, x.1.2)) p

theorem poly_columns : Poly columns := by
  unfold columns
  exact poly_cells (Poly.comp (f := entry)
    (g := fun x : (Grid NativeMatrix × ℕ) × ℕ => (x.1.1.1, x.2, x.1.2))
    poly_entry (by fun_prop))

/-- The representative of a finite-ring matrix entry in row order. -/
def matRows {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) : NativeMatrix :=
  List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

theorem matRows_entry {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) (i : Fin a) (j : Fin b) :
    entry (matRows A, i.val, j.val) = (A i j).val := by
  simp [entry, matRows, i.isLt, j.isLt]

theorem columns_eq {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    columns (matRows A, bs, as) = matRows A.transpose := by
  unfold columns cells matRows
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  exact matRows_entry A j i

abbrev PairOfMatrices := Grid (ℕ × NativeMatrix × NativeMatrix)

def getOperands (x : (PairOfMatrices × ℕ) × ℕ) : ℕ × ℕ × ℕ :=
  (x.1.1.1.1, entry (x.1.1.1.2.1, x.1.2, x.2),
    entry (x.1.1.1.2.2, x.1.2, x.2))

attribute [local fun_prop] poly_entry

private theorem poly_getOperands : Poly getOperands := by
  unfold getOperands
  fun_prop

/-- Pointwise matrix addition, reduced modulo the given nonzero modulus. -/
def add (p : PairOfMatrices) : NativeMatrix :=
  cells (fun x => let a := getOperands x
    if a.1 = 0 then 0 else (a.2.1 + a.2.2) % a.1) p

/-- Pointwise matrix subtraction with canonical residue inputs. -/
def sub (p : PairOfMatrices) : NativeMatrix :=
  cells (fun x => let a := getOperands x
    if a.1 = 0 then 0 else (a.2.1 + a.1 - a.2.2) % a.1) p

theorem poly_add : Poly add := by
  unfold add
  apply poly_cells
  refine Poly.comp (f := fun x : ℕ × ℕ × ℕ => if x.1 = 0 then 0 else (x.2.1 + x.2.2) % x.1)
    ?_ poly_getOperands
  exact Poly.ite_prop (by fun_prop) (by fun_prop) poly_mod_add

theorem poly_sub : Poly sub := by
  unfold sub
  apply poly_cells
  refine Poly.comp
    (f := fun x : ℕ × ℕ × ℕ => if x.1 = 0 then 0 else (x.2.1 + x.1 - x.2.2) % x.1)
    ?_ poly_getOperands
  exact Poly.ite_prop (by fun_prop) (by fun_prop) poly_mod_sub

private theorem cast_modular_sub {q : ℕ} [NeZero q] (a b : ZMod q) :
    (a.val + q - b.val) % q = (a - b).val := by
  have hle : b.val ≤ a.val + q := by
    have hb := ZMod.val_lt b
    omega
  rw [← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ZMod.natCast_self, add_zero]

theorem add_eq {q a b : ℕ} [NeZero q] (A B : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    add ((q, matRows A, matRows B), as, bs) = matRows (A + B) := by
  unfold add cells
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  simp [getOperands, entry, NeZero.ne q, matRows, i.isLt, j.isLt, ZMod.val_add]

theorem sub_eq {q a b : ℕ} [NeZero q] (A B : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    sub ((q, matRows A, matRows B), as, bs) = matRows (A - B) := by
  unfold sub cells
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  simp [getOperands, entry, NeZero.ne q, matRows, i.isLt, j.isLt, cast_modular_sub]

/-- Clocks for the image rows, gadget width, and expanded input rows. -/
abbrev GateEnv := ℕ × Str × Str × Str
abbrev Wire := NativeMatrix × NativeMatrix × Bool
abbrev State := GateEnv × List Wire

def zeroRows (d : Grid Unit) : NativeMatrix := cells (fun _ => 0) d

theorem poly_zeroRows : Poly zeroRows := by
  unfold zeroRows
  apply poly_cells
  fun_prop

def fallback (env : GateEnv) : Wire :=
  (zeroRows ((), env.2.1, env.2.2.1), zeroRows ((), env.2.2.2, env.2.2.1), false)

attribute [local fun_prop] poly_zeroRows poly_columns poly_add poly_sub poly_gadgetRows
  poly_inverseRows poly_modularMatrixMul

theorem poly_fallback : Poly fallback := by
  unfold fallback
  fun_prop

attribute [local fun_prop] poly_fallback

def nand (p : GateEnv × Wire × Wire) : Wire :=
  let q := p.1.1
  let rows := p.1.2.1
  let cols := p.1.2.2.1
  let expanded := p.1.2.2.2
  let L := p.2.1
  let R := p.2.2
  let G := gadgetRows (q, rows, cols)
  let D := columns (inverseRows ((q, rows, R.1), cols, cols), cols, cols)
  let BH := modularMatrixMul (q, L.1, D)
  let HH := modularMatrixMul (q, L.2.1, D)
  let Z := zeroRows ((), expanded, cols)
  let Hright := if L.2.2 then R.2.1 else Z
  (sub ((q, G, BH), rows, cols), sub ((q, Z, add ((q, HH, Hright), expanded, cols)), expanded, cols),
    !(L.2.2 && R.2.2))

theorem poly_nand : Poly nand := by
  unfold nand
  dsimp
  fun_prop

theorem zeroRows_eq {q a b : ℕ} (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    zeroRows ((), as, bs) = matRows (0 : Matrix (Fin a) (Fin b) (ZMod q)) := by
  unfold zeroRows cells matRows
  simp [ha, hb]

theorem mul_eq {q a b c : ℕ} [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) (B : Matrix (Fin b) (Fin c) (ZMod q))
    (bs cs : Str) (hb : bs.length = b) (hc : cs.length = c) :
    modularMatrixMul (q, matRows A, columns (matRows B, cs, bs)) = matRows (A * B) := by
  rw [columns_eq B bs cs hb hc]
  exact modularMatrixMul_val A B

def encodeWire {q n m ell : ℕ} (w : HomEvalNand.EvalWire q n m ell) : Wire :=
  (matRows w.image, matRows w.witness, w.value)

theorem nand_eq {q n m ell : ℕ} [NeZero q] (hq : 1 < q)
    (l r : HomEvalNand.EvalWire q n m ell) (ns ms ws : Str)
    (hn : ns.length = n) (hm : ms.length = m) (hw : ws.length = ell * m) :
    nand ((q, ns, ms, ws), encodeWire l, encodeWire r) = encodeWire (l.nand r) := by
  let D := gadgetInv q n m r.image
  have hg : gadgetRows (q, ns, ms) = matRows (gadget q n m) :=
    gadgetRows_eq ns ms hn hm
  have hd : inverseRows ((q, ns, matRows r.image), ms, ms) = matRows D :=
    inverseRows_eq hq r.image ns ms ms hn hm hm
  have hz : zeroRows ((), ws, ms) = matRows (0 : Matrix (Fin (ell * m)) (Fin m) (ZMod q)) :=
    zeroRows_eq ws ms hw hm
  dsimp only [nand, encodeWire, HomEvalNand.EvalWire.nand, HomEvalNand.imageNand]
  rw [hg, hd, mul_eq l.image D ms ms hm hm, mul_eq l.witness D ms ms hm hm, hz]
  rw [sub_eq _ _ ns ms hn hm]
  cases l.value <;> simp [add_eq _ _ ws ms hw hm, sub_eq _ _ ws ms hw hm,
    D, sub_eq_add_neg, neg_add_rev, add_comm]

end NativeNandMachine
end PPSLattice

namespace PPSLattice
namespace NativeNandMachine

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine
open scoped BigOperators

abbrev Gate := ℕ × ℕ

def step (x : State × Gate) : State :=
  let env := x.1.1
  let old := x.1.2
  let gate := x.2
  (env, old ++ [nand (env, old[gate.1]?.getD (fallback env), old[gate.2]?.getD (fallback env))])

private theorem poly_lookup : Poly (fun x : State × ℕ => x.1.2[x.2]?.getD (fallback x.1.1)) := by
  have hD : Poly (fun x : State × ℕ => fallback x.1.1) :=
    Poly.comp (f := fallback) poly_fallback (by fun_prop)
  have hc : Poly (fun x : State × ℕ => decide (x.2 < x.1.2.length)) :=
    Poly.nat_lt_comp Poly.snd (by fun_prop)
  have hget : Poly (fun x : State × ℕ => x.1.2[x.2]?.getD ([], [], false)) :=
    Poly.list_getD_comp ([], [], false) (by fun_prop) Poly.snd
  refine ⟨(Poly.ite_prop hc hget hD).program.congr _ ?_⟩
  intro x
  by_cases h : x.2 < x.1.2.length
  · simp [h]
  · simp [h]

attribute [local fun_prop] poly_lookup poly_nand

theorem poly_step : Poly step := by
  have he : Poly (fun x : State × Gate => x.1.1) := by fun_prop
  have hL := Poly.comp (f := fun x : State × ℕ => x.1.2[x.2]?.getD (fallback x.1.1))
    (g := fun x : State × Gate => (x.1, x.2.1)) poly_lookup (by fun_prop)
  have hR := Poly.comp (f := fun x : State × ℕ => x.1.2[x.2]?.getD (fallback x.1.1))
    (g := fun x : State × Gate => (x.1, x.2.2)) poly_lookup (by fun_prop)
  have hwire := Poly.comp (f := nand) poly_nand (Poly.pair he (Poly.pair hL hR))
  have hsing := Poly.comp (f := fun x : Wire × List Wire => x.1 :: x.2) Poly.list_cons
    (Poly.pair hwire (OAI.MetricKMedian.Binary.Automatic.Poly.const ([] : List Wire)))
  have hlist := Poly.comp (f := fun x : List Wire × List Wire => x.1 ++ x.2) Poly.list_append
    (Poly.pair (show Poly (fun x : State × Gate => x.1.2) by fun_prop) hsing)
  exact Poly.pair he hlist

private def nativeMatrixBound (q : ℕ) (rows cols : Str) : ℕ :=
  rows.length * (2 * (cols.length * (2 * q.bits.length + 1)) + 1)

private theorem sub_length_bound (p : PairOfMatrices) :
    (enc (sub p)).length ≤ nativeMatrixBound p.1.1 p.2.1 p.2.2 := by
  unfold nativeMatrixBound sub cells
  change (encodeList (encodeList Nat.bits) ((List.range p.2.1.length).map fun i =>
    (List.range p.2.2.length).map fun j => let a := getOperands ((p, i), j)
    if a.1 = 0 then 0 else (a.2.1 + a.1 - a.2.2) % a.1)).length ≤ _
  refine (EncodedList.length_bound _ _ (p.2.2.length * (2 * p.1.1.bits.length + 1)) ?_).trans ?_
  · intro row hrow
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrow
    refine (EncodedList.length_bound _ _ p.1.1.bits.length ?_).trans ?_
    · intro v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      have hval : (if p.1.1 = 0 then 0 else
        ((getOperands ((p,i),j)).2.1 + p.1.1 - (getOperands ((p,i),j)).2.2) % p.1.1) ≤ p.1.1 := by
        by_cases hq : p.1.1 = 0
        · simp [hq]
        · simp only [if_neg hq]
          exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)).le
      change (if p.1.1 = 0 then 0 else
        ((getOperands ((p,i),j)).2.1 + p.1.1 - (getOperands ((p,i),j)).2.2) % p.1.1).bits.length ≤ _
      simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hval
    · simp
  · simp

private def wireBound (env : GateEnv) : ℕ :=
  2 * nativeMatrixBound env.1 env.2.1 env.2.2.1 +
    2 * nativeMatrixBound env.1 env.2.2.2 env.2.2.1 + 3

private theorem nand_length_bound (env : GateEnv) (l r : Wire) :
    (enc (nand (env,l,r))).length ≤ wireBound env := by
  have hw (w : Wire) : (enc w).length = 2 * (enc w.1).length + 2 * (enc w.2.1).length + 3 := by
    change (encodePair enc (encodePair enc encodeBool) w).length = _
    simp only [encodePair_length, encodeBool, List.length_cons, List.length_nil]
    omega
  rw [hw]
  unfold nand wireBound
  dsimp
  have hleft := sub_length_bound ((env.1, gadgetRows (env.1, env.2.1, env.2.2.1),
    modularMatrixMul (env.1, l.1, columns
      (inverseRows ((env.1, env.2.1, r.1), env.2.2.1, env.2.2.1), env.2.2.1, env.2.2.1))),
      env.2.1, env.2.2.1)
  have hright := sub_length_bound ((env.1, zeroRows ((), env.2.2.2, env.2.2.1), add
    ((env.1, modularMatrixMul (env.1, l.2.1, columns
      (inverseRows ((env.1, env.2.1, r.1), env.2.2.1, env.2.2.1), env.2.2.1, env.2.2.1)),
      if l.2.2 then r.2.1 else zeroRows ((), env.2.2.2, env.2.2.1)), env.2.2.2, env.2.2.1)),
      env.2.2.2, env.2.2.1)
  dsimp at hleft hright
  omega

private theorem step_length (s : State) (g : Gate) :
    (enc (step (s,g))).length ≤ (enc s).length + 2 * wireBound s.1 + 1 := by
  have hw := nand_length_bound s.1 (s.2[g.1]?.getD (fallback s.1)) (s.2[g.2]?.getD (fallback s.1))
  change (encodePair enc (encodeList enc) (step (s,g))).length ≤
    (encodePair enc (encodeList enc) s).length + 2 * wireBound s.1 + 1
  rw [encodePair_length, encodePair_length]
  simp only [step, EncodedList.append, List.length_append, EncodedList.cons_length, EncodedList.nil,
    List.length_nil]
  omega

private theorem fold_env (gs : List Gate) (s : State) :
    (gs.foldl (fun s g => step (s,g)) s).1 = s.1 := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => exact ih (step (s,g))

private theorem fold_length (gs : List Gate) (s : State) :
    (enc (gs.foldl (fun s g => step (s,g)) s)).length ≤
      (enc s).length + gs.length * (2 * wireBound s.1 + 1) := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (gs.length * _)]
    exact (ih (step (s,g))).trans (by
      have hl := step_length s g
      change (enc (step (s, g))).length + gs.length * (2 * wireBound s.1 + 1) ≤ _
      omega)

private theorem matrix_bound_le {q : ℕ} {rs cs : Str} {b : ℕ}
    (hb : 1 ≤ b) (hq : q.bits.length ≤ b) (hr : rs.length ≤ b) (hc : cs.length ≤ b) :
    nativeMatrixBound q rs cs ≤ 7 * b ^ 3 := by
  unfold nativeMatrixBound
  calc
    _ ≤ b * (2 * (b * (2 * b + 1)) + 1) := by gcongr
    _ ≤ b * (2 * (b * (3 * b)) + b) := by gcongr; omega
    _ ≤ 7 * b ^ 3 := by
      have h := Nat.mul_le_mul_right (b*b) hb
      nlinarith

private theorem Env_components_le (s : State) (K : ℕ) (hs : (enc s).length ≤ K) :
    s.1.1.bits.length ≤ K ∧ s.1.2.1.length ≤ K ∧
      s.1.2.2.1.length ≤ K ∧ s.1.2.2.2.length ≤ K := by
  change (encodePair (encodePair Nat.bits
    (encodePair (encodeList encodeBool) (encodePair (encodeList encodeBool) (encodeList encodeBool))))
    (encodeList enc) s).length ≤ K at hs
  simp only [encodePair_length] at hs
  have hr := EncodedList.length_le encodeBool s.1.2.1
  have hc := EncodedList.length_le encodeBool s.1.2.2.1
  have hw := EncodedList.length_le encodeBool s.1.2.2.2
  omega

/-- Evaluate the list of NAND gates, retaining the old wires so wire lookup
uses the given straight-line numbering. -/
def fold (x : List Gate × State) : State := x.1.foldl (fun s g => step (s,g)) x.2

/-- The native gate fold is a deterministic polynomial-time Boolean-stack
program. The encoded state grows linearly in the number of processed gates
and each new wire has a cubic bound in the fixed shape and modulus size. -/
theorem poly_fold : Poly fold := by
  let B : Polynomial ℕ := 64 * (Polynomial.X + 1) ^ 4
  refine ⟨poly_step.program.listFold (0,0) B ?_⟩
  intro gs s pre suf he
  let N := (encodePair (encodeList enc) enc (gs, s)).length
  let b := N + 1
  have hb : 1 ≤ b := by omega
  have hs : (enc s).length ≤ b := by
    dsimp [b, N]
    rw [encodePair_length]
    change _ ≤ 2 * (encodeList enc gs).length + 1 + (enc s).length + 1
    omega
  have hgs : gs.length ≤ b := by
    have h := EncodedList.length_le enc gs
    dsimp [b, N]
    rw [encodePair_length]
    change _ ≤ 2 * (encodeList enc gs).length + 1 + (enc s).length + 1
    omega
  have hp : pre.length ≤ b := by
    rw [he, List.length_append] at hgs
    omega
  obtain ⟨hq, hn, hm, hw⟩ := Env_components_le s b hs
  have hwire : wireBound s.1 ≤ 28 * b^3 + 3 := by
    have hF := matrix_bound_le hb hq hn hm
    have hFX := matrix_bound_le hb hq hw hm
    unfold wireBound
    omega
  change (enc (pre.foldl (fun s g => step (s,g)) s)).length ≤ B.eval N
  have hB : B.eval N = 64 * b^4 := by
    simp [B, b]
  rw [hB]
  calc
    _ ≤ (enc s).length + pre.length * (2 * wireBound s.1 + 1) := fold_length pre s
    _ ≤ b + b * (2 * (28 * b^3 + 3) + 1) := by gcongr
    _ ≤ 64 * b^4 := by
      have hpow : b ≤ b^4 := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 4)
      nlinarith

theorem fallback_eq {q n m ell : ℕ}
    (ns ms ws : Str) (hn : ns.length = n) (hm : ms.length = m)
    (hw : ws.length = ell * m) :
    fallback (q,ns,ms,ws) = encodeWire (HomEvalNand.EvalWire.fallback q n m ell) := by
  unfold fallback encodeWire HomEvalNand.EvalWire.fallback
  exact Prod.ext (zeroRows_eq ns ms hn hm) (Prod.ext (zeroRows_eq ws ms hw hm) rfl)

theorem fold_eq {q n m ell : ℕ} [NeZero q] (hq : 1 < q)
    (ns ms ws : Str) (hn : ns.length = n) (hm : ms.length = m) (hw : ws.length = ell * m)
    (gs : List Gate) (initial : List (HomEvalNand.EvalWire q n m ell)) :
    fold (gs, ((q, ns, ms, ws), initial.map encodeWire)) =
      ((q,ns,ms,ws),
        (gs.foldl
          (HomEvalNand.extendWires (HomEvalNand.EvalWire.fallback q n m ell) HomEvalNand.EvalWire.nand)
          initial).map encodeWire) := by
  unfold fold
  apply List.foldl_hom (fun x : List (HomEvalNand.EvalWire q n m ell) =>
    ((q, ns, ms, ws), x.map encodeWire))
  intro x g
  unfold step HomEvalNand.extendWires
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [fallback_eq ns ms ws hn hm hw]
  change ((q,ns,ms,ws), x.map encodeWire ++
    [nand ((q,ns,ms,ws),
      (x.map encodeWire).getD g.1 (encodeWire (HomEvalNand.EvalWire.fallback q n m ell)),
      (x.map encodeWire).getD g.2 (encodeWire (HomEvalNand.EvalWire.fallback q n m ell)))]) = _
  rw [List.getD_map, List.getD_map, nand_eq hq _ _ ns ms ws hn hm hw]

end NativeNandMachine
end PPSLattice

namespace PPSLattice
namespace NativeNandMachine

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine

abbrev Context := GateEnv × Str × NativeMatrix × Str

private abbrev BlockGrid := Grid (NativeMatrix × ℕ)

private def inputBlock (p : BlockGrid) : NativeMatrix :=
  cells (fun x => entry (x.1.1.1.1, x.1.2, x.1.1.1.2 * x.1.1.2.2.length + x.2)) p

private theorem poly_inputBlock : Poly inputBlock := by
  unfold inputBlock
  apply poly_cells
  exact Poly.comp (f := entry)
    (g := fun x : (BlockGrid × ℕ) × ℕ =>
      (x.1.1.1.1, x.1.2, x.1.1.1.2 * x.1.1.2.2.length + x.2))
    poly_entry (by fun_prop)

private abbrev SelectorGrid := Grid ℕ

private def inputSelector (p : SelectorGrid) : NativeMatrix :=
  cells (fun x => if x.1.2 = x.1.1.1 * x.1.1.2.2.length + x.2 then 1 else 0) p

private theorem poly_inputSelector : Poly inputSelector := by
  unfold inputSelector
  apply poly_cells
  have hl : Poly (fun x : (SelectorGrid × ℕ) × ℕ => x.1.2) := by fun_prop
  have hr : Poly (fun x : (SelectorGrid × ℕ) × ℕ => x.1.1.1 * x.1.1.2.2.length + x.2) := by
    fun_prop
  exact Poly.ite_prop (Poly.nat_eq_comp hl hr)
    (OAI.MetricKMedian.Binary.Automatic.Poly.const (1 : ℕ)) (OAI.MetricKMedian.Binary.Automatic.Poly.const (0 : ℕ))

private def inputWire (p : Context × ℕ) : Wire :=
  (inputBlock ((p.1.2.2.1,p.2), p.1.1.2.1, p.1.1.2.2.1),
    inputSelector (p.2, p.1.1.2.2.2, p.1.1.2.2.1), (p.1.2.2.2[p.2]?).getD false)

attribute [local fun_prop] poly_inputBlock poly_inputSelector

private theorem poly_inputWire : Poly inputWire := by
  unfold inputWire
  apply Poly.pair
  · fun_prop
  · apply Poly.pair
    · fun_prop
    · exact Poly.list_getD_comp false (by fun_prop) Poly.snd

/-- Initialize the wires with the appropriate block images and selector witnesses. -/
def initWires (p : Context) : List Wire :=
  (List.range p.2.1.length).map fun i => inputWire (p,i)

theorem poly_initWires : Poly initWires := by
  unfold initWires
  exact Poly.list_map poly_inputWire
    (Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop))

private theorem init_map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

private theorem inputBlock_eq {q n m ell : ℕ} (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q))
    (ns ms : Str) (hn : ns.length = n) (hm : ms.length = m) (i : Fin ell) :
    inputBlock ((matRows B, i.val), ns, ms) = matRows (HomEvalNand.inputImage B i) := by
  unfold inputBlock cells HomEvalNand.inputImage
  simp only [hn, hm, init_map_range_eq_ofFn]
  congr 1
  funext r
  congr 1
  funext c
  have hc : (finProdFinEquiv (i,c)).val = i.val * m + c.val := by
    change c.val + m * i.val = _
    ac_rfl
  exact (congrArg (fun x => entry (matRows B, r.val, x)) hc.symm).trans
    (matRows_entry B r (finProdFinEquiv (i,c)))

private theorem inputSelector_eq {q m ell : ℕ} (hq : 1 < q)
    (ws ms : Str) (hw : ws.length = ell * m) (hm : ms.length = m) (i : Fin ell) :
    inputSelector (i.val,ws,ms) = matRows (HomEvalNand.inputWitness q (m := m) i) := by
  let : Fact (1 < q) := ⟨hq⟩
  unfold inputSelector cells HomEvalNand.inputWitness
  simp only [hw, hm, init_map_range_eq_ofFn]
  congr 1
  funext r
  congr 1
  funext c
  change (if r.val = i.val * m + c.val then 1 else 0) =
    (if r = finProdFinEquiv (i,c) then (1 : ZMod q) else 0).val
  have hc : (finProdFinEquiv (i,c)).val = i.val * m + c.val := by
    change c.val + m * i.val = _
    ac_rfl
  have hp : (r.val = i.val * m + c.val) = (r = finProdFinEquiv (i,c)) := by
    rw [← hc, Fin.val_inj]
  by_cases h : r = finProdFinEquiv (i,c)
  · have hv := hp.mpr h
    rw [if_pos hv, if_pos h, ZMod.val_one]
  · have hv : r.val ≠ i.val * m + c.val := fun e => h (hp.mp e)
    simp [hv, h]

theorem initWires_eq {q n m ell : ℕ} (hq : 1 < q)
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (ns ms es ws x : Str)
    (hn : ns.length = n) (hm : ms.length = m) (he : es.length = ell)
    (hw : ws.length = ell * m) :
    initWires ((q,ns,ms,ws),es,matRows B,x) =
      (List.ofFn (HomEvalNand.EvalWire.input B x)).map encodeWire := by
  unfold initWires
  rw [he, init_map_range_eq_ofFn, List.map_ofFn]
  congr 1
  funext i
  dsimp only [Function.comp_apply, inputWire, encodeWire, HomEvalNand.EvalWire.input]
  rw [inputBlock_eq B ns ms hn hm i, inputSelector_eq hq ws ms hw hm i]
  rfl

end NativeNandMachine
end PPSLattice

namespace PPSLattice
namespace NativeNandMachine

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine

abbrev Parsed := Context × (List Gate × List ℕ)

private def wordField (i : ℕ) (xs : List Str) : Str := xs[i]?.getD []

private theorem poly_wordField (i : ℕ) : Poly (wordField i) :=
  Poly.list_getD_comp [] Poly.identity (Automatic.Poly.const (i : ℕ))

private def unaryClock (raw : Str) : Str := raw.take (unaryValue raw)

private theorem poly_unaryClock : Poly unaryClock :=
  Poly.comp (f := fun p : Str × ℕ => p.1.take p.2)
    (show Poly (fun p : Str × ℕ => p.1.take p.2) from ⟨PolyProgram.listTake encodeBool false⟩)
    (Poly.pair Poly.identity poly_unaryValue)

private theorem unaryClock_encNat (n : ℕ) : unaryClock (encNat n) = List.replicate n true := by
  rw [unaryClock, unaryValue_encNat]
  simp [encNat]

private def clockMul (p : Str × Str) : Str := p.1.flatMap fun _ => p.2

private theorem poly_clockMul : Poly clockMul :=
  Poly.list_flatMap (show Poly (fun p : (Str × Str) × Bool => p.1.2) by fun_prop) Poly.fst

private theorem clockMul_length (l r : Str) : (clockMul (l,r)).length = l.length * r.length := by
  induction l with
  | nil => simp [clockMul]
  | cons b l ih =>
    simp only [clockMul, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih, Nat.add_mul, one_mul, Nat.add_comm]

private def parseRequest (xs : List Str) : Parsed :=
  let q := Word.value (wordField 0 xs)
  let ns := unaryClock (wordField 1 xs)
  let ms := unaryClock (wordField 2 xs)
  let es := unaryClock (wordField 3 xs)
  let ws := clockMul (es,ms)
  let B := MatrixResidueCodec.decode (q,ns,ws,wordField 4 xs)
  (((q,ns,ms,ws),es,B,wordField 6 xs), parseCircuit (wordField 5 xs))

attribute [local fun_prop] poly_wordField poly_unaryClock poly_clockMul MatrixResidueCodec.poly_decode
  poly_wordValue poly_parseCircuit poly_fold poly_initWires poly_zeroRows MatrixResidueCodec.poly_encode

private theorem poly_parseRequest : Poly parseRequest := by
  unfold parseRequest
  dsimp
  fun_prop

private def evalState (p : Parsed) : State :=
  fold (p.2.1, p.1.1, initWires p.1)

private theorem poly_evalState : Poly evalState := by
  unfold evalState
  fun_prop

private def selectWire (p : Parsed) : Wire :=
  let state := evalState p
  state.2[p.2.2.headD 0]?.getD (fallback p.1.1)

private theorem poly_selectWire : Poly selectWire := by
  have hp : Poly (fun p : Parsed => p.2.2.headD 0) := by
    simpa only [List.headD_eq_head?_getD] using Poly.list_head_comp 0
      (show Poly (fun p : Parsed => p.2.2) by fun_prop)
  have hs : Poly (fun p : Parsed => (evalState p).2) :=
    Poly.comp (f := fun s : State => s.2) Poly.snd poly_evalState
  have hf : Poly (fun p : Parsed => fallback p.1.1) :=
    Poly.comp (f := fallback) poly_fallback (by fun_prop)
  have hidx : Poly (fun p : Parsed => decide (p.2.2.headD 0 < (evalState p).2.length)) :=
    Poly.nat_lt_comp hp (Poly.comp (f := List.length) Poly.list_length hs)
  have hg : Poly (fun p : Parsed =>
      (evalState p).2[p.2.2.headD 0]?.getD ([],[],false)) :=
    Poly.list_getD_comp ([],[],false) hs hp
  refine ⟨(Poly.ite_prop hidx hg hf).program.congr _ ?_⟩
  intro p
  change _ = (evalState p).2[p.2.2.headD 0]?.getD (fallback p.1.1)
  by_cases h : p.2.2.headD 0 < (evalState p).2.length
  · rw [if_pos h, List.getElem?_eq_getElem h]
    rfl
  · rw [if_neg h, List.getElem?_eq_none_iff.mpr (by omega : (evalState p).2.length ≤ p.2.2.headD 0)]
    rfl

private def selectMatrix (wantWitness : Bool) (p : Parsed) : NativeMatrix :=
  if wantWitness then
    if p.1.1.2.1.isEmpty then zeroRows ((),p.1.1.2.2.2,p.1.1.2.2.1)
    else (selectWire p).2.1
  else (selectWire p).1

private theorem poly_selectMatrix (wantWitness : Bool) : Poly (selectMatrix wantWitness) := by
  cases wantWitness
  · exact Poly.comp (f := fun w : Wire => w.1) Poly.fst poly_selectWire
  · have hc : Poly (fun p : Parsed => p.1.1.2.1.isEmpty) :=
      Poly.comp (f := fun xs : Str => xs.isEmpty) Poly.list_empty (by fun_prop)
    have hf : Poly (fun p : Parsed => zeroRows ((),p.1.1.2.2.2,p.1.1.2.2.1)) := by
      fun_prop
    have ht : Poly (fun p : Parsed => (selectWire p).2.1) :=
      Poly.comp (f := fun w : Wire => w.2.1) (by fun_prop) poly_selectWire
    change Poly (fun p : Parsed => if p.1.1.2.1.isEmpty then
      zeroRows ((),p.1.1.2.2.2,p.1.1.2.2.1) else (selectWire p).2.1)
    exact Poly.ite hc hf ht

private def typedEval (wantWitness : Bool) (p : Parsed) : Str :=
  MatrixResidueCodec.encode (p.1.1.1, selectMatrix wantWitness p)

private theorem poly_typedEval (wantWitness : Bool) : Poly (typedEval wantWitness) :=
  Poly.comp (f := MatrixResidueCodec.encode) MatrixResidueCodec.poly_encode
    (Poly.pair (by fun_prop) (poly_selectMatrix wantWitness))

private def rawEval (wantWitness : Bool) (raw : Str) : Str :=
  typedEval wantWitness (parseRequest (TupleMachine.decode raw))

private theorem rawEval_polynomial (wantWitness : Bool) : PolyTimeComputable (rawEval wantWitness) := by
  let P : PolyProgram id id (rawEval wantWitness) :=
    (((BooleanLists.packProgram.comp TupleMachine.decodeTypedProgram).comp
      poly_parseRequest.program).comp (poly_typedEval wantWitness).program).comp
      BooleanLists.unpackProgram
  exact ⟨P.stock⟩

private theorem selectWire_eq {q n m ell : ℕ} [NeZero q] (hq : 1 < q)
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (f : RestrictedDec.Circuit)
    (ns ms es ws x : Str) (hn : ns.length = n) (hm : ms.length = m)
    (he : es.length = ell) (hw : ws.length = ell * m) :
    selectWire (((q,ns,ms,ws),es,matRows B,x),(f.gates,f.outs)) =
      encodeWire ((HomEvalNand.evaluatedWires B f x).getD (f.outs.headD 0)
        (HomEvalNand.EvalWire.fallback q n m ell)) := by
  unfold selectWire evalState
  change
    (fold (f.gates, ((q,ns,ms,ws), initWires ((q,ns,ms,ws),es,matRows B,x)))).2.getD
      (f.outs.headD 0) (fallback (q,ns,ms,ws)) = _
  rw [initWires_eq hq B ns ms es ws x hn hm he hw, fold_eq hq ns ms ws hn hm hw,
    fallback_eq ns ms ws hn hm hw]
  exact List.getD_map _ _ _

private theorem evaluatedImages_eq {q n m ell : ℕ}
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (f : RestrictedDec.Circuit) (x : Str) :
    HomEvalNand.evaluatedImages B f =
      (HomEvalNand.evaluatedWires B f x).map HomEvalNand.EvalWire.image := by
  unfold HomEvalNand.evaluatedImages HomEvalNand.evaluatedWires
  change f.gates.foldl
      (HomEvalNand.extendWires (HomEvalNand.EvalWire.fallback q n m ell).image HomEvalNand.imageNand)
      (List.ofFn (HomEvalNand.inputImage B)) = _
  rw [← show (List.ofFn (HomEvalNand.EvalWire.input B x)).map HomEvalNand.EvalWire.image =
    List.ofFn (HomEvalNand.inputImage B) by rw [List.map_ofFn]; rfl]
  apply List.foldl_hom
  intro w g
  unfold HomEvalNand.extendWires
  rw [List.getD_map, List.getD_map, List.map_append, List.map_cons, List.map_nil]
  rfl

private theorem selectMatrix_image {q n m ell : ℕ} [NeZero q] (hq : 1 < q)
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (f : RestrictedDec.Circuit)
    (ns ms es ws x : Str) (hn : ns.length = n) (hm : ms.length = m)
    (he : es.length = ell) (hw : ws.length = ell * m) :
    selectMatrix false (((q,ns,ms,ws),es,matRows B,x),(f.gates,f.outs)) =
      matRows (homEvalNand.evalF q n m ell B f) := by
  change (selectWire (((q,ns,ms,ws),es,matRows B,x),(f.gates,f.outs))).1 = _
  rw [selectWire_eq hq B f ns ms es ws x hn hm he hw]
  change _ = matRows ((HomEvalNand.evaluatedImages B f).getD (f.outs.headD 0) 0)
  rw [evaluatedImages_eq B f x]
  change matRows ((HomEvalNand.evaluatedWires B f x).getD (f.outs.headD 0)
    (HomEvalNand.EvalWire.fallback q n m ell)).image =
      matRows (((HomEvalNand.evaluatedWires B f x).map HomEvalNand.EvalWire.image).getD
        (f.outs.headD 0) (HomEvalNand.EvalWire.fallback q n m ell).image)
  rw [List.getD_map]

private theorem selectMatrix_witness {q n m ell : ℕ} [NeZero q] (hq : 1 < q)
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (f : RestrictedDec.Circuit)
    (ns ms es ws x : Str) (hn : ns.length = n) (hm : ms.length = m)
    (he : es.length = ell) (hw : ws.length = ell * m) :
    selectMatrix true (((q,ns,ms,ws),es,matRows B,x),(f.gates,f.outs)) =
      matRows (homEvalNand.evalFX q n m ell B f x) := by
  unfold selectMatrix homEvalNand
  simp only [if_true]
  have hempty : ns.isEmpty = decide (n = 0) := by
    rw [← hn]
    cases ns <;> rfl
  rw [hempty]
  by_cases h : n = 0
  · simpa [h] using (zeroRows_eq (q:=q) ws ms hw hm)
  · rw [selectWire_eq hq B f ns ms es ws x hn hm he hw]
    simp [h, encodeWire]

private def fields {q n m ell : ℕ} (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q))
    (f : RestrictedDec.Circuit) (x : Option Str) : List Str :=
  [encBin q, encNat n, encNat m, encNat ell, encMat q B, f.code] ++ x.toList

private def fromTyped {q n m ell : ℕ} (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q))
    (f : RestrictedDec.Circuit) (x : Option Str) : Parsed :=
  let ns := List.replicate n true
  let ms := List.replicate m true
  let es := List.replicate ell true
  let ws := clockMul (es,ms)
  (((q,ns,ms,ws),es,matRows B,x.getD []),(f.gates,f.outs))

private theorem parseRequest_fields {q n m ell : ℕ} [NeZero q]
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (f : RestrictedDec.Circuit)
    (x : Option Str) :
    parseRequest (fields B f x) = fromTyped B f x := by
  have hB :
      MatrixResidueCodec.decode (q, List.replicate n true,
        clockMul (List.replicate ell true, List.replicate m true), encMat q B) =
          matRows B :=
    MatrixResidueCodec.decode_matrix B _ _ (by simp) (by simp [clockMul_length])
  cases x <;>
    simp [parseRequest, fields, fromTyped, wordField, unaryClock_encNat,
      parseCircuit_code, encBin, Word.value_bits, hB]

private theorem encode_small_q {q : ℕ} (hq : q ≤ 1) (M : NativeMatrix) :
    MatrixResidueCodec.encode (q, M) = [] := by
  have hw : Nat.clog 2 q = 0 := Nat.clog_of_right_le_one hq _
  unfold MatrixResidueCodec.encode
  simp [hw, AvoidPlast.fixedBits]

private theorem rawEval_image {q n m ell : ℕ} (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q))
    (f : RestrictedDec.Circuit) :
    rawEval false (BeyondDS.tup (fields B f none)) = encMat q (homEvalNand.evalF q n m ell B f) := by
  unfold rawEval
  rw [TupleMachine.decode_tup]
  by_cases hq : q ≤ 1
  · have hqfield : (parseRequest (fields B f none)).1.1.1 = q := by
      simp [parseRequest, fields, wordField, encBin, Word.value_bits]
    unfold typedEval
    rw [hqfield, encode_small_q hq, ← MatrixResidueCodec.encode_matrix]
    exact (encode_small_q hq _).symm
  · let : NeZero q := ⟨by omega⟩
    rw [parseRequest_fields B f none]
    unfold fromTyped typedEval
    change MatrixResidueCodec.encode
      (q, selectMatrix false (((q, List.replicate n true, List.replicate m true,
        clockMul (List.replicate ell true, List.replicate m true)),
          List.replicate ell true, matRows B, []), (f.gates, f.outs))) = _
    rw [selectMatrix_image (by omega) B f _ _ _ _ [] (by simp) (by simp) (by simp)
      (by simp [clockMul_length])]
    exact MatrixResidueCodec.encode_matrix _

private theorem rawEval_witness {q n m ell : ℕ} (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q))
    (f : RestrictedDec.Circuit) (x : Str) :
    rawEval true (BeyondDS.tup (fields B f (some x))) = encMat q (homEvalNand.evalFX q n m ell B f x) := by
  unfold rawEval
  rw [TupleMachine.decode_tup]
  by_cases hq : q ≤ 1
  · have hqfield : (parseRequest (fields B f (some x))).1.1.1 = q := by
      simp [parseRequest, fields, wordField, encBin, Word.value_bits]
    unfold typedEval
    rw [hqfield, encode_small_q hq, ← MatrixResidueCodec.encode_matrix]
    exact (encode_small_q hq _).symm
  · let : NeZero q := ⟨by omega⟩
    rw [parseRequest_fields B f (some x)]
    unfold fromTyped typedEval
    change MatrixResidueCodec.encode
      (q, selectMatrix true (((q, List.replicate n true, List.replicate m true,
        clockMul (List.replicate ell true, List.replicate m true)),
          List.replicate ell true, matRows B, x), (f.gates, f.outs))) = _
    rw [selectMatrix_witness (by omega) B f _ _ _ _ x (by simp) (by simp) (by simp)
      (by simp [clockMul_length])]
    exact MatrixResidueCodec.encode_matrix _

/-- The algebraic NAND evaluator has exact polynomial-time realizations under
the mission's tuple, circuit, dimension and fixed-width matrix encodings. -/
theorem homEvalNand_efficient : homEvalNand.Efficient := by
  constructor
  · exact ⟨rawEval false, rawEval_polynomial false, fun _ _ _ _ B f => rawEval_image B f⟩
  · exact ⟨rawEval true, rawEval_polynomial true, fun _ _ _ _ B f x => rawEval_witness B f x⟩

end NativeNandMachine
end PPSLattice

theorem solution : PPSLattice.homEvalNand.Efficient :=
  PPSLattice.NativeNandMachine.homEvalNand_efficient

#print axioms solution
