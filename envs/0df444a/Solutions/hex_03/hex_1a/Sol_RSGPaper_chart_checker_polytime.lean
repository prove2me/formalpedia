-- Prove2me | solution 1 for RSGPaper.chart_checker_polytime
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T06:09:16.935138+00:00
-- url     : https://prove2.me/submissions/46c2e2ad-cf9c-4eb9-a9bd-f97fb0d3376c

import Definitions.hex_08.hex_ff.Def_rsg_paper_chart_checker
import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Sym.Sym2.Order

section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

end RSGPaper.EIGBinaryAddress

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSolve

theorem addRows_length (a b : Word) : (addRows a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addRows]
    | cons y b => simp [addRows, ih, Nat.succ_max_succ]

theorem eliminate_length (rows : List Row) : (eliminate rows).length = rows.length := by
  unfold eliminate
  cases rows.find? first <;> simp

end RSGPaper.EIGLinearSolve

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.VIGSATParser

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

/-! The computation certificate for the parser and validity check. -/

section Runtime

open QMCNumericRuntime

@[fun_prop] theorem list_all_poly {A B : Type} [Coding A] [Coding B] [Inhabited B]
    {p : A → B → Bool} {as : A → List B}
    (test : Poly (fun x : A × B => p x.1 x.2)) (items : Poly as) :
    Poly (fun x => (as x).all (p x)) :=
  ⟨((PolyProgram.identity enc).fanout items.program).comp (test.program.listAllWith default)⟩

@[fun_prop] theorem boolEq_poly : Poly (fun x : Bool × Bool => x.1 == x.2) :=
  ⟨PolyProgram.boolEq.congr _ (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)⟩

@[fun_prop] theorem bits_poly : Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

end Runtime
end RSGPaper.VIGSATParser

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearRuntime

open EIGLinearSolve
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open RSGPaper.VIGSATParser (list_all_poly)
open QMCNumericRuntime
open Polynomial

@[fun_prop] theorem xor_poly : Poly (fun x : Bool × Bool => (x.1 ^^ x.2)) := by
  have program : Poly (fun x : Bool × Bool => (x.1 || x.2) && !(x.1 && x.2)) := by fun_prop
  exact ⟨program.program.congr _ (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)⟩

@[fun_prop] theorem xor_comp {C : Type} [Coding C] {a b : C → Bool} (ha : Poly a) (hb : Poly b) :
    Poly (fun c => a c ^^ b c) := xor_poly.comp (ha.pair hb)

def addFast (x : Word × Word) : Word :=
  (x.1.zip x.2).map (fun p => p.1 ^^ p.2) ++ (x.1.drop x.2.length ++ x.2.drop x.1.length)

theorem addFast_correct (a b : Word) : addFast (a, b) = addRows a b := by
  induction a generalizing b with
  | nil => simp [addFast, addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addFast, addRows]
    | cons y b =>
      have h := ih b
      simp [addFast, addRows, ← h]

@[fun_prop] theorem addRows_poly : Poly (fun x : Word × Word => addRows x.1 x.2) := by
  have zipped : Poly (fun x : Word × Word => x.1.zip x.2) := Poly.list_zip
  have both : Poly (fun x : Word × Word => (x.1.zip x.2).map (fun p => p.1 ^^ p.2)) :=
    Poly.list_map (f := fun _ (p : Bool × Bool) => p.1 ^^ p.2) (xor_poly.comp Poly.snd) zipped
  have left : Poly (fun x : Word × Word => x.1.drop x.2.length) :=
    parser_drop_poly.comp (Poly.fst.pair (Poly.list_length.comp Poly.snd))
  have right : Poly (fun x : Word × Word => x.2.drop x.1.length) :=
    parser_drop_poly.comp (Poly.snd.pair (Poly.list_length.comp Poly.fst))
  have fast : Poly addFast := Poly.list_append.comp (both.pair (Poly.list_append.comp (left.pair right)))
  exact ⟨fast.program.congr _ (fun ⟨a, b⟩ => addFast_correct a b)⟩

@[fun_prop] theorem first_poly : Poly first := by unfold first; fun_prop

@[fun_prop] theorem dropFirst_poly : Poly dropFirst := by unfold dropFirst; fun_prop

@[fun_prop] theorem eliminateWith_poly : Poly (fun x : Row × Row => eliminateWith x.1 x.2) := by
  unfold eliminateWith
  fun_prop

def selection (rows : List Row) : Row := rows[rows.findIdx first]?.getD ([], false)

theorem selection_eq (rows : List Row) : selection rows = (rows.find? first).getD ([], false) := by
  rw [selection, List.find?_eq_getElem?_findIdx]

def eliminateFast (rows : List Row) : List Row := rows.map (eliminateWith (selection rows))

theorem eliminateFast_correct (rows : List Row) : eliminateFast rows = eliminate rows := by
  unfold eliminateFast eliminate
  rw [selection_eq]
  cases h : rows.find? first with
  | some found => rfl
  | none =>
    apply List.map_congr_left
    intro r seen
    have notFirst := (List.find?_eq_none.mp h) r seen
    simp [eliminateWith, notFirst]

@[fun_prop] theorem selection_poly : Poly selection := by
  unfold selection
  have find : Poly (fun rows : List Row => rows.findIdx first) := Poly.list_findIdx
    (f := fun (_ : List Row) r => first r) (first_poly.comp Poly.snd) Poly.identity
  exact Poly.list_getD_comp ([], false) Poly.identity find

@[fun_prop] theorem eliminate_poly : Poly eliminate := by
  have fast : Poly eliminateFast := by unfold eliminateFast; fun_prop
  exact ⟨fast.program.congr _ eliminateFast_correct⟩

private theorem tail_le (s : Word) : s.tail.length ≤ s.length := by cases s <;> simp

theorem eliminate_width (rows : List Row) (m : ℕ) (bounded : ∀ r ∈ rows, r.1.length ≤ m) :
    ∀ r ∈ eliminate rows, r.1.length ≤ m := by
  unfold eliminate
  cases h : rows.find? first with
  | none =>
    intro r member
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
    exact (tail_le x.1).trans (bounded x inside)
  | some pivot =>
    intro r member
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
    have pivotWidth := bounded pivot (List.mem_of_find?_eq_some h)
    unfold eliminateWith
    split
    · change (addRows x.1.tail pivot.1.tail).length ≤ m
      rw [addRows_length, max_le_iff]
      exact ⟨(tail_le _).trans (bounded x inside), (tail_le _).trans pivotWidth⟩
    · exact (tail_le x.1).trans (bounded x inside)

def step (s : List Row × Bool) : List Row := eliminate s.1

@[fun_prop] theorem step_poly : Poly step := eliminate_poly.comp Poly.fst

theorem fold_count (fuel : Word) (rows : List Row) :
    (fuel.foldl (fun s b => step (s, b)) rows).length = rows.length := by
  induction fuel generalizing rows with
  | nil => rfl
  | cons b fuel ih => rw [List.foldl_cons, ih, step, eliminate_length]

theorem fold_width (fuel : Word) (rows : List Row) (m : ℕ) (bounded : ∀ r ∈ rows, r.1.length ≤ m) :
    ∀ r ∈ fuel.foldl (fun s b => step (s, b)) rows, r.1.length ≤ m := by
  induction fuel generalizing rows with
  | nil => exact bounded
  | cons b fuel ih => exact ih (eliminate rows) (eliminate_width rows m bounded)

theorem row_encoding_length (r : Row) : (enc r).length = 6 * r.1.length + 2 := by
  change (encodePair (encodeList encodeBool) encodeBool r).length = _
  simp only [encodePair_length, booleanList_encoding_length]
  have one : ∀ b : Bool, (encodeBool b).length = 1 := by decide
  rw [one]
  omega

theorem rows_encoding_bound (rows : List Row) (m : ℕ) (bounded : ∀ r ∈ rows, r.1.length ≤ m) :
    (enc rows).length ≤ rows.length * (12 * m + 5) := by
  induction rows with
  | nil => simp [show (enc ([] : List Row)) = [] from rfl]
  | cons r rows ih =>
    change (encodeList enc (r :: rows)).length ≤ _
    rw [EncodedList.cons_length, row_encoding_length, List.length_cons, Nat.add_mul, one_mul]
    have head := bounded r List.mem_cons_self
    have tail := ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx))
    change (encodeList enc rows).length ≤ _ at tail
    omega

theorem row_width_le (rows : List Row) (r : Row) (inside : r ∈ rows) : r.1.length ≤ (enc rows).length := by
  induction rows with
  | nil => cases inside
  | cons x xs ih =>
    change r.1.length ≤ (encodeList enc (x :: xs)).length
    rw [EncodedList.cons_length, row_encoding_length]
    rcases List.mem_cons.mp inside with rfl | member
    · omega
    · have remaining := ih member
      change _ ≤ (encodeList enc xs).length at remaining
      omega

private noncomputable def foldBound : Polynomial ℕ := X * (12 * X + 5)

theorem bounded_fold (fuel : Word) (rows : List Row) (pre suf : Word) (_ : fuel = pre ++ suf) :
    (enc (pre.foldl (fun s b => step (s, b)) rows)).length ≤ foldBound.eval (encodePair (encodeList encodeBool) enc (fuel, rows)).length := by
  let n := (encodePair (encodeList encodeBool) enc (fuel, rows)).length
  have nRows : (enc rows).length ≤ n := by
    simp only [n, encodePair_length]
    omega
  have allWidths (r : Row) (inside : r ∈ rows) := (row_width_le rows r inside).trans nRows
  have iter := rows_encoding_bound _ n (fold_width pre rows n allWidths)
  rw [fold_count] at iter
  have cnt : rows.length ≤ n := (EncodedList.length_le enc rows).trans nRows
  change _ ≤ foldBound.eval n
  simp only [foldBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X]
  exact iter.trans (Nat.mul_le_mul_right _ cnt)

@[fun_prop] theorem iterate_poly : Poly (fun x : Word × List Row => x.1.foldl (fun s b => step (s, b)) x.2) :=
  ⟨step_poly.program.listFold false foldBound bounded_fold⟩

theorem run_fold (fuel : Word) (rows : List Row) :
    run fuel.length rows = (fuel.foldl (fun s b => step (s, b)) rows).all (fun r => !r.2) := by
  induction fuel generalizing rows with
  | nil => rfl
  | cons b fuel ih => exact ih (eliminate rows)

@[fun_prop] theorem run_poly : Poly (fun x : Word × List Row => run x.1.length x.2) := by
  have test : Poly (fun x : (Word × List Row) × Row => !x.2.2) := by fun_prop
  have proc := list_all_poly (p := fun (_ : Word × List Row) r => !r.2) test iterate_poly
  exact ⟨proc.program.congr _ (fun ⟨fuel, rows⟩ => (run_fold fuel rows).symm)⟩

end RSGPaper.EIGLinearRuntime

end

section

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace RSGPaper.VIGNumericVertices

open RSGRecognition
open RSGPaper.VIGSATParser
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem productList_poly {A B C : Type} [Coding A] [Coding B] [Coding C] [Inhabited A]
    [Inhabited B] {as : C → List A} {bs : C → List B} (ha : Poly as) (hb : Poly bs) :
    Poly (fun x => List.product (as x) (bs x)) := by
  unfold List.product
  apply Poly.list_flatMap _ ha
  exact Poly.list_map (by fun_prop) (hb.comp Poly.fst)

end RSGPaper.VIGNumericVertices

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGNumericVertices
open RSGPaper.VIGSATParser (bits_poly)

@[fun_prop] theorem bits_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩

@[fun_prop] theorem powerOfTwo_poly : Poly powerOfTwo := by
  have zeros : Poly (fun xs : List Bool => xs.map (fun _ => false)) :=
    Poly.list_map (f := fun _ _ => false) (OAI.MetricKMedian.Binary.Automatic.Poly.const false) Poly.identity
  exact bits_value_poly.comp (Poly.list_append.comp (zeros.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const [true])))

@[fun_prop] theorem boundedRange_poly : Poly (fun x : List Bool × ℕ => boundedRange x.1 x.2) :=
  parser_take_poly.comp ((Poly.list_indices.comp Poly.fst).pair Poly.snd)

@[fun_prop] theorem budgetPower_poly (p : ℕ) : Poly (budgetPower p) := by
  induction p with
  | zero => exact OAI.MetricKMedian.Binary.Automatic.Poly.const [false]
  | succ p ih =>
    exact Poly.list_map (f := fun _ (_ : Bool × Bool) => false) (OAI.MetricKMedian.Binary.Automatic.Poly.const false)
      (productList_poly Poly.identity ih)

@[fun_prop] theorem scaleTwo_poly (p : ℕ) : Poly (scaleTwo p) := by
  induction p with
  | zero => exact Poly.identity
  | succ p ih => exact Poly.list_append.comp (ih.pair ih)

end RSGPaper.EIGNumericRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericBits

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime
open EIGBinaryAddress

theorem testBit_value (xs : List Bool) (i : ℕ) : (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    cases i with
    | zero =>
      rw [Word.value_cons, Nat.testBit_zero]
      cases b <;> simp
    | succ i =>
      rw [Word.value_cons, Nat.testBit_succ]
      have divided : (b.toNat + 2 * Word.value xs) / 2 = Word.value xs := by
        have bound := toNat_le_one b
        omega
      rw [divided, ih i]
      rfl

theorem testBit_bits (n i : ℕ) : n.testBit i = n.bits[i]?.getD false := by
  simpa only [Word.value_bits] using testBit_value n.bits i

@[fun_prop] theorem testBit_poly : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  let p := Poly.list_getD_comp false (RSGPaper.VIGSATParser.bits_poly.comp Poly.fst) Poly.snd
  exact ⟨p.program.congr _ (fun x => (testBit_bits x.1 x.2).symm)⟩

@[fun_prop] theorem testBit_comp {C : Type} [Coding C] {a b : C → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun c => (a c).testBit (b c)) := testBit_poly.comp (ha.pair hb)

theorem getAddRows (xs ys : List Bool) (i : ℕ) :
    (EIGLinearSolve.addRows xs ys)[i]?.getD false = (xs[i]?.getD false ^^ ys[i]?.getD false) := by
  induction xs generalizing ys i with
  | nil => simp [EIGLinearSolve.addRows]
  | cons x xs ih =>
    cases ys with
    | nil => simp [EIGLinearSolve.addRows]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

theorem xor_value (a b : ℕ) : Word.value (EIGLinearSolve.addRows a.bits b.bits) = (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_value, getAddRows, Nat.testBit_xor, ← testBit_bits, ← testBit_bits]

@[fun_prop] theorem xorNat_poly : Poly (fun x : ℕ × ℕ => (x.1 ^^^ x.2)) := by
  have bits := RSGPaper.VIGSATParser.bits_poly
  have compute := bits_value_poly.comp (EIGLinearRuntime.addRows_poly.comp ((bits.comp Poly.fst).pair (bits.comp Poly.snd)))
  exact ⟨compute.program.congr _ (fun x => xor_value x.1 x.2)⟩

@[fun_prop] theorem xorNat_comp {C : Type} [Coding C] {a b : C → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x ^^^ b x) := xorNat_poly.comp (ha.pair hb)

end RSGPaper.EIGNumericBits

end

section

set_option autoImplicit false

namespace RSGPaper.EIGRawCoefficients

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress
open EIGNumericRuntime
open EIGNumericBits

open VIGSATParser (list_all_poly)
open scoped BigOperators

@[fun_prop] theorem xorSum_poly : Poly xorSum := by
  let fold := EIGLinearRuntime.xor_poly.program.listFoldLinear false 0 (by
    intro b a
    change (encodeBool (b ^^ a)).length ≤ (encodeBool b).length
    cases a <;> cases b <;> decide)
  let initial := (PolyProgram.identity (encodeList encodeBool)).fanout
    (PolyProgram.constant (encodeList encodeBool) encodeBool false)
  exact ⟨initial.comp fold⟩

end RSGPaper.EIGRawCoefficients

end

section

set_option autoImplicit false

namespace RSGPaper.AffineSolver

open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem zeroWord_poly : Poly zeroWord :=
  Poly.list_map (f := fun _ _ => false) (OAI.MetricKMedian.Binary.Automatic.Poly.const false) Poly.identity

@[fun_prop] theorem unit_poly : Poly (fun x : Word × ℕ => unit x.1 x.2) := by
  unfold unit
  have compare : Poly (fun x : (Word × ℕ) × ℕ => decide (x.2 = x.1.2)) :=
    Poly.nat_eq_comp Poly.snd (Poly.snd.comp Poly.fst)
  exact Poly.list_map (f := fun x j => decide (j = x.2)) compare (Poly.list_indices.comp Poly.fst)

theorem row_poly {C : Type} [Coding C] {fuel : C → Word} {evaluate : C → Word → Bool}
    (hf : Poly fuel) (he : Poly (fun x : C × Word => evaluate x.1 x.2)) :
    Poly (fun x => row (fuel x) (evaluate x)) := by
  have zero : Poly (fun x => evaluate x (zeroWord (fuel x))) := he.comp (Poly.identity.pair (zeroWord_poly.comp hf))
  have special : Poly (fun x : C × ℕ => evaluate x.1 (unit (fuel x.1) x.2)) :=
    he.comp (Poly.fst.pair (unit_poly.comp ((hf.comp Poly.fst).pair Poly.snd)))
  have xor : Poly (fun x : C × ℕ => evaluate x.1 (unit (fuel x.1) x.2) ^^ evaluate x.1 (zeroWord (fuel x.1))) :=
    EIGLinearRuntime.xor_poly.comp (special.pair (zero.comp Poly.fst))
  exact (Poly.list_map (f := fun x i => evaluate x (unit (fuel x) i) ^^ evaluate x (zeroWord (fuel x))) xor
    (Poly.list_indices.comp hf)).pair zero

theorem test_poly {C E : Type} [Coding C] [Coding E] [Inhabited E] {fuel : C → Word} {equations : C → List E}
    {evaluate : C → E → Word → Bool} (hf : Poly fuel) (hs : Poly equations)
    (he : Poly (fun x : C × E × Word => evaluate x.1 x.2.1 x.2.2)) :
    Poly (fun x => test (fuel x) (equations x) (evaluate x)) := by
  have natural : Poly (fun x : (C × E) × Word => evaluate x.1.1 x.1.2 x.2) :=
    he.comp (g := fun x : (C × E) × Word => (x.1.1, x.1.2, x.2)) (by fun_prop)
  have rowProof := row_poly (fuel := fun s : C × E => fuel s.1)
    (evaluate := fun s w => evaluate s.1 s.2 w) (hf.comp Poly.fst) natural
  exact EIGLinearRuntime.run_poly.comp (hf.pair (Poly.list_map (f := fun x e => row (fuel x) (evaluate x e)) rowProof hs))

end RSGPaper.AffineSolver

end

section

set_option autoImplicit false

namespace RSGPaper.ChartParser

open RSGRecognition
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_drop_poly parser_take_poly)

@[fun_prop] theorem entry_poly : Poly (fun x : Word × ℕ × ℕ × ℕ => entry x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold entry
  fun_prop

@[fun_prop] theorem coordinate_poly : Poly (fun x : Word × ℕ × ℕ => coordinate x.1 x.2.1 x.2.2) := by
  unfold coordinate
  have dropped : Poly (fun x : Word × ℕ × ℕ => x.1.drop (x.2.2 * x.2.1)) :=
    parser_drop_poly.comp (g := fun x : Word × ℕ × ℕ => (x.1, x.2.2 * x.2.1)) (by fun_prop)
  exact parser_take_poly.comp (dropped.pair (Poly.fst.comp Poly.snd))

end RSGPaper.ChartParser

end

section

set_option autoImplicit false

namespace RSGPaper.ChartNumericInput

open RSGRecognition
open ChartParser
open EIGNumericRuntime
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_drop_poly)

@[fun_prop] theorem order_poly : Poly order := by unfold order; fun_prop
@[fun_prop] theorem d_poly : Poly d := by unfold d; fun_prop
@[fun_prop] theorem r_poly : Poly r := by unfold r; fun_prop
@[fun_prop] theorem graph_poly : Poly graph := by unfold graph; fun_prop
@[fun_prop] theorem chart_poly : Poly chart := by unfold chart; fun_prop
@[fun_prop] theorem fuel_poly : Poly fuel := Poly.snd

@[fun_prop] theorem vertices_poly : Poly vertices := by unfold vertices; fun_prop
@[fun_prop] theorem powerPrefix_poly : Poly (fun x : RSGRecognition.Word × ℕ => powerPrefix x.1 x.2) :=
  powerOfTwo_poly.comp parser_take_poly
@[fun_prop] theorem positions_poly : Poly positions := by unfold positions; fun_prop
@[fun_prop] theorem labels_poly : Poly labels := by unfold labels; fun_prop

@[fun_prop] theorem adj_poly : Poly (fun x : Input × ℕ × ℕ => adj x.1 x.2.1 x.2.2) := by
  unfold adj
  fun_prop

@[fun_prop] theorem coordinateWord_poly : Poly (fun x : Input × ℕ => coordinateWord x.1 x.2) := by
  unfold coordinateWord
  fun_prop

@[fun_prop] theorem code_poly : Poly (fun x : Input × ℕ => code x.1 x.2) := by
  let take := parser_take_poly.comp (coordinateWord_poly.pair (d_poly.comp Poly.fst))
  let drop := parser_drop_poly.comp (coordinateWord_poly.pair (d_poly.comp Poly.fst))
  exact (bits_value_poly.comp take).pair (bits_value_poly.comp drop)

@[fun_prop] theorem vertex_poly : Poly (fun x : Input × ℕ × ℕ => vertex x.1 x.2.1 x.2.2) := by
  unfold vertex
  apply Poly.list_findIdx
  · fun_prop
  · exact vertices_poly.comp Poly.fst

@[fun_prop] theorem relation_poly : Poly (fun x : Input × ℕ × ℕ × ℕ × ℕ => relation x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold relation
  fun_prop

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => read (chartInstanceWord G isAdj ch)

end Correct

end RSGPaper.ChartNumericInput

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.NumericTransporters

open RSGRecognition
open ChartNumericInput
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly boolEq_poly)

@[fun_prop] theorem offsets_poly : Poly offsets :=
  VIGNumericVertices.productList_poly labels_poly labels_poly

@[fun_prop] theorem compares_poly : Poly (fun x : Slot × Offset × Offset => compares x.1 x.2.1 x.2.2) := by
  unfold compares
  fun_prop

@[fun_prop] theorem between_poly : Poly (fun x : Slot × Offset => between x.1 x.2) := by
  have eval : Poly (fun x : (Slot × Offset) × Offset => compares x.1.1 x.1.2 x.2) :=
    compares_poly.comp (g := fun x : (Slot × Offset) × Offset => (x.1.1,x.1.2,x.2)) (by fun_prop)
  exact list_all_poly (p := fun x : Slot × Offset => fun z => compares x.1 x.2 z)
    (as := fun x => offsets x.1.1) eval (offsets_poly.comp (Poly.fst.comp Poly.fst))

@[fun_prop] theorem baseIndex_poly : Poly baseIndex := by
  unfold baseIndex
  exact Poly.list_findIdx (f := fun s a => between s a) between_poly (offsets_poly.comp Poly.fst)

@[fun_prop] theorem baseOffset_poly : Poly baseOffset :=
  Poly.list_getD_comp (0,0) (offsets_poly.comp Poly.fst) baseIndex_poly

@[fun_prop] theorem known_poly : Poly known := by unfold known; fun_prop

@[fun_prop] theorem stabilizes_poly : Poly (fun x : Slot × Offset => stabilizes x.1 x.2) := by
  unfold stabilizes
  fun_prop

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

end Correct

end RSGPaper.NumericTransporters

end

section

set_option autoImplicit false

namespace RSGPaper.MatrixBits

open EIGRawCoefficients (xorSum xorSum_poly)
open OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem bit_poly : Poly (fun x : Word × ℕ => bit x.1 x.2) :=
  Poly.list_getD_comp false Poly.fst Poly.snd

theorem columnFold_poly {C : Type} [Coding C] {cols : C → Word} {entry : C → ℕ → Bool} {v : C → Word}
    (hc : Poly cols) (he : Poly (fun x : C × ℕ => entry x.1 x.2)) (hv : Poly v) :
    Poly (fun x => columnFold (cols x) (entry x) (v x)) := by
  let x := bit_poly.comp ((hv.comp Poly.fst).pair (Poly.snd : Poly (Prod.snd : C × ℕ → ℕ)))
  let both := Poly.bool_and.comp (he.pair x)
  exact xorSum_poly.comp (Poly.list_map (f := fun s j => entry s j && bit (v s) j) both (Poly.list_indices.comp hc))

theorem apply_poly {C : Type} [Coding C] {rows cols : C → Word} {entry : C → ℕ → ℕ → Bool}
    {v : C → Word} (hr : Poly rows) (hc : Poly cols)
    (he : Poly (fun x : C × ℕ × ℕ => entry x.1 x.2.1 x.2.2)) (hv : Poly v) :
    Poly (fun x => apply (rows x) (cols x) (entry x) (v x)) := by
  have nested : Poly (fun x : (C × ℕ) × ℕ => entry x.1.1 x.1.2 x.2) :=
    he.comp (g := fun x : (C × ℕ) × ℕ => (x.1.1,x.1.2,x.2)) (by fun_prop)
  have fold : Poly (fun x : C × ℕ => columnFold (cols x.1) (entry x.1 x.2) (v x.1)) :=
    columnFold_poly (cols := fun s : C × ℕ => cols s.1) (entry := fun s j => entry s.1 s.2 j)
      (v := fun s => v s.1) (hc.comp Poly.fst) nested (hv.comp Poly.fst)
  exact Poly.list_map (f := fun s i => columnFold (cols s) (entry s i) (v s)) fold (Poly.list_indices.comp hr)

end RSGPaper.MatrixBits

end

section

set_option autoImplicit false

namespace RSGPaper.TransporterDual

open RSGRecognition
open ChartNumericInput
open NumericTransporters
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic

open VIGSATParser (list_all_poly)
open QMCNumericRuntime (parser_take_poly)

@[fun_prop] theorem labelFuel_poly : Poly labelFuel :=
  parser_take_poly.comp (fuel_poly.pair r_poly)

@[fun_prop] theorem lowBits_poly : Poly (fun x : Word × ℕ => lowBits x.1 x.2) := by
  unfold lowBits
  exact Poly.list_map (f := fun s : Word × ℕ => fun j => s.2.testBit j)
    (testBit_comp (Poly.snd.comp Poly.fst) Poly.snd) (Poly.list_indices.comp Poly.fst)

@[fun_prop] theorem dot_poly : Poly (fun x : Word × ℕ × ℕ => dot x.1 x.2.1 x.2.2) := by
  unfold dot
  apply MatrixBits.columnFold_poly (cols := Prod.fst) (entry := fun s i => s.2.1.testBit i)
    (v := fun s : Word × ℕ × ℕ => lowBits s.1 s.2.2)
  · exact Poly.fst
  · exact testBit_comp (by fun_prop) Poly.snd
  · exact lowBits_poly.comp (Poly.fst.pair (Poly.snd.comp Poly.snd))

@[fun_prop] theorem evaluate_poly : Poly (fun x : Input × Offset × Offset => evaluate x.1 x.2.1 x.2.2) := by
  unfold evaluate
  fun_prop

@[fun_prop] theorem vanishes_poly : Poly (fun x : Slot × Offset × Offset => vanishes x.1 x.2.1 x.2.2) := by
  unfold vanishes
  fun_prop

@[fun_prop] theorem dual_poly : Poly (fun x : Slot × Offset => dual x.1 x.2) := by
  have eval : Poly (fun x : (Slot × Offset) × Offset => vanishes x.1.1 x.1.2 x.2) :=
    vanishes_poly.comp (g := fun x : (Slot × Offset) × Offset => (x.1.1,x.1.2,x.2)) (by fun_prop)
  exact list_all_poly (p := fun s : Slot × Offset => fun x => vanishes s.1 s.2 x)
    (as := fun s => offsets s.1.1) eval (offsets_poly.comp (Poly.fst.comp Poly.fst))

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

end Correct

end RSGPaper.TransporterDual

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.ChartModelBits

open RSGRecognition
open ChartNumericInput
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_reverse_poly)
open TransporterDual (labelFuel labelFuel_poly lowBits lowBits_poly)

@[fun_prop] theorem maxDim_poly : Poly maxDim := by unfold maxDim; fun_prop
@[fun_prop] theorem positionFuel_poly : Poly positionFuel := parser_take_poly.comp (fuel_poly.pair d_poly)
@[fun_prop] theorem dimensionFuel_poly : Poly dimensionFuel := by
  unfold dimensionFuel
  exact parser_take_poly.comp (fuel_poly.pair (by fun_prop))

@[fun_prop] theorem basisArea_poly : Poly basisArea := by unfold basisArea; fun_prop

@[fun_prop] theorem dimension_poly : Poly (fun x : Input × ℕ => dimension x.1 x.2) := by
  have check : Poly (fun p : (Input × ℕ) × ℕ => !(p.1.2.testBit (basisArea p.1.1 + p.2))) := by
    fun_prop
  exact Poly.list_findIdx (f := fun x : Input × ℕ => fun i => !(x.2.testBit (basisArea x.1 + i)))
    check (Poly.list_indices.comp (dimensionFuel_poly.comp Poly.fst))

@[fun_prop] theorem model_poly : Poly (fun x : Input × ℕ => model x.1 x.2) := by unfold model; fun_prop

@[fun_prop] theorem kernelFuel_poly : Poly kernelFuel := by
  unfold kernelFuel
  exact parser_take_poly.comp ((fuel_poly.comp Poly.fst).pair (Poly.snd.comp Poly.snd))

@[fun_prop] theorem matrixBase_poly : Poly matrixBase := by unfold matrixBase; fun_prop
@[fun_prop] theorem blockSize_poly : Poly blockSize := by unfold blockSize; fun_prop
@[fun_prop] theorem axisBase_poly : Poly (fun x : Input × ℕ => axisBase x.1 x.2) := by unfold axisBase; fun_prop
@[fun_prop] theorem readBase_poly : Poly readBase := axisBase_poly.comp (Poly.identity.pair d_poly)
@[fun_prop] theorem witnessBase_poly : Poly witnessBase := by unfold witnessBase; fun_prop

@[fun_prop] theorem basisBit_poly : Poly (fun x : Model × ℕ × ℕ => basisBit x.1 x.2.1 x.2.2) := by unfold basisBit; fun_prop
@[fun_prop] theorem leftBit_poly : Poly (fun x : Model × ℕ × ℕ × ℕ => leftBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by unfold leftBit; fun_prop
@[fun_prop] theorem rightBit_poly : Poly (fun x : Model × ℕ × ℕ × ℕ => rightBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by unfold rightBit; fun_prop
@[fun_prop] theorem readBit_poly : Poly (fun x : Model × ℕ × ℕ => readBit x.1 x.2.1 x.2.2) := by unfold readBit; fun_prop

@[fun_prop] theorem basisApply_poly : Poly (fun x : Model × Bits => basisApply x.1 x.2) := by
  exact MatrixBits.apply_poly (positionFuel_poly.comp (Poly.fst.comp Poly.fst))
    (positionFuel_poly.comp (Poly.fst.comp Poly.fst))
    (basisBit_poly.comp (g := fun x : (Model × Bits) × ℕ × ℕ => (x.1.1,x.2)) (by fun_prop)) Poly.snd

@[fun_prop] theorem basisValue_poly : Poly (fun x : Model × ℕ => basisValue x.1 x.2) := by
  unfold basisValue
  have input : Poly (fun x : Model × ℕ => lowBits (positionFuel x.1.1) x.2) := by fun_prop
  exact EIGNumericRuntime.bits_value_poly.comp (basisApply_poly.comp (Poly.fst.pair input))

@[fun_prop] theorem coefficients_poly : Poly (fun x : Model × ℕ => coefficients x.1 x.2) := by
  have point : Poly (fun x : (Model × ℕ) × ℕ => basisValue x.1.1 x.2) :=
    basisValue_poly.comp ((Poly.fst.comp Poly.fst).pair Poly.snd)
  have equal : Poly (fun x : (Model × ℕ) × ℕ => decide (basisValue x.1.1 x.2 = x.1.2)) :=
    Poly.nat_eq_comp point (Poly.snd.comp Poly.fst)
  exact Poly.list_findIdx (f := fun x : Model × ℕ => fun z => decide (basisValue x.1 z = x.2))
    equal (positions_poly.comp (Poly.fst.comp Poly.fst))

theorem act_width (q : Model) (axis : ℕ) (z : Bits) : (act q axis z).length = z.length := by
  simp [act, MatrixBits.apply, EIGLinearSolve.addRows_length]

abbrev ActInput := Model × ℕ × Bits

@[fun_prop] theorem act_poly : Poly (fun x : ActInput => act x.1 x.2.1 x.2.2) := by
  have rows : Poly (fun x : ActInput => labelFuel x.1.1) := labelFuel_poly.comp (Poly.fst.comp Poly.fst)
  have z : Poly (fun x : ActInput => x.2.2) := Poly.snd.comp Poly.snd
  have right : Poly (fun x : ActInput × ℕ × ℕ => rightBit x.1.1 x.1.2.1 x.2.1 x.2.2) :=
    rightBit_poly.comp (g := fun x : ActInput × ℕ × ℕ => (x.1.1,x.1.2.1,x.2)) (by fun_prop)
  have left : Poly (fun x : ActInput × ℕ × ℕ => leftBit x.1.1 x.1.2.1 x.2.1 x.2.2) :=
    leftBit_poly.comp (g := fun x : ActInput × ℕ × ℕ => (x.1.1,x.1.2.1,x.2)) (by fun_prop)
  have mid := MatrixBits.apply_poly (entry := fun s : ActInput => rightBit s.1 s.2.1) rows z right z
  have finish := MatrixBits.apply_poly (entry := fun s : ActInput => leftBit s.1 s.2.1) z rows left mid
  exact EIGLinearRuntime.addRows_poly.comp (z.pair finish)

@[fun_prop] theorem rootRead_poly : Poly (fun x : Model × Bits => rootRead x.1 x.2) :=
  MatrixBits.apply_poly (labelFuel_poly.comp (Poly.fst.comp Poly.fst)) Poly.snd
    (readBit_poly.comp (g := fun x : (Model × Bits) × ℕ × ℕ => (x.1.1,x.2)) (by fun_prop)) Poly.snd

@[fun_prop] theorem advance_poly : Poly advance := by
  have changed : Poly (fun x : State × ℕ => act x.1.1 x.2 x.1.2.2) :=
    act_poly.comp (g := fun x : State × ℕ => (x.1.1,x.2,x.1.2.2)) (by fun_prop)
  unfold advance
  fun_prop

private theorem boolWordLength (bits : Bits) : (encodeList encodeBool bits).length = 3 * bits.length := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    rw [OAI.MetricKMedian.Binary.EncodedList.cons_length, ih, List.length_cons]
    have len : (encodeBool bit).length = 1 := rfl
    rw [len]
    omega

theorem advance_size (s : State) (axis : ℕ) : (enc (advance (s,axis))).length ≤ (enc s).length + 0 := by
  have shape : (if s.2.1.testBit axis then act s.1 axis s.2.2 else s.2.2).length = s.2.2.length := by
    split <;> simp [act_width]
  change (encodePair (enc : Model → Bits) (encodePair Nat.bits (encodeList encodeBool))
    (s.1, s.2.1, if s.2.1.testBit axis then act s.1 axis s.2.2 else s.2.2)).length ≤
    (encodePair (enc : Model → Bits) (encodePair Nat.bits (encodeList encodeBool)) s).length + 0
  simp [encodePair_length, boolWordLength, shape]

@[fun_prop] theorem fold_poly : Poly (fun x : List ℕ × State => fold x.1 x.2) :=
  ⟨advance_poly.program.listFoldLinear 0 0 (fun s j => by simpa only [Nat.zero_mul] using advance_size s j)⟩

@[fun_prop] theorem profileValue_poly : Poly (fun x : Model × ℕ × Bits => profileValue x.1 x.2.1 x.2.2) := by
  have order : Poly (fun x : Model × ℕ × Bits => (List.range (positionFuel x.1.1).length).reverse) :=
    parser_reverse_poly.comp (Poly.list_indices.comp (positionFuel_poly.comp (Poly.fst.comp Poly.fst)))
  have start : Poly (fun x : Model × ℕ × Bits => ((x.1, coefficients x.1 x.2.1, x.2.2) : State)) := by fun_prop
  have result := fold_poly.comp (order.pair start)
  exact rootRead_poly.comp (Poly.fst.pair ((Poly.snd.comp Poly.snd).comp result))

@[fun_prop] theorem witnessVector_poly : Poly witnessVector := by
  have test : Poly (fun q : Model × ℕ => q.1.2.1.testBit (witnessBase q.1.1 + q.2)) := by fun_prop
  exact Poly.list_map (f := fun q : Model => fun i => q.2.1.testBit (witnessBase q.1 + i))
    test (Poly.list_indices.comp kernelFuel_poly)

end RSGPaper.ChartModelBits

end

section

set_option autoImplicit false

namespace RSGPaper.ChartZeroCheck

open RSGRecognition
open ChartNumericInput
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly boolEq_poly)

@[fun_prop] theorem vertexPairs_poly : Poly vertexPairs :=
  VIGNumericVertices.productList_poly vertices_poly vertices_poly

@[fun_prop] theorem applyShift_poly : Poly (fun x : Input × ℕ × ℕ => applyShift x.1 x.2.1 x.2.2) := by
  have pos : Poly (fun x : Input × ℕ × ℕ => (code x.1 x.2.2).1) :=
    Poly.fst.comp (code_poly.comp (g := fun x : Input × ℕ × ℕ => (x.1,x.2.2)) (by fun_prop))
  have label : Poly (fun x : Input × ℕ × ℕ => (code x.1 x.2.2).2) :=
    Poly.snd.comp (code_poly.comp (g := fun x : Input × ℕ × ℕ => (x.1,x.2.2)) (by fun_prop))
  have moved := xorNat_comp pos (Poly.fst.comp Poly.snd)
  exact vertex_poly.comp (Poly.fst.pair (moved.pair label))

@[fun_prop] theorem preserved_poly : Poly (fun x : Input × ℕ × Pair => preserved x.1 x.2.1 x.2.2) := by
  unfold preserved
  fun_prop

@[fun_prop] theorem automorphism_poly : Poly (fun x : Input × ℕ => automorphism x.1 x.2) := by
  have check : Poly (fun x : (Input × ℕ) × Pair => preserved x.1.1 x.1.2 x.2) :=
    preserved_poly.comp (g := fun x : (Input × ℕ) × Pair => (x.1.1,x.1.2,x.2)) (by fun_prop)
  exact list_all_poly (p := fun x : Input × ℕ => fun y => preserved x.1 x.2 y)
    (as := fun x => vertexPairs x.1) check (vertexPairs_poly.comp Poly.fst)

@[fun_prop] theorem direction_poly : Poly (fun x : Input × ℕ × ℕ => direction x.1 x.2.1 x.2.2) := by
  unfold direction
  fun_prop

@[fun_prop] theorem suitable_poly : Poly (fun x : Input × Pair => suitable x.1 x.2) := by
  unfold suitable
  fun_prop

@[fun_prop] theorem edgeCheck_poly : Poly edgeCheck := list_all_poly suitable_poly vertexPairs_poly

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

end Correct

end RSGPaper.ChartZeroCheck

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.ChartPackedLifts

open RSGRecognition
open ChartNumericInput
open ChartModelBits
open EIGNumericRuntime
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly)
open TransporterDual (labelFuel labelFuel_poly)
open ChartZeroCheck (vertexPairs vertexPairs_poly direction direction_poly)
open VIGSATParser (list_all_poly)

@[fun_prop] theorem nsites_poly : Poly nsites := by unfold nsites; fun_prop
@[fun_prop] theorem nvertices_poly : Poly nvertices := by unfold nvertices; fun_prop
@[fun_prop] theorem nlabels_poly : Poly nlabels := by unfold nlabels; fun_prop
@[fun_prop] theorem nkernel_poly : Poly nkernel := by unfold nkernel; fun_prop

@[fun_prop] theorem liftSize_poly : Poly liftSize := by unfold liftSize; fun_prop
@[fun_prop] theorem zeroOffset_poly : Poly zeroOffset := liftSize_poly
@[fun_prop] theorem closureOffset_poly : Poly closureOffset := by unfold closureOffset; fun_prop
@[fun_prop] theorem edgeOffset_poly : Poly edgeOffset := by unfold edgeOffset; fun_prop
@[fun_prop] theorem assignmentSize_poly : Poly assignmentSize := by unfold assignmentSize; fun_prop

@[fun_prop] theorem assignmentFuel_poly : Poly assignmentFuel := by
  unfold assignmentFuel
  exact parser_take_poly.comp ((by fun_prop : Poly (fun q : Model => scaleTwo 2 (budgetPower 3 (false :: fuel q.1)))).pair
    assignmentSize_poly)

@[fun_prop] theorem slice_poly : Poly (fun x : Bits × Bits × ℕ => slice x.1 x.2.1 x.2.2) := by
  have pick : Poly (fun x : (Bits × Bits × ℕ) × ℕ => MatrixBits.bit x.1.2.1 (x.1.2.2+x.2)) :=
    MatrixBits.bit_poly.comp (g := fun x : (Bits × Bits × ℕ) × ℕ => (x.1.2.1,x.1.2.2+x.2)) (by fun_prop)
  exact Poly.list_map (f := fun s : Bits × Bits × ℕ => fun j => MatrixBits.bit s.2.1 (s.2.2+j)) pick (Poly.list_indices.comp Poly.fst)

@[fun_prop] theorem liftStart_poly : Poly (fun x : Model × ℕ × ℕ => liftStart x.1 x.2.1 x.2.2) := by unfold liftStart; fun_prop
@[fun_prop] theorem closureStart_poly : Poly (fun x : Model × ℕ × ℕ => closureStart x.1 x.2.1 x.2.2) := by unfold closureStart; fun_prop
@[fun_prop] theorem edgeStart_poly : Poly (fun x : Model × ℕ × ℕ => edgeStart x.1 x.2.1 x.2.2) := by unfold edgeStart; fun_prop

@[fun_prop] theorem liftWord_poly : Poly (fun x : Model × Bits × ℕ × ℕ => liftWord x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  slice_poly.comp (g := fun x : Model × Bits × ℕ × ℕ => (labelFuel x.1.1,x.2.1,liftStart x.1 x.2.2.1 x.2.2.2)) (by fun_prop)
@[fun_prop] theorem zeroParams_poly : Poly (fun x : Model × Bits => zeroParams x.1 x.2) :=
  slice_poly.comp (g := fun x : Model × Bits => (kernelFuel x.1,x.2,zeroOffset x.1)) (by fun_prop)
@[fun_prop] theorem closureParams_poly : Poly (fun x : Model × Bits × ℕ × ℕ => closureParams x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  slice_poly.comp (g := fun x : Model × Bits × ℕ × ℕ => (kernelFuel x.1,x.2.1,closureStart x.1 x.2.2.1 x.2.2.2)) (by fun_prop)
@[fun_prop] theorem edgeParams_poly : Poly (fun x : Model × Bits × ℕ × ℕ => edgeParams x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  slice_poly.comp (g := fun x : Model × Bits × ℕ × ℕ => (kernelFuel x.1,x.2.1,edgeStart x.1 x.2.2.1 x.2.2.2)) (by fun_prop)

@[fun_prop] theorem labelIndices_poly : Poly labelIndices :=
  Poly.list_indices.comp (TransporterDual.labelFuel_poly.comp Poly.fst)

@[fun_prop] theorem positionBits_poly : Poly positionBits :=
  VIGNumericVertices.productList_poly (positions_poly.comp Poly.fst) labelIndices_poly

@[fun_prop] theorem sitePairs_poly : Poly sitePairs :=
  VIGNumericVertices.productList_poly (positions_poly.comp Poly.fst) (positions_poly.comp Poly.fst)

end RSGPaper.ChartPackedLifts

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.ChartPackedEquations

open RSGRecognition
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open NumericTransporters (offsets offsets_poly)
open VIGSATParser (list_all_poly)

@[fun_prop] theorem shifts_poly : Poly shifts :=
  VIGNumericVertices.productList_poly (positions_poly.comp Poly.fst) sitePairs_poly

@[fun_prop] theorem localKnown_poly : Poly (fun x : Model × (ℕ × ℕ × ℕ) => localKnown x.1 x.2) := by
  unfold localKnown
  fun_prop

@[fun_prop] theorem allKnown_poly : Poly allKnown := list_all_poly localKnown_poly shifts_poly

@[fun_prop] theorem transportInputs_poly : Poly transportInputs := by
  unfold transportInputs
  exact Poly.list_map (f := fun _ t => (0,t.1.1,t.1.2.1,t.1.2.2,t.2.1,t.2.2)) (by fun_prop)
    (VIGNumericVertices.productList_poly shifts_poly (offsets_poly.comp Poly.fst))

@[fun_prop] theorem zeroInputs_poly : Poly zeroInputs := by
  unfold zeroInputs
  exact Poly.list_map (f := fun _ t => (1,t.1,t.2,0,0,0)) (by fun_prop) positionBits_poly

@[fun_prop] theorem closureInputs_poly : Poly closureInputs := by
  unfold closureInputs
  exact Poly.list_map (f := fun _ t => (2,t.1.1,t.1.2,t.2.1,t.2.2,0)) (by fun_prop)
    (VIGNumericVertices.productList_poly sitePairs_poly positionBits_poly)

@[fun_prop] theorem involutionInputs_poly : Poly involutionInputs := by
  unfold involutionInputs
  exact Poly.list_map (f := fun _ t => (3,t.1.1,t.1.2,t.2.1,t.2.2,0)) (by fun_prop)
    (VIGNumericVertices.productList_poly (ChartZeroCheck.vertexPairs_poly.comp Poly.fst) positionBits_poly)

@[fun_prop] theorem endpointInputs_poly : Poly endpointInputs := by
  unfold endpointInputs
  exact Poly.list_map (f := fun _ t => (4,t.1.1,t.1.2,t.2,0,0)) (by fun_prop)
    (VIGNumericVertices.productList_poly (ChartZeroCheck.vertexPairs_poly.comp Poly.fst) labelIndices_poly)

@[fun_prop] theorem equations_poly : Poly equations := by unfold equations; fun_prop

@[fun_prop] theorem liftValue_poly : Poly (fun x : Context × ℕ × ℕ => liftValue x.1 x.2.1 x.2.2) := by
  unfold liftValue
  exact EIGNumericRuntime.bits_value_poly.comp (liftWord_poly.comp
    (g := fun x : Context × ℕ × ℕ => (x.1.1,x.1.2,x.2)) (by fun_prop))

@[fun_prop] theorem transportValue_poly :
    Poly (fun x : Context × ℕ × ℕ × ℕ × ℕ × ℕ => transportValue x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  unfold transportValue
  fun_prop

@[fun_prop] theorem liftBit_poly : Poly (fun x : Context × ℕ × ℕ × ℕ => liftBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold liftBit
  fun_prop

@[fun_prop] theorem kernelBit_poly :
    Poly (fun x : Model × ℕ × Bits × ℕ => kernelBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold kernelBit
  fun_prop

@[fun_prop] theorem zeroValue_poly : Poly (fun x : Context × ℕ × ℕ => zeroValue x.1 x.2.1 x.2.2) := by
  unfold zeroValue
  fun_prop

@[fun_prop] theorem closureValue_poly :
    Poly (fun x : Context × ℕ × ℕ × ℕ × ℕ => closureValue x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold closureValue
  fun_prop

@[fun_prop] theorem edgeBit_poly :
    Poly (fun x : Context × ℕ × ℕ × ℕ × ℕ × ℕ => edgeBit x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  unfold edgeBit
  fun_prop

@[fun_prop] theorem involutionValue_poly :
    Poly (fun x : Context × ℕ × ℕ × ℕ × ℕ => involutionValue x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold involutionValue
  fun_prop

@[fun_prop] theorem endpointValue_poly : Poly (fun x : Context × ℕ × ℕ × ℕ => endpointValue x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold endpointValue
  fun_prop

@[fun_prop] theorem evaluate_poly : Poly (fun x : Model × Equation × Bits => evaluate x.1 x.2.1 x.2.2) := by
  unfold evaluate
  fun_prop

@[fun_prop] theorem liftsExist_poly : Poly liftsExist := by
  have solve : Poly (fun q => AffineSolver.test (assignmentFuel q) (equations q) (evaluate q)) :=
    AffineSolver.test_poly assignmentFuel_poly equations_poly evaluate_poly
  unfold liftsExist
  exact Poly.bool_and.comp (allKnown_poly.pair solve)

end RSGPaper.ChartPackedEquations

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.ChartKernelChecks

open RSGRecognition
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartPackedEquations (kernelBit kernelBit_poly)
open ChartZeroCheck (vertexPairs vertexPairs_poly)
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open EIGNumericBits
open EIGNumericRuntime
open VIGSATParser (list_all_poly boolEq_poly)

@[fun_prop] theorem kernelIndices_poly : Poly kernelIndices := Poly.list_indices.comp kernelFuel_poly

@[fun_prop] theorem basisValue_poly :
    Poly (fun x : Model × ℕ × ℕ × ℕ => basisValue x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold basisValue
  fun_prop

@[fun_prop] theorem shiftValue_poly :
    Poly (fun x : (Model × SiteBit) × SiteBit × Bits => shiftValue x.1.1 x.1.2 x.2.1 x.2.2) := by
  unfold shiftValue
  fun_prop

@[fun_prop] theorem shiftMember_poly : Poly (fun x : Model × SiteBit => shiftMember x.1 x.2) :=
  AffineSolver.test_poly (kernelFuel_poly.comp Poly.fst) (positionBits_poly.comp Poly.fst) shiftValue_poly

@[fun_prop] theorem invariant_poly : Poly invariant :=
  list_all_poly shiftMember_poly (VIGNumericVertices.productList_poly (positions_poly.comp Poly.fst) kernelIndices_poly)

abbrev PureInput := Model × ℕ × ℕ

@[fun_prop] theorem pureImage_poly : Poly (fun x : PureInput => pureImage x.1 x.2.1 x.2.2) := by
  have p : Poly (fun x : PureInput => (code x.1.1 x.2.2).1) := by fun_prop
  have a : Poly (fun x : PureInput => (code x.1.1 x.2.2).2) := by fun_prop
  have value : Poly (fun x : PureInput => profileValue x.1 (code x.1.1 x.2.2).1 (AffineSolver.unit (kernelFuel x.1) x.2.1)) := by
    fun_prop
  exact vertex_poly.comp ((Poly.fst.comp Poly.fst).pair (p.pair (xorNat_comp a (bits_value_poly.comp value))))

@[fun_prop] theorem purePreserves_poly :
    Poly (fun x : (Model × ℕ) × (ℕ × ℕ) => purePreserves x.1.1 x.1.2 x.2) := by
  unfold purePreserves
  fun_prop

@[fun_prop] theorem pureGenerator_poly : Poly (fun x : Model × ℕ => pureGenerator x.1 x.2) :=
  list_all_poly (p := fun x : Model × ℕ => fun v => purePreserves x.1 x.2 v)
    purePreserves_poly (vertexPairs_poly.comp (Poly.fst.comp Poly.fst))

@[fun_prop] theorem pure_poly : Poly pure := list_all_poly pureGenerator_poly kernelIndices_poly

@[fun_prop] theorem rootValue_poly :
    Poly (fun x : (Model × ℕ) × ℕ × Bits => rootValue x.1.1 x.1.2 x.2.1 x.2.2) := by
  unfold rootValue
  fun_prop

@[fun_prop] theorem reachable_poly : Poly (fun x : Model × ℕ => reachable x.1 x.2) :=
  AffineSolver.test_poly (kernelFuel_poly.comp Poly.fst) (labelIndices_poly.comp Poly.fst) rootValue_poly

@[fun_prop] theorem onto_poly : Poly onto := list_all_poly reachable_poly (labels_poly.comp Poly.fst)

@[fun_prop] theorem centerEquations_poly : Poly centerEquations := by
  unfold centerEquations
  exact Poly.list_append.comp ((OAI.MetricKMedian.Binary.Automatic.Poly.const [(2,0)]).pair
    (VIGNumericVertices.productList_poly (OAI.MetricKMedian.Binary.Automatic.Poly.const [0,1]) labelIndices_poly))

@[fun_prop] theorem centerValue_poly :
    Poly (fun x : Center × (ℕ × ℕ) × Bits => centerValue x.1 x.2.1 x.2.2) := by
  unfold centerValue
  fun_prop

@[fun_prop] theorem centerFailure_poly : Poly centerFailure :=
  AffineSolver.test_poly (kernelFuel_poly.comp Poly.fst) (centerEquations_poly.comp Poly.fst) centerValue_poly

@[fun_prop] theorem centerAt_poly : Poly (fun x : Model × Edge => centerAt x.1 x.2) := by
  have point : Poly (fun x : (Model × Edge) × SiteBit => !(centerFailure (x.1.1,x.1.2,x.2))) :=
    Poly.bool_not.comp (centerFailure_poly.comp
      (g := fun x : (Model × Edge) × SiteBit => (x.1.1,x.1.2,x.2)) (by fun_prop))
  have all := list_all_poly (p := fun x : Model × Edge => fun p => !(centerFailure (x.1,x.2,p)))
    point (positionBits_poly.comp Poly.fst)
  unfold centerAt
  fun_prop

@[fun_prop] theorem centers_poly : Poly centers := list_all_poly centerAt_poly (vertexPairs_poly.comp Poly.fst)

@[fun_prop] theorem rootNeighbor_poly :
    Poly (fun x : (Model × ℕ) × ℕ => rootNeighbor x.1.1 x.1.2 x.2) := by
  unfold rootNeighbor
  fun_prop

@[fun_prop] theorem rootWitness_poly : Poly rootWitness := by
  have root : Poly (fun q : Model => vertex q.1 0 0) := by fun_prop
  have check : Poly (fun x : Model × ℕ => rootNeighbor x.1 (vertex x.1.1 0 0) x.2) :=
    rootNeighbor_poly.comp (g := fun x : Model × ℕ => ((x.1, vertex x.1.1 0 0),x.2)) (by fun_prop)
  have all := list_all_poly (p := fun q : Model => fun v => rootNeighbor q (vertex q.1 0 0) v)
    check (vertices_poly.comp Poly.fst)
  unfold rootWitness
  fun_prop

theorem test_poly (full : Bool) : Poly (fun x : Input × ℕ => test full x.1 x.2) := by
  unfold test
  fun_prop

end RSGPaper.ChartKernelChecks

end

open OAI.MetricKMedian.Binary.Automatic in
theorem solution (full : Bool) :
    Poly (fun x : RSGPaper.ChartNumericInput.Input × ℕ =>
      RSGPaper.ChartKernelChecks.test full x.1 x.2) :=
  RSGPaper.ChartKernelChecks.test_poly full
