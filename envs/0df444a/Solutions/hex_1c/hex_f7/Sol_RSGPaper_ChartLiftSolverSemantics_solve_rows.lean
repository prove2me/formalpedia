-- Prove2me | solution 1 for RSGPaper.ChartLiftSolverSemantics.solve_rows
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T07:04:07.092527+00:00
-- url     : https://prove2.me/submissions/cc3b5a18-9c18-4a63-9be5-98ae6bf58e8e

import Definitions.hex_9f.hex_fc.Def_rsg_paper_chart_lift_rows
import Mathlib
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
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
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Logic.Equiv.Fin.Basic

section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

def address (n : ℕ) (bits : Fin n → Bool) : Fin (2 ^ n) := ⟨number n bits, number_lt n bits⟩

def equiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := address n
  invFun i := bitsOf n i.val
  left_inv a := number_injective n (number_bitsOf n (number n a) (number_lt n a))
  right_inv i := Fin.ext (number_bitsOf n i.val i.isLt)

theorem number_false (n : ℕ) : number n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [number, ih]

end RSGPaper.EIGBinaryAddress

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSolve

def dot : Word → Word → Bool
  | b :: more, a :: rest => (b && a) ^^ dot more rest
  | _, _ => false

theorem dot_cons (row : Word) (a : Bool) (rest : Word) :
    dot row (a :: rest) = ((row.head?.getD false && a) ^^ dot row.tail rest) := by
  cases row <;> rfl

theorem dot_empty (row : Word) : dot row [] = false := by cases row <;> rfl

theorem dot_addRows (row pivot values : Word) :
    dot (addRows row pivot) values = (dot row values ^^ dot pivot values) := by
  induction values generalizing row pivot with
  | nil => simp [dot_empty]
  | cons v values ih =>
    cases row with
    | nil => simp [addRows, dot]
    | cons a row =>
      cases pivot with
      | nil => simp [addRows, dot]
      | cons b pivot =>
        simp only [dot, addRows, ih]
        have law : ∀ a b v d e : Bool,
            (((a ^^ b) && v) ^^ (d ^^ e)) = (((a && v) ^^ d) ^^ ((b && v) ^^ e)) := by decide
        exact law a b v _ _

def Holds (rows : List Row) (values : Word) : Prop := ∀ r ∈ rows, dot r.1 values = r.2

theorem eliminate_drop (r : Row) (a : Bool) (rest : Word) (no : first r = false) :
    dot r.1 (a :: rest) = r.2 ↔ dot (dropFirst r).1 rest = (dropFirst r).2 := by
  rw [dot_cons]
  change ((first r && a) ^^ dot r.1.tail rest) = r.2 ↔ dot r.1.tail rest = r.2
  simp [no]

theorem pivot_test (pivot : Row) (rest : Word) (yes : first pivot = true) :
    dot pivot.1 ((pivot.2 ^^ dot pivot.1.tail rest) :: rest) = pivot.2 := by
  rw [dot_cons]
  change ((first pivot && (pivot.2 ^^ dot pivot.1.tail rest)) ^^ dot pivot.1.tail rest) = pivot.2
  simp [yes]

theorem eliminateWith_correct (pivot r : Row) (a : Bool) (rest : Word)
    (yes : first pivot = true) (ok : dot pivot.1 (a :: rest) = pivot.2) :
    dot r.1 (a :: rest) = r.2 ↔ dot (eliminateWith pivot r).1 rest = (eliminateWith pivot r).2 := by
  rw [dot_cons] at ok
  change ((first pivot && a) ^^ dot pivot.1.tail rest) = pivot.2 at ok
  rw [yes, Bool.true_and] at ok
  by_cases rFirst : first r = true
  · rw [eliminateWith, if_pos rFirst, dot_addRows, dot_cons]
    change ((first r && a) ^^ dot r.1.tail rest) = r.2 ↔
      (dot r.1.tail rest ^^ dot pivot.1.tail rest) = (r.2 ^^ pivot.2)
    rw [rFirst, Bool.true_and, ← ok]
    have law : ∀ a b c d : Bool, (a ^^ b) = c ↔ (b ^^ d) = (c ^^ (a ^^ d)) := by decide
    exact law _ _ _ _
  · have off : first r = false := Bool.eq_false_iff.mpr rFirst
    rw [eliminateWith, if_neg rFirst, eliminate_drop r a rest off]

theorem can_eliminate (rows : List Row) (values : Word) :
    Holds (eliminate rows) values ↔ ∃ a : Bool, Holds rows (a :: values) := by
  unfold eliminate
  cases h : rows.find? first with
  | none =>
    have noHit (r : Row) (mem : r ∈ rows) : first r = false := Bool.eq_false_iff.mpr ((List.find?_eq_none.mp h) r mem)
    constructor
    · intro kept
      refine ⟨false, ?_⟩
      intro r mem
      exact (eliminate_drop r false values (noHit r mem)).mpr (kept _ (List.mem_map_of_mem mem))
    · rintro ⟨a, all⟩ r mem
      obtain ⟨s, inside, rfl⟩ := List.mem_map.mp mem
      exact (eliminate_drop s a values (noHit s inside)).mp (all s inside)
  | some pivot =>
    have yes : first pivot = true := List.find?_some h
    have inside : pivot ∈ rows := List.mem_of_find?_eq_some h
    constructor
    · intro kept
      let a := pivot.2 ^^ dot pivot.1.tail values
      refine ⟨a, ?_⟩
      intro r mem
      exact (eliminateWith_correct pivot r a values yes (pivot_test pivot values yes)).mpr
        (kept _ (List.mem_map_of_mem mem))
    · rintro ⟨a, all⟩ r mem
      obtain ⟨s, member, rfl⟩ := List.mem_map.mp mem
      exact (eliminateWith_correct pivot s a values yes (all pivot inside)).mp (all s member)

/-- Column elimination preserves satisfiability and needs only one pass per variable. -/
theorem run_correct (n : ℕ) (rows : List Row) :
    run n rows = true ↔ ∃ values : Word, values.length = n ∧ Holds rows values := by
  induction n generalizing rows with
  | zero =>
    rw [run, List.all_eq_true]
    have law : ∀ b : Bool, (!b) = true ↔ false = b := by decide
    constructor
    · intro all
      refine ⟨[], rfl, ?_⟩
      intro r mem
      rw [dot_empty]
      exact (law r.2).mp (all r mem)
    · rintro ⟨values, count, all⟩ r mem
      have empty : values = [] := List.length_eq_zero_iff.mp count
      have here := all r mem
      rw [empty, dot_empty] at here
      exact (law r.2).mpr here
  | succ n ih =>
    rw [run, ih]
    constructor
    · rintro ⟨values, count, kept⟩
      obtain ⟨a, all⟩ := (can_eliminate rows values).mp kept
      exact ⟨a :: values, by simp [count], all⟩
    · rintro ⟨values, count, kept⟩
      cases values with
      | nil => simp at count
      | cons a values =>
        exact ⟨values, Nat.succ.inj count, (can_eliminate rows values).mpr ⟨a, kept⟩⟩

theorem addRows_length (a b : Word) : (addRows a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addRows]
    | cons y b => simp [addRows, ih, Nat.succ_max_succ]

end RSGPaper.EIGLinearSolve

end

section

set_option autoImplicit false

namespace RSGPaper.EIGSiteChecks

open EIGAmbientLabel

def toBool (b : Bit) : Bool := decide (b = 1)

@[simp] theorem toBool_fromBool (b : Bool) : toBool (fromBool b) = b := by revert b; decide
@[simp] theorem fromBool_toBool (b : Bit) : fromBool (toBool b) = b := by revert b; decide
@[simp] theorem toBool_zero : toBool 0 = false := rfl
@[simp] theorem toBool_one : toBool 1 = true := rfl
@[simp] theorem fromBool_false : fromBool false = 0 := rfl

theorem toBool_injective : Function.Injective toBool :=
  fun _ _ eq => (fromBool_toBool _).symm.trans ((congrArg fromBool eq).trans (fromBool_toBool _))

theorem toBool_and (a b : Bit) : toBool (a * b) = (toBool a && toBool b) := by revert a b; decide

end RSGPaper.EIGSiteChecks

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSystem

open EIGAmbientLabel
open EIGLinearSolve
open EIGSiteChecks
open scoped BigOperators

theorem toBool_add (a b : Bit) : toBool (a + b) = (toBool a ^^ toBool b) := by revert a b; decide

theorem dot_ofFn {n : ℕ} (a b : Bits n) :
    dot (List.ofFn (fun i => toBool (a i))) (List.ofFn (fun i => toBool (b i))) =
      toBool (∑ i : Fin n, a i * b i) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dot, Fin.sum_univ_succ, toBool_add, toBool_and]
    rw [ih (fun i => a i.succ) (fun i => b i.succ)]

def basis {n : ℕ} (i : Fin n) : Bits n := Pi.single i 1

theorem basis_sum {n : ℕ} (a : Bits n) : (∑ i : Fin n, a i • basis i) = a := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ different
    simp [basis, Pi.single_eq_of_ne different.symm]
  · simp

theorem apply_basis {n : ℕ} (f : Bits n →ₗ[Bit] Bit) (a : Bits n) :
    f a = ∑ i : Fin n, f (basis i) * a i := by
  conv_lhs => rw [← basis_sum a]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

abbrev Equation (n : ℕ) := (Bits n →ₗ[Bit] Bit) × Bit

def row {n : ℕ} (e : Equation n) : Row :=
  (List.ofFn (fun i => toBool (e.1 (basis i))), toBool e.2)

def pack {n : ℕ} (a : Bits n) : Word := List.ofFn fun i => toBool (a i)

theorem eval_row {n : ℕ} (e : Equation n) (a : Bits n) :
    dot (row e).1 (pack a) = (row e).2 ↔ e.1 a = e.2 := by
  change dot (List.ofFn _) (List.ofFn _) = toBool e.2 ↔ _
  rw [dot_ofFn, ← apply_basis]
  exact toBool_injective.eq_iff

theorem pack_exists {n : ℕ} (a : Word) (length : a.length = n) : ∃ x : Bits n, pack x = a := by
  subst n
  refine ⟨fun i => fromBool (a.get i), ?_⟩
  simp [pack]

def solve {n : ℕ} (es : List (Equation n)) : Bool := run n (es.map row)

theorem solve_correct {n : ℕ} (es : List (Equation n)) :
    solve es = true ↔ ∃ x : Bits n, ∀ e ∈ es, e.1 x = e.2 := by
  rw [solve, run_correct]
  constructor
  · rintro ⟨a, length, accepts⟩
    obtain ⟨x, rfl⟩ := pack_exists a length
    exact ⟨x, fun e mem => (eval_row e x).mp (accepts _ (List.mem_map_of_mem mem))⟩
  · rintro ⟨x, accepts⟩
    refine ⟨pack x, List.length_ofFn, ?_⟩
    intro r mem
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
    exact (eval_row e x).mpr (accepts e inside)

end RSGPaper.EIGLinearSystem

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime

theorem powerOfTwo_value (digits : List Bool) : powerOfTwo digits = 2 ^ digits.length := by
  induction digits with
  | nil => decide
  | cons b xs ih =>
    change Word.value (false :: (xs.map (fun _ => false) ++ [true])) = 2 ^ (xs.length + 1)
    rw [Word.value_cons, ← powerOfTwo, ih, Nat.pow_succ]
    simp [Nat.mul_comm]

theorem boundedRange_eq (fuel : List Bool) {n : ℕ} (enough : n ≤ fuel.length) :
    boundedRange fuel n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left enough]

theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp

theorem budgetPower_length (p : ℕ) (fuel : List Bool) : (budgetPower p fuel).length = fuel.length ^ p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have lengthProduct : (fuel.product (budgetPower p fuel)).length = fuel.length * (budgetPower p fuel).length :=
      List.length_product _ _
    simp [budgetPower, lengthProduct, ih, pow_succ, Nat.mul_comm]

theorem scaleTwo_length (p : ℕ) (fuel : List Bool) : (scaleTwo p fuel).length = 2 ^ p * fuel.length := by
  induction p with
  | zero => simp [scaleTwo]
  | succ p ih => simp only [scaleTwo, List.length_append, ih, pow_succ]; ring

end RSGPaper.EIGNumericRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericBits

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGNumericRuntime
open EIGBinaryAddress
open EIGSiteChecks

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

theorem bitsOf_testBit (n x : ℕ) (i : Fin n) : EIGBinaryAddress.bitsOf n x i = x.testBit i.val := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [EIGBinaryAddress.bitsOf]
    · rw [show (j.succ : Fin (n + 1)).val = j.val + 1 from rfl, Nat.testBit_succ]
      exact ih (x / 2) j

theorem number_testBit (n : ℕ) (xs : Fin n → Bool) (i : Fin n) : (number n xs).testBit i.val = xs i := by
  have inv := congrFun ((equiv n).symm_apply_apply xs) i
  change EIGBinaryAddress.bitsOf n (number n xs) i = _ at inv
  rwa [bitsOf_testBit] at inv

theorem number_xor (n : ℕ) (a b : Fin n → Bool) : number n (fun i => a i ^^ b i) = (number n a ^^^ number n b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases below : i < n
  · let j : Fin n := ⟨i, below⟩
    change (number n _).testBit j.val = ((number n a).testBit j.val ^^ (number n b).testBit j.val)
    rw [number_testBit, number_testBit, number_testBit]
  · have small (bits : Fin n → Bool) : number n bits < 2 ^ i :=
      (number_lt n bits).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt below))
    rw [Nat.testBit_lt_two_pow (small _), Nat.testBit_lt_two_pow (small a), Nat.testBit_lt_two_pow (small b)]
    rfl

end RSGPaper.EIGNumericBits

end

section

set_option autoImplicit false

namespace RSGPaper.EIGRawPositions

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress
open EIGNumericBits
open EIGNumericRuntime
open EIGSiteChecks

open QMCNumericRuntime (parser_take_poly)

theorem number_ofFn (n : ℕ) (a : Fin n → Bool) : number n a = Word.value (List.ofFn a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [number, List.ofFn_succ, Word.value_cons, ih]

end RSGPaper.EIGRawPositions

end

section

set_option autoImplicit false

namespace RSGPaper.EIGRawCoefficients

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress
open EIGNumericRuntime
open EIGNumericBits
open EIGRawPositions
open EIGSiteChecks
open EIGLinearSystem (toBool_add)

open scoped BigOperators

theorem xorFold_bits (xs : List Bool) (start : Bool) :
    xs.foldl (fun x y => x ^^ y) start = toBool (fromBool start + (xs.map fromBool).sum) := by
  induction xs generalizing start with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons, ih]
    have l : fromBool (start ^^ b) = fromBool start + fromBool b := by
      apply toBool_injective
      simp [toBool_add]
    rw [l, List.map_cons, List.sum_cons, add_assoc]

end RSGPaper.EIGRawCoefficients

end

section

set_option autoImplicit false

namespace RSGPaper.AffineSolver

open EIGAmbientLabel
open EIGLinearSystem
open EIGSiteChecks (toBool)
open OAI.MetricKMedian.Binary.Automatic

theorem zeroWord_correct (fuel : Word) : zeroWord fuel = pack (0 : Bits fuel.length) := by
  apply List.ext_getElem
  · simp [zeroWord, pack]
  · intro j left right
    simp [zeroWord, pack]

theorem unit_correct (fuel : Word) (i : Fin fuel.length) : unit fuel i.val = pack (basis i) := by
  apply List.ext_getElem
  · simp [unit, pack]
  · intro j left right
    have inside : j < fuel.length := by simpa [unit] using left
    let k : Fin fuel.length := ⟨j, inside⟩
    have yes : k = i ↔ j = i.val := Fin.ext_iff
    simp only [unit, List.getElem_map, List.getElem_range, pack, List.getElem_ofFn]
    change decide (j = i.val) = toBool (basis i k)
    by_cases eq : k = i
    · simp [basis, eq, yes.mp eq]
    · have different : j ≠ i.val := fun h => eq (yes.mpr h)
      simp [basis, Pi.single_eq_of_ne eq, different]

theorem row_correct (fuel : Word) (F : Bits fuel.length →ₗ[Bit] Bit) (b : Bit) (eval : Word → Bool)
    (evaluator : ∀ x, eval (pack x) = toBool (F x + b)) :
    row fuel eval = EIGLinearSystem.row (F,b) := by
  have atZero : eval (zeroWord fuel) = toBool b := by
    rw [zeroWord_correct, evaluator, map_zero, zero_add]
  apply Prod.ext
  · change (List.range fuel.length).map (fun i => eval (unit fuel i) ^^ eval (zeroWord fuel)) =
      List.ofFn (fun i => toBool (F (basis i)))
    apply List.ext_getElem
    · simp
    · intro j left right
      have below : j < fuel.length := by simpa using left
      let i : Fin fuel.length := ⟨j, below⟩
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      change (eval (unit fuel i.val) ^^ eval (zeroWord fuel)) = toBool (F (basis i))
      rw [unit_correct, evaluator, atZero, ← toBool_add]
      have cancel : ∀ x y : Bit, x + y + y = x := by decide
      rw [cancel]
  · exact atZero

theorem test_correct {E : Type} (fuel : Word) (equations : List E)
    (value : E → Bits fuel.length →ₗ[Bit] Bit) (rhs : E → Bit) (eval : E → Word → Bool)
    (evaluator : ∀ e ∈ equations, ∀ x, eval e (pack x) = toBool (value e x + rhs e)) :
    test fuel equations eval = true ↔ ∃ x : Bits fuel.length, ∀ e ∈ equations, value e x = rhs e := by
  have lists : equations.map (fun e => row fuel (eval e)) =
      (equations.map fun e => (value e,rhs e)).map EIGLinearSystem.row := by
    rw [List.map_map]
    apply List.map_congr_left
    exact fun e inside => row_correct fuel (value e) (rhs e) (eval e) (evaluator e inside)
  rw [test, lists, ← solve, solve_correct]
  constructor
  · rintro ⟨x, ok⟩
    exact ⟨x, fun e mem => ok _ (List.mem_map_of_mem mem)⟩
  · rintro ⟨x, ok⟩
    refine ⟨x, ?_⟩
    intro e mem
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp mem
    exact ok i inside

end RSGPaper.AffineSolver

end

section

set_option autoImplicit false

namespace RSGPaper.ChartParser

open RSGRecognition
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_drop_poly parser_take_poly)

theorem coordinate_correct {n : ℕ} (rows : Fin n → Word) (width : ℕ) (uniform : ∀ i, (rows i).length = width)
    (i : Fin n) :
    coordinate (List.ofFn rows).flatten width i.val = rows i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [coordinate, List.ofFn_succ, List.flatten_cons, Fin.val_zero, Nat.zero_mul, List.drop_zero]
      rw [← uniform 0, List.take_left]
    · have eq : (j.val + 1) * width = width + j.val * width := by rw [Nat.add_mul, one_mul, add_comm]
      simp only [coordinate, List.ofFn_succ, List.flatten_cons, Fin.val_succ, eq, Nat.add_comm width]
      have drop (a b : Word) (z : ℕ) : (a ++ b).drop (z + a.length) = b.drop z := by
        rw [Nat.add_comm, ← List.drop_drop, List.drop_left]
      rw [← uniform 0, drop, uniform 0]
      exact ih (fun k => rows k.succ) (fun k => uniform k.succ) j

end RSGPaper.ChartParser

end

section

set_option autoImplicit false

namespace RSGPaper.ChartNumericInput

open RSGRecognition
open ChartParser
open EIGNumericRuntime
open ChartTransporters
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_drop_poly)

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => read (chartInstanceWord G isAdj ch)

theorem vertices_correct : vertices data = List.range n := by
  unfold vertices
  have count : order data = n := by simp [order, read, parse_correct]
  rw [count]
  exact boundedRange_eq _ (order_le_length G isAdj ch)

private theorem power_width (w : RSGRecognition.Word) (a : ℕ) (fit : a ≤ w.length) :
    powerPrefix w a = 2 ^ a := by
  simp [powerPrefix, powerOfTwo_value, Nat.min_eq_left fit]

theorem positions_correct : positions data = List.range (2 ^ ch.d) := by
  have count : d data = ch.d := by simp [d, read, parse_correct]
  have below : 2 ^ ch.d ≤ n := by
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right ch.d ch.r)).trans_eq
      (ChartTime.chart_card ch).symm
  have width : ch.d ≤ (fuel data).length := Nat.lt_two_pow_self.le.trans (below.trans (order_le_length G isAdj ch))
  rw [positions, count, power_width _ _ width]
  exact boundedRange_eq _ (below.trans (order_le_length G isAdj ch))

theorem labels_correct : labels data = List.range (2 ^ ch.r) := by
  have count : r data = ch.r := by simp [r, read, parse_correct]
  have below : 2 ^ ch.r ≤ n := by
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left ch.r ch.d)).trans_eq
      (ChartTime.chart_card ch).symm
  have width : ch.r ≤ (fuel data).length := Nat.lt_two_pow_self.le.trans (below.trans (order_le_length G isAdj ch))
  rw [labels, count, power_width _ _ width]
  exact boundedRange_eq _ (below.trans (order_le_length G isAdj ch))

theorem coordinates_correct (v : Fin n) :
    coordinateWord data v.val = RSGPaper.bitsOf (ch.coord v).1 ++ RSGPaper.bitsOf (ch.coord v).2 := by
  unfold coordinateWord chart d r read
  rw [parse_correct]
  exact coordinate_correct _ _ (by intro j; simp [RSGPaper.bitsOf]) v

private theorem value_ofFn (s : ℕ) (bits : Fin s → Bool) : Word.value (List.ofFn bits) = EIGBinaryAddress.number s bits := by
  induction s with
  | zero => rfl
  | succ s ih => rw [List.ofFn_succ, Word.value_cons, EIGBinaryAddress.number, ih]

theorem code_correct (v : Fin n) :
    code data v.val = (vectorCode (ch.coord v).1, vectorCode (ch.coord v).2) := by
  have count : d data = ch.d := by simp [d, read, parse_correct]
  unfold code
  dsimp only
  rw [coordinates_correct, count]
  let left := RSGPaper.bitsOf (ch.coord v).1
  let right := RSGPaper.bitsOf (ch.coord v).2
  have width : left.length = ch.d := by simp [left, RSGPaper.bitsOf]
  have take : (left ++ right).take ch.d = left := by
    simpa only [width] using (show (left ++ right).take left.length = left by rw [List.take_left])
  have drop : (left ++ right).drop ch.d = right := by
    simpa only [width] using (show (left ++ right).drop left.length = right by rw [List.drop_left])
  change (Word.value ((left ++ right).take ch.d), Word.value ((left ++ right).drop ch.d)) = _
  rw [take, drop]
  simp only [left, right, RSGPaper.bitsOf, value_ofFn, vectorCode]

theorem adj_correct (u v : Fin n) : adj data u.val v.val = @decide (G.Adj u v) (isAdj u v) := by
  let rows (j : Fin n) := List.ofFn fun k : Fin n => @decide (G.Adj j k) (isAdj j k)
  have row := coordinate_correct rows n (by intro j; simp [rows]) u
  have atV := congrArg (fun words : RSGRecognition.Word => words[v.val]?.getD false) row
  simp only [coordinate, List.getElem?_take, v.isLt, if_true, List.getElem?_drop] at atV
  simpa [adj, entry, graph, order, read, parse_correct, rows, Nat.add_comm] using atV

theorem vectorCode_zero (s : ℕ) : vectorCode (0 : Fin s → ZMod 2) = 0 := by
  simpa [vectorCode] using EIGBinaryAddress.number_false s

theorem vectorCode_add {s : ℕ} (u v : Fin s → ZMod 2) :
    vectorCode (u + v) = (vectorCode u ^^^ vectorCode v) := by
  rw [vectorCode, vectorCode, vectorCode, ← EIGNumericBits.number_xor]
  apply congrArg (EIGBinaryAddress.number s)
  funext j
  have xor : ∀ a b : ZMod 2, decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by decide
  exact xor _ _

theorem vertex_correct (p : Pos ch.d) (a : Lab ch.r) :
    vertex data (vectorCode p) (vectorCode a) = (ch.coord.symm (p,a)).val := by
  let v := ch.coord.symm (p,a)
  let test (i : ℕ) := decide ((code data i).1 = vectorCode p) && decide ((code data i).2 = vectorCode a)
  have recognizes (u : Fin n) : test u.val = true ↔ u = v := by
    simp only [test, code_correct, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨pos, label⟩
      apply ch.coord.injective
      rw [show ch.coord v = (p,a) from ch.coord.apply_symm_apply _]
      exact Prod.ext (vectorCode_injective ch.d pos) (vectorCode_injective ch.r label)
    · rintro rfl
      simp [v]
  change (vertices data).findIdx test = v.val
  rw [vertices_correct]
  apply (List.findIdx_eq (by simpa using v.isLt)).mpr
  constructor
  · simpa only [List.getElem_range] using (recognizes v).mpr rfl
  · intro i hi
    simp only [List.getElem_range]
    have below := hi.trans v.isLt
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (Nat.ne_of_lt hi) (congrArg Fin.val ((recognizes ⟨i, below⟩).mp yes))

theorem relation_correct (p q : Pos ch.d) (u v : Lab ch.r) :
    relation data (vectorCode p) (vectorCode q) (vectorCode u) (vectorCode v) =
      @decide (adjacentAt G ch p q (u,v)) (isAdj _ _) := by
  rw [relation, vertex_correct, vertex_correct]
  exact adj_correct G isAdj ch _ _

end Correct

end RSGPaper.ChartNumericInput

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.NumericTransporters

open RSGRecognition
open ChartNumericInput
open ChartTransporters
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic

theorem baseOffset_between (s : Slot) (found : known s = true) : between s (baseOffset s) = true := by
  have index : baseIndex s < (offsets s.1).length := of_decide_eq_true found
  unfold baseOffset
  rw [List.getElem?_eq_getElem index]
  exact List.findIdx_getElem (w := index)

theorem baseOffset_mem (s : Slot) (found : known s = true) : baseOffset s ∈ offsets s.1 := by
  have index : baseIndex s < (offsets s.1).length := of_decide_eq_true found
  unfold baseOffset
  rw [List.getElem?_eq_getElem index]
  exact List.getElem_mem index

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

theorem offsets_list : offsets data = (List.range (2 ^ ch.r)).product (List.range (2 ^ ch.r)) := by
  simp [offsets, labels_correct]

theorem pair_encoded (o : Offset) (inside : o ∈ offsets data) :
    ∃ u v : Lab ch.r, o = (vectorCode u, vectorCode v) := by
  rcases o with ⟨x,y⟩
  have range : (x,y) ∈ (List.range (2 ^ ch.r)) ×ˢ (List.range (2 ^ ch.r)) := by
    rw [offsets_list] at inside
    exact inside
  obtain ⟨first, second⟩ := List.mem_product.mp range
  obtain ⟨u, uEq⟩ := vectorCode_exists (List.mem_range.mp first)
  obtain ⟨v, vEq⟩ := vectorCode_exists (List.mem_range.mp second)
  exact ⟨u,v,Prod.ext uEq.symm vEq.symm⟩

theorem encoded_mem (u v : Lab ch.r) : (vectorCode u, vectorCode v) ∈ offsets data := by
  rw [offsets_list]
  exact List.mem_product.mpr ⟨List.mem_range.mpr (vectorCode_lt _), List.mem_range.mpr (vectorCode_lt _)⟩

theorem all_offsets (test : Offset → Bool) :
    (offsets data).all test = true ↔ ∀ u v : Lab ch.r, test (vectorCode u, vectorCode v) = true := by
  rw [List.all_eq_true]
  refine ⟨fun law u v => law _ (encoded_mem G isAdj ch u v), ?_⟩
  intro law o member
  obtain ⟨u,v,rfl⟩ := pair_encoded G isAdj ch o member
  exact law u v

private theorem decide_equality {a b : Prop} [Decidable a] [Decidable b] :
    (decide a == decide b) = true ↔ (a ↔ b) := by
  by_cases a <;> by_cases b <;> simp_all

theorem between_correct (a p q : Pos ch.d) (u v : Lab ch.r) :
    between (data, vectorCode p, vectorCode q, vectorCode a) (vectorCode u, vectorCode v) = true ↔
      Between (adjacentAt G ch p q) (adjacentAt G ch (p+a) (q+a)) (u,v) := by
  unfold between Between
  rw [all_offsets]
  have displayed (x y : Lab ch.r) :
      compares (data, vectorCode p, vectorCode q, vectorCode a) (vectorCode u, vectorCode v)
        (vectorCode x, vectorCode y) = true ↔
        (adjacentAt G ch p q (x,y) ↔ adjacentAt G ch (p+a) (q+a) (x+u,y+v)) := by
    simp only [compares, ← vectorCode_add, relation_correct]
    exact @decide_equality _ _ (isAdj _ _) (isAdj _ _)
  constructor
  · rintro law ⟨x,y⟩
    exact (displayed x y).mp (law x y)
  · intro law x y
    exact (displayed x y).mpr (law (x,y))

theorem first_correct (a p q : Pos ch.d)
    (found : known (data, vectorCode p, vectorCode q, vectorCode a) = true) :
    ∃ (u v : Lab ch.r),
      baseOffset (data, vectorCode p, vectorCode q, vectorCode a) = (vectorCode u, vectorCode v) ∧
      Between (adjacentAt G ch p q) (adjacentAt G ch (p+a) (q+a)) (u,v) := by
  let slot : Slot := (data, vectorCode p, vectorCode q, vectorCode a)
  have inside : baseOffset slot ∈ offsets data := baseOffset_mem slot found
  obtain ⟨u,v,code⟩ := pair_encoded G isAdj ch (baseOffset slot) inside
  have accepts : between slot (baseOffset slot) = true := baseOffset_between slot found
  rw [code] at accepts
  exact ⟨u,v,code,(between_correct G isAdj ch a p q u v).mp accepts⟩

end Correct

end RSGPaper.NumericTransporters

end

section

set_option autoImplicit false

namespace RSGPaper.MatrixBits

open EIGAmbientLabel
open EIGSiteChecks
open EIGLinearSystem
open EIGRawCoefficients (xorSum xorFold_bits)
open OAI.MetricKMedian.Binary.Automatic

theorem ofFn_map_range {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  rw [← EIGNumericRuntime.finRange_vals, List.map_map, List.finRange, List.map_ofFn]
  rfl

theorem bit_pack {n : ℕ} (z : Bits n) (j : Fin n) : bit (pack z) j.val = toBool (z j) := by
  simp [bit, pack, j.isLt]

private theorem sum_ofFn {A : Type} [AddCommMonoid A] (n : ℕ) (g : Fin n → A) :
    (List.ofFn g).sum = ∑ i, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

theorem columnFold_correct (cols : Word) (f : ℕ → Bool) (coef input : Bits cols.length)
    (reads : ∀ j : Fin cols.length, f j.val = toBool (coef j)) :
    columnFold cols f (pack input) = toBool (∑ j, coef j * input j) := by
  unfold columnFold xorSum
  rw [xorFold_bits, fromBool_false, zero_add, ofFn_map_range]
  congr 1
  rw [List.map_ofFn]
  simp only [Function.comp_def, bit_pack, reads, ← toBool_and, fromBool_toBool, sum_ofFn]

theorem apply_correct (rows cols : Word) (f : ℕ → ℕ → Bool) (M : Fin rows.length → Bits cols.length)
    (x : Bits cols.length) (reads : ∀ (i : Fin rows.length) (j : Fin cols.length), f i.val j.val = toBool (M i j)) :
    apply rows cols f (pack x) = pack (fun i => ∑ j, M i j * x j) := by
  rw [apply, ofFn_map_range, pack]
  congr 1
  funext i
  exact columnFold_correct cols (f i.val) (M i) x (reads i)

end RSGPaper.MatrixBits

end

section

set_option autoImplicit false

namespace RSGPaper.TransporterDual

open RSGRecognition
open ChartTransporters
open ChartNumericInput
open NumericTransporters
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic
open EIGAmbientLabel (Bit Bits)
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack basis apply_basis)

open QMCNumericRuntime (parser_take_poly)

theorem encoded_bit {s : ℕ} (a : Bits s) (j : Fin s) : (vectorCode a).testBit j.val = toBool (a j) :=
  number_testBit _ _ _

theorem dot_correct {s : ℕ} (fuel : Word) (width : fuel.length = s) (a b : Bits s) :
    dot fuel (vectorCode a) (vectorCode b) = toBool (∑ i, a i * b i) := by
  subst s
  have encoded : lowBits fuel (vectorCode b) = pack b := by
    rw [lowBits, MatrixBits.ofFn_map_range, pack]
    congr 1
    funext j
    exact encoded_bit b j
  rw [dot, encoded]
  exact MatrixBits.columnFold_correct fuel _ a b (encoded_bit a)

theorem form_apply {s : ℕ} (a b u v : Bits s) :
    form a b (u,v) = (∑ i, a i * u i) + (∑ i, b i * v i) := by
  simp [form, rowForm, LinearMap.sum_apply, smul_eq_mul]

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

theorem evaluates (a b u v : Lab ch.r) :
    evaluate data (vectorCode a, vectorCode b) (vectorCode u, vectorCode v) = toBool (form a b (u,v)) := by
  rw [evaluate, form_apply, EIGLinearSystem.toBool_add]
  rw [dot_correct _ (labelFuel_width G isAdj ch), dot_correct _ (labelFuel_width G isAdj ch)]

end Correct

end RSGPaper.TransporterDual

end

section

set_option autoImplicit false

namespace RSGPaper.ChartZeroCheck

open RSGRecognition
open ChartTransporters
open ChartNumericInput
open EIGNumericBits
open OAI.MetricKMedian.Binary.Automatic

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

theorem direction_correct (u v : Fin n) :
    direction data u.val v.val = vectorCode (ChartZeroLabels.direction ch u v) := by
  rw [direction, code_correct, code_correct, ChartZeroLabels.direction, vectorCode_add]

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
open TransporterDual (labelFuel)
open ChartZeroCheck (vertexPairs direction)

theorem assignmentSize_bound (q : Model) : assignmentSize q ≤ 4 * ((fuel q.1).length + 1) ^ 3 := by
  let n := (fuel q.1).length
  have s : nsites q ≤ n := by simp [nsites, positions, boundedRange, n]
  have v : nvertices q ≤ n := by simp [nvertices, vertices, boundedRange, n]
  have r : nlabels q ≤ n := by simp [nlabels, labelFuel, n]
  have m : nkernel q ≤ n := by simp [nkernel, kernelFuel, n]
  have sr := Nat.mul_le_mul (Nat.mul_le_mul s s) r
  have sm := Nat.mul_le_mul (Nat.mul_le_mul s s) m
  have vm := Nat.mul_le_mul (Nat.mul_le_mul v v) m
  change assignmentSize q ≤ 4 * (n + 1) ^ 3
  unfold assignmentSize edgeOffset closureOffset zeroOffset liftSize
  have one : n ≤ (n + 1) ^ 3 := by
    calc
      _ ≤ n + 1 := Nat.le_succ _
      _ = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have cubic : n * n * n ≤ (n + 1) ^ 3 := by
    simpa only [pow_succ, pow_zero, one_mul] using Nat.pow_le_pow_left (Nat.le_succ n) 3
  omega

theorem assignmentFuel_length (q : Model) : (assignmentFuel q).length = assignmentSize q := by
  have budget := assignmentSize_bound q
  simp [assignmentFuel, scaleTwo_length, budgetPower_length, Nat.min_eq_left budget]

end RSGPaper.ChartPackedLifts

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.ChartEquationIndex

open RSGRecognition
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartPackedEquations
open NumericTransporters (Offset pair_encoded encoded_mem)

def encode {n d r : ℕ} : Typed n d r → Equation
  | .transport a p q c e => (0, vectorCode a, vectorCode p, vectorCode q, vectorCode c, vectorCode e)
  | .zero p j => (1, vectorCode p, j.val, 0, 0, 0)
  | .closure a b p j => (2, vectorCode a, vectorCode b, vectorCode p, j.val, 0)
  | .involution u v p j => (3, u.val, v.val, vectorCode p, j.val, 0)
  | .endpoint u v j => (4, u.val, v.val, j.val, 0, 0)

theorem encode_injective {n d r : ℕ} : Function.Injective (@encode n d r) := by
  intro f g eq
  cases f <;> cases g <;> simp_all [encode, (vectorCode_injective _).eq_iff, Fin.ext_iff]

theorem product_mem_iff {A B : Type} {a : A} {b : B} {as : List A} {bs : List B} :
    (a,b) ∈ as.product bs ↔ a ∈ as ∧ b ∈ bs := List.mem_product

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask

theorem site_mem (p : Pos ch.d) : vectorCode p ∈ positions data := by
  rw [positions_correct]
  exact List.mem_range.mpr (vectorCode_lt p)

theorem site_decode (a : ℕ) (mem : a ∈ positions data) :
    ∃ p : Pos ch.d, a = vectorCode p := by
  rw [positions_correct] at mem
  obtain ⟨p, eq⟩ := vectorCode_exists (List.mem_range.mp mem)
  exact ⟨p,eq.symm⟩

theorem label_mem (j : Fin ch.r) : j.val ∈ labelIndices q := by
  have width : nlabels q = ch.r := TransporterDual.labelFuel_width G isAdj ch
  rw [labelIndices, width]
  exact List.mem_range.mpr j.isLt

theorem label_decode (j : ℕ) (mem : j ∈ labelIndices q) :
    ∃ u : Fin ch.r, j = u.val := by
  have width : nlabels q = ch.r := TransporterDual.labelFuel_width G isAdj ch
  rw [labelIndices, width] at mem
  exact ⟨⟨j,List.mem_range.mp mem⟩,rfl⟩

theorem vertex_mem (u : Fin n) : u.val ∈ vertices data := by
  rw [vertices_correct]
  exact List.mem_range.mpr u.isLt

theorem vertex_decode (u : ℕ) (mem : u ∈ vertices data) :
    ∃ v : Fin n, u = v.val := by
  rw [vertices_correct] at mem
  exact ⟨⟨u,List.mem_range.mp mem⟩,rfl⟩

theorem encoded_mem_eqs (e : Typed n ch.d ch.r) : encode e ∈ equations q := by
  have sit := site_mem G isAdj ch
  have label := label_mem G isAdj ch mask
  have vertex := vertex_mem G isAdj ch
  simp only [equations, List.mem_append, or_assoc]
  cases e with
  | transport a p t u v =>
    apply Or.inl
    exact List.mem_map.mpr ⟨((vectorCode a,vectorCode p,vectorCode t),(vectorCode u,vectorCode v)),
      product_mem_iff.mpr ⟨product_mem_iff.mpr ⟨sit a,product_mem_iff.mpr ⟨sit p,sit t⟩⟩,
        encoded_mem G isAdj ch u v⟩,rfl⟩
  | zero p j =>
    apply Or.inr
    apply Or.inl
    exact List.mem_map.mpr ⟨(vectorCode p,j.val),product_mem_iff.mpr ⟨sit p,label j⟩,rfl⟩
  | closure a b p j =>
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact List.mem_map.mpr ⟨((vectorCode a,vectorCode b),(vectorCode p,j.val)),
      product_mem_iff.mpr ⟨product_mem_iff.mpr ⟨sit a,sit b⟩,product_mem_iff.mpr ⟨sit p,label j⟩⟩,rfl⟩
  | involution u v p j =>
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact List.mem_map.mpr ⟨((u.val,v.val),(vectorCode p,j.val)),
      product_mem_iff.mpr ⟨product_mem_iff.mpr ⟨vertex u,vertex v⟩,product_mem_iff.mpr ⟨sit p,label j⟩⟩,rfl⟩
  | endpoint u v j =>
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact List.mem_map.mpr ⟨((u.val,v.val),j.val),
      product_mem_iff.mpr ⟨product_mem_iff.mpr ⟨vertex u,vertex v⟩,label j⟩,rfl⟩

theorem equation_decode (raw : Equation) (member : raw ∈ equations q) :
    ∃ t : Typed n ch.d ch.r, raw = encode t := by
  simp only [equations, List.mem_append, or_assoc] at member
  have sit := site_decode G isAdj ch
  have label := label_decode G isAdj ch mask
  have vertex := vertex_decode G isAdj ch
  rcases member with h | h | h | h | h
  · obtain ⟨⟨⟨a,p,t⟩,labels⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨first,second⟩ := product_mem_iff.mp mem
    obtain ⟨x,y⟩ := product_mem_iff.mp first
    obtain ⟨z,w⟩ := product_mem_iff.mp y
    obtain ⟨a,rfl⟩ := sit a x
    obtain ⟨p,rfl⟩ := sit p z
    obtain ⟨t,rfl⟩ := sit t w
    obtain ⟨u,v,rfl⟩ := pair_encoded G isAdj ch labels second
    exact ⟨.transport a p t u v,rfl⟩
  · obtain ⟨⟨p,j⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,b⟩ := product_mem_iff.mp mem
    obtain ⟨p,rfl⟩ := sit p a
    obtain ⟨j,rfl⟩ := label j b
    exact ⟨.zero p j,rfl⟩
  · obtain ⟨⟨⟨a,b⟩,⟨p,j⟩⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨first,second⟩ := product_mem_iff.mp mem
    obtain ⟨ha,hb⟩ := product_mem_iff.mp first
    obtain ⟨hp,hj⟩ := product_mem_iff.mp second
    obtain ⟨a,rfl⟩ := sit a ha
    obtain ⟨b,rfl⟩ := sit b hb
    obtain ⟨p,rfl⟩ := sit p hp
    obtain ⟨j,rfl⟩ := label j hj
    exact ⟨.closure a b p j,rfl⟩
  · obtain ⟨⟨⟨u,v⟩,⟨p,j⟩⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨first,second⟩ := product_mem_iff.mp mem
    obtain ⟨hu,hv⟩ := product_mem_iff.mp first
    obtain ⟨hp,hj⟩ := product_mem_iff.mp second
    obtain ⟨u,rfl⟩ := vertex u hu
    obtain ⟨v,rfl⟩ := vertex v hv
    obtain ⟨p,rfl⟩ := sit p hp
    obtain ⟨j,rfl⟩ := label j hj
    exact ⟨.involution u v p j,rfl⟩
  · obtain ⟨⟨⟨u,v⟩,j⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨first,second⟩ := product_mem_iff.mp mem
    obtain ⟨hu,hv⟩ := product_mem_iff.mp first
    obtain ⟨u,rfl⟩ := vertex u hu
    obtain ⟨v,rfl⟩ := vertex v hv
    obtain ⟨j,rfl⟩ := label j second
    exact ⟨.endpoint u v j,rfl⟩

end Valid

end RSGPaper.ChartEquationIndex

end

section

set_option autoImplicit false

namespace RSGPaper.ChartModelSemantics

open ChartModelBits
open ChartFactors (Bit Space)
open EIGSiteChecks (toBool fromBool toBool_fromBool)
open EIGLinearSystem (pack toBool_add)
open TransporterDual (labelFuel)
open EIGNumericBits (getAddRows)

theorem matrixMap_entry (rows cols : ℕ) (f : ℕ → ℕ → Bool) (z : Space cols) (i : Fin rows) :
    matrixMap rows cols f z i = ∑ j : Fin cols, fromBool (f i.val j.val) * z j := by
  simp [matrixMap, smul_eq_mul]

theorem numeric_apply (rows cols : Bits) (f : ℕ → ℕ → Bool) (z : Space cols.length) :
    MatrixBits.apply rows cols f (pack z) = pack (matrixMap rows.length cols.length f z) := by
  rw [MatrixBits.apply_correct rows cols f (fun i j => fromBool (f i.val j.val)) z
    (fun i j => (toBool_fromBool _).symm)]
  congr 1
  funext i
  exact (matrixMap_entry rows.length cols.length f z i).symm

theorem packed_length {m : ℕ} (z : Space m) : (pack z).length = m := List.length_ofFn

theorem numeric_apply_cast {rows cols : ℕ} (r c : Bits)
    (hr : r.length = rows) (hc : c.length = cols) (f : ℕ → ℕ → Bool) (z : Space cols) :
    MatrixBits.apply r c f (pack z) = pack (matrixMap rows cols f z) := by
  subst rows cols
  exact numeric_apply r c f z

theorem addPacked {m : ℕ} (x y : Space m) :
    EIGLinearSolve.addRows (pack x) (pack y) = pack (x + y) := by
  apply List.ext_getElem
  · simp [EIGLinearSolve.addRows_length, packed_length]
  · intro i left right
    have fit : i < m := by simpa [packed_length] using right
    let j : Fin m := ⟨i,fit⟩
    have eq := getAddRows (pack x) (pack y) i
    simp only [List.getElem?_eq_getElem left, Option.getD_some] at eq
    have xread := MatrixBits.bit_pack x j
    have yread := MatrixBits.bit_pack y j
    change (pack x)[i]?.getD false = toBool (x j) at xread
    change (pack y)[i]?.getD false = toBool (y j) at yread
    rw [eq, xread, yread, ← toBool_add]
    simp only [pack, List.getElem_ofFn]
    rfl

theorem act_correct (q : Model) (j : ℕ) {m : ℕ} (z : Space m) :
    act q j (pack z) = pack (actMap q j m z) := by
  let r := (labelFuel q.1).length
  simp only [act]
  rw [numeric_apply_cast (labelFuel q.1) (pack z) (rfl : (labelFuel q.1).length = r) (packed_length z)]
  rw [numeric_apply_cast (pack z) (labelFuel q.1) (packed_length z) (rfl : (labelFuel q.1).length = r)]
  rw [addPacked]
  rfl

theorem root_correct (q : Model) {m : ℕ} (z : Space m) :
    rootRead q (pack z) = pack (rootMap q m z) := by
  exact numeric_apply_cast (labelFuel q.1) (pack z) rfl (packed_length z) (readBit q) z

theorem fold_correct (q : Model) (coeff : ℕ) {m : ℕ} (indices : List ℕ)
    (initial : Space m →ₗ[Bit] Space m) (z : Space m) :
    fold indices (q,coeff,pack (initial z)) = (q,coeff,pack (foldMap q coeff m indices initial z)) := by
  induction indices generalizing initial with
  | nil => rfl
  | cons j rest ih =>
    rw [fold, List.foldl_cons]
    change fold rest (advance ((q,coeff,pack (initial z)), j)) = _
    unfold foldMap
    simp only [List.foldl_cons]
    by_cases selected : coeff.testBit j = true
    · simp only [advance, selected, if_true, act_correct]
      exact ih ((actMap q j m).comp initial)
    · have notSelected : coeff.testBit j = false := Bool.eq_false_iff.mpr selected
      simp only [advance, notSelected, Bool.false_eq_true, if_false]
      exact ih initial

theorem profile_correct (q : Model) (p : ℕ) {m : ℕ} (z : Space m) :
    profileValue q p (pack z) = pack (profileMap q p m z) := by
  simp only [profileValue]
  rw [show fold (List.range (positionFuel q.1).length).reverse (q,coefficients q p,pack z) =
    (q,coefficients q p,pack (foldMap q (coefficients q p) m (List.range (positionFuel q.1).length).reverse LinearMap.id z))
    from fold_correct q _ _ LinearMap.id z]
  exact root_correct q _

end RSGPaper.ChartModelSemantics

end

section

set_option autoImplicit false

namespace RSGPaper.ChartLayout

open EIGAmbientLabel (Bit Bits)
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack)

theorem bit_read {n : ℕ} (z : Bits n) (i : ℕ) :
    MatrixBits.bit (pack z) i = toBool (atIndex n i z) := by
  by_cases below : i < n
  · simpa [atIndex, below] using MatrixBits.bit_pack z ⟨i,below⟩
  · simp [atIndex, below, MatrixBits.bit, pack]

end RSGPaper.ChartLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.ChartPackedSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartLayout
open ChartModelSemantics
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack)
open OAI.MetricKMedian.Binary

theorem slice_pack {n width : ℕ} (widthFuel : List Bool) (h : widthFuel.length = width) (offset : ℕ) (x : Space n) :
    slice widthFuel (pack x) offset = pack (fun j : Fin width => atIndex n (offset + j.val) x) := by
  rw [slice, h, MatrixBits.ofFn_map_range, pack]
  congr 1
  funext j
  exact bit_read x _

theorem pack_reindex {width dest : ℕ} (eq : width = dest) (x : Space width) :
    pack (reindex eq x) = pack x := by
  subst dest
  rfl

theorem pack_value {w : ℕ} (x : Space w) : Word.value (pack x) = vectorCode x := by
  exact (EIGRawPositions.number_ofFn w (fun i => toBool (x i))).symm

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "modelBits" => model data mask
local notation "sites" => (2 ^ ch.d)
local notation "rankWidth" => nkernel modelBits
local notation "N" => ChartLayout.length sites ch.r rankWidth n

theorem number_sites : nsites modelBits = sites := by
  change (positions data).length = _
  rw [positions_correct, List.length_range]

theorem number_vertices : nvertices modelBits = n := by
  change (vertices data).length = _
  rw [vertices_correct, List.length_range]

theorem size : (assignmentFuel modelBits).length = N := by
  rw [assignmentFuel_length]
  simp only [assignmentSize, edgeOffset, closureOffset, zeroOffset, liftSize, length,
    number_sites G isAdj ch mask, number_vertices G isAdj ch mask, number_labels G isAdj ch mask]

theorem lift_read (x : Space N) (a p : Pos ch.d) :
    liftWord modelBits (pack x) (vectorCode a) (vectorCode p) =
      pack (liftLinear G isAdj ch mask a p x) :=
  slice_pack _ (number_labels G isAdj ch mask) _ x

theorem zero_read (x : Space N) :
    zeroParams modelBits (pack x) = pack (zeroLinear G isAdj ch mask x) :=
  slice_pack _ rfl _ x

theorem closure_read (x : Space N) (a b : Pos ch.d) :
    closureParams modelBits (pack x) (vectorCode a) (vectorCode b) =
      pack (closureLinear G isAdj ch mask a b x) :=
  slice_pack _ rfl _ x

theorem edge_read (x : Space N) (u v : Fin n) :
    edgeParams modelBits (pack x) u.val v.val = pack (edgeLinear G isAdj ch mask u v x) :=
  slice_pack _ rfl _ x

theorem kernel_read (p : Pos ch.d) (z : Space rankWidth) :
    profileValue modelBits (vectorCode p) (pack z) = pack (kernel G isAdj ch mask z p) := by
  rw [profile_correct]
  exact (pack_reindex (number_labels G isAdj ch mask) _).symm

end Valid

end RSGPaper.ChartPackedSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.ChartKernelSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartActions
open ChartLiftFamilies
open ChartLinearLifts
open ChartPackedSemantics
open ChartLayout
open ChartTestSemantics
open ChartKernelChecks
open EIGSiteChecks (toBool fromBool toBool_fromBool fromBool_toBool toBool_injective toBool_zero)
open EIGLinearSystem (pack basis basis_sum toBool_add)
open ChartPackedEquations (kernelBit)
open OAI.MetricKMedian.Binary

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "K" => kernel G isAdj ch mask
local notation "decoded" => LinearMap.range (kernel G isAdj ch mask)

end Valid

end RSGPaper.ChartKernelSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 650000

noncomputable section

namespace RSGPaper.ChartLiftSolverSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartPackedSemantics
open ChartPackedEquations
open ChartEquationIndex
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack toBool_add)
open OAI.MetricKMedian.Binary

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "N" => ChartLayout.length (2 ^ ch.d) ch.r rankWidth n
local notation "K" => kernel G isAdj ch mask
local notation "X" => Space N

theorem local_of_all (h : allKnown q = true) (a p t : Pos ch.d) :
    NumericTransporters.known (slot G isAdj ch a p t) = true := by
  have member : (vectorCode a,vectorCode p,vectorCode t) ∈ shifts q := by
    change (vectorCode a, (vectorCode p, vectorCode t)) ∈
      (positions data).product ((positions data).product (positions data))
    exact List.mem_product.mpr ⟨site_mem G isAdj ch a,
      List.mem_product.mpr ⟨site_mem G isAdj ch p,site_mem G isAdj ch t⟩⟩
  have check : (shifts q).all (localKnown q) = true := h
  exact (List.all_eq_true.mp check) (vectorCode a,vectorCode p,vectorCode t) member

@[simp] theorem labelOf_code (f : Lab ch.r) : labelOf ch (vectorCode f) = f := by
  unfold labelOf
  calc
    _ = (vectorEquiv ch.r).symm (vectorEquiv ch.r f) := by
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt (vectorCode_lt f))
    _ = f := (vectorEquiv ch.r).symm_apply_apply f

theorem base_spec (h : allKnown q = true) (a p t : Pos ch.d) :
    let val := chosenBase G isAdj ch a p t
    NumericTransporters.baseOffset (slot G isAdj ch a p t) = (vectorCode val.1,vectorCode val.2) ∧
      Between (adjacentAt G ch p t) (Target G ch a p t) val := by
  have knownAt := local_of_all G isAdj ch mask h a p t
  obtain ⟨u,v,raw,law⟩ := NumericTransporters.first_correct G isAdj ch a p t knownAt
  have same : chosenBase G isAdj ch a p t = (u,v) := by
    simp only [chosenBase]
    change (labelOf ch (NumericTransporters.baseOffset (slot G isAdj ch a p t)).1,
      labelOf ch (NumericTransporters.baseOffset (slot G isAdj ch a p t)).2) = _
    change NumericTransporters.baseOffset (slot G isAdj ch a p t) = _ at raw
    rw [raw]
    simp
  dsimp only
  rw [same]
  exact ⟨raw, law⟩

theorem liftBit_read (a p : Pos ch.d) (j : Fin ch.r) (x : X) :
    liftBit (q,pack x) (vectorCode a) (vectorCode p) j.val = toBool (liftAt G isAdj ch mask a p x j) := by
  rw [liftBit, lift_read G isAdj ch mask x a p]
  exact MatrixBits.bit_pack _ j

theorem kernelBit_read (p : Pos ch.d) (j : Fin ch.r) (z : Space rankWidth) :
    kernelBit q (vectorCode p) (pack z) j.val = toBool (K z p j) := by
  rw [kernelBit, kernel_read G isAdj ch mask p z]
  exact MatrixBits.bit_pack _ j

theorem edgeBit_read (u v : Fin n) (p : Pos ch.d) (j : Fin ch.r) (x : X) :
    edgeBit (q,pack x) (vectorCode (ChartZeroLabels.direction ch u v)) u.val v.val (vectorCode p) j.val =
      toBool (edgeAt G isAdj ch mask u v p x j) := by
  rw [edgeBit, liftBit_read, edge_read, kernelBit_read, ← toBool_add]
  rfl

theorem liftValue_read (a p : Pos ch.d) (x : X) :
    liftValue (q,pack x) (vectorCode a) (vectorCode p) = vectorCode (liftAt G isAdj ch mask a p x) := by
  rw [liftValue, lift_read G isAdj ch mask x a p, pack_value]
  rfl

end Valid

end RSGPaper.ChartLiftSolverSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 850000

noncomputable section

namespace RSGPaper.ChartLiftSolverSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartPackedSemantics
open ChartPackedEquations
open ChartEquationIndex
open EIGSiteChecks (toBool)
open EIGLinearSystem (pack toBool_add)
open OAI.MetricKMedian.Binary

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "N" => ChartLayout.length (2 ^ ch.d) ch.r rankWidth n
local notation "K" => kernel G isAdj ch mask
local notation "X" => Space N

theorem evaluate_row (known : allKnown q = true) (eq : RowTag ch) (x : X) :
    evaluate q (encode eq) (pack x) =
      toBool (rowValue G isAdj ch mask eq x + rowRhs G isAdj ch eq) := by
  cases eq <;> simp only [ChartPackedEquations.evaluate, ChartEquationIndex.encode,
    Nat.reduceEqDiff, eq_self, if_true, if_false]
  case transport a p t c e =>
    have base : NumericTransporters.baseOffset (data, vectorCode p, vectorCode t, vectorCode a) =
        (vectorCode (chosenBase G isAdj ch a p t).1, vectorCode (chosenBase G isAdj ch a p t).2) :=
      (base_spec G isAdj ch mask known a p t).1
    by_cases yes : constrained G isAdj ch a p t c e = true
    · have raw : TransporterDual.dual (slot G isAdj ch a p t) (vectorCode c,vectorCode e) = true := yes
      unfold transportValue
      dsimp only
      change (if TransporterDual.dual (slot G isAdj ch a p t) (vectorCode c,vectorCode e) then _ else false) = _
      rw [if_pos raw, liftValue_read, liftValue_read, show q.1 = data from rfl, base,
        TransporterDual.evaluates G isAdj ch, TransporterDual.evaluates G isAdj ch, ← toBool_add]
      simp only [rowValue, rowRhs, yes, if_true]
      rfl
    · have raw : TransporterDual.dual (slot G isAdj ch a p t) (vectorCode c,vectorCode e) = false :=
        Bool.eq_false_iff.mpr yes
      change (if TransporterDual.dual (slot G isAdj ch a p t) (vectorCode c,vectorCode e) then _ else false) = _
      rw [if_neg (Bool.eq_false_iff.mp raw)]
      simp [rowValue, rowRhs, yes, EIGSiteChecks.toBool_zero]
  case zero p j =>
    have entry := liftBit_read G isAdj ch mask (0 : Pos ch.d) p j x
    rw [vectorCode_zero] at entry
    rw [zeroValue, entry, zero_read, kernelBit_read, ← toBool_add]
    simp [rowValue, rowRhs, zeroAt, kernelAt]
  case closure a b p j =>
    simp only [closureValue, ← vectorCode_add, liftBit_read, closure_read, kernelBit_read, ← toBool_add]
    simp [rowValue, rowRhs, closureAt, kernelAt]
  case involution u v p j =>
    unfold involutionValue
    dsimp only
    rw [show q.1 = data from rfl]
    by_cases edge : G.Adj u v
    · have decoded : adj data u.val v.val = true := (adj_correct G isAdj ch u v).trans
        (@decide_eq_true _ (isAdj u v) edge)
      simp only [decoded, if_true, ChartZeroCheck.direction_correct, ← vectorCode_add,
        edgeBit_read, ← toBool_add]
      simp [rowValue, rowRhs, edge]
    · have decoded : adj data u.val v.val = false := (adj_correct G isAdj ch u v).trans
        (@decide_eq_false _ (isAdj u v) edge)
      simp [decoded, rowValue, rowRhs, edge, EIGSiteChecks.toBool_zero]
  case endpoint u v j =>
    unfold endpointValue
    dsimp only
    rw [show q.1 = data from rfl]
    by_cases edge : G.Adj u v
    · have decoded : adj data u.val v.val = true := (adj_correct G isAdj ch u v).trans
        (@decide_eq_true _ (isAdj u v) edge)
      simp only [decoded, if_true, ChartZeroCheck.direction_correct, code_correct,
        ← vectorCode_add, edgeBit_read, TransporterDual.encoded_bit, ← toBool_add]
      simp [rowValue, rowRhs, edge]
    · have decoded : adj data u.val v.val = false := (adj_correct G isAdj ch u v).trans
        (@decide_eq_false _ (isAdj u v) edge)
      simp [decoded, rowValue, rowRhs, edge, EIGSiteChecks.toBool_zero]

noncomputable def readTag (raw : Equation) : RowTag ch := by
  classical
  exact if h : ∃ e : RowTag ch, raw = encode e then h.choose else .transport 0 0 0 0 0

theorem readTag_encoded (e : RowTag ch) : readTag ch (encode e) = e := by
  unfold readTag
  split
  · rename_i witness
    exact encode_injective witness.choose_spec.symm
  · rename_i absent
    exact (absent ⟨e,rfl⟩).elim

private theorem affine_cast {width : ℕ} (fuel : List Bool) (h : fuel.length = width)
    (eqs : List Equation) (a : Equation → Space width →ₗ[Bit] Bit) (b : Equation → Bit)
    (eval : Equation → List Bool → Bool)
    (correct : ∀ e ∈ eqs, ∀ x, eval e (pack x) = toBool (a e x + b e)) :
    AffineSolver.test fuel eqs eval = true ↔ ∃ x : Space width, ∀ e ∈ eqs, a e x = b e := by
  subst width
  exact AffineSolver.test_correct fuel eqs a b eval correct

theorem solve_rows (known : allKnown q = true) :
    AffineSolver.test (assignmentFuel q) (equations q) (evaluate q) = true ↔
    ∃ x : X, ∀ e : RowTag ch, rowValue G isAdj ch mask e x = rowRhs G isAdj ch e := by
  let value : Equation → X →ₗ[Bit] Bit := rowValue G isAdj ch mask ∘ readTag ch
  let rhs : Equation → Bit := rowRhs G isAdj ch ∘ readTag ch
  have legality (raw : Equation) (inside : raw ∈ equations q) (x : X) :
      evaluate q raw (pack x) = toBool (value raw x + rhs raw) := by
    obtain ⟨e,rfl⟩ := equation_decode G isAdj ch mask raw inside
    rw [evaluate_row G isAdj ch mask known]
    simp [value, rhs, readTag_encoded]
  rw [affine_cast (assignmentFuel q) (size G isAdj ch mask) (equations q) value rhs _ legality]
  constructor
  · rintro ⟨x,all⟩
    refine ⟨x, fun e => ?_⟩
    simpa [value, rhs, readTag_encoded] using all (encode e) (encoded_mem_eqs G isAdj ch mask e)
  · rintro ⟨x,all⟩
    refine ⟨x, fun raw inside => ?_⟩
    obtain ⟨e,rfl⟩ := equation_decode G isAdj ch mask raw inside
    simpa [value, rhs, readTag_encoded] using all e

end Valid

end RSGPaper.ChartLiftSolverSemantics

end

open RSGRecognition RSGPaper.ChartLiftFamilies RSGPaper.ChartFactors
open RSGPaper.ChartLinearLifts RSGPaper.ChartPackedSemantics RSGPaper.ChartTransporters
open RSGPaper.ChartPackedEquations RSGPaper.ChartPackedLifts RSGPaper.ChartModelBits RSGPaper.ChartNumericInput
open RSGPaper.ChartLiftSolverSemantics
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n))
    (mask : ℕ) (known : allKnown (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask) = true) :
    RSGPaper.AffineSolver.test (assignmentFuel (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask)) (equations (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask)) (evaluate (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask)) = true ↔
    ∃ x : Space (RSGPaper.ChartLayout.length (2 ^ ch.d) ch.r (nkernel (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask)) n), ∀ e : RowTag ch, rowValue G isAdj ch mask e x = rowRhs G isAdj ch e :=
  RSGPaper.ChartLiftSolverSemantics.solve_rows G isAdj ch mask known
