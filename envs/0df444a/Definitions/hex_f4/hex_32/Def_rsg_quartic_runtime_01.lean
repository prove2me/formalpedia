-- Prove2me | Definitions.hex_f4.hex_32.Def_rsg_quartic_runtime_01
-- name    : rsg_quartic_runtime_01
-- status  : Definition
-- author  : @sirawit
-- created : 2026-11-30T17:16:41.862362+00:00
-- url     : https://prove2.me/theorems/f4320600-70ca-535f-9ed9-48d7dcaab807
-- title:
--   Binary coordinates, affine constraints, and graph color removal
-- statement:
--   Defines binary label coordinates, finite affine constraint calculations, raw 3-SAT parsing, the color-removal graph and action, and the first profile and guard definitions.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib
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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

section

set_option autoImplicit false

namespace RSGPaper.EIGAmbientLabel

abbrev Bit := ZMod 2
abbrev Bits (n : ℕ) := Fin n → Bit

private theorem bit_add_self (x : Bit) : x + x = 0 := by
  revert x
  decide

private theorem bits_add_self {n : ℕ} (x : Bits n) : x + x = 0 :=
  funext fun i => bit_add_self (x i)

def twiceBit : Bit →+ ZMod 4 where
  toFun b := if b = 0 then 0 else 2
  map_zero' := rfl
  map_add' := by decide

/-- Only additivity in the two arguments is used by the label group. -/
structure Bilinear (W Z : Type) [AddCommGroup W] [AddCommGroup Z] where
  value : W → W → Z
  add_left : ∀ x y z, value (x + y) z = value x z + value y z
  add_right : ∀ x y z, value x (y + z) = value x y + value x z

@[simp] theorem Bilinear.zero_left {W Z : Type} [AddCommGroup W] [AddCommGroup Z]
    (B : Bilinear W Z) (x : W) : B.value 0 x = 0 := by
  have h := B.add_left 0 0 x
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[simp] theorem Bilinear.zero_right {W Z : Type} [AddCommGroup W] [AddCommGroup Z]
    (B : Bilinear W Z) (x : W) : B.value x 0 = 0 := by
  have h := B.add_right x 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

structure Rule (w z : ℕ) where
  flags : Bilinear (Bits w) (Bits z)
  output : Bilinear (Bits w) Bit

@[ext] structure Label {w z : ℕ} (rule : Rule w z) (taps : ℕ) where
  bits : Bits w
  tap : Bits taps
  y : ZMod 4
  flags : Bits z

variable {w z d : ℕ} {R : Rule w z}

private def product (a b : Label R d) : Label R d :=
  ⟨a.bits + b.bits, a.tap + b.tap, a.y + b.y + twiceBit (R.output.value a.bits b.bits),
    a.flags + b.flags + R.flags.value a.bits b.bits⟩

private def identity : Label R d := ⟨0, 0, 0, 0⟩

private def inverse (a : Label R d) : Label R d :=
  ⟨a.bits, a.tap, -a.y - twiceBit (R.output.value a.bits a.bits),
    a.flags + R.flags.value a.bits a.bits⟩

instance : Group (Label R d) where
  mul := product
  one := identity
  inv := inverse
  mul_assoc a b c := by
    apply Label.ext
    · exact add_assoc a.bits b.bits c.bits
    · exact add_assoc a.tap b.tap c.tap
    · change (a.y + b.y + twiceBit (R.output.value a.bits b.bits)) + c.y +
          twiceBit (R.output.value (a.bits + b.bits) c.bits) =
        a.y + (b.y + c.y + twiceBit (R.output.value b.bits c.bits)) +
          twiceBit (R.output.value a.bits (b.bits + c.bits))
      rw [R.output.add_left, R.output.add_right, map_add, map_add]
      abel
    · change (a.flags + b.flags + R.flags.value a.bits b.bits) + c.flags +
          R.flags.value (a.bits + b.bits) c.bits =
        a.flags + (b.flags + c.flags + R.flags.value b.bits c.bits) +
          R.flags.value a.bits (b.bits + c.bits)
      rw [R.flags.add_left, R.flags.add_right]
      abel
  one_mul a := by
    apply Label.ext
    · exact zero_add a.bits
    · exact zero_add a.tap
    · change 0 + a.y + twiceBit (R.output.value 0 a.bits) = a.y
      simp
    · change 0 + a.flags + R.flags.value 0 a.bits = a.flags
      simp
  mul_one a := by
    apply Label.ext
    · exact add_zero a.bits
    · exact add_zero a.tap
    · change a.y + 0 + twiceBit (R.output.value a.bits 0) = a.y
      simp
    · change a.flags + 0 + R.flags.value a.bits 0 = a.flags
      simp
  inv_mul_cancel a := by
    apply Label.ext
    · exact bits_add_self _
    · exact bits_add_self _
    · change -a.y - twiceBit (R.output.value a.bits a.bits) + a.y +
        twiceBit (R.output.value a.bits a.bits) = 0
      abel
    · change a.flags + R.flags.value a.bits a.bits + a.flags + R.flags.value a.bits a.bits = 0
      calc
        _ = (a.flags + a.flags) + (R.flags.value a.bits a.bits + R.flags.value a.bits a.bits) := by abel
        _ = 0 := by simp only [bits_add_self, add_zero]

end RSGPaper.EIGAmbientLabel

end

section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

def number : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, bits => (bits 0).toNat + 2 * number n (fun i => bits i.succ)

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem number_lt : ∀ (n : ℕ) (bits : Fin n → Bool), number n bits < 2 ^ n := by
  intro n
  induction n with
  | zero => intro bits; exact Nat.zero_lt_one
  | succ n ih =>
    intro bits
    have bound := ih (fun i => bits i.succ)
    have low := toNat_le_one (bits 0)
    rw [number, pow_succ]
    omega

theorem number_injective (n : ℕ) : Function.Injective (number n) := by
  induction n with
  | zero => intro a b _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro a b eq
    rw [number, number] at eq
    have la := toNat_le_one (a 0)
    have lb := toNat_le_one (b 0)
    have low : (a 0).toNat = (b 0).toNat := by omega
    have high : number n (fun i => a i.succ) = number n (fun i => b i.succ) := by omega
    funext i
    refine Fin.cases ?_ (fun j => congrFun (ih high) j) i
    have inject : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
    exact inject _ _ low

def bitsOf : (n : ℕ) → ℕ → Fin n → Bool
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.cases (decide (x % 2 = 1)) (bitsOf n (x / 2))

theorem number_bitsOf (n x : ℕ) (bound : x < 2 ^ n) : number n (bitsOf n x) = x := by
  induction n generalizing x with
  | zero =>
    have zero : x = 0 := by simpa using bound
    simp [number, zero]
  | succ n ih =>
    have smaller : x / 2 < 2 ^ n := by rw [pow_succ] at bound; omega
    rw [number]
    simp only [bitsOf, Fin.cases_zero, Fin.cases_succ]
    rw [ih _ smaller]
    by_cases odd : x % 2 = 1 <;> simp [odd] <;> omega

theorem number_false (n : ℕ) : number n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [number, ih]

end RSGPaper.EIGBinaryAddress

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSolve

abbrev Word := List Bool
abbrev Row := Word × Bool

def addRows : Word → Word → Word
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a ^^ b) :: addRows as bs

def first (r : Row) : Bool := r.1.head?.getD false

def dropFirst (r : Row) : Row := (r.1.tail, r.2)

def eliminateWith (pivot r : Row) : Row :=
  if first r then (addRows r.1.tail pivot.1.tail, r.2 ^^ pivot.2) else dropFirst r

def eliminate (rows : List Row) : List Row :=
  match rows.find? first with
  | none => rows.map dropFirst
  | some pivot => rows.map (eliminateWith pivot)

def run : ℕ → List Row → Bool
  | 0, rows => rows.all (fun r => !r.2)
  | n + 1, rows => run n (eliminate rows)

end RSGPaper.EIGLinearSolve

end

section

set_option autoImplicit false

namespace RSGPaper.EIGSiteChecks

open EIGAmbientLabel

def fromBool (b : Bool) : Bit := if b then 1 else 0

def toBool (b : Bit) : Bool := decide (b = 1)

end RSGPaper.EIGSiteChecks

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSystem

open EIGAmbientLabel
open EIGLinearSolve
open EIGSiteChecks
open scoped BigOperators

def basis {n : ℕ} (i : Fin n) : Bits n := Pi.single i 1

abbrev Equation (n : ℕ) := (Bits n →ₗ[Bit] Bit) × Bit

def row {n : ℕ} (e : Equation n) : Row :=
  (List.ofFn (fun i => toBool (e.1 (basis i))), toBool e.2)

end RSGPaper.EIGLinearSystem

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.VIGSATParser

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

abbrev Triple := Literal × Literal × Literal
abbrev Clauses := List Triple

def fromClause (c : Clause) : Triple := (c 0, c 1, c 2)
def fromFormula (F : Formula) : Clauses := F.map fromClause

def readLiteral (w : RSGRecognition.Word) : Literal × RSGRecognition.Word :=
  let number := QMCNumericRuntime.readNat w.tail
  ((number.1, w.head?.getD false), number.2)

def readClause (w : RSGRecognition.Word) : Triple × RSGRecognition.Word :=
  let a := readLiteral w
  let b := readLiteral a.2
  let c := readLiteral b.2
  ((a.1, b.1, c.1), c.2)

def renderLiteral (l : Literal) : RSGRecognition.Word :=
  l.2 :: ((l.1.bits.map (fun _ => true)) ++ false :: l.1.bits)

def renderClause (c : Triple) : RSGRecognition.Word :=
  renderLiteral c.1 ++ renderLiteral c.2.1 ++ renderLiteral c.2.2

def renderFormula (cs : Clauses) : RSGRecognition.Word := cs.flatMap renderClause

private theorem readLiteral_rest_length (w : RSGRecognition.Word) : (readLiteral w).2.length ≤ w.length :=
  (QMCNumericRuntime.readNat_rest_length w.tail).trans (by simp)

private theorem readClause_rest_length (w : RSGRecognition.Word) : (readClause w).2.length ≤ w.length :=
  (readLiteral_rest_length _).trans ((readLiteral_rest_length _).trans (readLiteral_rest_length _))

abbrev ParseState := RSGRecognition.Word × Clauses

def step (state : ParseState) (_ : Bool) : ParseState :=
  if state.1.isEmpty then state
  else let c := readClause state.1; (c.2, c.1 :: state.2)

def parse (w : RSGRecognition.Word) : Clauses :=
  (w.foldl step (w, [])).2.reverse

def canonical (w : RSGRecognition.Word) : Bool := renderFormula (parse w) == w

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

@[fun_prop] private theorem readLiteral_poly : Poly readLiteral := by
  unfold readLiteral
  fun_prop

@[fun_prop] private theorem readClause_poly : Poly readClause := by
  unfold readClause
  fun_prop

@[fun_prop] private theorem step_poly : Poly (fun p : ParseState × Bool => step p.1 p.2) := by
  unfold step
  fun_prop

private noncomputable def clauseBound : Polynomial ℕ := readClause_poly.program.sizeBound.comp (3 * X)

private theorem clause_width (w : RSGRecognition.Word) : (enc (readClause w).1).length ≤ clauseBound.eval w.length := by
  have bound := readClause_poly.program.length_bound w
  change (encodePair enc (encodeList encodeBool) (readClause w)).length ≤
    readClause_poly.program.sizeBound.eval (encodeList encodeBool w).length at bound
  simp only [encodePair_length, booleanList_encoding_length] at bound
  simp only [clauseBound, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

private theorem fold_bounds (fuel : RSGRecognition.Word) (w : RSGRecognition.Word) (cs : Clauses) :
    (fuel.foldl step (w, cs)).1.length ≤ w.length ∧
    (enc (fuel.foldl step (w, cs)).2).length ≤ (enc cs).length +
      fuel.length * (2 * clauseBound.eval w.length + 1) := by
  induction fuel generalizing w cs with
  | nil => simp
  | cons b fuel ih =>
    simp only [List.foldl_cons, step, List.length_cons]
    split
    · have h := ih w cs
      have larger : fuel.length * (2 * clauseBound.eval w.length + 1) ≤
          (fuel.length + 1) * (2 * clauseBound.eval w.length + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact ⟨h.1, h.2.trans (by omega)⟩
    · have hr := readClause_rest_length w
      have h := ih (readClause w).2 ((readClause w).1 :: cs)
      have monotone := polynomial_eval_mono clauseBound hr
      have appendWidth := clause_width w
      have compare : fuel.length * (2 * clauseBound.eval (readClause w).2.length + 1) ≤
          fuel.length * (2 * clauseBound.eval w.length + 1) := Nat.mul_le_mul_left _ (by omega)
      refine ⟨h.1.trans hr, h.2.trans ?_⟩
      change (encodeList enc ((readClause w).1 :: cs)).length + _ ≤ (encodeList enc cs).length + _
      simp only [EncodedList.cons_length, Nat.add_mul, one_mul]
      omega

private noncomputable def foldBound : Polynomial ℕ :=
  X + X * (2 * clauseBound + 1)

private theorem fold_size (as : RSGRecognition.Word) (b : ParseState) (pre suf : RSGRecognition.Word)
    (parts : as = pre ++ suf) :
    (enc (pre.foldl step b)).length ≤ foldBound.eval (encodePair (encodeList encodeBool) enc (as, b)).length := by
  let N := (encodePair (encodeList encodeBool) enc (as, b)).length
  have pair_length (s : ParseState) : (enc s).length = 6 * s.1.length + 1 + (enc s.2).length := by
    change (encodePair (encodeList encodeBool) enc s).length = _
    simp only [encodePair_length, booleanList_encoding_length]
    omega
  have init : (enc b).length ≤ N := by
    simp only [N, encodePair_length]
    omega
  have width : b.1.length ≤ N := by rw [pair_length] at init; omega
  have fuel : pre.length ≤ N := by
    simp [N, encodePair_length, booleanList_encoding_length, parts]
    omega
  have h := fold_bounds pre b.1 b.2
  change (pre.foldl step b).1.length ≤ b.1.length ∧
    (enc (pre.foldl step b).2).length ≤ (enc b.2).length +
      pre.length * (2 * clauseBound.eval b.1.length + 1) at h
  have growth : (enc (pre.foldl step b)).length ≤ (enc b).length +
      pre.length * (2 * clauseBound.eval b.1.length + 1) := by
    rw [pair_length, pair_length]
    omega
  have compare := polynomial_eval_mono clauseBound width
  have product : pre.length * (2 * clauseBound.eval b.1.length + 1) ≤
      N * (2 * clauseBound.eval N + 1) := Nat.mul_le_mul fuel (by omega)
  change _ ≤ foldBound.eval N
  simp only [foldBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

@[fun_prop] private theorem fold_poly : Poly (fun x : RSGRecognition.Word × ParseState => x.1.foldl step x.2) :=
  ⟨step_poly.program.listFold false foldBound fold_size⟩

@[fun_prop] theorem parse_poly : Poly parse := by
  unfold parse
  have asInput : Poly (id : RSGRecognition.Word → RSGRecognition.Word) := Poly.identity
  have initial : Poly (fun _ : RSGRecognition.Word => ([] : Clauses)) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const (α := RSGRecognition.Word) (β := Clauses) []
  have run := fold_poly.comp (asInput.pair (asInput.pair initial))
  exact parser_reverse_poly.comp (Poly.snd.comp run)

@[fun_prop] private theorem renderLiteral_poly : Poly renderLiteral := by
  unfold renderLiteral
  fun_prop

@[fun_prop] private theorem renderClause_poly : Poly renderClause := by
  unfold renderClause
  fun_prop

@[fun_prop] private theorem renderFormula_poly : Poly renderFormula := by
  unfold renderFormula
  apply Poly.list_flatMap
  · exact renderClause_poly.comp Poly.snd
  · exact Poly.identity

private theorem wordEq (v : RSGRecognition.Word × RSGRecognition.Word) :
    (v.1 == v.2) = (decide (v.1.length = v.2.length) && (List.range v.1.length).all
      (fun i => v.1[i]?.getD false == v.2[i]?.getD false)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h, hh⟩
    apply List.ext_getElem h
    intro i h1 h2
    simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using hh i h1

@[fun_prop] private theorem wordEq_poly : Poly (fun v : RSGRecognition.Word × RSGRecognition.Word => v.1 == v.2) := by
  let left : (RSGRecognition.Word × RSGRecognition.Word) × ℕ → Bool :=
    fun x => x.1.1[x.2]?.getD false
  let right : (RSGRecognition.Word × RSGRecognition.Word) × ℕ → Bool :=
    fun x => x.1.2[x.2]?.getD false
  have leftTime : Poly left := Poly.list_getD_comp false (Poly.fst.comp Poly.fst) Poly.snd
  have rightTime : Poly right := Poly.list_getD_comp false (Poly.snd.comp Poly.fst) Poly.snd
  have tests := boolEq_poly.comp (leftTime.pair rightTime)
  have indices := Poly.list_indices.comp (Poly.fst : Poly (Prod.fst : RSGRecognition.Word × RSGRecognition.Word → _))
  have equalLength : Poly (fun v : RSGRecognition.Word × RSGRecognition.Word => decide (v.1.length = v.2.length)) :=
    Poly.nat_eq_comp (Poly.list_length.comp Poly.fst) (Poly.list_length.comp Poly.snd)
  have test : Poly (fun v : RSGRecognition.Word × RSGRecognition.Word =>
    decide (v.1.length = v.2.length) && (List.range v.1.length).all
      (fun i => v.1[i]?.getD false == v.2[i]?.getD false)) :=
    Poly.bool_and.comp (equalLength.pair (list_all_poly tests indices))
  exact ⟨test.program.congr _ (fun v => (wordEq v).symm)⟩

@[fun_prop] theorem canonical_poly : Poly canonical := by
  unfold canonical
  exact wordEq_poly.comp (Poly.pair (renderFormula_poly.comp parse_poly) Poly.identity)

end Runtime
end RSGPaper.VIGSATParser

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

def powerOfTwo (digits : List Bool) : ℕ := Word.value (digits.map (fun _ => false) ++ [true])

def boundedRange (fuel : List Bool) (n : ℕ) : List ℕ := (List.range fuel.length).take n

def scaleTwo : ℕ → List Bool → List Bool
  | 0, fuel => fuel
  | p + 1, fuel => let f := scaleTwo p fuel; f ++ f

@[fun_prop] theorem scaleTwo_poly (p : ℕ) : Poly (scaleTwo p) := by
  induction p with
  | zero => exact Poly.identity
  | succ p ih => exact Poly.list_append.comp (ih.pair ih)

end RSGPaper.EIGNumericRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.EIGRawCoefficients

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open EIGBinaryAddress
open EIGNumericRuntime
open EIGSiteChecks

open VIGSATParser (Clauses list_all_poly)
open scoped BigOperators

def xorSum (xs : List Bool) : Bool := xs.foldl (fun x y => x ^^ y) false

end RSGPaper.EIGRawCoefficients

end

section

set_option autoImplicit false

namespace RSGPaper.AffineSolver

open EIGAmbientLabel
open EIGLinearSystem
open EIGSiteChecks (toBool)
open OAI.MetricKMedian.Binary.Automatic

abbrev Word := List Bool

def unit (fuel : Word) (i : ℕ) : Word :=
  (List.range fuel.length).map fun j => decide (j = i)

end RSGPaper.AffineSolver

end

section

set_option autoImplicit false

namespace RSGPaper.BooleanMonomials

abbrev Bit := ZMod 2
abbrev Cube (k : ℕ) := Fin k → Bit
abbrev Coefficients (k : ℕ) := Finset (Fin k) → Bit

variable {k : ℕ}

def indicator (A : Finset (Fin k)) : Cube k := fun i => if i ∈ A then 1 else 0

def monomial (A : Finset (Fin k)) (x : Cube k) : Bit := ∏ i ∈ A, x i

theorem monomial_indicator (A B : Finset (Fin k)) :
    monomial A (indicator B) = if A ⊆ B then 1 else 0 := by
  classical
  by_cases subset : A ⊆ B
  · rw [if_pos subset]
    apply Finset.prod_eq_one
    intro i inside
    simp [indicator,subset inside]
  · rw [if_neg subset]
    obtain ⟨i,inside,outside⟩ := Finset.not_subset.mp subset
    apply Finset.prod_eq_zero inside
    simp [indicator,outside]

def eval (coeff : Coefficients k) (x : Cube k) : Bit :=
  ∑ A : Finset (Fin k), coeff A * monomial A x

theorem eval_indicator (coeff : Coefficients k) (B : Finset (Fin k)) :
    eval coeff (indicator B) = ∑ A ∈ B.powerset, coeff A := by
  classical
  have regions : (Finset.univ.filter fun A : Finset (Fin k) => A ⊆ B) = B.powerset := by
    ext A
    simp [Finset.mem_powerset]
  simp only [eval, monomial_indicator, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, regions]

def flip (j : Fin k) (x : Cube k) : Cube k := x + indicator {j}

theorem flip_other (j i : Fin k) (distinct : i ≠ j) (x : Cube k) : flip j x i = x i := by
  simp [flip, indicator, distinct]

theorem flip_here (j : Fin k) (x : Cube k) : flip j x j = x j + 1 := by
  simp [flip, indicator]

theorem monomial_erase (A : Finset (Fin k)) (j : Fin k) (inside : j ∈ A) (x : Cube k) :
    monomial A x = x j * monomial (A.erase j) x := by
  unfold monomial
  exact (Finset.mul_prod_erase A x inside).symm

theorem monomial_flip (A : Finset (Fin k)) (j : Fin k) (x : Cube k) :
    monomial A (flip j x) + monomial A x =
      if j ∈ A then monomial (A.erase j) x else 0 := by
  classical
  have twice : ∀ b : Bit, b + b = 0 := by decide
  by_cases inside : j ∈ A
  · rw [if_pos inside, monomial_erase A j inside, monomial_erase A j inside, flip_here]
    have same : monomial (A.erase j) (flip j x) = monomial (A.erase j) x := by
      unfold monomial
      apply Finset.prod_congr rfl
      intro i belongs
      exact flip_other j i (Finset.ne_of_mem_erase belongs) x
    rw [same]
    calc
      _ = (x j + x j) * monomial (A.erase j) x + monomial (A.erase j) x := by ring
      _ = _ := by rw [twice, zero_mul, zero_add]
  · rw [if_neg inside]
    have same : monomial A (flip j x) = monomial A x := by
      unfold monomial
      apply Finset.prod_congr rfl
      intro i belongs
      exact flip_other j i (fun h => inside (h ▸ belongs)) x
    rw [same, twice]

theorem eval_flip_formula (c : Coefficients k) (j : Fin k) (x : Cube k) :
    eval c (flip j x) + eval c x =
      ∑ A : Finset (Fin k), if j ∈ A then c A * monomial (A.erase j) x else 0 := by
  simp only [eval, ← Finset.sum_add_distrib, ← mul_add, monomial_flip, mul_ite, mul_zero]

def derivative (j : Fin k) (c : Coefficients k) : Coefficients k := fun A =>
  if j ∈ A then 0 else c (insert j A)

theorem derivative_eval (j : Fin k) (c : Coefficients k) (x : Cube k) :
    eval (derivative j c) x = eval c (flip j x) + eval c x := by
  classical
  rw [eval_flip_formula, ← Finset.sum_filter]
  have second : eval (derivative j c) x =
      ∑ T ∈ (Finset.univ.filter fun T : Finset (Fin k) => j ∉ T), c (insert j T) * monomial T x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    by_cases mem : j ∈ T <;> simp [derivative, mem]
  rw [second]
  symm
  refine Finset.sum_nbij' (fun A : Finset (Fin k) => A.erase j) (insert j) ?_ ?_ ?_ ?_ ?_
  · intro A _
    simp
  · intro A _
    simp
  · intro A h
    exact Finset.insert_erase ((Finset.mem_filter.mp h).2)
  · intro A h
    exact Finset.erase_insert ((Finset.mem_filter.mp h).2)
  · intro A h
    rw [Finset.insert_erase ((Finset.mem_filter.mp h).2)]

end RSGPaper.BooleanMonomials

end

section

set_option autoImplicit false

namespace RSGPaper.ChartNumericInput

open RSGRecognition
open EIGNumericRuntime
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_drop_poly)

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => read (chartInstanceWord G isAdj ch)

def vectorCode {s : ℕ} (v : Fin s → ZMod 2) : ℕ :=
  EIGBinaryAddress.number s (fun i => decide (v i = 1))

theorem vectorCode_lt {s : ℕ} (v : Fin s → ZMod 2) : vectorCode v < 2 ^ s :=
  EIGBinaryAddress.number_lt _ _

theorem vectorCode_injective (s : ℕ) : Function.Injective (@vectorCode s) := by
  intro v w h
  have value := EIGBinaryAddress.number_injective s h
  have inject : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b := by decide
  funext i
  exact inject _ _ (congrFun value i)

theorem vectorCode_zero (s : ℕ) : vectorCode (0 : Fin s → ZMod 2) = 0 := by
  simpa [vectorCode] using EIGBinaryAddress.number_false s

end Correct

end RSGPaper.ChartNumericInput

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalRigidity

open RSGRecognition

variable {t : ℕ}

def basisDir (j : Fin t) : Pos t := Pi.single j 1

theorem add_self (x : Pos t) : x + x = 0 := by
  have bit : ∀ b : ZMod 2, b + b = 0 := by decide
  exact funext fun j => bit (x j)

def overlap (S : Finset (Pos t)) (a : Pos t) : ℕ :=
  (S.filter (fun x => x + a ∈ S)).card

def IsolatedDirections (S : Finset (Pos t)) : Prop :=
  ∀ j a, overlap S a = overlap S (basisDir j) → a = basisDir j

end RSGPaper.ColorRemovalRigidity

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalGraph

open RSGRecognition
open ColorRemovalRigidity

structure Palette (U : Type) (c : ℕ) where
  color : U → U → Option (Fin c)
  symmetric : ∀ u v, color u v = color v u
  diagonal : ∀ u, color u u = none

abbrev Vertex (U : Type) (t : ℕ) := U × Bool × Pos t
abbrev Fiber (U : Type) := U × Bool

variable {U : Type} {c t : ℕ}

def fiber (x : Vertex U t) : Fiber U := (x.1,x.2.1)

def opposite (x : Vertex U t) : Fiber U := (x.1,!x.2.1)

def external (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y : Vertex U t) : Prop :=
  x.2.1 = y.2.1 ∧ ∃ i, B.color x.1 y.1 = some i ∧ x.2.2 + y.2.2 ∈ S i

def graph (B : Palette U c) (S : Fin c → Finset (Pos t)) : SimpleGraph (Vertex U t) where
  Adj x y := fiber y = opposite x ∨ external B S x y
  symm := ⟨by
    intro x y edge
    rcases edge with internal | outside
    · left
      have base : y.1 = x.1 := congrArg (fun f : Fiber U => f.1) internal
      have side : y.2.1 = (!x.2.1) := congrArg (fun f : Fiber U => f.2) internal
      refine Prod.ext base.symm ?_
      change x.2.1 = (!y.2.1)
      rw [side, Bool.not_not]
    · right
      rcases outside with ⟨same,i,col,labels⟩
      exact ⟨same.symm,i,(B.symmetric _ _).trans col,by rwa [add_comm]⟩⟩
  loopless := ⟨by
    intro x edge
    rcases edge with internal | outside
    · have impossible : x.2.1 = (!x.2.1) := congrArg (fun f : Fiber U => f.2) internal
      cases h : x.2.1 <;> simp [h] at impossible
    · rcases outside with ⟨_,i,h,_⟩
      rw [B.diagonal] at h
      contradiction⟩

variable [Fintype U]

end RSGPaper.ColorRemovalGraph

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalAutomorphisms

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} [Fintype U]
variable (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))

def baseGraph : SimpleGraph U where
  Adj u v := ∃ i, B.color u v = some i
  symm := ⟨by
    rintro u v ⟨i,edge⟩
    exact ⟨i,(B.symmetric v u).trans edge⟩⟩
  loopless := ⟨by
    rintro u ⟨i,edge⟩
    rw [B.diagonal] at edge
    cases edge⟩

end RSGPaper.ColorRemovalAutomorphisms

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalAction

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalRigidity
open ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}

def colored (B : Palette U c) : Subgroup (Equiv.Perm U) where
  carrier := {g | ∀ u v, B.color (g u) (g v) = B.color u v}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g allowedF allowedG u v
    exact (allowedF (g u) (g v)).trans (allowedG u v)
  inv_mem' := by
    intro f allowed u v
    have h := allowed (f.symm u) (f.symm v)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

theorem undoSide (s flipSide : Bool) : ((s ^^ flipSide) ^^ flipSide) = s := by
  cases s <;> cases flipSide <;> rfl

def action (π : Equiv.Perm U) (flipSide : Bool) (shift : Bool → Pos t) :
    Equiv.Perm (Vertex U t) where
  toFun x := (π x.1, x.2.1 ^^ flipSide, x.2.2 + shift x.2.1)
  invFun y := (π.symm y.1, y.2.1 ^^ flipSide, y.2.2 + shift (y.2.1 ^^ flipSide))
  left_inv x := by
    rcases x with ⟨u,s,x⟩
    change (π.symm (π u), (s ^^ flipSide) ^^ flipSide,
      x + shift s + shift ((s ^^ flipSide) ^^ flipSide)) = (u,s,x)
    rw [Equiv.symm_apply_apply, undoSide, add_assoc, add_self, add_zero]
  right_inv x := by
    rcases x with ⟨u,s,x⟩
    change (π (π.symm u), (s ^^ flipSide) ^^ flipSide,
      x + shift (s ^^ flipSide) + shift (s ^^ flipSide)) = (u,s,x)
    rw [Equiv.apply_symm_apply, undoSide, add_assoc, add_self, add_zero]

theorem action_parameters [Nonempty U] {π σ : Equiv.Perm U} {b c : Bool}
    {f g : Bool → Pos t} (equal : action π b f = action σ c g) :
    π = σ ∧ b = c ∧ f = g := by
  obtain ⟨root⟩ := (inferInstance : Nonempty U)
  have observations (u : U) (side : Bool) :
      (π u, side ^^ b, f side) = (σ u, side ^^ c, g side) := by
    have h := congrArg (fun p : Equiv.Perm (Vertex U t) => p (u,side,0)) equal
    simpa only [action, Equiv.coe_fn_mk, zero_add] using h
  refine ⟨Equiv.ext fun u => congrArg (fun x : Vertex U t => x.1) (observations u false), ?_, ?_⟩
  · have same := congrArg (fun x : Vertex U t => x.2.1) (observations root false)
    simpa using same
  · funext s
    exact congrArg (fun x : Vertex U t => x.2.2) (observations root s)

end RSGPaper.ColorRemovalAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace RSGPaper.ColorRemovalGroup

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalRigidity
open ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}

theorem action_one :
    action (1 : Equiv.Perm U) false (fun _ => (0 : Pos t)) = 1 := by
  apply Equiv.ext
  rintro ⟨u,s,x⟩
  change (u,s ^^ false,x+0) = (u,s,x)
  simp

theorem action_mul (π σ : Equiv.Perm U) (a b : Bool) (f g : Bool → Pos t) :
    action π a f * action σ b g = action (π*σ) (b ^^ a) (fun s => g s + f (s ^^ b)) := by
  apply Equiv.ext
  rintro ⟨u,s,x⟩
  change (π (σ u),(s ^^ b) ^^ a,(x+g s)+f (s ^^ b)) =
    (π (σ u),s ^^ (b ^^ a),x+(g s+f (s ^^ b)))
  rw [Bool.xor_assoc, add_assoc]

theorem action_inv (π : Equiv.Perm U) (a : Bool) (f : Bool → Pos t) :
    (action π a f)⁻¹ = action π⁻¹ a (fun s => f (s ^^ a)) := by
  apply Equiv.ext
  intro x
  rfl

structure SideAction (t : ℕ) where
  swap : Bool
  offset : Bool → Pos t

namespace SideAction

variable {t : ℕ}

def on (a : SideAction t) (π : Equiv.Perm U) : Equiv.Perm (Vertex U t) :=
  action π a.swap a.offset

private def identity : SideAction t := ⟨false,0⟩

 def compose (a b : SideAction t) : SideAction t :=
  ⟨b.swap ^^ a.swap, fun s => b.offset s + a.offset (s ^^ b.swap)⟩

private def inverse (a : SideAction t) : SideAction t := ⟨a.swap,fun s => a.offset (s ^^ a.swap)⟩

private theorem faithful : Function.Injective (fun a : SideAction t => a.on (1 : Equiv.Perm Unit)) := by
  rintro ⟨a,f⟩ ⟨b,g⟩ eq
  obtain ⟨_,rfl,rfl⟩ := action_parameters eq
  rfl

private theorem read_identity : identity.on (1 : Equiv.Perm U) = (1 : Equiv.Perm (Vertex U t)) :=
  action_one

private theorem read_compose (a b : SideAction t) (π σ : Equiv.Perm U) :
    (compose a b).on (π*σ) = a.on π * b.on σ := (action_mul π σ a.swap b.swap a.offset b.offset).symm

private theorem read_inverse (a : SideAction t) (π : Equiv.Perm U) :
    (inverse a).on π⁻¹ = (a.on π)⁻¹ := (action_inv π a.swap a.offset).symm

private theorem compose_unit (a b : SideAction t) :
    (compose a b).on (1 : Equiv.Perm Unit) = a.on 1 * b.on 1 := by
  simpa only [mul_one] using read_compose a b (1 : Equiv.Perm Unit) 1

private theorem inverse_unit (a : SideAction t) :
    (inverse a).on (1 : Equiv.Perm Unit) = (a.on 1)⁻¹ := by
  simpa only [inv_one] using read_inverse a (1 : Equiv.Perm Unit)

instance : Group (SideAction t) where
  one := identity
  mul := compose
  inv := inverse
  mul_assoc a b c := faithful (by
    change (compose (compose a b) c).on (1 : Equiv.Perm Unit) = (compose a (compose b c)).on 1
    simp only [compose_unit, mul_assoc])
  one_mul a := faithful (by
    change (compose identity a).on (1 : Equiv.Perm Unit) = a.on 1
    simp only [compose_unit, read_identity, one_mul])
  mul_one a := faithful (by
    change (compose a identity).on (1 : Equiv.Perm Unit) = a.on 1
    simp only [compose_unit, read_identity, mul_one])
  inv_mul_cancel a := faithful (by
    change (compose (inverse a) a).on (1 : Equiv.Perm Unit) = identity.on 1
    simp only [compose_unit, inverse_unit, read_identity, inv_mul_cancel])

@[simp] theorem one_on : (1 : SideAction t).on (1 : Equiv.Perm U) = 1 :=
  read_identity

theorem mul_on (a b : SideAction t) (π σ : Equiv.Perm U) :
    (a*b).on (π*σ) = a.on π * b.on σ := read_compose a b π σ

def coordinates : SideAction t ≃ Bool × (Bool → Pos t) where
  toFun a := (a.swap,a.offset)
  invFun a := ⟨a.1,a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (SideAction t) := Fintype.ofEquiv _ coordinates.symm

end SideAction

section Full

open ColorRemovalRigidity

variable [Fintype U] (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
variable (zero : ∀ i, 0 ∈ S i) (distinct : Function.Injective (fun i : Fin c => (S i).card))
variable (isolated : ∀ i, IsolatedDirections (S i))
variable (period : ∀ i a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a = 0)
variable (connected : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)

end Full

end RSGPaper.ColorRemovalGroup

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.ColorRemovalNumeric

open RSGRecognition
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic

open VIGSATParser (list_all_poly)

abbrev Data := List ℕ × List ℕ × List ℕ

abbrev Input := Word × Data

def absent (value : ℕ) (excluded : List ℕ) : Bool :=
  excluded.all (fun z => !decide (value = z))

def avoids (a : ℕ) (placed excluded : List ℕ) : Bool :=
  placed.all (fun p => absent (a ^^^ p) excluded)

def admissible (data : Data) (a : ℕ) : Bool :=
  data.1.all (fun o => avoids (a ^^^ o) data.2.1 data.2.2)

def anchor (x : Input) : ℕ :=
  (List.range x.1.length).findIdx (admissible x.2)

variable {t : ℕ}

end RSGPaper.ColorRemovalNumeric

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.ColorRemovalNumericStep

open RSGRecognition
open ChartNumericInput
open ColorRemovalNumeric
open OAI.MetricKMedian.Binary.Automatic

def sums (placed : List ℕ) : List ℕ :=
  (placed.product placed).map (fun p => p.1 ^^^ p.2)

def excluded (basis placed : List ℕ) : List ℕ := 0 :: (sums placed ++ basis)

def added (a : ℕ) (offsets : List ℕ) : List ℕ :=
  offsets.map (fun o => a ^^^ o)

abbrev Input := Word × List ℕ × List ℕ × List ℕ

def plant (x : Input) : List ℕ :=
  let (fuel,basis,placed,offsets) := x
  let a := anchor (fuel,offsets,placed,excluded basis placed)
  placed ++ added a offsets

variable {t : ℕ}

end RSGPaper.ColorRemovalNumericStep

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.ColorRemovalNumericFold

open RSGRecognition
open ChartNumericInput
open ColorRemovalNumeric
open ColorRemovalNumericStep
open ColorRemovalRigidity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev StepCode := Bool × ℕ
abbrev Step := Word × StepCode
abbrev State := List ℕ × List ℕ

def offsets (step : StepCode) : List ℕ := if step.1 then [0,step.2] else [0]

def advance (input : State × Step) : State :=
  let (state,step) := input
  (state.1,ColorRemovalNumericStep.plant (step.1,state.1,state.2,offsets step.2))

def run (fuel : Word) (basis start : List ℕ) (plan : List StepCode) : List ℕ :=
  ((plan.map fun entry => (fuel,entry)).foldl (fun state step => advance (state,step)) (basis,start)).2

variable {t : ℕ}

def encodeStep : Option (Fin t) → StepCode
  | none => (false,0)
  | some i => (true,vectorCode (basisDir i))

end RSGPaper.ColorRemovalNumericFold

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.ColorRemovalPalette

open RSGRecognition
open ColorRemovalRigidity

variable {t : ℕ}

def pairs (indices : List (Fin t)) : List (Option (Fin t)) :=
  indices.flatMap fun i => List.replicate (i.val+3) (some i)

end RSGPaper.ColorRemovalPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.ColorRemovalNumericPalette

open RSGRecognition
open ChartNumericInput
open ColorRemovalNumeric
open ColorRemovalNumericFold
open ColorRemovalPalette
open ColorRemovalRigidity

variable {t : ℕ}

def baseLabels (fuel : Word) (basis : List ℕ) (t : ℕ) : List ℕ :=
  run fuel basis [0] ((pairs (List.finRange t)).map encodeStep)

def binLabels (fuel : Word) (basis base : List ℕ) (i : ℕ) : List ℕ :=
  run fuel basis base (List.replicate (i+1) (false,0))

def decoded (t : ℕ) (numbers : List ℕ) : Finset (Pos t) :=
  Finset.univ.filter fun p => vectorCode p ∈ numbers

end RSGPaper.ColorRemovalNumericPalette

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalWordPlan

open RSGRecognition
open ChartNumericInput
open ColorRemovalNumeric
open ColorRemovalNumericPalette
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

def basisCodes (t : ℕ) : List ℕ := (List.finRange t).map fun i => vectorCode (basisDir i)

def bins (fuel : Word) (t : ℕ) : ℕ → List ℕ :=
  let basis := basisCodes t
  binLabels fuel basis (baseLabels fuel basis t)

def plants (fuel : Word) (t c : ℕ) (i : Fin c) : Finset (Pos t) := decoded t (bins fuel t i.val)

variable {U : Type} {c t : ℕ}

def adjacent (B : Palette U c) (equal : U → U → Bool) (bins : Fin c → List ℕ)
    (x y : Vertex U t) : Bool :=
  (equal x.1 y.1 && decide (x.2.1 ≠ y.2.1)) ||
    (decide (x.2.1 = y.2.1) && (B.color x.1 y.1).any
      (fun i => (bins i).contains (vectorCode (x.2.2+y.2.2))))

theorem adjacent_correct (B : Palette U c) (equal : U → U → Bool) (bins : Fin c → List ℕ)
    (exactEq : ∀ x y, equal x y = true ↔ x=y) (x y : Vertex U t) :
    adjacent B equal bins x y = true ↔ (graph B (fun i => decoded t (bins i))).Adj x y := by
  have distinct : x.2.1 ≠ y.2.1 ↔ y.2.1 = !x.2.1 := by
    cases x.2.1 <;> cases y.2.1 <;> decide
  have inside : equal x.1 y.1 = true ∧ x.2.1 ≠ y.2.1 ↔ fiber y = opposite x := by
    rw [exactEq,distinct]
    change x.1 = y.1 ∧ y.2.1 = !x.2.1 ↔ (y.1,y.2.1) = (x.1,!x.2.1)
    exact ⟨fun ⟨eq,side⟩ => Prod.ext eq.symm side,fun pair =>
      ⟨(congrArg Prod.fst pair).symm,congrArg Prod.snd pair⟩⟩
  have outside : (B.color x.1 y.1).any (fun i => (bins i).contains (vectorCode (x.2.2+y.2.2))) = true ↔
      ∃ i, B.color x.1 y.1 = some i ∧ x.2.2+y.2.2 ∈ decoded t (bins i) := by
    cases h : B.color x.1 y.1 <;> simp [h,decoded]
  unfold adjacent
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,inside,outside] <;> rfl

end RSGPaper.ColorRemovalWordPlan

end

section

set_option autoImplicit false

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def dot (u v : Cube k) : Bit := ∑ i : Fin k, u i * v i

def direction (a : Cube k) (f : Cube k → Bit) (x : Cube k) : Bit := f (x+a) + f x

def scalar (a : Cube k) (f : Cube k → Cube k) (x : Cube k) : Bit :=
  dot a (f (x+a) + f x)

def coordinate (f : Cube k → Cube k) (j : Fin k) : Cube k → Bit := fun x => f x j

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

abbrev e (i : Fin k) : Cube k := indicator {i}

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def gradient (c : Coefficients k) (x : Cube k) : Cube k :=
  fun i => eval (derivative i c) x

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def dotLinear (a : Cube k) : Cube k →ₗ[Bit] Bit :=
  ∑ i, a i • LinearMap.proj i

theorem dotLinear_read (a b : Cube k) : dotLinear a b = dot a b := by
  simp [dotLinear, dot, LinearMap.sum_apply, smul_eq_mul]

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace RSGPaper.QuarticCayley

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalAction

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable {c : ℕ}

theorem double (x : V) : x+x = 0 := by
  calc
    _ = ((1 : ZMod 2)+1) • x := by rw [add_smul,one_smul]
    _ = 0 := by rw [show (1 : ZMod 2)+1 = 0 by decide,zero_smul]

theorem cancel_twice (a x : V) : a+(a+x) = x := by rw [← add_assoc,double,zero_add]

def palette (classify : V → Option (Fin c)) (loopless : classify 0 = none) : Palette V c where
  color x y := classify (x+y)
  symmetric x y := congrArg classify (add_comm x y)
  diagonal x := (congrArg classify (double x)).trans loopless

def translation (a : V) : Equiv.Perm V where
  toFun x := a+x
  invFun x := a+x
  left_inv := cancel_twice a
  right_inv := cancel_twice a

end RSGPaper.QuarticCayley

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticDirectionSpan

open BooleanMonomials
open CubicGauge

abbrev Position (m : ℕ) := Cube m × Cube m × Bit

variable {m : ℕ}

def geometry : Set (Position m) := {p | p.2.2 = 1 ∧ dot p.1 p.2.1 = 1}

end RSGPaper.QuarticDirectionSpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem dot_swap (u v : Cube m) : dot u v = dot v u := by
  simp only [dot]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dot_right_add (u v z : Cube m) : dot u (v+z) = dot u v+dot u z := by
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem dot_left_add (u v z : Cube m) : dot (u+v) z = dot u z+dot v z := by
  rw [dot_swap (u+v),dot_right_add,dot_swap z u,dot_swap z v]

theorem dot_right_smul (u v : Cube m) (w : Bit) : dot u (w•v) = w*dot u v := by
  have scalar : ∀ w : Bit, w = 0 ∨ w = 1 := by decide
  rcases scalar w with rfl | rfl
  · simp [dot]
  · simp

def pairing (a b : Position m) : Bit :=
  dot a.1 b.1 + dot a.2.1 b.2.1 + a.2.2 * b.2.2

def quadratic (a : Position m) : Position m :=
  (a.2.2 • a.2.1, a.2.2 • a.1, dot a.1 a.2.1)

def polar (a b : Position m) : Position m :=
  (a.2.2 • b.2.1 + b.2.2 • a.2.1,
    a.2.2 • b.1 + b.2.2 • a.1,
    dot a.1 b.2.1 + dot b.1 a.2.1)

private theorem distribute_quadratic {A : Type} [AddCommGroup A] [Module Bit A] (x y : A) (s t : Bit) :
    (s+t) • (x+y) + s•x + t•y = s•y + t•x := by
  rw [add_smul,smul_add,smul_add]
  calc
    _ = s•y+t•x+(s•x+s•x)+(t•y+t•y) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero]

theorem polar_eq (a b : Position m) : quadratic (a+b) + quadratic a + quadratic b = polar a b := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change ((s+t)•(v+y)+s•v+t•y, (s+t)•(u+x)+s•u+t•x,
    dot (u+x) (v+y)+dot u v+dot x y) = (s•y+t•v,s•x+t•u,dot u y+dot x v)
  rw [distribute_quadratic,distribute_quadratic,dot_left_add,dot_right_add,dot_right_add]
  have repeats : ∀ z : Bit, z+z=0 := by decide
  have last : dot u v + dot u y + (dot x v + dot x y) + dot u v + dot x y =
      dot u y + dot x v := by
    calc
      _ = dot u y+dot x v+(dot u v+dot u v)+(dot x y+dot x y) := by abel
      _ = _ := by rw [repeats,repeats,add_zero,add_zero]
  rw [last]

def profile (M : Cube m →ₗ[Bit] Cube m) (a : Position m) : Position m :=
  quadratic a + (M a.2.1,M a.1,0)

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticGuardRows

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

variable {m : ℕ}

def firstPolarMap (a : Position m) : Position m →ₗ[Bit] Position m where
  toFun := polar a
  map_add' b c := by
    change
      (a.2.2 • (b.2.1+c.2.1) + (b.2.2+c.2.2) • a.2.1,
        a.2.2 • (b.1+c.1) + (b.2.2+c.2.2) • a.1,
        CubicGauge.dot a.1 (b.2.1+c.2.1) + CubicGauge.dot (b.1+c.1) a.2.1) = _
    rw [dot_right_add,dot_left_add]
    simp only [smul_add,add_smul,polar,Prod.mk_add_mk,Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel⟩
  map_smul' z b := by
    have cases : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
    rcases cases z with rfl | rfl <;> simp [polar,CubicGauge.dot]

def swapClear : Position m →ₗ[Bit] Position m where
  toFun x := (x.2.1,x.1,0)
  map_add' x y := by
    change (x.2.1+y.2.1,x.1+y.1,(0 : Bit)) = (x.2.1+y.2.1,x.1+y.1,(0 : Bit)+0)
    rw [add_zero]
  map_smul' t x := by
    change (t•x.2.1,t•x.1,(0 : Bit)) = (t•x.2.1,t•x.1,t•(0 : Bit))
    rw [smul_zero]

def explicitRow (θ : Position m →ₗ[Bit] Bit) : Position m →ₗ[Bit] Bit := θ.comp swapClear

end RSGPaper.QuarticGuardRows

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticJointGuards

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

def delta (a : A) (f : A → B) (x : A) : B := f (x+a) + f x

variable {m : ℕ}

end RSGPaper.QuarticJointGuards

end


