-- Prove2me | Definitions.hex_8a.hex_88.Def_ALMC_001
-- name    : ALMC_001
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:25:54.411054+00:00
-- url     : https://prove2.me/theorems/8a88620d-dee2-59a9-a399-cccea3c63468
-- title:
--   Almost-linear modular composition library, part 001
-- statement:
--   Part `ALMC_001` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Lifting`, `Solutions.DF.Circuit`, `Solutions.DF.Polynomial.Schoolbook`, `Solutions.DF.Polynomial.Encoding`, `Solutions.DF.Newton`, `Solutions.DF.Constants`, `Solutions.DF.Polynomial.VectorResize`, `Solutions.DF.Polynomial.VectorReverse`, `Solutions.DF.Polynomial.MonicEncodingCircuit`, `Solutions.DF.Polynomial.VectorEvaluation`, `Solutions.DF.Fourier.Scatter`, `Solutions.DF.Fourier.Basic`, `Solutions.DF.Fourier.Radix`, `Solutions.DF.Polynomial.FullMultiplication`, `Solutions.DF.Fourier.Polynomial`, `Solutions.DF.Fourier.FiniteTransform`, `Solutions.DF.Fourier.CoefficientSplit`, `Solutions.DF.Fourier.CyclicCircuits`, `Solutions.DF.Fourier.Cyclotomic`, `Solutions.DF.Fourier.CyclicRepresentation`, `Solutions.DF.Fourier.CoefficientRecombine`, `Solutions.DF.Fourier.CyclicRadix`, `Solutions.DF.Fourier.CyclicProduct`, `Solutions.DF.Fourier.CyclicSchoolbook`, `Solutions.DF.Fourier.CyclicProductPolynomial`, `Solutions.DF.Fourier.ExtensionProduct`, `Solutions.DF.Fourier.BlockReductionCircuit`, `Solutions.DF.Fourier.BlockPadding`, `Solutions.DF.Fourier.BlockReduction`, `Solutions.DF.Fourier.CyclotomicTower`, `Solutions.DF.Fourier.CyclotomicSplitMap`, `Solutions.DF.Fourier.CyclotomicMultiplier`, `Solutions.DF.Fourier.CyclicProductResources`, `Solutions.DF.Circuit.Evaluation`, `Solutions.DF.Fourier.TwoBlockEvaluation` in dependency order, each wrapped in its own section; it imports only Mathlib and platform definitions.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Init.Data.Vector.OfFn
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.CharP.Algebra

section
namespace DivisionFree.Lifting
open Matrix
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
theorem isUnit_one_add_smul (t : R) (A : Matrix ι ι R) (L : ℕ) (ht : t ^ L = 0) :
    IsUnit (1 + t • A) := by
  apply IsNilpotent.isUnit_one_add
  refine ⟨L, ?_⟩
  rw [smul_pow, ht, zero_smul]
omit [DecidableEq ι] in
theorem hensel_correction (G : Matrix ι ι R) (b x₀ x₁ r ε : ι → R)
    (t : R) (q h : ℕ) (hh : h ≤ q) (ht : t ^ q = 0)
    (hresidual : b - G *ᵥ x₀ = t ^ h • r)
    (hcorrection : G *ᵥ x₁ = r + t ^ (q - h) • ε) :
    G *ᵥ (x₀ + t ^ h • x₁) = b := by
  rw [mulVec_add, mulVec_smul, hcorrection, smul_add, smul_smul,
    ← pow_add, Nat.add_sub_of_le hh, ht, zero_smul, add_zero, ← hresidual]
  exact add_sub_cancel _ _
theorem linear_solution_unique (G : Matrix ι ι R) (hG : IsUnit G)
    (x y b : ι → R) (hx : G *ᵥ x = b) (hy : G *ᵥ y = b) : x = y := by
  exact mulVec_injective_of_isUnit hG (hx.trans hy.symm)
theorem isUnit_add_smul (H A : Matrix ι ι R) (hH : IsUnit H)
    (t : R) (L : ℕ) (ht : t ^ L = 0) : IsUnit (H + t • A) := by
  obtain ⟨U, rfl⟩ := hH
  have h := U.isUnit.mul (isUnit_one_add_smul t ((↑U⁻¹ : Matrix ι ι R) * A) L ht)
  convert h using 1
  simp [mul_add, ← mul_assoc]
end DivisionFree.Lifting
end
section
namespace DivisionFree
open scoped BigOperators
inductive Circuit : Type → Type → Type 1 where
  | wire {I O : Type} (select : O → I) : Circuit I O
  | zero {I O : Type} : Circuit I O
  | integer {I O : Type} (value : ℤ) : Circuit I O
  | add : Circuit Bool PUnit
  | neg : Circuit PUnit PUnit
  | mul : Circuit Bool PUnit
  | comp {I J O : Type} [Fintype J] (first : Circuit I J)
      (second : Circuit J O) : Circuit I O
  | pair {I O P : Type} (left : Circuit I O) (right : Circuit I P) :
      Circuit I (O ⊕ P)
  | bundle {I J O : Type} [Fintype J] (branches : J → Circuit I O) :
      Circuit I (J × O)
noncomputable def materialize {I : Type} {α : Type*} [Fintype I]
    (f : I → α) : I → α :=
  let values := Vector.ofFn (fun j => f ((Fintype.equivFin I).symm j))
  fun i => values[((Fintype.equivFin I) i).val]
@[simp] theorem materialize_apply {I : Type} {α : Type*} [Fintype I]
    (f : I → α) (i : I) : materialize f i = f i := by
  simp [materialize]
@[simp] theorem materialize_eq {I : Type} {α : Type*} [Fintype I]
    (f : I → α) : materialize f = f := funext (materialize_apply f)
namespace Circuit
variable {R : Type*} [Ring R]
noncomputable def eval : {I O : Type} → Circuit I O → (I → R) → O → R
  | _, _, .wire select, input => fun o => input (select o)
  | _, _, .zero, _ => fun _ => 0
  | _, _, .integer z, _ => fun _ => (z : R)
  | _, _, .add, input =>
      let value := input false + input true
      fun _ => value
  | _, _, .neg, input =>
      let value := -input PUnit.unit
      fun _ => value
  | _, _, .mul, input =>
      let value := input false * input true
      fun _ => value
  | _, _, @Circuit.comp _ J _ inst first second, input =>
      letI := inst
      let middle := materialize (I := J) (eval first input)
      eval second middle
  | _, _, .pair left right, input =>
      let leftValue := eval left input
      let rightValue := eval right input
      Sum.elim leftValue rightValue
  | _, _, @Circuit.bundle _ J _ inst branches, input =>
      letI := inst
      let outputs := materialize (fun j : J => eval (branches j) input)
      fun p => outputs p.1 p.2
def additions : {I O : Type} → Circuit I O → ℕ
  | _, _, .wire _ => 0
  | _, _, .zero => 0
  | _, _, .integer _ => 0
  | _, _, .add => 1
  | _, _, .neg => 0
  | _, _, .mul => 0
  | _, _, @Circuit.comp _ _ _ _ first second => additions first + additions second
  | _, _, .pair left right => additions left + additions right
  | _, _, @Circuit.bundle _ J _ inst branches =>
      letI := inst
      ∑ j : J, additions (branches j)
def negations : {I O : Type} → Circuit I O → ℕ
  | _, _, .wire _ => 0
  | _, _, .zero => 0
  | _, _, .integer _ => 0
  | _, _, .add => 0
  | _, _, .neg => 1
  | _, _, .mul => 0
  | _, _, @Circuit.comp _ _ _ _ first second => negations first + negations second
  | _, _, .pair left right => negations left + negations right
  | _, _, @Circuit.bundle _ J _ inst branches =>
      letI := inst
      ∑ j : J, negations (branches j)
def multiplications : {I O : Type} → Circuit I O → ℕ
  | _, _, .wire _ => 0
  | _, _, .zero => 0
  | _, _, .integer _ => 0
  | _, _, .add => 0
  | _, _, .neg => 0
  | _, _, .mul => 1
  | _, _, @Circuit.comp _ _ _ _ first second => multiplications first + multiplications second
  | _, _, .pair left right => multiplications left + multiplications right
  | _, _, @Circuit.bundle _ J _ inst branches =>
      letI := inst
      ∑ j : J, multiplications (branches j)
def cost {I O : Type} (program : Circuit I O) : ℕ :=
  program.additions + program.negations + program.multiplications
@[simp] theorem eval_wire {I O : Type} (select : O → I) (input : I → R) (o : O) :
    (wire select).eval input o = input (select o) := rfl
@[simp] theorem eval_zero {I O : Type} (input : I → R) (o : O) :
    (zero : Circuit I O).eval input o = 0 := rfl
@[simp] theorem eval_integer {I O : Type} (z : ℤ) (input : I → R) (o : O) :
    (integer z).eval input o = (z : R) := rfl
@[simp] theorem eval_add (input : Bool → R) (o : PUnit) :
    add.eval input o = input false + input true := rfl
@[simp] theorem eval_neg (input : PUnit → R) (o : PUnit) :
    neg.eval input o = -input PUnit.unit := rfl
@[simp] theorem eval_mul (input : Bool → R) (o : PUnit) :
    mul.eval input o = input false * input true := rfl
@[simp] theorem eval_comp {I J O : Type} [Fintype J]
    (first : Circuit I J) (second : Circuit J O) (input : I → R) (o : O) :
    (comp first second).eval input o = second.eval (first.eval input) o := by
  simp [eval]
@[simp] theorem eval_pair_inl {I O P : Type} (left : Circuit I O)
    (right : Circuit I P) (input : I → R) (o : O) :
    (pair left right).eval input (.inl o) = left.eval input o := rfl
@[simp] theorem eval_pair_inr {I O P : Type} (left : Circuit I O)
    (right : Circuit I P) (input : I → R) (p : P) :
    (pair left right).eval input (.inr p) = right.eval input p := rfl
@[simp] theorem eval_bundle {I J O : Type} [Fintype J]
    (branches : J → Circuit I O) (input : I → R) (p : J × O) :
    (bundle branches).eval input p = (branches p.1).eval input p.2 := by
  simp [eval]
@[simp] theorem wire_cost {I O : Type} (select : O → I) :
    (wire select).cost = 0 := rfl
@[simp] theorem zero_cost {I O : Type} : (zero : Circuit I O).cost = 0 := rfl
@[simp] theorem integer_cost {I O : Type} (z : ℤ) :
    (integer z : Circuit I O).cost = 0 := rfl
@[simp] theorem add_cost : add.cost = 1 := rfl
@[simp] theorem neg_cost : neg.cost = 1 := rfl
@[simp] theorem mul_cost : mul.cost = 1 := rfl
@[simp] theorem comp_cost {I J O : Type} [Fintype J]
    (first : Circuit I J) (second : Circuit J O) :
    (comp first second).cost = first.cost + second.cost := by
  simp only [cost, additions, negations, multiplications]
  omega
@[simp] theorem pair_cost {I O P : Type} (left : Circuit I O) (right : Circuit I P) :
    (pair left right).cost = left.cost + right.cost := by
  simp only [cost, additions, negations, multiplications]
  omega
@[simp] theorem bundle_cost {I J O : Type} [Fintype J]
    (branches : J → Circuit I O) : (bundle branches).cost = ∑ j, (branches j).cost := by
  simp only [cost, additions, negations, multiplications, Finset.sum_add_distrib]
@[simp] theorem wire_multiplications {I O : Type} (select : O → I) :
    (wire select).multiplications = 0 := rfl
@[simp] theorem zero_multiplications {I O : Type} :
    (zero : Circuit I O).multiplications = 0 := rfl
@[simp] theorem integer_multiplications {I O : Type} (z : ℤ) :
    (integer z : Circuit I O).multiplications = 0 := rfl
@[simp] theorem add_multiplications : add.multiplications = 0 := rfl
@[simp] theorem neg_multiplications : neg.multiplications = 0 := rfl
@[simp] theorem mul_multiplications : mul.multiplications = 1 := rfl
@[simp] theorem comp_multiplications {I J O : Type} [Fintype J]
    (first : Circuit I J) (second : Circuit J O) :
    (comp first second).multiplications = first.multiplications + second.multiplications := rfl
@[simp] theorem pair_multiplications {I O P : Type}
    (left : Circuit I O) (right : Circuit I P) :
    (pair left right).multiplications = left.multiplications + right.multiplications := rfl
@[simp] theorem bundle_multiplications {I J O : Type} [Fintype J]
    (branches : J → Circuit I O) :
    (bundle branches).multiplications = ∑ j, (branches j).multiplications := rfl
def sum {I : Type} (left right : Circuit I PUnit) : Circuit I PUnit :=
  comp (pair left right)
    (comp (wire (fun b : Bool => if b then Sum.inr PUnit.unit else Sum.inl PUnit.unit)) add)
def negative {I : Type} (program : Circuit I PUnit) : Circuit I PUnit :=
  comp program neg
@[simp] theorem eval_sum {I : Type} (left right : Circuit I PUnit)
    (input : I → R) (o : PUnit) :
    (sum left right).eval input o = left.eval input PUnit.unit + right.eval input PUnit.unit := by
  simp [sum]
@[simp] theorem eval_negative {I : Type} (program : Circuit I PUnit)
    (input : I → R) (o : PUnit) :
    (negative program).eval input o = -program.eval input PUnit.unit := by
  simp [negative]
@[simp] theorem sum_cost {I : Type} (left right : Circuit I PUnit) :
    (sum left right).cost = left.cost + right.cost + 1 := by simp [sum]
@[simp] theorem negative_cost {I : Type} (program : Circuit I PUnit) :
    (negative program).cost = program.cost + 1 := by simp [negative]
@[simp] theorem sum_multiplications {I : Type} (left right : Circuit I PUnit) :
    (sum left right).multiplications = left.multiplications + right.multiplications := by
  simp [sum, multiplications]
@[simp] theorem negative_multiplications {I : Type} (program : Circuit I PUnit) :
    (negative program).multiplications = program.multiplications := by
  simp [negative, multiplications]
end Circuit
def nscale {I : Type} (i : I) : ℕ → Circuit I PUnit
  | 0 => .zero
  | n + 1 => Circuit.sum (nscale i n) (.wire (fun _ => i))
@[simp] theorem nscale_eval {I : Type} {R : Type*} [Ring R]
    (i : I) (n : ℕ) (input : I → R) (o : PUnit) :
    (nscale i n).eval input o = n • input i := by
  induction n with
  | zero => simp [nscale]
  | succ n ih => simp [nscale, ih, add_mul]
@[simp] theorem nscale_cost {I : Type} (i : I) (n : ℕ) : (nscale i n).cost = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nscale, ih]
@[simp] theorem nscale_multiplications {I : Type} (i : I) (n : ℕ) :
    (nscale i n).multiplications = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nscale, ih, Circuit.multiplications]
def zscale {I : Type} (i : I) : ℤ → Circuit I PUnit
  | .ofNat n => nscale i n
  | .negSucc n => Circuit.negative (nscale i (n + 1))
@[simp] theorem zscale_eval {I : Type} {R : Type*} [Ring R]
    (i : I) (n : ℤ) (input : I → R) (o : PUnit) :
    (zscale i n).eval input o = n • input i := by
  cases n with
  | ofNat n => simp [zscale]
  | negSucc n => simp [zscale]; noncomm_ring
theorem zscale_cost_le {I : Type} (i : I) (n : ℤ) :
    (zscale i n).cost ≤ n.natAbs + 1 := by
  cases n <;> simp [zscale]
@[simp] theorem zscale_multiplications {I : Type} (i : I) (n : ℤ) :
    (zscale i n).multiplications = 0 := by
  cases n <;> simp [zscale]
def linearCombinationList {I : Type} (coeff : I → ℤ) : List I → Circuit I PUnit
  | [] => .zero
  | i :: is => Circuit.sum (zscale i (coeff i)) (linearCombinationList coeff is)
@[simp] theorem linearCombinationList_eval {I : Type} {R : Type*} [Ring R]
    (coeff : I → ℤ) (is : List I) (input : I → R) (o : PUnit) :
    (linearCombinationList coeff is).eval input o =
      (is.map fun i => coeff i • input i).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [linearCombinationList, ih]
theorem linearCombinationList_cost_le {I : Type}
    (coeff : I → ℤ) (is : List I) :
    (linearCombinationList coeff is).cost ≤
      (is.map fun i => (coeff i).natAbs + 2).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [linearCombinationList, Circuit.sum_cost, List.map_cons, List.sum_cons]
    have hi := zscale_cost_le i (coeff i)
    omega
@[simp] theorem linearCombinationList_multiplications {I : Type}
    (coeff : I → ℤ) (is : List I) :
    (linearCombinationList coeff is).multiplications = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [linearCombinationList, ih]
noncomputable def linearCombination {I : Type} [Fintype I]
    (coeff : I → ℤ) : Circuit I PUnit :=
  linearCombinationList coeff Finset.univ.toList
@[simp] theorem linearCombination_eval {I : Type} {R : Type*} [Ring R]
    [Fintype I] (coeff : I → ℤ) (input : I → R) (o : PUnit) :
    (linearCombination coeff).eval input o = ∑ i, coeff i • input i := by
  classical
  simp [linearCombination]
theorem linearCombination_cost_le {I : Type} [Fintype I] (coeff : I → ℤ) :
    (linearCombination coeff).cost ≤ ∑ i, ((coeff i).natAbs + 2) := by
  classical
  simpa [linearCombination] using linearCombinationList_cost_le coeff Finset.univ.toList
@[simp] theorem linearCombination_multiplications {I : Type} [Fintype I]
    (coeff : I → ℤ) : (linearCombination coeff).multiplications = 0 := by
  simp [linearCombination]
end DivisionFree
end
section
namespace DivisionFree
open scoped BigOperators
namespace Circuit
def sumList {I : Type} : List (Circuit I PUnit) → Circuit I PUnit
  | [] => .zero
  | p :: ps => sum p (sumList ps)
theorem sumList_eval {I : Type} {R : Type*} [Ring R]
    (ps : List (Circuit I PUnit)) (x : I → R) :
    (sumList ps).eval x PUnit.unit = (ps.map (fun p => p.eval x PUnit.unit)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sumList, ih]
theorem sumList_cost {I : Type} (ps : List (Circuit I PUnit)) :
    (sumList ps).cost = (ps.map Circuit.cost).sum + ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sumList, ih]; omega
end Circuit
namespace PolynomialArithmetic
universe u
noncomputable def vectorPolynomial {R : Type*} [Semiring R]
    (n : ℕ) (x : Fin n → R) : Polynomial R := by
  classical
  exact Polynomial.ofFn n x
def coefficientTerm (n : ℕ) (j : Fin n) (i : Fin (j.val + 1)) :
    Circuit (Bool × Fin n) PUnit :=
  .comp (.wire (fun b : Bool => if b then
      (true, ⟨j.val - i.val, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)
    else (false, ⟨i.val, lt_of_lt_of_le i.isLt j.isLt⟩))) .mul
def coefficientCircuit (n : ℕ) (j : Fin n) : Circuit (Bool × Fin n) PUnit :=
  Circuit.sumList (List.ofFn (coefficientTerm n j))
def schoolbook (n : ℕ) : Circuit (Bool × Fin n) (Fin n) :=
  .comp (.bundle (coefficientCircuit n)) (.wire (fun j => (j, PUnit.unit)))
@[simp] theorem coefficientTerm_cost (n : ℕ) (j : Fin n) (i : Fin (j.val + 1)) :
    (coefficientTerm n j i).cost = 1 := by simp [coefficientTerm]
theorem coefficientCircuit_cost (n : ℕ) (j : Fin n) :
    (coefficientCircuit n j).cost = 2 * (j.val + 1) := by
  simp [coefficientCircuit, Circuit.sumList_cost, List.map_ofFn, List.sum_ofFn]
  omega
theorem schoolbook_cost_exact (n : ℕ) : (schoolbook n).cost = n * (n + 1) := by
  simp only [schoolbook, Circuit.comp_cost, Circuit.bundle_cost, Circuit.wire_cost,
    Nat.add_zero, coefficientCircuit_cost]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring
theorem schoolbook_cost_le (n : ℕ) : (schoolbook n).cost ≤ 2 * n ^ 2 := by
  simp only [schoolbook, Circuit.comp_cost, Circuit.bundle_cost, Circuit.wire_cost,
    Nat.add_zero, coefficientCircuit_cost]
  calc
    ∑ j : Fin n, 2 * (j.val + 1) ≤ ∑ _ : Fin n, 2 * n :=
      Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left 2 j.isLt)
    _ = 2 * n ^ 2 := by simp; ring
theorem schoolbook_correct {R : Type*} [CommRing R]
    (n : ℕ) (x : Bool × Fin n → R) (j : Fin n) :
    (schoolbook n).eval x j =
      (vectorPolynomial n (fun i => x (false, i)) *
       vectorPolynomial n (fun i => x (true, i))).coeff j.val := by
  classical
  unfold vectorPolynomial
  simp only [schoolbook, Circuit.eval_comp, Circuit.eval_wire, Circuit.eval_bundle,
    coefficientCircuit, Circuit.sumList_eval, List.map_ofFn, List.sum_ofFn]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [coefficientTerm,
    Polynomial.ofFn_coeff_eq_val_of_lt _ (lt_of_lt_of_le i.isLt j.isLt),
    Polynomial.ofFn_coeff_eq_val_of_lt _ (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt)]
structure Multiplier (n : ℕ) where
  circuit : Circuit (Bool × Fin n) (Fin n)
  correct : ∀ (R : Type u) [CommRing R]
    (x : Bool × Fin n → R) (j : Fin n),
    circuit.eval x j =
      (vectorPolynomial n (fun i => x (false, i)) *
       vectorPolynomial n (fun i => x (true, i))).coeff j.val
def Multiplier.cost {n : ℕ} (A : Multiplier n) : ℕ := A.circuit.cost
def schoolbookMultiplier (n : ℕ) : Multiplier n where
  circuit := schoolbook n
  correct _ _ := schoolbook_correct n
theorem schoolbookMultiplier_cost_exact (n : ℕ) :
    (schoolbookMultiplier n).cost = n * (n + 1) :=
  schoolbook_cost_exact n
theorem schoolbookMultiplier_cost (n : ℕ) : (schoolbookMultiplier n).cost ≤ 2 * n ^ 2 :=
  schoolbook_cost_le n
end PolynomialArithmetic
end DivisionFree
end
section
namespace DivisionFree
namespace PolynomialArithmetic
theorem vectorPolynomial_coeff_of_lt {R : Type*} [Semiring R]
    (n i : ℕ) (x : Fin n → R) (hi : i < n) :
    (vectorPolynomial n x).coeff i = x ⟨i, hi⟩ := by
  classical
  simpa [vectorPolynomial] using Polynomial.ofFn_coeff_eq_val_of_lt x hi
theorem vectorPolynomial_coeff_eq_zero_of_ge {R : Type*} [Semiring R]
    (n i : ℕ) (x : Fin n → R) (hi : n ≤ i) :
    (vectorPolynomial n x).coeff i = 0 := by
  classical
  simpa [vectorPolynomial] using Polynomial.ofFn_coeff_eq_zero_of_ge x hi
theorem vectorPolynomial_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n : ℕ) (x : Fin n → R) :
    Polynomial.map f (vectorPolynomial n x) =
      vectorPolynomial n (fun i => f (x i)) := by
  classical
  apply Polynomial.ext
  intro i
  by_cases hi : i < n
  · simp [vectorPolynomial_coeff_of_lt, hi]
  · have hni : n ≤ i := Nat.le_of_not_gt hi
    simp [Polynomial.coeff_map, vectorPolynomial_coeff_eq_zero_of_ge, hni]
theorem vectorPolynomial_injective {R : Type*} [Semiring R] (n : ℕ) :
    Function.Injective (vectorPolynomial (R := R) n) := by
  intro x y h
  apply funext
  intro i
  have hc := congrArg (fun p : Polynomial R => p.coeff i.val) h
  simpa [vectorPolynomial_coeff_of_lt] using hc
end PolynomialArithmetic
end DivisionFree
end
section
namespace DivisionFree.Newton
variable {R : Type*} [CommRing R]
def step (u v : R) : R := v * (2 - u * v)
theorem residual_step (u v : R) : 1 - u * step u v = (1 - u * v) ^ 2 := by
  unfold step
  ring
theorem precision_doubles (t u v : R) (h : ℕ) (hv : t ^ h ∣ 1 - u * v) :
    t ^ (2 * h) ∣ 1 - u * step u v := by
  rw [residual_step, pow_two, show 2 * h = h + h by omega, pow_add]
  exact mul_dvd_mul hv hv
def iterate (u v : R) : ℕ → R
  | 0 => v
  | k + 1 => step u (iterate u v k)
theorem residual_iterate (u v : R) (k : ℕ) :
    1 - u * iterate u v k = (1 - u * v) ^ (2 ^ k) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => rw [iterate, residual_step, ih, ← pow_mul, pow_succ]
theorem inverse_of_nilpotent_residual (u v : R) (k : ℕ)
    (h : (1 - u * v) ^ (2 ^ k) = 0) : u * iterate u v k = 1 := by
  have he := residual_iterate u v k
  rw [h, sub_eq_zero] at he
  exact he.symm
open Polynomial
theorem residual_mod (u v q : R[X]) (h : q ∣ 1 - u * v) :
    q ∣ 1 - u * (v %ₘ q) := by
  rw [modByMonic_eq_sub_mul_div]
  convert dvd_add h (dvd_mul_right q (u * (v /ₘ q))) using 1
  ring
noncomputable def polynomialInverse (u : R[X]) : ℕ → R[X]
  | 0 => 1
  | k + 1 => step u (polynomialInverse u k) %ₘ (X ^ (2 ^ (k + 1)))
theorem polynomialInverse_correct (u : R[X]) (hu : u.coeff 0 = 1) (k : ℕ) :
    (X : R[X]) ^ (2 ^ k) ∣ 1 - u * polynomialInverse u k := by
  induction k with
  | zero => simp only [polynomialInverse, pow_zero, pow_one, mul_one]
            apply X_dvd_iff.mpr
            simp [hu]
  | succ k ih =>
    apply residual_mod
    simpa [pow_succ, Nat.mul_comm] using precision_doubles X u
      (polynomialInverse u k) (2 ^ k) ih
end DivisionFree.Newton
end
section
namespace DivisionFree
open scoped BigOperators
def Circuit.constantBits : {I O : Type} → Circuit I O → ℕ
  | _, _, .wire _ => 0
  | _, _, .zero => 0
  | _, _, .integer z => z.natAbs.size + 1
  | _, _, .add => 0
  | _, _, .neg => 0
  | _, _, .mul => 0
  | _, _, @Circuit.comp _ _ _ _ p q => p.constantBits + q.constantBits
  | _, _, .pair p q => p.constantBits + q.constantBits
  | _, _, @Circuit.bundle _ J _ inst ps =>
      letI := inst
      ∑ j : J, (ps j).constantBits
@[simp] theorem Circuit.integer_constantBits {I O : Type} (z : ℤ) :
    (Circuit.integer z : Circuit I O).constantBits = z.natAbs.size + 1 := rfl
@[simp] theorem Circuit.comp_constantBits {I J O : Type} [Fintype J]
    (p : Circuit I J) (q : Circuit J O) :
    (Circuit.comp p q).constantBits = p.constantBits + q.constantBits := rfl
def newtonCircuit : Circuit Bool PUnit :=
  .comp (.pair (.wire (fun _ : PUnit => true))
    (Circuit.sum (.integer 2) (Circuit.negative .mul)))
    (.comp (.wire (fun b : Bool => if b then Sum.inr PUnit.unit else Sum.inl PUnit.unit)) .mul)
theorem newtonCircuit_correct {R : Type*} [CommRing R] (x : Bool → R) :
    newtonCircuit.eval x PUnit.unit = Newton.step (x false) (x true) := by
  simp [newtonCircuit, Newton.step, sub_eq_add_neg]
theorem newtonCircuit_cost : newtonCircuit.cost = 4 := by
  simp [newtonCircuit]
theorem newtonCircuit_constantBits : newtonCircuit.constantBits = 3 := by
  decide
end DivisionFree
end
section
namespace DivisionFree
open PolynomialArithmetic
def resize (n m : ℕ) : Circuit (Fin n) (Fin m) :=
  .comp
    (.bundle (fun i : Fin m =>
      if h : i.val < n then
        .wire (fun _ : PUnit => (⟨i.val, h⟩ : Fin n))
      else .zero))
    (.wire (fun i : Fin m => (i, PUnit.unit)))
@[simp] theorem resize_eval {R : Type*} [Ring R]
    (n m : ℕ) (x : Fin n → R) (i : Fin m) :
    (resize n m).eval x i = if h : i.val < n then x ⟨i.val, h⟩ else 0 := by
  by_cases h : i.val < n <;> simp [resize, h]
theorem resize_cost (n m : ℕ) : (resize n m).cost = 0 := by
  classical
  simp [resize]
  intro i
  split_ifs <;> simp
theorem resize_multiplications (n m : ℕ) :
    (resize n m).multiplications = 0 := by
  classical
  simp [resize]
  intro i
  split_ifs <;> simp
theorem resize_constantBits (n m : ℕ) :
    (resize n m).constantBits = 0 := by
  classical
  simp [resize, Circuit.constantBits]
  intro i
  split_ifs <;> simp [Circuit.constantBits]
theorem modByMonic_X_pow_coeff {R : Type*} [CommRing R]
    (p : Polynomial R) (m k : ℕ) :
    (p %ₘ (Polynomial.X ^ m)).coeff k = if k < m then p.coeff k else 0 := by
  by_cases hkm : k < m
  · have hrel := congrArg (fun q : Polynomial R => q.coeff k)
      (Polynomial.modByMonic_add_div p (Polynomial.X ^ m))
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hrel
    simp only [if_neg (by omega : ¬m ≤ k), add_zero] at hrel
    simpa [hkm] using hrel
  · have hmk : m ≤ k := Nat.le_of_not_gt hkm
    by_cases hm : m = 0
    · subst m
      simp [Polynomial.modByMonic_one]
    · nontriviality R
      have hdeg : (p %ₘ (Polynomial.X ^ m)).degree < (m : WithBot ℕ) := by
        simpa [Polynomial.degree_X_pow] using
          (Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow m))
      rw [if_neg hkm]
      exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast hmk))
theorem vectorPolynomial_resize_mod {R : Type*} [CommRing R]
    (n m : ℕ) (x : Fin n → R) :
    vectorPolynomial m ((resize n m).eval x) =
      vectorPolynomial n x %ₘ (Polynomial.X ^ m) := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hkm : k < m
  · rw [vectorPolynomial_coeff_of_lt m k _ hkm,
      modByMonic_X_pow_coeff]
    simp only [if_pos hkm]
    rw [resize_eval]
    by_cases hkn : k < n
    · simp [hkn, vectorPolynomial_coeff_of_lt n k x hkn]
    · have hnk : n ≤ k := Nat.le_of_not_gt hkn
      simp [hkn, vectorPolynomial_coeff_eq_zero_of_ge n k x hnk]
  · rw [vectorPolynomial_coeff_eq_zero_of_ge m k _ (Nat.le_of_not_gt hkm),
      modByMonic_X_pow_coeff]
    simp [hkm]
theorem vectorPolynomial_resize_eq_of_le {R : Type*} [CommRing R]
    {n m : ℕ} (hnm : n ≤ m) (x : Fin n → R) :
    vectorPolynomial m ((resize n m).eval x) = vectorPolynomial n x := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hkn : k < n
  · have hkm : k < m := lt_of_lt_of_le hkn hnm
    rw [vectorPolynomial_coeff_of_lt m k _ hkm,
      vectorPolynomial_coeff_of_lt n k x hkn]
    simp [resize_eval, hkn]
  · have hnk : n ≤ k := Nat.le_of_not_gt hkn
    by_cases hkm : k < m
    · rw [vectorPolynomial_coeff_of_lt m k _ hkm,
        vectorPolynomial_coeff_eq_zero_of_ge n k x hnk]
      simp [resize_eval, hkn]
    · rw [vectorPolynomial_coeff_eq_zero_of_ge m k _ (Nat.le_of_not_gt hkm),
        vectorPolynomial_coeff_eq_zero_of_ge n k x hnk]
theorem vectorPolynomial_truncate_coeff {R : Type*} [CommRing R]
    {m n : ℕ} (hmn : m ≤ n) (x : Fin n → R) (k : ℕ) :
    (vectorPolynomial n x %ₘ (Polynomial.X ^ m)).coeff k =
      if h : k < m then x ⟨k, lt_of_lt_of_le h hmn⟩ else 0 := by
  rw [modByMonic_X_pow_coeff]
  split_ifs with h
  · simp [vectorPolynomial_coeff_of_lt n k x (lt_of_lt_of_le h hmn)]
  · rfl
theorem resize_comp_eval_of_le {n m k : ℕ} (hkm : k ≤ m)
    {R : Type*} [Ring R] (x : Fin n → R) (i : Fin k) :
    (resize m k).eval ((resize n m).eval x) i = (resize n k).eval x i := by
  have hik : i.val < m := lt_of_lt_of_le i.isLt hkm
  simp [resize_eval, hik]
theorem resize_comp_eval_of_le_input {n m k : ℕ} (hnm : n ≤ m)
    {R : Type*} [Ring R] (x : Fin n → R) (i : Fin k) :
    (resize m k).eval ((resize n m).eval x) i = (resize n k).eval x i := by
  by_cases hik : i.val < m
  · simp [resize_eval, hik]
  · have hin : ¬ i.val < n := by omega
    simp [resize_eval, hik, hin]
end DivisionFree
end
section
namespace DivisionFree.PolynomialArithmetic
open DivisionFree
def reverseVector (n : ℕ) : Circuit (Fin n) (Fin n) :=
  .wire Fin.rev
@[simp] theorem reverseVector_eval {R : Type*} [Ring R]
    (n : ℕ) (x : Fin n → R) (i : Fin n) :
    (reverseVector n).eval x i = x (Fin.rev i) := rfl
theorem reverseVector_cost (n : ℕ) : (reverseVector n).cost = 0 := rfl
theorem reverseVector_constantBits (n : ℕ) :
    (reverseVector n).constantBits = 0 := rfl
theorem reverseVector_eval_involutive {R : Type*} [Ring R]
    (n : ℕ) (x : Fin n → R) (i : Fin n) :
    (reverseVector n).eval ((reverseVector n).eval x) i = x i := by
  simp [reverseVector, Fin.rev_rev]
theorem vectorPolynomial_reverse {R : Type*} [CommRing R]
    (n : ℕ) (x : Fin n → R) :
    vectorPolynomial n ((reverseVector n).eval x) =
      Polynomial.reflect (n - 1) (vectorPolynomial n x) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [vectorPolynomial, reverseVector]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_reflect]
    by_cases hk : k < n
    · rw [vectorPolynomial_coeff_of_lt n k _ hk]
      rw [reverseVector_eval]
      rw [Polynomial.revAt_le (by omega : k ≤ n - 1)]
      have hr : (Fin.rev (⟨k, hk⟩ : Fin n)).val = n - 1 - k := by
        simp [Fin.rev]
        omega
      rw [vectorPolynomial_coeff_of_lt n (n - 1 - k) x (by omega)]
      congr 1
      exact Fin.ext hr
    · rw [vectorPolynomial_coeff_eq_zero_of_ge n k _ (Nat.le_of_not_gt hk)]
      rw [Polynomial.revAt_eq_self_of_lt (by omega : n - 1 < k)]
      exact (vectorPolynomial_coeff_eq_zero_of_ge n k x (Nat.le_of_not_gt hk)).symm
def highReverse (n : ℕ) : Circuit (Fin (2 * n)) (Fin n) :=
  .wire fun i => ⟨2 * n - 1 - i.val, by omega⟩
@[simp] theorem highReverse_eval {R : Type*} [Ring R]
    (n : ℕ) (x : Fin (2 * n) → R) (i : Fin n) :
    (highReverse n).eval x i = x ⟨2 * n - 1 - i.val, by omega⟩ := rfl
theorem highReverse_cost (n : ℕ) : (highReverse n).cost = 0 := rfl
theorem highReverse_constantBits (n : ℕ) :
    (highReverse n).constantBits = 0 := rfl
theorem vectorPolynomial_highReverse_mod {R : Type*} [CommRing R]
    (n : ℕ) (x : Fin (2 * n) → R) :
    vectorPolynomial n ((highReverse n).eval x) =
      Polynomial.reflect (2 * n - 1) (vectorPolynomial (2 * n) x) %ₘ
        (Polynomial.X ^ n) := by
  classical
  apply Polynomial.ext
  intro k
  rw [modByMonic_X_pow_coeff]
  by_cases hk : k < n
  · rw [if_pos hk]
    rw [vectorPolynomial_coeff_of_lt n k _ hk, highReverse_eval,
      Polynomial.coeff_reflect, Polynomial.revAt_le (by omega : k ≤ 2 * n - 1)]
    have hidx : 2 * n - 1 - k < 2 * n := by omega
    rw [vectorPolynomial_coeff_of_lt (2 * n) (2 * n - 1 - k) x hidx]
  · rw [if_neg hk]
    exact vectorPolynomial_coeff_eq_zero_of_ge n k _ (Nat.le_of_not_gt hk)
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
open DivisionFree
noncomputable def monicPolynomial {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → R) : Polynomial R :=
  Polynomial.X ^ n + vectorPolynomial n a
theorem monicPolynomial_monic {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → R) :
    (monicPolynomial n a).Monic := by
  classical
  apply Polynomial.monic_X_pow_add
  simpa [vectorPolynomial] using Polynomial.ofFn_degree_lt a
theorem monicPolynomial_degree {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (a : Fin n → R) : (monicPolynomial n a).degree = n := by
  classical
  rw [monicPolynomial, Polynomial.degree_add_eq_left_of_degree_lt]
  · exact Polynomial.degree_X_pow n
  · rw [Polynomial.degree_X_pow]
    simpa [vectorPolynomial] using (Polynomial.ofFn_degree_lt a)
theorem monicPolynomial_coeff_leading {R : Type*} [CommRing R]
    (n : ℕ) (a : Fin n → R) : (monicPolynomial n a).coeff n = 1 := by
  rw [monicPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
    vectorPolynomial_coeff_eq_zero_of_ge n n a (Nat.le_refl n), add_zero]
theorem monicPolynomial_coeff_below {R : Type*} [CommRing R]
    (n : ℕ) (a : Fin n → R) (k : ℕ) (hk : k < n) :
    (monicPolynomial n a).coeff k = a ⟨k, hk⟩ := by
  rw [monicPolynomial, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, vectorPolynomial_coeff_of_lt n k a hk]
  simp [ne_of_lt hk]
theorem monicPolynomial_coefficients {R : Type*} [CommRing R]
    (F : Polynomial R) (hF : F.Monic) :
    monicPolynomial F.natDegree (fun i => F.coeff i.val) = F := by
  classical
  nontriviality R
  apply Polynomial.ext
  intro k
  by_cases hk : k < F.natDegree
  · exact monicPolynomial_coeff_below _ _ k hk
  · by_cases heq : k = F.natDegree
    · subst k
      rw [monicPolynomial_coeff_leading, hF.coeff_natDegree]
    · have hlt : F.natDegree < k := by omega
      rw [monicPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        if_neg heq,
        vectorPolynomial_coeff_eq_zero_of_ge _ _ _ (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_add]
def reverseMonicPrefix (n : ℕ) : Circuit (Fin n) (Fin n) :=
  .comp (.pair (.wire id) (Circuit.integer 1))
    (.comp
      (.bundle fun i : Fin n =>
        if hi : i.val = 0 then
          .wire fun _ : PUnit => Sum.inr PUnit.unit
        else
          .wire fun _ : PUnit => Sum.inl (⟨n - i.val, by omega⟩ : Fin n))
      (.wire fun i : Fin n => (i, PUnit.unit)))
theorem reverseMonicPrefix_eval {R : Type*} [Ring R]
    (n : ℕ) (a : Fin n → R) (i : Fin n) :
    (reverseMonicPrefix n).eval a i =
      if hi : i.val = 0 then 1 else a ⟨n - i.val, by omega⟩ := by
  by_cases hi : i.val = 0 <;> simp [reverseMonicPrefix, hi]
private theorem reverseMonicPrefix_branch_cost (n : ℕ) (i : Fin n) :
    (if h : i.val = 0 then
      (Circuit.wire (fun _ : PUnit => Sum.inr PUnit.unit) : Circuit (Fin n ⊕ PUnit) PUnit)
    else Circuit.wire (fun _ : PUnit => Sum.inl (⟨n - i.val, by omega⟩ : Fin n))).cost = 0 := by
  split_ifs <;> rfl
private theorem reverseMonicPrefix_branch_multiplications (n : ℕ) (i : Fin n) :
    (if h : i.val = 0 then
      (Circuit.wire (fun _ : PUnit => Sum.inr PUnit.unit) : Circuit (Fin n ⊕ PUnit) PUnit)
    else Circuit.wire (fun _ : PUnit => Sum.inl (⟨n - i.val, by omega⟩ : Fin n))).multiplications = 0 := by
  split_ifs <;> rfl
private theorem reverseMonicPrefix_branch_constantBits (n : ℕ) (i : Fin n) :
    (if h : i.val = 0 then
      (Circuit.wire (fun _ : PUnit => Sum.inr PUnit.unit) : Circuit (Fin n ⊕ PUnit) PUnit)
    else Circuit.wire (fun _ : PUnit => Sum.inl (⟨n - i.val, by omega⟩ : Fin n))).constantBits = 0 := by
  split_ifs <;> rfl
theorem reverseMonicPrefix_cost (n : ℕ) :
    (reverseMonicPrefix n).cost = 0 := by
  classical
  simp [reverseMonicPrefix, reverseMonicPrefix_branch_cost]
theorem reverseMonicPrefix_multiplications (n : ℕ) :
    (reverseMonicPrefix n).multiplications = 0 := by
  classical
  simp [reverseMonicPrefix, Circuit.multiplications,
    reverseMonicPrefix_branch_multiplications]
theorem reverseMonicPrefix_constantBits (n : ℕ) :
    (reverseMonicPrefix n).constantBits ≤ 2 := by
  classical
  simp [reverseMonicPrefix, Circuit.constantBits,
    reverseMonicPrefix_branch_constantBits]
  decide
theorem reverseMonicPrefix_leading {R : Type*} [Ring R]
    (n : ℕ) (hn : 0 < n) (a : Fin n → R) :
    (reverseMonicPrefix n).eval a ⟨0, hn⟩ = 1 := by
  simp [reverseMonicPrefix_eval]
theorem reverseMonicPrefix_reflect_mod {R : Type*} [CommRing R]
    (n : ℕ) (a : Fin n → R) :
    vectorPolynomial n ((reverseMonicPrefix n).eval a) =
      Polynomial.reflect n (monicPolynomial n a) %ₘ (Polynomial.X ^ n) := by
  classical
  apply Polynomial.ext
  intro k
  rw [modByMonic_X_pow_coeff]
  by_cases hk : k < n
  · rw [if_pos hk, vectorPolynomial_coeff_of_lt n k _ hk,
      Polynomial.coeff_reflect, Polynomial.revAt_le (by omega : k ≤ n)]
    by_cases hk0 : k = 0
    · subst k
      simp [reverseMonicPrefix_eval, monicPolynomial_coeff_leading]
    · have hbelow : n - k < n := by omega
      simp [reverseMonicPrefix_eval, hk0,
        monicPolynomial_coeff_below n a (n - k) hbelow]
  · rw [if_neg hk, vectorPolynomial_coeff_eq_zero_of_ge n k _ (Nat.le_of_not_gt hk)]
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
open scoped BigOperators
theorem vectorPolynomial_coefficients {R : Type*} [Semiring R]
    (n : ℕ) (p : Polynomial R) (hp : ∀ k, n ≤ k → p.coeff k = 0) :
    vectorPolynomial n (fun i => p.coeff i.val) = p := by
  apply Polynomial.ext
  intro k
  by_cases hk : k < n
  · rw [vectorPolynomial_coeff_of_lt n k _ hk]
  · rw [vectorPolynomial_coeff_eq_zero_of_ge n k _ (by omega), hp k (by omega)]
theorem vectorPolynomial_eval₂ {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n : ℕ) (x : Fin n → R) (w : S) :
    (vectorPolynomial n x).eval₂ f w = ∑ i : Fin n, f (x i) * w ^ i.val := by
  classical
  simp only [vectorPolynomial, Polynomial.ofFn_eq_sum_monomial,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.Fourier
open DivisionFree
open scoped BigOperators
variable {I O : Type} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]
private noncomputable def scatterFiber (f : I → O) (o : O) : Circuit I PUnit :=
  Circuit.sumList (((Finset.univ.filter fun i => f i = o).toList).map
    fun i => Circuit.wire (fun _ => i))
noncomputable def scatter (f : I → O) : Circuit I O :=
  .comp (.bundle fun o => scatterFiber f o)
    (.wire fun o : O => (o, PUnit.unit))
omit [DecidableEq I] in
@[simp] theorem scatter_eval {R : Type*} [Ring R]
    (f : I → O) (x : I → R) (o : O) :
    (scatter f).eval x o = ∑ i : I, if f i = o then x i else 0 := by
  classical
  simp [scatter, scatterFiber, Circuit.sumList_eval, List.map_map,
    Function.comp_def, Finset.sum_filter]
omit [DecidableEq I] [Fintype O] in
private theorem scatterFiber_cost (f : I → O) (o : O) :
    (scatterFiber f o).cost = (Finset.univ.filter fun i => f i = o).card := by
  simp [scatterFiber, Circuit.sumList_cost, List.map_map, Function.comp_def]
omit [DecidableEq I] in
theorem scatter_cost (f : I → O) : (scatter f).cost = Fintype.card I := by
  classical
  simp only [scatter, Circuit.comp_cost, Circuit.bundle_cost, Circuit.wire_cost,
    scatterFiber_cost]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp
private theorem sumList_wire_multiplications {J I : Type} (is : List J)
    (select : J → I) :
    (Circuit.sumList (is.map fun j => Circuit.wire (fun _ : PUnit => select j))).multiplications = 0 := by
  induction is with
  | nil => rfl
  | cons j js ih => simp [Circuit.sumList, ih]
private theorem sumList_wire_constantBits {J I : Type} (is : List J)
    (select : J → I) :
    (Circuit.sumList (is.map fun j => Circuit.wire (fun _ : PUnit => select j))).constantBits = 0 := by
  induction is with
  | nil => rfl
  | cons j js ih => simp [Circuit.sumList, ih, Circuit.sum, Circuit.constantBits]
omit [DecidableEq I] in
theorem scatter_multiplications (f : I → O) :
    (scatter f).multiplications = 0 := by
  classical
  simp [scatter, scatterFiber, sumList_wire_multiplications, Circuit.multiplications]
omit [DecidableEq I] in
theorem scatter_constantBits (f : I → O) :
    (scatter f).constantBits = 0 := by
  classical
  simp [scatter, scatterFiber, sumList_wire_constantBits, Circuit.constantBits]
omit [DecidableEq I] in
theorem scatter_weighted_sum {R : Type*} [CommRing R]
    (f : I → O) (x : I → R) (w : O → R) :
    (∑ o : O, (scatter f).eval x o * w o) =
      ∑ i : I, x i * w (f i) := by
  classical
  simp_rw [scatter_eval, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
variable {n : ℕ} [NeZero n] {R S : Type*} [CommRing R] [CommRing S]
def Orthogonal (χ : AddChar (ZMod n) R) : Prop :=
  ∀ t : ZMod n, ∑ j : ZMod n, χ (j * t) = if t = 0 then (n : R) else 0
noncomputable def transform (χ : AddChar (ZMod n) R)
    (a : ZMod n → R) (k : ZMod n) : R :=
  ∑ j : ZMod n, a j * χ (j * k)
noncomputable def inverseTransform (χ : AddChar (ZMod n) R)
    (a : ZMod n → R) (k : ZMod n) : R :=
  ∑ j : ZMod n, a j * χ (-(j * k))
noncomputable def convolution (a b : ZMod n → R) (k : ZMod n) : R :=
  ∑ j : ZMod n, a j * b (k - j)
theorem orthogonal_of_primitive [IsDomain R] {w : R}
    (hw : IsPrimitiveRoot w n) : Orthogonal (AddChar.zmodChar n hw.pow_eq_one) := by
  intro t
  simpa using AddChar.sum_mulShift t (AddChar.zmodChar_primitive_of_primitive_root n hw)
theorem Orthogonal.map {χ : AddChar (ZMod n) R} (hχ : Orthogonal χ)
    (f : R →+* S) : Orthogonal (f.toMonoidHom.compAddChar χ) := by
  intro t
  change (∑ j : ZMod n, f (χ (j * t))) = if t = 0 then (n : S) else 0
  rw [← map_sum, hχ t]
  by_cases ht : t = 0 <;> simp [ht]
theorem inverseTransform_transform (χ : AddChar (ZMod n) R)
    (hχ : Orthogonal χ) (a : ZMod n → R) (k : ZMod n) :
    inverseTransform χ (transform χ a) k = (n : R) * a k := by
  classical
  unfold inverseTransform transform
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (j i : ZMod n) :
      a j * χ (j * i) * χ (-(i * k)) = a j * χ (i * (j - k)) := by
    rw [mul_assoc, ← χ.map_add_eq_mul]
    congr 2
    ring
  have hsum : ∀ t : ZMod n, ∑ j : ZMod n, χ (j * t) =
      if t = 0 then (n : R) else 0 := hχ
  simp_rw [hterm, ← Finset.mul_sum, hsum]
  simp [sub_eq_zero, mul_comm]
theorem transform_convolution (χ : AddChar (ZMod n) R)
    (a b : ZMod n → R) (k : ZMod n) :
    transform χ (convolution a b) k = transform χ a k * transform χ b k := by
  classical
  unfold transform convolution
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  calc
    ∑ i : ZMod n, a j * b (i - j) * χ (i * k) =
        ∑ l : ZMod n, a j * b l * χ ((j + l) * k) := by
      symm
      exact Fintype.sum_bijective _ (AddGroup.addLeft_bijective j) _ _
        (fun l => by simp)
    _ = ∑ l : ZMod n, a j * χ (j * k) * (b l * χ (l * k)) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [add_mul, χ.map_add_eq_mul]
      ring
theorem scaled_convolution (χ : AddChar (ZMod n) R) (hχ : Orthogonal χ)
    (a b : ZMod n → R) (k : ZMod n) :
    inverseTransform χ (fun j => transform χ a j * transform χ b j) k =
      (n : R) * convolution a b k := by
  have h : (fun j => transform χ a j * transform χ b j) =
      transform χ (convolution a b) :=
    funext fun j => (transform_convolution χ a b j).symm
  rw [h, inverseTransform_transform χ hχ]
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
noncomputable section
private def lowerInputs (s m : ℕ) (i : Fin s) :
    Circuit (Fin (m * s) ⊕ Fin (m * s)) (Fin m ⊕ Fin m) :=
  .wire fun j => match j with
    | .inl j => .inl (finProdFinEquiv (j, ⟨0, lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩))
    | .inr j => .inr (finProdFinEquiv (j, i))
private def radixTerm (s m : ℕ) (hs : 0 < s) (hm : 0 < m)
    (k : Fin (m * s)) (i : Fin s) :
    Circuit (Fin (m * s) ⊕ (Fin s × Fin m)) PUnit :=
  .comp (.wire fun b : Bool => if b then
      .inr (i, ⟨k.val % m, Nat.mod_lt _ hm⟩)
    else .inl ⟨(i.val * k.val) % (m * s), Nat.mod_lt _ (Nat.mul_pos hm hs)⟩)
    .mul
private def radixStage (s m : ℕ) (hs : 0 < s) (hm : 0 < m) :
    Circuit (Fin (m * s) ⊕ (Fin s × Fin m)) (Fin (m * s)) :=
  .comp (.bundle fun k => Circuit.sumList
    (Finset.univ.toList.map (radixTerm s m hs hm k)))
    (.wire fun k => (k, PUnit.unit))
private theorem radixStage_eval {R : Type*} [CommRing R]
    (s m : ℕ) (hs : 0 < s) (hm : 0 < m)
    (p : Fin (m * s) → R) (y : Fin s × Fin m → R) (k : Fin (m * s)) :
    (radixStage s m hs hm).eval (Sum.elim p y) k =
      ∑ i : Fin s, p ⟨(i.val * k.val) % (m * s), Nat.mod_lt _ (Nat.mul_pos hm hs)⟩ *
        y (i, ⟨k.val % m, Nat.mod_lt _ hm⟩) := by
  classical
  simp [radixStage, radixTerm, Circuit.sumList_eval, List.map_map, Function.comp_def]
private theorem radixStage_cost (s m : ℕ) (hs : 0 < s) (hm : 0 < m) :
    (radixStage s m hs hm).cost = 2 * s * (m * s) := by
  classical
  simp [radixStage, radixTerm, Circuit.sumList_cost, List.map_map, Function.comp_def]
  ring
private def radixLayer (s m : ℕ) (hs : 0 < s) (hm : 0 < m)
    (P : Circuit (Fin m ⊕ Fin m) (Fin m)) :
    Circuit (Fin (m * s) ⊕ Fin (m * s)) (Fin (m * s)) :=
  .comp (.pair (.wire Sum.inl)
    (.bundle fun i : Fin s => .comp (lowerInputs s m i) P))
    (radixStage s m hs hm)
private theorem radixLayer_cost (s m : ℕ) (hs : 0 < s) (hm : 0 < m)
    (P : Circuit (Fin m ⊕ Fin m) (Fin m)) :
    (radixLayer s m hs hm P).cost = s * P.cost + 2 * s * (m * s) := by
  simp [radixLayer, lowerInputs, radixStage_cost]
def radixTransform (s : ℕ) (hs : 0 < s) : (r : ℕ) →
    Circuit (Fin (s ^ r) ⊕ Fin (s ^ r)) (Fin (s ^ r))
  | 0 => .wire Sum.inr
  | r + 1 =>
    radixLayer s (s ^ r) hs (pow_pos hs r) (radixTransform s hs r)
theorem radixTransform_cost (s : ℕ) (hs : 0 < s) (r : ℕ) :
    (radixTransform s hs r).cost = 2 * s * r * s ^ r := by
  induction r with
  | zero => simp [radixTransform]
  | succ r ih =>
    change (radixLayer s (s ^ r) hs (pow_pos hs r) (radixTransform s hs r)).cost = _
    rw [radixLayer_cost, ih, pow_succ]
    ring
def finTransform {R : Type*} [CommRing R] {n : ℕ}
    (w : R) (a : Fin n → R) (k : Fin n) : R :=
  ∑ j : Fin n, a j * w ^ (j.val * k.val)
theorem finTransform_eq_eval {R : Type*} [CommRing R] {n : ℕ}
    (w : R) (a : Fin n → R) (k : Fin n) :
    finTransform w a k =
      (PolynomialArithmetic.vectorPolynomial n a).eval (w ^ k.val) := by
  classical
  simp [finTransform, PolynomialArithmetic.vectorPolynomial,
    Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, pow_mul, Nat.mul_comm]
theorem finTransform_radix {R : Type*} [CommRing R]
    (s m : ℕ) (hm : 0 < m) (w : R) (hw : w ^ (m * s) = 1)
    (a : Fin (m * s) → R) (k : Fin (m * s)) :
    finTransform w a k = ∑ i : Fin s, w ^ (i.val * k.val) *
      finTransform (w ^ s) (fun j => a (finProdFinEquiv (j, i)))
        ⟨k.val % m, Nat.mod_lt _ hm⟩ := by
  have hws : (w ^ s) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm s m, hw]
  unfold finTransform
  rw [← finProdFinEquiv.sum_comp (fun j : Fin (m * s) => a j * w ^ (j.val * k.val)),
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hp : (w ^ s) ^ (j.val * (k.val % m)) = (w ^ s) ^ (j.val * k.val) := by
    rw [pow_eq_pow_mod (j.val * (k.val % m)) hws, pow_eq_pow_mod (j.val * k.val) hws]
    simp [Nat.mul_mod]
  simp only [finProdFinEquiv_apply_val]
  rw [hp, show (i.val + s * j.val) * k.val = i.val * k.val + s * (j.val * k.val) by ring,
    pow_add, pow_mul]
  ring
theorem radixTransform_eval {R : Type*} [CommRing R]
    (s : ℕ) (hs : 0 < s) (r : ℕ) (w : R) (hw : w ^ (s ^ r) = 1)
    (a : Fin (s ^ r) → R) (k : Fin (s ^ r)) :
    (radixTransform s hs r).eval (Sum.elim (fun j => w ^ j.val) a) k =
      finTransform w a k := by
  induction r generalizing w with
  | zero =>
    have hsub : ∀ j j' : Fin (s ^ 0), j = j' := fun j j' => Fin.ext (by
      have := j.isLt; have := j'.isLt; simp at *; omega)
    show a k = finTransform w a k
    unfold finTransform
    rw [Fintype.sum_eq_single k (fun j hj => absurd (hsub j k) hj)]
    have hk : k.val = 0 := by have := k.isLt; simp at this; omega
    simp [hk]
  | succ r ih =>
    change Fin (s ^ r * s) → R at a
    change Fin (s ^ r * s) at k
    change w ^ (s ^ r * s) = 1 at hw
    change (radixLayer s (s ^ r) hs (pow_pos hs r) (radixTransform s hs r)).eval
      (Sum.elim (fun j => w ^ j.val) a) k = finTransform w a k
    have hm : 0 < s ^ r := pow_pos hs r
    have hws : (w ^ s) ^ (s ^ r) = 1 := by
      rw [← pow_mul, Nat.mul_comm s (s ^ r)]
      exact hw
    have hlow (i : Fin s) :
        (lowerInputs s (s ^ r) i).eval (Sum.elim (fun j => w ^ j.val) a) =
          Sum.elim (fun j => (w ^ s) ^ j.val)
            (fun j => a (finProdFinEquiv (j, i))) := by
      funext j
      cases j with
      | inl j => simp [lowerInputs, finProdFinEquiv_apply_val, pow_mul]
      | inr j => rfl
    have hbranch : (fun z : Fin s × Fin (s ^ r) =>
        (radixTransform s hs r).eval
          ((lowerInputs s (s ^ r) z.1).eval (Sum.elim (fun j => w ^ j.val) a)) z.2) =
        (fun z : Fin s × Fin (s ^ r) =>
          finTransform (w ^ s) (fun j => a (finProdFinEquiv (j, z.1))) z.2) := by
      funext z
      rw [hlow, ih _ hws]
    have hpair : (Circuit.pair (Circuit.wire Sum.inl)
        (Circuit.bundle (fun i : Fin s =>
          Circuit.comp (lowerInputs s (s ^ r) i) (radixTransform s hs r)))).eval
        (Sum.elim (fun j => w ^ j.val) a) =
        Sum.elim (fun j => w ^ j.val)
          (fun z => (radixTransform s hs r).eval
            ((lowerInputs s (s ^ r) z.1).eval (Sum.elim (fun j => w ^ j.val) a)) z.2) := by
      funext z
      cases z <;> simp
    change (radixLayer s (s ^ r) hs hm (radixTransform s hs r)).eval
      (Sum.elim (fun j => w ^ j.val) a) k = _
    rw [radixLayer, Circuit.eval_comp, hpair]
    rw [hbranch, radixStage_eval, finTransform_radix s (s ^ r) hm w hw]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_eq_pow_mod (i.val * k.val) hw]
theorem radixTransform_eval_polynomial {R : Type*} [CommRing R]
    (s : ℕ) (hs : 0 < s) (r : ℕ) (w : R) (hw : w ^ (s ^ r) = 1)
    (a : Fin (s ^ r) → R) (k : Fin (s ^ r)) :
    (radixTransform s hs r).eval (Sum.elim (fun j => w ^ j.val) a) k =
      (PolynomialArithmetic.vectorPolynomial (s ^ r) a).eval (w ^ k.val) := by
  rw [radixTransform_eval s hs r w hw, finTransform_eq_eval]
end
end DivisionFree.Fourier
end
section
namespace DivisionFree
namespace PolynomialArithmetic
universe u
structure FullMultiplier (n : ℕ) where
  circuit : Circuit (Bool × Fin n) (Fin (2 * n))
  correct : ∀ (R : Type u) [CommRing R]
    (x : Bool × Fin n → R),
    vectorPolynomial (2 * n) (circuit.eval x) =
      vectorPolynomial n (fun i => x (false, i)) *
      vectorPolynomial n (fun i => x (true, i))
def FullMultiplier.cost {n : ℕ} (A : FullMultiplier n) : ℕ := A.circuit.cost
def paddedInputs {R : Type*} [Zero R] {n : ℕ} (x : Bool × Fin n → R) :
    Bool × Fin (2 * n) → R := fun (b, i) =>
  if hi : i.val < n then x (b, ⟨i.val, hi⟩) else 0
def paddingCircuit (n : ℕ) :
    Circuit (Bool × Fin n) (Bool × Fin (2 * n)) :=
  .comp
    (.bundle (fun j : Bool × Fin (2 * n) =>
      if hi : j.2.val < n then
        .wire (fun _ : PUnit => (j.1, ⟨j.2.val, hi⟩))
      else .zero))
    (.wire (fun j : Bool × Fin (2 * n) => (j, PUnit.unit)))
theorem paddingCircuit_eval {R : Type*} [Ring R] (n : ℕ)
    (x : Bool × Fin n → R) (j : Bool × Fin (2 * n)) :
    (paddingCircuit n).eval x j = paddedInputs x j := by
  classical
  by_cases hi : j.2.val < n
  · simp [paddingCircuit, paddedInputs, hi, Circuit.eval_comp]
  · simp [paddingCircuit, paddedInputs, hi, Circuit.eval_comp]
theorem vectorPolynomial_paddedInputs {R : Type*} [CommRing R] (n : ℕ)
    (x : Bool × Fin n → R) (b : Bool) :
    vectorPolynomial (2 * n) (fun i => paddedInputs x (b, i)) =
      vectorPolynomial n (fun i => x (b, i)) := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hk : k < n
  · rw [vectorPolynomial_coeff_of_lt (2 * n) k _ (by omega),
      vectorPolynomial_coeff_of_lt n k _ hk]
    simp [paddedInputs, hk]
  · by_cases hk2 : k < 2 * n
    · have hnk : n ≤ k := Nat.le_of_not_gt hk
      rw [vectorPolynomial_coeff_of_lt (2 * n) k _ hk2,
        vectorPolynomial_coeff_eq_zero_of_ge n k _ hnk]
      simp [paddedInputs, hk]
    · have h2n : 2 * n ≤ k := Nat.le_of_not_gt hk2
      rw [vectorPolynomial_coeff_eq_zero_of_ge (2 * n) k _ h2n,
        vectorPolynomial_coeff_eq_zero_of_ge n k _ (by omega)]
theorem vectorPolynomial_mul_coeff_eq_zero_of_ge {R : Type*} [CommRing R]
    (n k : ℕ) (x y : Fin n → R) (hk : 2 * n - 1 ≤ k) :
    (vectorPolynomial n x * vectorPolynomial n y).coeff k = 0 := by
  classical
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
  by_cases hi : n ≤ ij.1
  · simp [vectorPolynomial_coeff_eq_zero_of_ge n ij.1 x hi]
  · have hi' : ij.1 < n := Nat.lt_of_not_ge hi
    have hj : n ≤ ij.2 := by omega
    simp [vectorPolynomial_coeff_eq_zero_of_ge n ij.2 y hj]
def fullSchoolbookCircuit (n : ℕ) :
    Circuit (Bool × Fin n) (Fin (2 * n)) :=
  .comp (paddingCircuit n) (schoolbook (2 * n))
theorem fullSchoolbook_correct {R : Type*} [CommRing R] (n : ℕ)
    (x : Bool × Fin n → R) :
    vectorPolynomial (2 * n) ((fullSchoolbookCircuit n).eval x) =
      vectorPolynomial n (fun i => x (false, i)) *
      vectorPolynomial n (fun i => x (true, i)) := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hk : k < 2 * n
  · rw [vectorPolynomial_coeff_of_lt (2 * n) k _ hk]
    simp only [fullSchoolbookCircuit, Circuit.eval_comp]
    rw [schoolbook_correct]
    have hpad : (paddingCircuit n).eval x = paddedInputs x := by
      funext j
      exact paddingCircuit_eval n x j
    rw [hpad, vectorPolynomial_paddedInputs n x false,
      vectorPolynomial_paddedInputs n x true]
  · have hk2 : 2 * n ≤ k := Nat.le_of_not_gt hk
    rw [vectorPolynomial_coeff_eq_zero_of_ge (2 * n) k _ hk2,
      vectorPolynomial_mul_coeff_eq_zero_of_ge n k _ _ (by omega)]
theorem fullSchoolbook_last_coeff_zero {R : Type*} [CommRing R] (n : ℕ)
    (hn : 0 < n) (x : Bool × Fin n → R) :
    (fullSchoolbookCircuit n).eval x ⟨2 * n - 1, by omega⟩ = 0 := by
  have hc := congrArg (fun p : Polynomial R => p.coeff (2 * n - 1))
    (fullSchoolbook_correct n x)
  rw [vectorPolynomial_coeff_of_lt (2 * n) (2 * n - 1)
      ((fullSchoolbookCircuit n).eval x) (by omega),
    vectorPolynomial_mul_coeff_eq_zero_of_ge n (2 * n - 1)
      (fun i => x (false, i)) (fun i => x (true, i)) (by omega)] at hc
  exact hc
def fullSchoolbook (n : ℕ) : FullMultiplier n where
  circuit := fullSchoolbookCircuit n
  correct _ _ := fullSchoolbook_correct n
theorem paddingCircuit_cost (n : ℕ) : (paddingCircuit n).cost = 0 := by
  classical
  simp only [paddingCircuit, Circuit.comp_cost, Circuit.bundle_cost,
    Circuit.wire_cost]
  rw [Finset.sum_eq_zero]
  intro j hj
  by_cases hi : j.2.val < n <;> simp [hi]
theorem fullSchoolbook_cost_exact (n : ℕ) :
    (fullSchoolbook n).cost = 4 * n ^ 2 + 2 * n := by
  rw [show (fullSchoolbook n).cost = (schoolbook (2 * n)).cost by
    simp [fullSchoolbook, FullMultiplier.cost, fullSchoolbookCircuit,
      paddingCircuit_cost], schoolbook_cost_exact]
  ring
theorem fullSchoolbook_cost_le (n : ℕ) :
    (fullSchoolbook n).cost ≤ 8 * n ^ 2 := by
  calc
    (fullSchoolbook n).cost = (schoolbook (2 * n)).cost := by
      simp [fullSchoolbook, FullMultiplier.cost, fullSchoolbookCircuit,
        paddingCircuit_cost]
    _ ≤ 2 * (2 * n) ^ 2 := schoolbook_cost_le (2 * n)
    _ = 8 * n ^ 2 := by ring
end PolynomialArithmetic
end DivisionFree
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
open PolynomialArithmetic
variable {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
noncomputable def toPolynomial (a : ZMod n → R) : Polynomial R :=
  ∑ j : ZMod n, Polynomial.monomial j.val (a j)
@[simp] theorem toPolynomial_coeff (a : ZMod n → R) (k : ZMod n) :
    (toPolynomial a).coeff k.val = a k := by
  classical
  simp [toPolynomial, Polynomial.coeff_monomial, (ZMod.val_injective n).eq_iff]
theorem toPolynomial_coeff_zero (a : ZMod n → R) (k : ℕ) (hk : n ≤ k) :
    (toPolynomial a).coeff k = 0 := by
  classical
  simp only [toPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  have hj := ZMod.val_lt j
  omega
theorem toPolynomial_coefficients (p : Polynomial R)
    (hp : ∀ k, n ≤ k → p.coeff k = 0) :
    toPolynomial (fun j : ZMod n => p.coeff j.val) = p := by
  apply Polynomial.ext
  intro k
  by_cases hk : k < n
  · have h := toPolynomial_coeff (fun j : ZMod n => p.coeff j.val) (k : ZMod n)
    simpa only [ZMod.val_natCast_of_lt hk] using h
  · rw [toPolynomial_coeff_zero _ k (by omega), hp k (by omega)]
theorem transform_eq_eval (χ : AddChar (ZMod n) R) (a : ZMod n → R) (k : ZMod n) :
    transform χ a k = (toPolynomial a).eval (χ k) := by
  classical
  simp only [transform, toPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have h := χ.map_nsmul_eq_pow j.val k
  simpa only [nsmul_eq_mul, ZMod.natCast_zmod_val] using h
theorem transform_coefficients (χ : AddChar (ZMod n) R) (p : Polynomial R)
    (hp : ∀ k, n ≤ k → p.coeff k = 0) (k : ZMod n) :
    transform χ (fun j : ZMod n => p.coeff j.val) k = p.eval (χ k) := by
  rw [transform_eq_eval, toPolynomial_coefficients p hp]
theorem scaled_polynomial_product (χ : AddChar (ZMod n) R) (hχ : Orthogonal χ)
    (p q : Polynomial R)
    (hp : ∀ k, n ≤ k → p.coeff k = 0)
    (hq : ∀ k, n ≤ k → q.coeff k = 0)
    (hpq : ∀ k, n ≤ k → (p * q).coeff k = 0) (k : ZMod n) :
    inverseTransform χ
      (fun j => transform χ (fun i : ZMod n => p.coeff i.val) j *
        transform χ (fun i : ZMod n => q.coeff i.val) j) k =
      (n : R) * (p * q).coeff k.val := by
  have h : (fun j => transform χ (fun i : ZMod n => p.coeff i.val) j *
      transform χ (fun i : ZMod n => q.coeff i.val) j) =
      transform χ (fun i : ZMod n => (p * q).coeff i.val) := by
    funext j
    rw [transform_coefficients χ p hp, transform_coefficients χ q hq,
      transform_coefficients χ (p * q) hpq, Polynomial.eval_mul]
  rw [h, inverseTransform_transform χ hχ]
theorem scaled_vector_product (χ : AddChar (ZMod n) R) (hχ : Orthogonal χ)
    (s : ℕ) (hs : 2 * s ≤ n) (a b : Fin s → R) (k : ZMod n) :
    inverseTransform χ
      (fun j => transform χ (fun i : ZMod n => (vectorPolynomial s a).coeff i.val) j *
        transform χ (fun i : ZMod n => (vectorPolynomial s b).coeff i.val) j) k =
      (n : R) * (vectorPolynomial s a * vectorPolynomial s b).coeff k.val := by
  apply scaled_polynomial_product χ hχ
  · intro l hl
    exact vectorPolynomial_coeff_eq_zero_of_ge s l a (by omega)
  · intro l hl
    exact vectorPolynomial_coeff_eq_zero_of_ge s l b (by omega)
  · intro l hl
    exact vectorPolynomial_mul_coeff_eq_zero_of_ge s l a b (by omega)
theorem scaled_convolution_coefficients (χ : AddChar (ZMod n) R)
    (hχ : Orthogonal χ) (p q : Polynomial R)
    (hp : ∀ k, n ≤ k → p.coeff k = 0)
    (hq : ∀ k, n ≤ k → q.coeff k = 0)
    (hpq : ∀ k, n ≤ k → (p * q).coeff k = 0) (k : ZMod n) :
    (n : R) * convolution (fun i : ZMod n => p.coeff i.val)
      (fun i : ZMod n => q.coeff i.val) k =
      (n : R) * (p * q).coeff k.val := by
  calc
    (n : R) * convolution (fun i : ZMod n => p.coeff i.val)
        (fun i : ZMod n => q.coeff i.val) k =
      inverseTransform χ
        (fun j => transform χ (fun i : ZMod n => p.coeff i.val) j *
          transform χ (fun i : ZMod n => q.coeff i.val) j) k :=
            (scaled_convolution χ hχ _ _ _).symm
    _ = (n : R) * (p * q).coeff k.val :=
      scaled_polynomial_product χ hχ p q hp hq hpq k
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
def cyclicIndexEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun j := ⟨j.val, ZMod.val_lt j⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast_of_lt i.isLt])
  right_inv j := by
    apply ZMod.val_injective n
    simp
@[simp] theorem cyclicIndexEquiv_apply (n : ℕ) [NeZero n] (i : Fin n) :
    cyclicIndexEquiv n i = (i.val : ZMod n) := rfl
@[simp] theorem cyclicIndexEquiv_symm_apply (n : ℕ) [NeZero n] (j : ZMod n) :
    (cyclicIndexEquiv n).symm j = ⟨j.val, ZMod.val_lt j⟩ := rfl
theorem transform_fin {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (χ : AddChar (ZMod n) R) (a : Fin n → R) (k : Fin n) :
    transform χ (fun j => a ((cyclicIndexEquiv n).symm j))
      (cyclicIndexEquiv n k) = finTransform (χ 1) a k := by
  classical
  unfold transform finTransform
  rw [← (cyclicIndexEquiv n).sum_comp
    (fun j : ZMod n => a ((cyclicIndexEquiv n).symm j) * χ (j * (cyclicIndexEquiv n k)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Equiv.symm_apply_apply]
  congr 1
  have h := χ.map_nsmul_eq_pow (i.val * k.val) (1 : ZMod n)
  simpa [nsmul_eq_mul, ← Nat.cast_mul] using h
theorem inverseTransform_eq_transform_neg {n : ℕ} [NeZero n]
    {R : Type*} [CommRing R] (χ : AddChar (ZMod n) R)
    (a : ZMod n → R) (k : ZMod n) :
    inverseTransform χ a k = transform χ a (-k) := by
  simp [inverseTransform, transform, mul_neg]
def negIndex (n : ℕ) [NeZero n] (k : Fin n) : Fin n :=
  (cyclicIndexEquiv n).symm (-(cyclicIndexEquiv n k))
theorem finTransform_scaled_convolution {n : ℕ} [NeZero n]
    {R : Type*} [CommRing R] (χ : AddChar (ZMod n) R)
    (hχ : Orthogonal χ) (d : R) (a b : Fin n → R) (k : Fin n) :
    finTransform (χ 1)
        (fun i => d * (finTransform (χ 1) a i * finTransform (χ 1) b i))
        (negIndex n k) =
      d * (n : R) * convolution
        (fun j => a ((cyclicIndexEquiv n).symm j))
        (fun j => b ((cyclicIndexEquiv n).symm j))
        (cyclicIndexEquiv n k) := by
  let A : ZMod n → R := fun j => a ((cyclicIndexEquiv n).symm j)
  let B : ZMod n → R := fun j => b ((cyclicIndexEquiv n).symm j)
  rw [← transform_fin χ
    (fun i => d * (finTransform (χ 1) a i * finTransform (χ 1) b i))
    (negIndex n k)]
  simp only [negIndex, Equiv.apply_symm_apply]
  simp_rw [← transform_fin χ a, ← transform_fin χ b]
  simp_rw [Equiv.apply_symm_apply]
  rw [← inverseTransform_eq_transform_neg]
  change inverseTransform χ
      (fun j => d * (transform χ A j * transform χ B j))
      (cyclicIndexEquiv n k) = _
  calc
    inverseTransform χ (fun j => d * (transform χ A j * transform χ B j))
        (cyclicIndexEquiv n k) =
      d * inverseTransform χ (fun j => transform χ A j * transform χ B j)
        (cyclicIndexEquiv n k) := by
          unfold inverseTransform
          calc
            (∑ j : ZMod n, d * (transform χ A j * transform χ B j) * χ (-(j * cyclicIndexEquiv n k))) =
              ∑ j : ZMod n, d * ((transform χ A j * transform χ B j) * χ (-(j * cyclicIndexEquiv n k))) := by
                apply Finset.sum_congr rfl
                intro j hj
                ring
            _ = d * ∑ j : ZMod n,
                (transform χ A j * transform χ B j) * χ (-(j * cyclicIndexEquiv n k)) := by
                  rw [Finset.mul_sum]
    _ = d * ((n : R) * convolution A B (cyclicIndexEquiv n k)) := by
      rw [scaled_convolution χ hχ A B]
    _ = d * (n : R) * convolution A B (cyclicIndexEquiv n k) := by ring
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open DivisionFree
open scoped BigOperators
def splitCoefficients {R : Type*} (m n : ℕ) [NeZero m] [NeZero n]
    (x : ZMod (m * n) → R) (k : Fin n) (j : ZMod m) : R :=
  x ((n * j.val + k.val : ℕ) : ZMod (m * n))
def splitInput (m n L : ℕ) [NeZero m] [NeZero n] :
    Circuit (Bool × ZMod (m * n)) (Bool × (Fin L × ZMod m)) :=
  .comp
    (.bundle (fun o : Bool × (Fin L × ZMod m) =>
      if o.2.1.val < n then
        .wire (fun _ : PUnit =>
          (o.1, ((n * o.2.2.val + o.2.1.val : ℕ) : ZMod (m * n))))
      else .zero))
    (.wire (fun o : Bool × (Fin L × ZMod m) => (o, PUnit.unit)))
@[simp] theorem splitInput_eval {R : Type*} [Ring R]
    (m n L : ℕ) [NeZero m] [NeZero n]
    (x : Bool × ZMod (m * n) → R) (b : Bool) (k : Fin L) (j : ZMod m) :
    (splitInput m n L).eval x (b, (k, j)) =
      if k.val < n then
        x (b, ((n * j.val + k.val : ℕ) : ZMod (m * n)))
      else 0 := by
  by_cases h : k.val < n <;> simp [splitInput, h]
theorem splitInput_cost (m n L : ℕ) [NeZero m] [NeZero n] :
    (splitInput m n L).cost = 0 := by
  classical
  simp only [splitInput, Circuit.comp_cost, Circuit.bundle_cost,
    Circuit.wire_cost]
  apply Finset.sum_eq_zero
  intro o ho
  split_ifs <;> simp
theorem splitInput_constantBits (m n L : ℕ) [NeZero m] [NeZero n] :
    (splitInput m n L).constantBits = 0 := by
  classical
  simp only [splitInput, Circuit.comp_constantBits, Circuit.constantBits]
  apply Finset.sum_eq_zero
  intro o ho
  split_ifs <;> simp [Circuit.constantBits]
theorem coefficientSum_split {R S : Type*} [CommRing R] [CommRing S]
    (m n : ℕ) [NeZero m] [NeZero n] (f : R →+* S)
    (x : ZMod (m * n) → R) (w : S) :
    (∑ i : ZMod (m * n), f (x i) * w ^ i.val) =
      ∑ k : Fin n,
        (∑ j : ZMod m,
          f (splitCoefficients m n x k j) * (w ^ n) ^ j.val) * w ^ k.val := by
  classical
  let e : Fin n × Fin m ≃ Fin (m * n) :=
    (Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv
  rw [← (cyclicIndexEquiv (m * n)).sum_comp
      (fun i : ZMod (m * n) =>
        f (x i) * w ^ i.val)]
  simp [cyclicIndexEquiv_apply, Nat.mod_eq_of_lt]
  rw [← e.sum_comp
      (fun p : Fin (m * n) =>
        f (x (p.val : ZMod (m * n))) * w ^ p.val)]
  simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, finProdFinEquiv_apply_val,
    splitCoefficients]
  simp_rw [pow_add, pow_mul, Nat.mul_comm n]
  rw [Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro k
  simp only [Prod.swap]
  rw [Finset.sum_mul]
  apply Fintype.sum_equiv (cyclicIndexEquiv m)
  intro j
  simp [Nat.mod_eq_of_lt j.isLt, add_comm]
  ring
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open DivisionFree
variable (m : ℕ) [NeZero m]
def cyclicShift (e : ZMod m) : Circuit (ZMod m) (ZMod m) :=
  .wire (fun j => j - e)
omit [NeZero m] in
@[simp] theorem cyclicShift_eval (e : ZMod m) {R : Type*} [Ring R] (x : ZMod m → R) (j : ZMod m) :
    (cyclicShift m e).eval x j = x (j - e) := rfl
omit [NeZero m] in
@[simp] theorem cyclicShift_cost (e : ZMod m) : (cyclicShift m e).cost = 0 := rfl
omit [NeZero m] in
@[simp] theorem cyclicShift_constantBits (e : ZMod m) :
    (cyclicShift m e).constantBits = 0 := rfl
def cyclicAdd : Circuit (Bool × ZMod m) (ZMod m) :=
  .comp
    (.bundle (fun j : ZMod m =>
      .comp (.wire (fun b : Bool => (b, j))) .add))
    (.wire (fun j : ZMod m => (j, PUnit.unit)))
@[simp] theorem cyclicAdd_eval {R : Type*} [Ring R]
    (x : Bool × ZMod m → R) (j : ZMod m) :
    (cyclicAdd m).eval x j = x (false, j) + x (true, j) := by
  simp [cyclicAdd]
theorem cyclicAdd_cost : (cyclicAdd m).cost = m := by
  classical
  simp [cyclicAdd]
theorem cyclicAdd_constantBits : (cyclicAdd m).constantBits = 0 := by
  classical
  simp [cyclicAdd, Circuit.constantBits]
def cyclicNeg : Circuit (ZMod m) (ZMod m) :=
  .comp
    (.bundle (fun j : ZMod m =>
      .comp (.wire (fun _ : PUnit => j)) .neg))
    (.wire (fun j : ZMod m => (j, PUnit.unit)))
@[simp] theorem cyclicNeg_eval {R : Type*} [Ring R]
    (x : ZMod m → R) (j : ZMod m) :
    (cyclicNeg m).eval x j = -x j := by
  simp [cyclicNeg]
theorem cyclicNeg_cost : (cyclicNeg m).cost = m := by
  classical
  simp [cyclicNeg]
theorem cyclicNeg_constantBits : (cyclicNeg m).constantBits = 0 := by
  classical
  simp [cyclicNeg, Circuit.constantBits]
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open Polynomial
variable (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
abbrev CyclotomicRing := AdjoinRoot (cyclotomic n R)
noncomputable def cyclotomicRoot : CyclotomicRing R n :=
  AdjoinRoot.root (cyclotomic n R)
instance integerCyclotomicDomain : IsDomain (CyclotomicRing ℤ n) :=
  AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible (NeZero.pos n)).prime
instance integerCyclotomicCharZero : CharZero (CyclotomicRing ℤ n) :=
  charZero_of_injective_ringHom
    (AdjoinRoot.of.injective_of_degree_ne_zero
      (ne_of_gt (degree_cyclotomic_pos n ℤ (NeZero.pos n))))
theorem integerRoot_primitive : IsPrimitiveRoot (cyclotomicRoot ℤ n) n := by
  apply (isRoot_cyclotomic_iff_charZero (NeZero.pos n)).mp
  rw [← map_cyclotomic_int n (CyclotomicRing ℤ n)]
  exact AdjoinRoot.isRoot_root (cyclotomic n ℤ)
noncomputable def cyclotomicBaseChange : CyclotomicRing ℤ n →+* CyclotomicRing R n :=
  AdjoinRoot.map (Int.castRingHom R) (cyclotomic n ℤ) (cyclotomic n R)
    (by rw [map_cyclotomic_int])
omit [NeZero n] in
@[simp] theorem cyclotomicBaseChange_root :
    cyclotomicBaseChange R n (cyclotomicRoot ℤ n) = cyclotomicRoot R n := by
  simp [cyclotomicBaseChange, cyclotomicRoot]
theorem cyclotomicRoot_pow : cyclotomicRoot R n ^ n = 1 := by
  have h := congrArg (cyclotomicBaseChange R n) (integerRoot_primitive n).pow_eq_one
  simpa using h
noncomputable def cyclotomicCharacter : AddChar (ZMod n) (CyclotomicRing R n) :=
  AddChar.zmodChar n (cyclotomicRoot_pow R n)
theorem cyclotomicCharacter_orthogonal : Orthogonal (cyclotomicCharacter R n) := by
  have h := (orthogonal_of_primitive (integerRoot_primitive n)).map
    (cyclotomicBaseChange R n)
  have heq : (cyclotomicBaseChange R n).toMonoidHom.compAddChar
      (AddChar.zmodChar n (integerRoot_primitive n).pow_eq_one) =
      cyclotomicCharacter R n := by
    ext t
    simp [cyclotomicCharacter, AddChar.zmodChar_apply]
  rw [heq] at h
  exact h
theorem cyclotomicSubroot_pow (d : ℕ) (hd : d ∣ n) :
    (cyclotomicRoot R n ^ (n / d)) ^ d = 1 := by
  rw [← pow_mul, Nat.div_mul_cancel hd, cyclotomicRoot_pow]
noncomputable def cyclotomicSubcharacter (d : ℕ) [NeZero d] (hd : d ∣ n) :
    AddChar (ZMod d) (CyclotomicRing R n) :=
  AddChar.zmodChar d (cyclotomicSubroot_pow R n d hd)
theorem cyclotomicSubcharacter_orthogonal (d : ℕ) [NeZero d] (hd : d ∣ n) :
    Orthogonal (cyclotomicSubcharacter R n d hd) := by
  have hw : IsPrimitiveRoot (cyclotomicRoot ℤ n ^ (n / d)) d :=
    IsPrimitiveRoot.pow (NeZero.pos n) (integerRoot_primitive n) (Nat.div_mul_cancel hd).symm
  have h := (orthogonal_of_primitive hw).map (cyclotomicBaseChange R n)
  have heq : (cyclotomicBaseChange R n).toMonoidHom.compAddChar
      (AddChar.zmodChar d hw.pow_eq_one) = cyclotomicSubcharacter R n d hd := by
    ext t
    simp [cyclotomicSubcharacter, AddChar.zmodChar_apply]
  rw [heq] at h
  exact h
theorem cyclotomic_scaled_convolution (a b : ZMod n → CyclotomicRing R n) (k : ZMod n) :
    inverseTransform (cyclotomicCharacter R n)
      (fun j => transform (cyclotomicCharacter R n) a j *
        transform (cyclotomicCharacter R n) b j) k =
      (n : CyclotomicRing R n) * convolution a b k :=
  scaled_convolution _ (cyclotomicCharacter_orthogonal R n) a b k
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
variable {m : ℕ} [NeZero m] {R S : Type*} [CommRing R] [CommRing S]
noncomputable def cyclicEval (f : R →+* S) (χ : AddChar (ZMod m) S)
    (x : ZMod m → R) : S := ∑ j : ZMod m, f (x j) * χ j
@[simp] theorem cyclicEval_zero (f : R →+* S) (χ : AddChar (ZMod m) S) :
    cyclicEval f χ (fun _ => 0) = 0 := by simp [cyclicEval]
@[simp] theorem cyclicEval_add (f : R →+* S) (χ : AddChar (ZMod m) S)
    (x y : ZMod m → R) :
    cyclicEval f χ (fun j => x j + y j) = cyclicEval f χ x + cyclicEval f χ y := by
  simp [cyclicEval, add_mul, Finset.sum_add_distrib]
@[simp] theorem cyclicEval_neg (f : R →+* S) (χ : AddChar (ZMod m) S)
    (x : ZMod m → R) :
    cyclicEval f χ (fun j => -x j) = -cyclicEval f χ x := by
  simp [cyclicEval, Finset.sum_neg_distrib]
theorem cyclicEval_sum {I : Type*} [Fintype I] (f : R →+* S)
    (χ : AddChar (ZMod m) S) (x : I → ZMod m → R) :
    cyclicEval f χ (fun j => ∑ i : I, x i j) = ∑ i : I, cyclicEval f χ (x i) := by
  simp only [cyclicEval, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem cyclicEval_shift (f : R →+* S) (χ : AddChar (ZMod m) S)
    (e : ZMod m) (x : ZMod m → R) :
    cyclicEval f χ (fun j => x (j - e)) = χ e * cyclicEval f χ x := by
  unfold cyclicEval
  calc
    ∑ j : ZMod m, f (x (j - e)) * χ j =
        ∑ j : ZMod m, f (x j) * χ (e + j) := by
      symm
      exact Fintype.sum_bijective _ (AddGroup.addLeft_bijective e) _ _ (by intro j; simp)
    _ = χ e * ∑ j : ZMod m, f (x j) * χ j := by
      simp only [χ.map_add_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
theorem cyclicShift_correct (f : R →+* S) (χ : AddChar (ZMod m) S)
    (e : ZMod m) (x : ZMod m → R) :
    cyclicEval f χ ((cyclicShift m e).eval x) = χ e * cyclicEval f χ x :=
  cyclicEval_shift f χ e x
theorem cyclicEval_eq_polynomial (f : R →+* S) (χ : AddChar (ZMod m) S)
    (x : ZMod m → R) :
    cyclicEval f χ x = (toPolynomial (fun j => f (x j))).eval (χ 1) := by
  simpa [cyclicEval, transform] using transform_eq_eval χ (fun j => f (x j)) 1
theorem cyclicEval_convolution (f : R →+* S) (χ : AddChar (ZMod m) S)
    (x y : ZMod m → R) :
    cyclicEval f χ (convolution x y) = cyclicEval f χ x * cyclicEval f χ y := by
  have h := transform_convolution χ (fun j => f (x j)) (fun j => f (y j)) 1
  simpa [cyclicEval, transform, convolution] using h
noncomputable def toCyclotomic (x : ZMod m → R) : CyclotomicRing R m :=
  cyclicEval (AdjoinRoot.of _) (cyclotomicCharacter R m) x
theorem toCyclotomic_eq_mk (x : ZMod m → R) :
    toCyclotomic x = AdjoinRoot.mk (Polynomial.cyclotomic m R) (toPolynomial x) := by
  simp only [toCyclotomic, cyclicEval, cyclotomicCharacter, AddChar.zmodChar_apply,
    toPolynomial, map_sum, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    AdjoinRoot.mk_C, AdjoinRoot.mk_X, cyclotomicRoot]
theorem toCyclotomic_shift (e : ZMod m) (x : ZMod m → R) :
    toCyclotomic ((cyclicShift m e).eval x) =
      cyclotomicRoot R m ^ e.val * toCyclotomic x :=
  cyclicShift_correct (AdjoinRoot.of _) (cyclotomicCharacter R m) e x
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
noncomputable def coefficientRecombine (m n L : ℕ) [NeZero m] [NeZero n] :
    Circuit (Fin L × ZMod m) (ZMod (m * n)) :=
  scatter fun ij => ((n * ij.2.val + ij.1.val : ℕ) : ZMod (m * n))
theorem coefficientRecombine_cost (m n L : ℕ) [NeZero m] [NeZero n] :
    (coefficientRecombine m n L).cost = L * m := by
  classical
  simp [coefficientRecombine, scatter_cost]
theorem coefficientRecombine_multiplications (m n L : ℕ) [NeZero m] [NeZero n] :
    (coefficientRecombine m n L).multiplications = 0 := by
  simp [coefficientRecombine, scatter_multiplications]
theorem coefficientRecombine_constantBits (m n L : ℕ) [NeZero m] [NeZero n] :
    (coefficientRecombine m n L).constantBits = 0 := by
  simp [coefficientRecombine, scatter_constantBits]
theorem coefficientRecombine_eval {R : Type*} [Ring R]
    (m n L : ℕ) [NeZero m] [NeZero n]
    (x : Fin L × ZMod m → R) (j : ZMod (m * n)) :
    (coefficientRecombine m n L).eval x j =
      ∑ ij : Fin L × ZMod m,
        if ((n * ij.2.val + ij.1.val : ℕ) : ZMod (m * n)) = j then x ij else 0 := by
  simp [coefficientRecombine, scatter_eval]
theorem coefficientRecombine_transform {R S : Type*} [CommRing R] [CommRing S]
    (m n L : ℕ) [NeZero m] [NeZero n]
    (f : R →+* S) (w : S) (hw : w ^ (m * n) = 1)
    (x : Fin L × ZMod m → R) :
    ∑ j : ZMod (m * n),
        f ((coefficientRecombine m n L).eval x j) * w ^ j.val =
      ∑ k : Fin L,
        (∑ j : ZMod m, f (x (k, j)) * (w ^ n) ^ j.val) * w ^ k.val := by
  classical
  let g : Fin L × ZMod m → ZMod (m * n) :=
    fun ij => ((n * ij.2.val + ij.1.val : ℕ) : ZMod (m * n))
  have hmap (j : ZMod (m * n)) :
      f ((scatter g).eval x j) = (scatter g).eval (fun ij => f (x ij)) j := by
    rw [scatter_eval, scatter_eval, map_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    by_cases h : g ij = j <;> simp [h]
  calc
    ∑ j : ZMod (m * n), f ((scatter g).eval x j) * w ^ j.val =
        ∑ ij : Fin L × ZMod m, f (x ij) * w ^ (g ij).val := by
          simp_rw [hmap]
          exact scatter_weighted_sum g (fun ij => f (x ij)) (fun j => w ^ j.val)
    _ = ∑ k : Fin L,
          (∑ j : ZMod m, f (x (k, j)) * (w ^ n) ^ j.val) * w ^ k.val := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro k hk
        calc
          (∑ j : ZMod m, f (x (k, j)) * w ^ (g (k, j)).val) =
              ∑ j : ZMod m, f (x (k, j)) * ((w ^ n) ^ j.val * w ^ k.val) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hpow : w ^ (g (k, j)).val = (w ^ n) ^ j.val * w ^ k.val := by
              dsimp [g]
              rw [ZMod.val_natCast, ← pow_eq_pow_mod (n * j.val + k.val) hw]
              simp [pow_mul, pow_add]
            rw [hpow]
          _ = (∑ j : ZMod m, f (x (k, j)) * (w ^ n) ^ j.val) * w ^ k.val := by
            calc
              (∑ j : ZMod m, f (x (k, j)) * ((w ^ n) ^ j.val * w ^ k.val)) =
                  ∑ j : ZMod m, (f (x (k, j)) * (w ^ n) ^ j.val) * w ^ k.val := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    ring
              _ = (∑ j : ZMod m, f (x (k, j)) * (w ^ n) ^ j.val) * w ^ k.val := by
                    exact (Finset.sum_mul Finset.univ _ _).symm
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
noncomputable section
variable (M : ℕ) [NeZero M]
private def arraySum {I : Type} (a b : Circuit I (ZMod M)) : Circuit I (ZMod M) :=
  .comp (.pair a b)
    (.comp (.wire fun j : Bool × ZMod M => if j.1 then .inr j.2 else .inl j.2)
      (cyclicAdd M))
private theorem arraySum_eval {I : Type} {R : Type*} [Ring R]
    (a b : Circuit I (ZMod M)) (x : I → R) (j : ZMod M) :
    (arraySum M a b).eval x j = a.eval x j + b.eval x j := by
  simp [arraySum]
private theorem arraySum_cost {I : Type} (a b : Circuit I (ZMod M)) :
    (arraySum M a b).cost = a.cost + b.cost + M := by simp [arraySum, cyclicAdd_cost]
private def arraySumList {I : Type} : List (Circuit I (ZMod M)) → Circuit I (ZMod M)
  | [] => .zero
  | a :: as => arraySum M a (arraySumList as)
private theorem arraySumList_eval {I : Type} {R : Type*} [Ring R]
    (ps : List (Circuit I (ZMod M))) (x : I → R) (j : ZMod M) :
    (arraySumList M ps).eval x j = (ps.map fun p => p.eval x j).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [arraySumList, arraySum_eval, ih]
private theorem arraySumList_cost {I : Type} (ps : List (Circuit I (ZMod M))) :
    (arraySumList M ps).cost = (ps.map Circuit.cost).sum + M * ps.length := by
  induction ps with
  | nil => simp [arraySumList]
  | cons p ps ih => simp [arraySumList, arraySum_cost, ih]; ring
private def cyclicStage (s n : ℕ) (hn : 0 < n) (e : ZMod M) :
    Circuit (Fin s × (Fin n × ZMod M)) (Fin (n * s) × ZMod M) :=
  .bundle fun k : Fin (n * s) => arraySumList M
    (Finset.univ.toList.map fun i : Fin s =>
      .wire fun j : ZMod M => (i, (⟨k.val % n, Nat.mod_lt _ hn⟩,
        j - (i.val * k.val) • e)))
private theorem cyclicStage_eval {R : Type*} [Ring R]
    (s n : ℕ) (hn : 0 < n) (e : ZMod M)
    (x : Fin s × (Fin n × ZMod M) → R) (k : Fin (n * s)) (j : ZMod M) :
    (cyclicStage M s n hn e).eval x (k, j) =
      ∑ i : Fin s, x (i, (⟨k.val % n, Nat.mod_lt _ hn⟩, j - (i.val * k.val) • e)) := by
  simp [cyclicStage, arraySumList_eval, List.map_map, Function.comp_def]
private theorem cyclicStage_cost (s n : ℕ) (hn : 0 < n) (e : ZMod M) :
    (cyclicStage M s n hn e).cost = M * s * (n * s) := by
  simp [cyclicStage, arraySumList_cost, List.map_map, Function.comp_def]
  ring
private theorem cyclicStage_correct {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : AddChar (ZMod M) S)
    (s n : ℕ) (hn : 0 < n) (e : ZMod M)
    (x : Fin s × (Fin n × ZMod M) → R) (k : Fin (n * s)) :
    cyclicEval f χ (fun j => (cyclicStage M s n hn e).eval x (k, j)) =
      ∑ i : Fin s, χ e ^ (i.val * k.val) *
        cyclicEval f χ (fun j => x (i, (⟨k.val % n, Nat.mod_lt _ hn⟩, j))) := by
  simp only [cyclicStage_eval]
  rw [cyclicEval_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cyclicEval_shift f χ ((i.val * k.val) • e)
    (fun j => x (i, (⟨k.val % n, Nat.mod_lt _ hn⟩, j))), χ.map_nsmul_eq_pow]
private def cyclicLayer (s n : ℕ) (hn : 0 < n) (e : ZMod M)
    (P : Circuit (Fin n × ZMod M) (Fin n × ZMod M)) :
    Circuit (Fin (n * s) × ZMod M) (Fin (n * s) × ZMod M) :=
  .comp (.bundle fun i : Fin s =>
    .comp (.wire fun j : Fin n × ZMod M => (finProdFinEquiv (j.1, i), j.2)) P)
    (cyclicStage M s n hn e)
private theorem cyclicLayer_cost (s n : ℕ) (hn : 0 < n) (e : ZMod M)
    (P : Circuit (Fin n × ZMod M) (Fin n × ZMod M)) :
    (cyclicLayer M s n hn e P).cost = s * P.cost + M * s * (n * s) := by
  simp [cyclicLayer, cyclicStage_cost]
private theorem cyclicLayer_eval {R : Type*} [CommRing R] (s n : ℕ) (hn : 0 < n) (e : ZMod M)
    (P : Circuit (Fin n × ZMod M) (Fin n × ZMod M))
    (x : Fin (n * s) × ZMod M → R) (k : Fin (n * s)) (j : ZMod M) :
    (cyclicLayer M s n hn e P).eval x (k, j) =
      ∑ i : Fin s, P.eval (fun z => x (finProdFinEquiv (z.1, i), z.2))
        (⟨k.val % n, Nat.mod_lt _ hn⟩, j - (i.val * k.val) • e) := by
  unfold cyclicLayer
  rw [Circuit.eval_comp, cyclicStage_eval]
  simp only [Circuit.eval_bundle, Circuit.eval_comp]
  rfl
def cyclicRadix (s : ℕ) (hs : 0 < s) : (r : ℕ) → (e : ZMod M) →
    Circuit (Fin (s ^ r) × ZMod M) (Fin (s ^ r) × ZMod M)
  | 0, _ => .wire id
  | r + 1, e => cyclicLayer M s (s ^ r) (pow_pos hs r) e
      (cyclicRadix s hs r (s • e))
theorem cyclicRadix_succ_eval {R : Type*} [CommRing R]
    (s : ℕ) (hs : 0 < s) (r : ℕ) (e : ZMod M)
    (x : Fin (s ^ (r + 1)) × ZMod M → R)
    (k : Fin (s ^ (r + 1))) (j : ZMod M) :
    (cyclicRadix M s hs (r + 1) e).eval x (k, j) =
      ∑ i : Fin s, (cyclicRadix M s hs r (s • e)).eval
        (fun z => x (finProdFinEquiv (z.1, i), z.2))
        (⟨k.val % s ^ r, Nat.mod_lt _ (pow_pos hs r)⟩,
          j - (i.val * k.val) • e) := by
  exact cyclicLayer_eval M s (s ^ r) (pow_pos hs r) e _ x k j
theorem cyclicRadix_cost (s : ℕ) (hs : 0 < s) (r : ℕ) (e : ZMod M) :
    (cyclicRadix M s hs r e).cost = M * s * r * s ^ r := by
  induction r generalizing e with
  | zero => simp [cyclicRadix]
  | succ r ih =>
    change (cyclicLayer M s (s ^ r) (pow_pos hs r) e
      (cyclicRadix M s hs r (s • e))).cost = _
    rw [cyclicLayer_cost, ih, pow_succ]
    ring
theorem cyclicRadix_correct {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : AddChar (ZMod M) S) (s : ℕ) (hs : 0 < s) (r : ℕ)
    (e : ZMod M) (he : χ e ^ (s ^ r) = 1)
    (x : Fin (s ^ r) × ZMod M → R) (k : Fin (s ^ r)) :
    cyclicEval f χ (fun j => (cyclicRadix M s hs r e).eval x (k, j)) =
      finTransform (χ e) (fun i => cyclicEval f χ (fun j => x (i, j))) k := by
  induction r generalizing e with
  | zero =>
    have hk : k.val = 0 := by have := k.isLt; simp at this; omega
    have hsub : ∀ j j' : Fin (s ^ 0), j = j' := fun j j' => Fin.ext (by
      have := j.isLt; have := j'.isLt; simp at *; omega)
    show cyclicEval f χ (fun j => x (k, j)) = finTransform (χ e) (fun i => cyclicEval f χ (fun j => x (i, j))) k
    unfold finTransform
    rw [Fintype.sum_eq_single k (fun j hj => absurd (hsub j k) hj)]
    simp [hk]
  | succ r ih =>
    change Fin (s ^ r * s) × ZMod M → R at x
    change Fin (s ^ r * s) at k
    change χ e ^ (s ^ r * s) = 1 at he
    change cyclicEval f χ (fun j =>
      (cyclicLayer M s (s ^ r) (pow_pos hs r) e
        (cyclicRadix M s hs r (s • e))).eval x (k, j)) =
      finTransform (χ e) (fun i => cyclicEval f χ (fun j => x (i, j))) k
    have hroot : χ (s • e) ^ (s ^ r) = 1 := by
      rw [χ.map_nsmul_eq_pow, ← pow_mul, Nat.mul_comm s (s ^ r), he]
    have hmiddle : (Circuit.bundle fun i : Fin s =>
        Circuit.comp (Circuit.wire fun j : Fin (s ^ r) × ZMod M =>
          (finProdFinEquiv (j.1, i), j.2)) (cyclicRadix M s hs r (s • e))).eval x =
        (fun z : Fin s × (Fin (s ^ r) × ZMod M) =>
          (cyclicRadix M s hs r (s • e)).eval
            (fun j => x (finProdFinEquiv (j.1, z.1), j.2)) z.2) := by
      funext z
      simp only [Circuit.eval_bundle, Circuit.eval_comp]
      rfl
    simp only [cyclicLayer, Circuit.eval_comp]
    rw [hmiddle, cyclicStage_correct, finTransform_radix s (s ^ r) (pow_pos hs r) (χ e) he]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [ih (s • e) hroot, χ.map_nsmul_eq_pow]
theorem cyclicRadix_cyclotomic {R : Type*} [CommRing R]
    (s : ℕ) (hs : 0 < s) (r : ℕ) (hdiv : s ^ r ∣ M)
    (x : Fin (s ^ r) × ZMod M → R) (k : Fin (s ^ r)) :
    toCyclotomic (fun j =>
        (cyclicRadix M s hs r (M / s ^ r : ZMod M)).eval x (k, j)) =
      finTransform (cyclotomicRoot R M ^ (M / s ^ r))
        (fun i => toCyclotomic (fun j => x (i, j))) k := by
  let χ := cyclotomicCharacter R M
  have hperiod : (s ^ r) • (M / s ^ r : ZMod M) = 0 := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdiv, ZMod.natCast_self]
  have he : χ (M / s ^ r : ZMod M) ^ (s ^ r) = 1 := by
    rw [← χ.map_nsmul_eq_pow, hperiod, χ.map_zero_eq_one]
  have hchar : χ (M / s ^ r : ZMod M) = cyclotomicRoot R M ^ (M / s ^ r) := by
    change cyclotomicRoot R M ^ (M / s ^ r : ZMod M).val = _
    rw [ZMod.val_natCast, ← pow_eq_pow_mod _ (cyclotomicRoot_pow R M)]
  have h := cyclicRadix_correct M (AdjoinRoot.of _) χ s hs r _ he x k
  simpa only [toCyclotomic, hchar] using h
private theorem arraySum_multiplications {I : Type} (a b : Circuit I (ZMod M)) :
    (arraySum M a b).multiplications = a.multiplications + b.multiplications := by
  simp [arraySum, cyclicAdd, Circuit.multiplications]
private theorem arraySumList_multiplications {I : Type}
    (ps : List (Circuit I (ZMod M))) :
    (arraySumList M ps).multiplications = (ps.map Circuit.multiplications).sum := by
  induction ps with
  | nil => rfl
  | cons a as ih => simp [arraySumList, arraySum_multiplications, ih]
private theorem arraySum_constantBits {I : Type} (a b : Circuit I (ZMod M)) :
    (arraySum M a b).constantBits = a.constantBits + b.constantBits := by
  simp [arraySum, cyclicAdd, Circuit.constantBits]
private theorem arraySumList_constantBits {I : Type}
    (ps : List (Circuit I (ZMod M))) :
    (arraySumList M ps).constantBits = (ps.map Circuit.constantBits).sum := by
  induction ps with
  | nil => rfl
  | cons a as ih => simp [arraySumList, arraySum_constantBits, ih]
private theorem arraySum_negations {I : Type} (a b : Circuit I (ZMod M)) :
    (arraySum M a b).negations = a.negations + b.negations := by
  simp [arraySum, cyclicAdd, Circuit.negations]
private theorem arraySumList_negations {I : Type}
    (ps : List (Circuit I (ZMod M))) :
    (arraySumList M ps).negations = (ps.map Circuit.negations).sum := by
  induction ps with
  | nil => rfl
  | cons a as ih => simp [arraySumList, arraySum_negations, ih]
private theorem cyclicStage_multiplications (s n : ℕ) (hn : 0 < n) (e : ZMod M) :
    (cyclicStage M s n hn e).multiplications = 0 := by
  simp [cyclicStage, arraySumList_multiplications]
private theorem cyclicStage_constantBits (s n : ℕ) (hn : 0 < n) (e : ZMod M) :
    (cyclicStage M s n hn e).constantBits = 0 := by
  simp [cyclicStage, arraySumList_constantBits, Circuit.constantBits]
private theorem cyclicStage_negations (s n : ℕ) (hn : 0 < n) (e : ZMod M) :
    (cyclicStage M s n hn e).negations = 0 := by
  simp [cyclicStage, arraySumList_negations, Circuit.negations]
private theorem cyclicLayer_multiplications (s n : ℕ) (hn : 0 < n) (e : ZMod M)
    (P : Circuit (Fin n × ZMod M) (Fin n × ZMod M)) :
    (cyclicLayer M s n hn e P).multiplications = s * P.multiplications := by
  simp [cyclicLayer, cyclicStage_multiplications]
private theorem cyclicLayer_constantBits (s n : ℕ) (hn : 0 < n) (e : ZMod M)
    (P : Circuit (Fin n × ZMod M) (Fin n × ZMod M)) :
    (cyclicLayer M s n hn e P).constantBits = s * P.constantBits := by
  simp [cyclicLayer, cyclicStage_constantBits, Circuit.constantBits]
private theorem cyclicLayer_negations (s n : ℕ) (hn : 0 < n) (e : ZMod M)
    (P : Circuit (Fin n × ZMod M) (Fin n × ZMod M)) :
    (cyclicLayer M s n hn e P).negations = s * P.negations := by
  simp [cyclicLayer, cyclicStage_negations, Circuit.negations]
theorem cyclicRadix_multiplications (s : ℕ) (hs : 0 < s) (r : ℕ) (e : ZMod M) :
    (cyclicRadix M s hs r e).multiplications = 0 := by
  induction r generalizing e with
  | zero => simp [cyclicRadix]
  | succ r ih =>
    change (cyclicLayer M s (s ^ r) (pow_pos hs r) e
      (cyclicRadix M s hs r (s • e))).multiplications = 0
    rw [cyclicLayer_multiplications, ih]
    simp
theorem cyclicRadix_constantBits (s : ℕ) (hs : 0 < s) (r : ℕ) (e : ZMod M) :
    (cyclicRadix M s hs r e).constantBits = 0 := by
  induction r generalizing e with
  | zero => simp [cyclicRadix, Circuit.constantBits]
  | succ r ih =>
    change (cyclicLayer M s (s ^ r) (pow_pos hs r) e
      (cyclicRadix M s hs r (s • e))).constantBits = 0
    rw [cyclicLayer_constantBits, ih]
    simp
theorem cyclicRadix_negations (s : ℕ) (hs : 0 < s) (r : ℕ) (e : ZMod M) :
    (cyclicRadix M s hs r e).negations = 0 := by
  induction r generalizing e with
  | zero => simp [cyclicRadix, Circuit.negations]
  | succ r ih =>
    change (cyclicLayer M s (s ^ r) (pow_pos hs r) e
      (cyclicRadix M s hs r (s • e))).negations = 0
    rw [cyclicLayer_negations, ih]
    simp
end
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
noncomputable section
variable (M : ℕ) [NeZero M]
def forwardPair (s : ℕ) (hs : 0 < s) (r : ℕ) (e : ZMod M) :
    Circuit (Bool × (Fin (s ^ r) × ZMod M)) (Bool × (Fin (s ^ r) × ZMod M)) :=
  .bundle fun b : Bool =>
    .comp (.wire fun j => (b, j)) (cyclicRadix M s hs r e)
private theorem forwardPair_cost (s : ℕ) (hs : 0 < s) (r : ℕ) (e : ZMod M) :
    (forwardPair M s hs r e).cost = 2 * (M * s * r * s ^ r) := by
  simp [forwardPair, cyclicRadix_cost, two_mul]
def pointwise (n : ℕ) (P : Circuit (Bool × ZMod M) (ZMod M)) :
    Circuit (Bool × (Fin n × ZMod M)) (Fin n × ZMod M) :=
  .bundle fun k : Fin n => .comp (.wire fun j : Bool × ZMod M => (j.1, (k, j.2))) P
private theorem pointwise_cost (n : ℕ) (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (pointwise M n P).cost = n * P.cost := by simp [pointwise]
def cyclicProduct (s : ℕ) (hs : 0 < s) (r : ℕ) [NeZero (s ^ r)]
    (e : ZMod M) (P : Circuit (Bool × ZMod M) (ZMod M)) :
    Circuit (Bool × (Fin (s ^ r) × ZMod M)) (Fin (s ^ r) × ZMod M) :=
  .comp (forwardPair M s hs r e)
    (.comp (pointwise M (s ^ r) P)
      (.comp (cyclicRadix M s hs r e)
        (.wire fun j => (negIndex (s ^ r) j.1, j.2))))
theorem cyclicProduct_cost (s : ℕ) (hs : 0 < s) (r : ℕ) [NeZero (s ^ r)]
    (e : ZMod M) (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (cyclicProduct M s hs r e P).cost =
      3 * M * s * r * s ^ r + s ^ r * P.cost := by
  simp only [cyclicProduct, Circuit.comp_cost, Circuit.wire_cost,
    forwardPair_cost, pointwise_cost, cyclicRadix_cost]
  ring
theorem cyclicProduct_correct {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : AddChar (ZMod M) S)
    (s : ℕ) (hs : 0 < s) (r : ℕ) [NeZero (s ^ r)]
    (ψ : AddChar (ZMod (s ^ r)) S) (hψ : Orthogonal ψ)
    (e : ZMod M) (he : χ e = ψ 1) (d : S)
    (P : Circuit (Bool × ZMod M) (ZMod M))
    (hP : ∀ z : Bool × ZMod M → R,
      cyclicEval f χ (P.eval z) = d *
        (cyclicEval f χ (fun j => z (false, j)) * cyclicEval f χ (fun j => z (true, j))))
    (x : Bool × (Fin (s ^ r) × ZMod M) → R) (k : Fin (s ^ r)) :
    cyclicEval f χ (fun j => (cyclicProduct M s hs r e P).eval x (k, j)) =
      d * (s ^ r : ℕ) * convolution
        (fun i => cyclicEval f χ (fun j => x (false, ((cyclicIndexEquiv (s ^ r)).symm i, j))))
        (fun i => cyclicEval f χ (fun j => x (true, ((cyclicIndexEquiv (s ^ r)).symm i, j))))
        (cyclicIndexEquiv (s ^ r) k) := by
  have hroot : χ e ^ (s ^ r) = 1 := by
    rw [he, ← ψ.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  let A : Fin (s ^ r) → S := fun i => cyclicEval f χ (fun j => x (false, (i, j)))
  let B : Fin (s ^ r) → S := fun i => cyclicEval f χ (fun j => x (true, (i, j)))
  let y := (forwardPair M s hs r e).eval x
  let z := (pointwise M (s ^ r) P).eval y
  have hy (b : Bool) (i : Fin (s ^ r)) :
      cyclicEval f χ (fun j => y (b, (i, j))) =
        finTransform (χ e) (fun t => cyclicEval f χ (fun j => x (b, (t, j)))) i := by
    have hh : (fun j => y (b, (i, j))) =
        (fun j => (cyclicRadix M s hs r e).eval (fun t => x (b, t)) (i, j)) := by
      funext j
      simp only [y, forwardPair, Circuit.eval_bundle, Circuit.eval_comp]
      rfl
    rw [hh]
    exact cyclicRadix_correct M f χ s hs r e hroot _ i
  have hz (i : Fin (s ^ r)) : cyclicEval f χ (fun j => z (i, j)) =
      d * (finTransform (ψ 1) A i * finTransform (ψ 1) B i) := by
    have hh : (fun j => z (i, j)) = P.eval (fun j => y (j.1, (i, j.2))) := by
      funext j
      simp only [z, pointwise, Circuit.eval_bundle, Circuit.eval_comp]
      rfl
    rw [hh]
    rw [hP, hy false, hy true, he]
  have hzfun : (fun i => cyclicEval f χ (fun j => z (i, j))) =
      (fun i => d * (finTransform (ψ 1) A i * finTransform (ψ 1) B i)) := funext hz
  have h := cyclicRadix_correct M f χ s hs r e hroot z (negIndex (s ^ r) k)
  rw [hzfun, he, finTransform_scaled_convolution ψ hψ d A B k] at h
  simpa only [cyclicProduct, Circuit.eval_comp, Circuit.eval_wire, z, y, A, B] using h
end
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open DivisionFree
open scoped BigOperators
private def cyclicProductTerm (M : ℕ) (k j : ZMod M) :
    Circuit (Bool × ZMod M) PUnit :=
  .comp (.wire (fun b : Bool => if b then (true, k - j) else (false, j))) .mul
private theorem sumList_constantBits {I : Type} (ps : List (Circuit I PUnit))
    (h : ∀ p ∈ ps, p.constantBits = 0) :
    (Circuit.sumList ps).constantBits = 0 := by
  induction ps with
  | nil => simp [Circuit.sumList, Circuit.constantBits]
  | cons p ps ih =>
      have hp : p.constantBits = 0 := h p (by simp)
      have hps : ∀ q ∈ ps, q.constantBits = 0 := by
        intro q hq
        exact h q (by simp [hq])
      simp [Circuit.sumList, Circuit.sum, Circuit.constantBits, hp, ih hps]
noncomputable def cyclicSchoolbook (M : ℕ) [NeZero M] :
    Circuit (Bool × ZMod M) (ZMod M) :=
  .comp (.bundle fun k => Circuit.sumList
    (Finset.univ.toList.map (cyclicProductTerm M k)))
    (.wire fun k => (k, PUnit.unit))
theorem cyclicProductTerm_cost (M : ℕ) (k j : ZMod M) :
    (cyclicProductTerm M k j).cost = 1 := by
  simp [cyclicProductTerm]
theorem cyclicSchoolbook_eval {R : Type*} [CommRing R]
    (M : ℕ) [NeZero M] (x : Bool × ZMod M → R) (k : ZMod M) :
    (cyclicSchoolbook M).eval x k =
      ∑ j : ZMod M, x (false, j) * x (true, k - j) := by
  classical
  simp [cyclicSchoolbook, cyclicProductTerm, Circuit.sumList_eval,
    List.map_map, Function.comp_def]
theorem cyclicSchoolbook_eq_convolution {R : Type*} [CommRing R]
    (M : ℕ) [NeZero M] (x : Bool × ZMod M → R) (k : ZMod M) :
    (cyclicSchoolbook M).eval x k =
      convolution (fun j => x (false, j)) (fun j => x (true, j)) k := by
  rw [cyclicSchoolbook_eval]
  rfl
theorem cyclicSchoolbook_cost (M : ℕ) [NeZero M] :
    (cyclicSchoolbook M).cost = 2 * M ^ 2 := by
  classical
  simp [cyclicSchoolbook, cyclicProductTerm, Circuit.sumList_cost,
    List.map_map, Function.comp_def, ZMod.card]
  ring
theorem cyclicSchoolbook_constantBits (M : ℕ) [NeZero M] :
    (cyclicSchoolbook M).constantBits = 0 := by
  classical
  simp only [cyclicSchoolbook, Circuit.comp_constantBits, Circuit.constantBits]
  apply Finset.sum_eq_zero
  intro k hk
  apply sumList_constantBits
  intro p hp
  rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
  simp [cyclicProductTerm, Circuit.constantBits]
private theorem sumList_multiplications_eq_length {I : Type}
    (ps : List (Circuit I PUnit)) (h : ∀ p ∈ ps, p.multiplications = 1) :
    (Circuit.sumList ps).multiplications = ps.length := by
  induction ps with
  | nil => simp [Circuit.sumList]
  | cons p ps ih =>
      have hp := h p (by simp)
      have hps : ∀ q ∈ ps, q.multiplications = 1 := by
        intro q hq
        exact h q (by simp [hq])
      simp [Circuit.sumList, hp, ih hps]
      omega
theorem cyclicSchoolbook_multiplications_eq (M : ℕ) [NeZero M] :
    (cyclicSchoolbook M).multiplications = M ^ 2 := by
  classical
  unfold cyclicSchoolbook
  change (∑ k : ZMod M,
      (Circuit.sumList (Finset.univ.toList.map (cyclicProductTerm M k))).multiplications) = M ^ 2
  calc
    (∑ k : ZMod M,
        (Circuit.sumList (Finset.univ.toList.map (cyclicProductTerm M k))).multiplications) =
        ∑ _k : ZMod M, M := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [sumList_multiplications_eq_length]
          · simp [ZMod.card]
          · intro p hp
            rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
            simp [cyclicProductTerm]
    _ = M ^ 2 := by simp [ZMod.card, pow_two]
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
theorem cyclicProduct_polynomial_correct
    {M : ℕ} [NeZero M] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : AddChar (ZMod M) S)
    (s : ℕ) (hs : 0 < s) (r : ℕ) [NeZero (s ^ r)]
    (ψ : AddChar (ZMod (s ^ r)) S) (hψ : Orthogonal ψ)
    (e : ZMod M) (he : χ e = ψ 1) (d : S)
    (P : Circuit (Bool × ZMod M) (ZMod M))
    (hP : ∀ z : Bool × ZMod M → R,
      cyclicEval f χ (P.eval z) = d *
        (cyclicEval f χ (fun j => z (false, j)) *
          cyclicEval f χ (fun j => z (true, j))))
    (p q : Polynomial S)
    (hp : ∀ k, s ^ r ≤ k → p.coeff k = 0)
    (hq : ∀ k, s ^ r ≤ k → q.coeff k = 0)
    (hpq : ∀ k, s ^ r ≤ k → (p * q).coeff k = 0)
    (x : Bool × (Fin (s ^ r) × ZMod M) → R)
    (hx₀ : ∀ i : Fin (s ^ r),
      cyclicEval f χ (fun j => x (false, (i, j))) = p.coeff i.val)
    (hx₁ : ∀ i : Fin (s ^ r),
      cyclicEval f χ (fun j => x (true, (i, j))) = q.coeff i.val)
    (k : Fin (s ^ r)) :
    cyclicEval f χ (fun j =>
      (cyclicProduct M s hs r e P).eval x (k, j)) =
      d * ((s ^ r : ℕ) : S) * (p * q).coeff k.val := by
  have hstep := cyclicProduct_correct M f χ s hs r ψ hψ e he d P hP x k
  have hA : ∀ i : ZMod (s ^ r),
      cyclicEval f χ (fun j => x (false, ((cyclicIndexEquiv (s ^ r)).symm i, j))) =
        p.coeff i.val := by
    intro i
    simpa [cyclicIndexEquiv] using hx₀ ((cyclicIndexEquiv (s ^ r)).symm i)
  have hB : ∀ i : ZMod (s ^ r),
      cyclicEval f χ (fun j => x (true, ((cyclicIndexEquiv (s ^ r)).symm i, j))) =
        q.coeff i.val := by
    intro i
    simpa [cyclicIndexEquiv] using hx₁ ((cyclicIndexEquiv (s ^ r)).symm i)
  rw [hstep]
  simp_rw [hA, hB]
  have hscaled := scaled_convolution_coefficients ψ hψ p q hp hq hpq
    (cyclicIndexEquiv (s ^ r) k)
  calc
    d * ((s ^ r : ℕ) : S) *
        convolution (fun i : ZMod (s ^ r) => p.coeff i.val)
          (fun i : ZMod (s ^ r) => q.coeff i.val) (cyclicIndexEquiv (s ^ r) k) =
        d * (((s ^ r : ℕ) : S) *
          convolution (fun i : ZMod (s ^ r) => p.coeff i.val)
            (fun i : ZMod (s ^ r) => q.coeff i.val) (cyclicIndexEquiv (s ^ r) k)) := by simp [mul_assoc]
    _ = d * (((s ^ r : ℕ) : S) * (p * q).coeff (cyclicIndexEquiv (s ^ r) k).val) := by
      rw [hscaled]
    _ = d * ((s ^ r : ℕ) : S) * (p * q).coeff k.val := by
      have hkval : (cyclicIndexEquiv (s ^ r) k).val = k.val := by
        simp [cyclicIndexEquiv, ZMod.val_natCast_of_lt k.isLt]
      rw [hkval]
      simp [mul_assoc]
theorem cyclicSchoolbook_correct {M : ℕ} [NeZero M]
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : AddChar (ZMod M) S)
    (x : Bool × ZMod M → R) :
    cyclicEval f χ (fun j => (cyclicSchoolbook M).eval x j) =
      cyclicEval f χ (fun j => x (false, j)) *
        cyclicEval f χ (fun j => x (true, j)) := by
  have heval : (fun j => (cyclicSchoolbook M).eval x j) =
      convolution (fun j => x (false, j)) (fun j => x (true, j)) := by
    funext j
    exact cyclicSchoolbook_eval M x j
  rw [heval]
  exact cyclicEval_convolution f χ _ _
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
open PolynomialArithmetic
noncomputable section
variable (m n : ℕ) [NeZero m] [NeZero n]
def extensionProduct (s : ℕ) (hs : 0 < s) (r : ℕ) [NeZero (s ^ r)]
    (P : Circuit (Bool × ZMod m) (ZMod m)) :
    Circuit (Bool × ZMod (m * n)) (ZMod (m * n)) :=
  .comp (splitInput m n (s ^ r))
    (.comp (cyclicProduct m s hs r ((m / s ^ r : ℕ) : ZMod m) P)
      (coefficientRecombine m n (s ^ r)))
theorem extensionProduct_cost (s : ℕ) (hs : 0 < s) (r : ℕ) [NeZero (s ^ r)]
    (P : Circuit (Bool × ZMod m) (ZMod m)) :
    (extensionProduct m n s hs r P).cost =
      3 * m * s * r * s ^ r + s ^ r * P.cost + s ^ r * m := by
  simp [extensionProduct, splitInput_cost, cyclicProduct_cost,
    coefficientRecombine_cost, Nat.add_assoc]
omit [NeZero n] in
theorem toCyclotomic_map_sum {R T : Type*} [CommRing R] [CommRing T]
    (τ : CyclotomicRing R m →+* T) (f : R →+* T) (w : T)
    (hτ : ∀ a, τ (AdjoinRoot.of _ a) = f a)
    (hroot : τ (cyclotomicRoot R m) = w ^ n) (x : ZMod m → R) :
    τ (toCyclotomic x) = ∑ j : ZMod m, f (x j) * (w ^ n) ^ j.val := by
  simp only [toCyclotomic, cyclicEval, cyclotomicCharacter, AddChar.zmodChar_apply,
    map_sum, map_mul, map_pow, hτ, hroot]
private theorem splitInput_coefficients {R : Type*} [CommRing R]
    (L : ℕ) (x : Bool × ZMod (m * n) → R) (b : Bool) (i : Fin L) :
    toCyclotomic (fun j => (splitInput m n L).eval x (b, (i, j))) =
      (vectorPolynomial n (fun k =>
        toCyclotomic (splitCoefficients m n (fun j => x (b, j)) k))).coeff i.val := by
  by_cases hi : i.val < n
  · rw [vectorPolynomial_coeff_of_lt n i.val _ hi]
    congr 1
    funext j
    simp [splitInput_eval, hi, splitCoefficients]
  · rw [vectorPolynomial_coeff_eq_zero_of_ge n i.val _ (by omega)]
    simp [splitInput_eval, hi, toCyclotomic]
theorem extensionProduct_correct {R T : Type*} [CommRing R] [CommRing T]
    (s : ℕ) (hs : 0 < s) (r : ℕ) [NeZero (s ^ r)]
    (hlen : 2 * n ≤ s ^ r) (hdiv : s ^ r ∣ m)
    (τ : CyclotomicRing R m →+* T) (f : R →+* T) (w : T)
    (hτ : ∀ a, τ (AdjoinRoot.of _ a) = f a)
    (hroot : τ (cyclotomicRoot R m) = w ^ n) (hw : w ^ (m * n) = 1)
    (d : CyclotomicRing R m) (P : Circuit (Bool × ZMod m) (ZMod m))
    (hP : ∀ z : Bool × ZMod m → R, toCyclotomic (P.eval z) = d *
      (toCyclotomic (fun j => z (false, j)) * toCyclotomic (fun j => z (true, j))))
    (x : Bool × ZMod (m * n) → R) :
    (∑ j : ZMod (m * n), f ((extensionProduct m n s hs r P).eval x j) * w ^ j.val) =
      τ d * (s ^ r : ℕ) *
        ((∑ j : ZMod (m * n), f (x (false, j)) * w ^ j.val) *
          (∑ j : ZMod (m * n), f (x (true, j)) * w ^ j.val)) := by
  let A (b : Bool) := vectorPolynomial n (fun k =>
    toCyclotomic (splitCoefficients m n (fun j => x (b, j)) k))
  let y := (splitInput m n (s ^ r)).eval x
  let z := (cyclicProduct m s hs r ((m / s ^ r : ℕ) : ZMod m) P).eval y
  have hA (b : Bool) (k : ℕ) (hk : s ^ r ≤ k) : (A b).coeff k = 0 :=
    vectorPolynomial_coeff_eq_zero_of_ge n k _ (by omega)
  have hAB (k : ℕ) (hk : s ^ r ≤ k) : (A false * A true).coeff k = 0 :=
    vectorPolynomial_mul_coeff_eq_zero_of_ge n k _ _ (by omega)
  have he : cyclotomicCharacter R m ((m / s ^ r : ℕ) : ZMod m) =
      cyclotomicSubcharacter R m (s ^ r) hdiv 1 := by
    unfold cyclotomicCharacter cyclotomicSubcharacter
    rw [show (1 : ZMod (s ^ r)) = ((1 : ℕ) : ZMod (s ^ r)) by simp]
    rw [AddChar.zmodChar_apply', AddChar.zmodChar_apply', pow_one]
  have hz (k : Fin (s ^ r)) : toCyclotomic (fun j => z (k, j)) =
      d * (s ^ r : ℕ) * (A false * A true).coeff k.val := by
    exact cyclicProduct_polynomial_correct (AdjoinRoot.of _) (cyclotomicCharacter R m)
      s hs r (cyclotomicSubcharacter R m (s ^ r) hdiv)
      (cyclotomicSubcharacter_orthogonal R m (s ^ r) hdiv) _ he d P hP
      (A false) (A true) (hA false) (hA true) hAB y
      (splitInput_coefficients m n (s ^ r) x false)
      (splitInput_coefficients m n (s ^ r) x true) k
  have hzpoly : vectorPolynomial (s ^ r) (fun k => toCyclotomic (fun j => z (k, j))) =
      Polynomial.C (d * (s ^ r : ℕ)) * (A false * A true) := by
    apply Polynomial.ext
    intro k
    by_cases hk : k < s ^ r
    · rw [vectorPolynomial_coeff_of_lt (s ^ r) k _ hk, hz, Polynomial.coeff_C_mul]
    · rw [vectorPolynomial_coeff_eq_zero_of_ge (s ^ r) k _ (by omega),
        Polynomial.coeff_C_mul, hAB k (by omega), mul_zero]
  have hAeval (b : Bool) : (A b).eval₂ τ w =
      ∑ j : ZMod (m * n), f (x (b, j)) * w ^ j.val := by
    rw [coefficientSum_split m n f (fun j => x (b, j)) w]
    simp only [A, vectorPolynomial_eval₂, toCyclotomic_map_sum m n τ f w hτ hroot]
  calc
    _ = ∑ k : Fin (s ^ r),
        (∑ j : ZMod m, f (z (k, j)) * (w ^ n) ^ j.val) * w ^ k.val := by
      have h := coefficientRecombine_transform m n (s ^ r) f w hw z
      simpa only [extensionProduct, Circuit.eval_comp, z, y] using h
    _ = (vectorPolynomial (s ^ r) (fun k => toCyclotomic (fun j => z (k, j)))).eval₂ τ w := by
      simp only [vectorPolynomial_eval₂, toCyclotomic_map_sum m n τ f w hτ hroot]
    _ = τ d * (s ^ r : ℕ) *
        ((∑ j : ZMod (m * n), f (x (false, j)) * w ^ j.val) *
          (∑ j : ZMod (m * n), f (x (true, j)) * w ^ j.val)) := by
      rw [hzpoly, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        hAeval false, hAeval true, map_mul, map_natCast]
end
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open DivisionFree
def blockReduction (p m : ℕ) :
    Circuit (Fin (p + 1) × Fin m) (Fin p × Fin m) :=
  .comp
    (.bundle (fun ij : Fin p × Fin m =>
      Circuit.sum
        (.wire (fun _ : PUnit => (ij.1.castSucc, ij.2)))
        (Circuit.negative (.wire (fun _ : PUnit => (Fin.last p, ij.2))))))
    (.wire (fun ij : Fin p × Fin m => (ij, PUnit.unit)))
@[simp] theorem blockReduction_eval {R : Type*} [Ring R]
    (p m : ℕ) (x : Fin (p + 1) × Fin m → R) (i : Fin p) (j : Fin m) :
    (blockReduction p m).eval x (i, j) =
      x (i.castSucc, j) - x (Fin.last p, j) := by
  simp [blockReduction, sub_eq_add_neg]
theorem blockReduction_cost (p m : ℕ) :
    (blockReduction p m).cost = 2 * p * m := by
  classical
  simp [blockReduction, mul_comm, mul_left_comm, mul_assoc]
theorem blockReduction_multiplications (p m : ℕ) :
    (blockReduction p m).multiplications = 0 := by
  classical
  simp [blockReduction]
theorem blockReduction_constantBits (p m : ℕ) :
    (blockReduction p m).constantBits = 0 := by
  classical
  simp [blockReduction, Circuit.constantBits, Circuit.sum, Circuit.negative]
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open DivisionFree
def blockPadding (p m : ℕ) :
    Circuit (Fin p × Fin m) (Fin (p + 1) × Fin m) :=
  .comp
    (.bundle (fun ij : Fin (p + 1) × Fin m =>
      Fin.lastCases
        (.zero : Circuit (Fin p × Fin m) PUnit)
        (fun i => .wire (fun _ : PUnit => (i, ij.2))) ij.1))
    (.wire (fun ij : Fin (p + 1) × Fin m => (ij, PUnit.unit)))
@[simp] theorem blockPadding_eval_castSucc {R : Type*} [Ring R]
    (p m : ℕ) (x : Fin p × Fin m → R) (i : Fin p) (j : Fin m) :
    (blockPadding p m).eval x (i.castSucc, j) = x (i, j) := by
  simp [blockPadding]
@[simp] theorem blockPadding_eval_last {R : Type*} [Ring R]
    (p m : ℕ) (x : Fin p × Fin m → R) (j : Fin m) :
    (blockPadding p m).eval x (Fin.last p, j) = 0 := by
  simp [blockPadding]
theorem blockPadding_cost (p m : ℕ) : (blockPadding p m).cost = 0 := by
  classical
  simp only [blockPadding, Circuit.comp_cost, Circuit.bundle_cost, Circuit.wire_cost]
  apply Finset.sum_eq_zero
  intro ij hij
  refine Fin.lastCases ?_ (fun i => ?_) ij.1 <;> simp
theorem blockPadding_multiplications (p m : ℕ) :
    (blockPadding p m).multiplications = 0 := by
  classical
  simp only [blockPadding, Circuit.comp_multiplications,
    Circuit.bundle_multiplications, Circuit.wire_multiplications]
  apply Finset.sum_eq_zero
  intro ij hij
  refine Fin.lastCases ?_ (fun i => ?_) ij.1 <;> simp
theorem blockPadding_constantBits (p m : ℕ) :
    (blockPadding p m).constantBits = 0 := by
  classical
  simp only [blockPadding, Circuit.comp_constantBits, Circuit.constantBits]
  apply Finset.sum_eq_zero
  intro ij hij
  refine Fin.lastCases ?_ (fun i => ?_) ij.1 <;> simp [Circuit.constantBits]
def blockNormalize (p m : ℕ) :
    Circuit (Fin (p + 1) × Fin m) (Fin (p + 1) × Fin m) :=
  .comp (blockReduction p m) (blockPadding p m)
theorem blockNormalize_cost (p m : ℕ) :
    (blockNormalize p m).cost = 2 * p * m := by
  simp [blockNormalize, blockReduction_cost, blockPadding_cost]
@[simp] theorem blockNormalize_eval_last {R : Type*} [Ring R]
    (p m : ℕ) (x : Fin (p + 1) × Fin m → R) (j : Fin m) :
    (blockNormalize p m).eval x (Fin.last p, j) = 0 := by
  simp [blockNormalize]
@[simp] theorem blockNormalize_eval_castSucc {R : Type*} [Ring R]
    (p m : ℕ) (x : Fin (p + 1) × Fin m → R) (i : Fin p) (j : Fin m) :
    (blockNormalize p m).eval x (i.castSucc, j) =
      x (i.castSucc, j) - x (Fin.last p, j) := by
  simp [blockNormalize, blockReduction_eval]
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
open PolynomialArithmetic
variable {R S : Type*} [CommRing R] [CommRing S]
noncomputable def blockEval {p m : ℕ} (f : R →+* S) (w : S)
    (x : Fin p × Fin m → R) : S :=
  ∑ i : Fin p, w ^ (m * i.val) * ∑ j : Fin m, f (x (i, j)) * w ^ j.val
theorem blockPadding_correct (p m : ℕ) (f : R →+* S) (w : S)
    (x : Fin p × Fin m → R) :
    blockEval f w ((blockPadding p m).eval x) = blockEval f w x := by
  unfold blockEval
  rw [Fin.sum_univ_castSucc]
  simp
theorem blockReduction_correct (p m : ℕ) (f : R →+* S) (w : S)
    (hw : ∑ i : Fin (p + 1), w ^ (m * i.val) = 0)
    (x : Fin (p + 1) × Fin m → R) :
    blockEval f w ((blockReduction p m).eval x) = blockEval f w x := by
  classical
  unfold blockEval
  simp only [blockReduction_eval, map_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [← Finset.sum_mul, Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_castSucc] at hw
  simp only [Fin.val_castSucc, Fin.val_last] at hw ⊢
  linear_combination -(∑ j : Fin m, f (x (Fin.last p, j)) * w ^ j.val) * hw
theorem blockNormalize_correct (p m : ℕ) (f : R →+* S) (w : S)
    (hw : ∑ i : Fin (p + 1), w ^ (m * i.val) = 0)
    (x : Fin (p + 1) × Fin m → R) :
    blockEval f w ((blockNormalize p m).eval x) = blockEval f w x := by
  have h : (blockNormalize p m).eval x =
      (blockPadding p m).eval ((blockReduction p m).eval x) := by
    funext j
    simp [blockNormalize]
  rw [h, blockPadding_correct, blockReduction_correct p m f w hw]
theorem blockEval_eq_polynomial {p m : ℕ} (f : R →+* S) (w : S)
    (x : Fin p × Fin m → R) :
    blockEval f w x =
      (vectorPolynomial (p * m) (fun i => x (finProdFinEquiv.symm i))).eval₂ f w := by
  classical
  simp only [vectorPolynomial, Polynomial.ofFn_eq_sum_monomial,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
  rw [← finProdFinEquiv.sum_comp (fun i : Fin (p * m) =>
    f (x (finProdFinEquiv.symm i)) * w ^ i.val), Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, finProdFinEquiv_apply_val, blockEval,
    Finset.mul_sum, pow_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem cyclotomicRoot_geom_sum (p q : ℕ) (hp : p.Prime) :
    ∑ i : Fin p, cyclotomicRoot R (p ^ (q + 1)) ^ (p ^ q * i.val) = 0 := by
  have h := congrArg (AdjoinRoot.mk (Polynomial.cyclotomic (p ^ (q + 1)) R))
    (Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := R) (n := q) hp)
  rw [AdjoinRoot.mk_self] at h
  rw [Fin.sum_univ_eq_sum_range
    (fun i => cyclotomicRoot R (p ^ (q + 1)) ^ (p ^ q * i)) p]
  simpa only [map_sum, map_pow, AdjoinRoot.mk_X, ← pow_mul,
    cyclotomicRoot] using h.symm
theorem blockReduction_cyclotomic (p q : ℕ) (hp : (p + 1).Prime)
    (x : Fin (p + 1) × Fin ((p + 1) ^ q) → R) :
    blockEval (AdjoinRoot.of _) (cyclotomicRoot R ((p + 1) ^ (q + 1)))
        ((blockReduction p ((p + 1) ^ q)).eval x) =
      blockEval (AdjoinRoot.of _) (cyclotomicRoot R ((p + 1) ^ (q + 1))) x :=
  blockReduction_correct p ((p + 1) ^ q) _ _ (cyclotomicRoot_geom_sum (R := R) (p + 1) q hp) x
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
variable {R : Type*} [CommRing R]
theorem cyclotomicTower_relation (p q r : ℕ) (hp : p.Prime) :
    (Polynomial.cyclotomic (p ^ (q + 1)) R).eval₂
      (AdjoinRoot.of (Polynomial.cyclotomic (p ^ (q + r + 1)) R))
      (cyclotomicRoot R (p ^ (q + r + 1)) ^ (p ^ r)) = 0 := by
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := R) (n := q) hp]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have h := cyclotomicRoot_geom_sum (R := R) p (q + r) hp
  rw [Fin.sum_univ_eq_sum_range
    (fun i => cyclotomicRoot R (p ^ (q + r + 1)) ^ (p ^ (q + r) * i)) p] at h
  calc
    ∑ i ∈ Finset.range p,
        ((cyclotomicRoot R (p ^ (q + r + 1)) ^ (p ^ r)) ^ (p ^ q)) ^ i =
        ∑ i ∈ Finset.range p, cyclotomicRoot R (p ^ (q + r + 1)) ^ (p ^ (q + r) * i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [← pow_mul, pow_add]
      congr 1
      ring
    _ = 0 := h
noncomputable def cyclotomicTowerMap (p q r : ℕ) (hp : p.Prime) :
    CyclotomicRing R (p ^ (q + 1)) →+* CyclotomicRing R (p ^ (q + r + 1)) :=
  AdjoinRoot.lift (AdjoinRoot.of _) (cyclotomicRoot R (p ^ (q + r + 1)) ^ (p ^ r))
    (cyclotomicTower_relation p q r hp)
@[simp] theorem cyclotomicTowerMap_root (p q r : ℕ) (hp : p.Prime) :
    cyclotomicTowerMap (R := R) p q r hp (cyclotomicRoot R (p ^ (q + 1))) =
      cyclotomicRoot R (p ^ (q + r + 1)) ^ (p ^ r) := by
  simp [cyclotomicTowerMap, cyclotomicRoot]
@[simp] theorem cyclotomicTowerMap_of (p q r : ℕ) (hp : p.Prime) (a : R) :
    cyclotomicTowerMap (R := R) p q r hp (AdjoinRoot.of _ a) = AdjoinRoot.of _ a := by
  simp [cyclotomicTowerMap]
theorem cyclotomicTowerMap_coefficients (p q r : ℕ) (hp : p.Prime)
    [NeZero (p ^ (q + 1))] (x : ZMod (p ^ (q + 1)) → R) :
    cyclotomicTowerMap (R := R) p q r hp (toCyclotomic x) =
      ∑ i : ZMod (p ^ (q + 1)), AdjoinRoot.of _ (x i) *
        (cyclotomicRoot R (p ^ (q + r + 1)) ^ (p ^ r)) ^ i.val := by
  simp only [toCyclotomic, cyclicEval, cyclotomicCharacter, AddChar.zmodChar_apply,
    map_sum, map_mul, map_pow, cyclotomicTowerMap_root, cyclotomicTowerMap_of]
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
variable {R : Type*} [CommRing R]
theorem cyclotomicSplit_relation (p q r : ℕ) (hp : p.Prime) (hq : 0 < q) :
    (Polynomial.cyclotomic (p ^ q) R).eval₂
      (AdjoinRoot.of (Polynomial.cyclotomic (p ^ q * p ^ r) R))
      (cyclotomicRoot R (p ^ q * p ^ r) ^ (p ^ r)) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have he : p ^ (t + 1) * p ^ r = p ^ (t + r + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he]
  exact cyclotomicTower_relation p t r hp
noncomputable def cyclotomicSplitMap (p q r : ℕ) (hp : p.Prime) (hq : 0 < q) :
    CyclotomicRing R (p ^ q) →+* CyclotomicRing R (p ^ q * p ^ r) :=
  AdjoinRoot.lift (AdjoinRoot.of _) (cyclotomicRoot R (p ^ q * p ^ r) ^ (p ^ r))
    (cyclotomicSplit_relation p q r hp hq)
@[simp] theorem cyclotomicSplitMap_root (p q r : ℕ) (hp : p.Prime) (hq : 0 < q) :
    cyclotomicSplitMap (R := R) p q r hp hq (cyclotomicRoot R (p ^ q)) =
      cyclotomicRoot R (p ^ q * p ^ r) ^ (p ^ r) := by
  simp [cyclotomicSplitMap, cyclotomicRoot]
@[simp] theorem cyclotomicSplitMap_of (p q r : ℕ) (hp : p.Prime) (hq : 0 < q)
    (a : R) :
    cyclotomicSplitMap (R := R) p q r hp hq (AdjoinRoot.of _ a) =
      AdjoinRoot.of _ a := by
  simp [cyclotomicSplitMap]
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
universe u
def CyclotomicCorrect (m : ℕ) [NeZero m] (d : ℕ)
    (P : Circuit (Bool × ZMod m) (ZMod m)) : Prop :=
  ∀ (R : Type u) [CommRing R] (x : Bool × ZMod m → R),
    toCyclotomic (P.eval x) = (d : CyclotomicRing R m) *
      (toCyclotomic (fun j => x (false, j)) * toCyclotomic (fun j => x (true, j)))
def castCyclotomicCircuit {m n : ℕ} (h : m = n)
    (P : Circuit (Bool × ZMod m) (ZMod m)) :
    Circuit (Bool × ZMod n) (ZMod n) := h ▸ P
@[simp] theorem castCyclotomicCircuit_cost {m n : ℕ} (h : m = n)
    (P : Circuit (Bool × ZMod m) (ZMod m)) :
    (castCyclotomicCircuit h P).cost = P.cost := by
  subst n
  rfl
theorem castCyclotomicCircuit_correct {m n : ℕ} [NeZero m] [NeZero n]
    (h : m = n) (d : ℕ) (P : Circuit (Bool × ZMod m) (ZMod m))
    (hP : CyclotomicCorrect.{u} m d P) :
    CyclotomicCorrect.{u} n d (castCyclotomicCircuit h P) := by
  subst n
  exact hP
theorem cyclicSchoolbook_cyclotomicCorrect (m : ℕ) [NeZero m] :
    CyclotomicCorrect.{u} m 1 (cyclicSchoolbook m) := by
  intro R _ x
  simpa only [toCyclotomic, Nat.cast_one, one_mul] using
    cyclicSchoolbook_correct (AdjoinRoot.of _) (cyclotomicCharacter R m) x
theorem extensionProduct_primePower_correct (p q r : ℕ) [NeZero p]
    (hp : p.Prime) (hq : 0 < q) (hqr : r + 1 ≤ q)
    (d : ℕ) (P : Circuit (Bool × ZMod (p ^ q)) (ZMod (p ^ q)))
    (hP : CyclotomicCorrect.{u} (p ^ q) d P) :
    CyclotomicCorrect.{u} (p ^ q * p ^ r) (d * p ^ (r + 1))
      (extensionProduct (p ^ q) (p ^ r) p (NeZero.pos p) (r + 1) P) := by
  intro R _ x
  have hlen : 2 * p ^ r ≤ p ^ (r + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right (p ^ r) hp.two_le |>.trans_eq (Nat.mul_comm p (p ^ r))
  have hdiv : p ^ (r + 1) ∣ p ^ q := Nat.pow_dvd_pow p hqr
  have h := extensionProduct_correct (p ^ q) (p ^ r) p (NeZero.pos p) (r + 1)
    hlen hdiv (cyclotomicSplitMap p q r hp hq) (AdjoinRoot.of _)
    (cyclotomicRoot R (p ^ q * p ^ r))
    (cyclotomicSplitMap_of p q r hp hq)
    (cyclotomicSplitMap_root p q r hp hq)
    (cyclotomicRoot_pow R (p ^ q * p ^ r)) (d : CyclotomicRing R (p ^ q)) P (hP R) x
  simpa only [toCyclotomic, cyclicEval, cyclotomicCharacter, AddChar.zmodChar_apply,
    map_natCast, Nat.cast_mul, Nat.cast_pow] using h
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open DivisionFree
variable (M : ℕ) [NeZero M]
theorem cyclicProduct_multiplications (s : ℕ) (hs : 0 < s) (r : ℕ)
    [NeZero (s ^ r)] (e : ZMod M) (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (cyclicProduct M s hs r e P).multiplications = s ^ r * P.multiplications := by
  classical
  simp [cyclicProduct, forwardPair, pointwise, Circuit.multiplications,
    cyclicRadix_multiplications]
theorem cyclicProduct_constantBits (s : ℕ) (hs : 0 < s) (r : ℕ)
    [NeZero (s ^ r)] (e : ZMod M) (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (cyclicProduct M s hs r e P).constantBits = s ^ r * P.constantBits := by
  classical
  simp [cyclicProduct, forwardPair, pointwise, Circuit.constantBits,
    cyclicRadix_constantBits]
variable (m n : ℕ) [NeZero m] [NeZero n]
theorem splitInput_multiplications (L : ℕ) :
    (splitInput m n L).multiplications = 0 := by
  classical
  simp only [splitInput, Circuit.comp_multiplications, Circuit.bundle_multiplications]
  apply Finset.sum_eq_zero
  intro o ho
  by_cases h : o.2.1.val < n <;> simp [h]
theorem extensionProduct_multiplications (s : ℕ) (hs : 0 < s) (r : ℕ)
    [NeZero (s ^ r)] (P : Circuit (Bool × ZMod m) (ZMod m)) :
    (extensionProduct m n s hs r P).multiplications = s ^ r * P.multiplications := by
  classical
  simp [extensionProduct, splitInput_multiplications,
    coefficientRecombine_multiplications, cyclicProduct_multiplications,
    Circuit.multiplications]
theorem extensionProduct_constantBits (s : ℕ) (hs : 0 < s) (r : ℕ)
    [NeZero (s ^ r)] (P : Circuit (Bool × ZMod m) (ZMod m)) :
    (extensionProduct m n s hs r P).constantBits = s ^ r * P.constantBits := by
  classical
  simp [extensionProduct, splitInput_constantBits,
    coefficientRecombine_constantBits, cyclicProduct_constantBits,
    Circuit.constantBits]
end DivisionFree.Fourier
end
section
namespace DivisionFree.Circuit
variable {R : Type*} [Ring R]
@[simp] theorem eval_wire_function {I O : Type} (select : O → I)
    (input : I → R) :
    (Circuit.wire select).eval input = fun o => input (select o) := rfl
@[simp] theorem eval_zero_function {I O : Type} (input : I → R) :
    (Circuit.zero : Circuit I O).eval input = fun _ => 0 := rfl
@[simp] theorem eval_comp_function {I J O : Type} [Fintype J]
    (first : Circuit I J) (second : Circuit J O) (input : I → R) :
    (Circuit.comp first second).eval input = second.eval (first.eval input) := by
  funext o
  exact eval_comp first second input o
@[simp] theorem eval_pair_function {I O P : Type}
    (left : Circuit I O) (right : Circuit I P) (input : I → R) :
    (Circuit.pair left right).eval input =
      Sum.elim (left.eval input) (right.eval input) := rfl
@[simp] theorem eval_bundle_function {I J O : Type} [Fintype J]
    (branches : J → Circuit I O) (input : I → R) :
    (Circuit.bundle branches).eval input = fun p =>
      (branches p.1).eval input p.2 := by
  funext p
  exact eval_bundle branches input p
end DivisionFree.Circuit
end
section
namespace DivisionFree.Fourier
open DivisionFree.PolynomialArithmetic
open scoped BigOperators
theorem eval_twoBlock_coefficients {S : Type*} [CommRing S]
    (n : ℕ) (c : Polynomial S)
    (hc : ∀ k, 2 * n ≤ k → c.coeff k = 0)
    (w z : S) (hw : w ^ n = z) :
    c.eval w = ∑ k : Fin n,
      (c.coeff k.val + z * c.coeff (n + k.val)) * w ^ k.val := by
  classical
  have hrepr := vectorPolynomial_coefficients (2 * n) c hc
  have heval := congrArg (fun p : Polynomial S => p.eval₂ (RingHom.id S) w) hrepr
  have hsum : c.eval w = ∑ i : Fin (2 * n), c.coeff i.val * w ^ i.val := by
    simpa only [Polynomial.eval₂_id, vectorPolynomial_eval₂, RingHom.id_apply] using heval.symm
  have hsplit := hsum
  rw [show 2 * n = n + n by omega, Fin.sum_univ_add] at hsplit
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hsplit
  have hupper :
      (∑ i : Fin n, c.coeff (n + i.val) * w ^ (n + i.val)) =
        ∑ i : Fin n, (z * c.coeff (n + i.val)) * w ^ i.val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_add, hw]
    ring
  rw [hupper] at hsplit
  calc
    c.eval w =
        (∑ i : Fin n, c.coeff i.val * w ^ i.val) +
          ∑ i : Fin n, (z * c.coeff (n + i.val)) * w ^ i.val := hsplit
    _ = ∑ i : Fin n,
          (c.coeff i.val + z * c.coeff (n + i.val)) * w ^ i.val := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
end DivisionFree.Fourier
end


