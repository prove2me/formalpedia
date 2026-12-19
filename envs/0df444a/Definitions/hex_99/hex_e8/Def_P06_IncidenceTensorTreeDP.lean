-- Prove2me | Definitions.hex_99.hex_e8.Def_P06_IncidenceTensorTreeDP
-- name    : P06_IncidenceTensorTreeDP
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T00:09:57.43329+00:00
-- url     : https://prove2.me/theorems/99e83473-1321-562f-a883-6247f9a0a352
-- title:
--   Typed incidence tensor tree transitions
-- statement:
--   A self-contained two-state tensor coefficient algebra, finite typed nice-tree syntax, selector-indexed tensor tables, type-changing variable introduction/forget operations, clause selector branches, incidence-edge literal updates, and tensor joins.
-- source:
--   Self-contained formalization bundling the concrete two-state algebra from execute-incidence-ips/TwoState.lean and new typed bag/tensor transition results.

import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! The two-coordinate normal-form multiplication for R[u]/(u^2+u+z).
Using an arbitrary commutative coefficient ring requires the signs in
`u^2 = -u-z`; over F₂ these signs disappear. -/
namespace IncidenceIPS

open scoped BigOperators

variable {R : Type*} [CommRing R]

structure State (R : Type*) where
  one : R
  u : R
  deriving DecidableEq

/-- Multiply normal forms `a₀ + a₁u` and `b₀ + b₁u`, reducing
`u²=-u-z`, the exact relation from `u²+u+z=0`. -/
def multiply (z : R) (a b : State R) : State R :=
  ⟨a.one * b.one - z * (a.u * b.u),
   a.one * b.u + a.u * b.one - a.u * b.u⟩

def add (a b : State R) : State R :=
  ⟨a.one + b.one, a.u + b.u⟩

def scalar (r : R) : State R := ⟨r, 0⟩
def basisOne : State R := ⟨1, 0⟩
def basisU : State R := ⟨0, 1⟩
def uSquareNormalForm (z : R) : State R := ⟨-z, -1⟩

/-- Replace the basis symbol `u` by the ordinary polynomial variable `x`. -/
def represent (x : R) (a : State R) : R := a.one + a.u * x

theorem represent_basisOne (x : R) : represent x basisOne = 1 := by
  simp [represent, basisOne]

theorem represent_basisU (x : R) : represent x basisU = x := by
  simp [represent, basisU]

/-- Substituting `z=-(x²+x)` makes representation an algebra homomorphism. -/
theorem represent_multiply (x : R) (a b : State R) :
    represent x (multiply (-(x * x + x)) a b) =
      represent x a * represent x b := by
  rcases a with ⟨a₀, a₁⟩
  rcases b with ⟨b₀, b₁⟩
  simp [represent, multiply]
  ring

theorem multiply_basisOne_basisOne (z : R) :
    multiply z basisOne basisOne = basisOne := by
  simp [multiply, basisOne]

theorem multiply_basisOne_basisU (z : R) :
    multiply z basisOne basisU = basisU := by
  simp [multiply, basisOne, basisU]

theorem multiply_basisU_basisOne (z : R) :
    multiply z basisU basisOne = basisU := by
  simp [multiply, basisOne, basisU]

theorem multiply_basisU_basisU (z : R) :
    multiply z basisU basisU = uSquareNormalForm z := by
  simp [multiply, basisU, uSquareNormalForm]

/-- In characteristic two, the `-z,-1` normal form is exactly `z,1`. -/
theorem charTwo_u_square_table (h2 : ∀ r : R, r + r = 0) (z : R) :
    multiply z basisU basisU = ⟨z, 1⟩ := by
  have hneg (r : R) : -r = r := by
    calc
      -r = -r + 0 := by simp
      _ = -r + (r + r) := by rw [h2 r]
      _ = r := by ring
  simp [multiply, basisU, hneg]

theorem u_sq_normal_form (z : R) :
    multiply z basisU basisU = uSquareNormalForm z :=
  multiply_basisU_basisU z

/-- Multiplication distributes over sums in each coordinate. -/
theorem multiply_add_left (z : R) (a b c : State R) :
    multiply z (add a b) c = add (multiply z a c) (multiply z b c) := by
  rcases a with ⟨a₀, a₁⟩
  rcases b with ⟨b₀, b₁⟩
  rcases c with ⟨c₀, c₁⟩
  simp only [add, multiply, State.mk.injEq]
  constructor <;> ring

theorem multiply_add_right (z : R) (a b c : State R) :
    multiply z a (add b c) = add (multiply z a b) (multiply z a c) := by
  rcases a with ⟨a₀, a₁⟩
  rcases b with ⟨b₀, b₁⟩
  rcases c with ⟨c₀, c₁⟩
  simp only [add, multiply, State.mk.injEq]
  constructor <;> ring

/-- The represented multiplicative identity. -/
theorem multiply_one_left (z : R) (a : State R) :
    multiply z basisOne a = a := by
  rcases a with ⟨a₀, a₁⟩
  simp [multiply, basisOne]

theorem multiply_one_right (z : R) (a : State R) :
    multiply z a basisOne = a := by
  rcases a with ⟨a₀, a₁⟩
  simp [multiply, basisOne]

/-- Multiplication of the two-coordinate representatives is associative. -/
theorem multiply_assoc (z : R) (a b c : State R) :
    multiply z (multiply z a b) c = multiply z a (multiply z b c) := by
  rcases a with ⟨a₀, a₁⟩
  rcases b with ⟨b₀, b₁⟩
  rcases c with ⟨c₀, c₁⟩
  simp only [multiply, State.mk.injEq]
  constructor <;> ring

/-- Four basis input pairs produce five scalar terms: in the `u,u` case,
the exact general-ring normal form has two coordinates `-z` and `-1`. -/
theorem four_join_products (z : R) :
    multiply z basisOne basisOne = basisOne ∧
    multiply z basisOne basisU = basisU ∧
    multiply z basisU basisOne = basisU ∧
    multiply z basisU basisU = uSquareNormalForm z := by
  exact ⟨multiply_basisOne_basisOne z, multiply_basisOne_basisU z,
    multiply_basisU_basisOne z, multiply_basisU_basisU z⟩

/-- A table indexed by the live clause-selection assignment. -/
def Table (S : Type*) := S → State R

def tableAdd {S : Type*} (A B : Table (R := R) S) : Table (R := R) S :=
  fun s => add (A s) (B s)

/-- Join matches the clause-selection assignment and multiplies the local
two-state coordinate; all operations are pointwise in the selector key. -/
def tableJoin (z : R) {S : Type*} (A B : Table (R := R) S) :
    Table (R := R) S :=
  fun s => multiply z (A s) (B s)

theorem tableJoin_add_left (z : R) {S : Type*} (A B C : Table (R := R) S) :
    tableJoin z (tableAdd A B) C =
      tableAdd (tableJoin z A C) (tableJoin z B C) := by
  funext s
  exact multiply_add_left z (A s) (B s) (C s)

theorem tableJoin_add_right (z : R) {S : Type*} (A B C : Table (R := R) S) :
    tableJoin z A (tableAdd B C) =
      tableAdd (tableJoin z A B) (tableJoin z A C) := by
  funext s
  exact multiply_add_right z (A s) (B s) (C s)

theorem tableJoin_assoc (z : R) {S : Type*} (A B C : Table (R := R) S) :
    tableJoin z (tableJoin z A B) C =
      tableJoin z A (tableJoin z B C) := by
  funext s
  exact multiply_assoc z (A s) (B s) (C s)

theorem tableJoin_unit (z : R) {S : Type*} (A : Table (R := R) S) :
    tableJoin z (fun _ => basisOne) A = A := by
  funext s
  exact multiply_one_left z (A s)

#print axioms IncidenceIPS.four_join_products
#print axioms IncidenceIPS.represent_multiply
#print axioms IncidenceIPS.multiply_assoc
#print axioms IncidenceIPS.tableJoin_assoc

/-- Multilinear basis indices for the tensor product of `n` two-state
coordinates. -/
abbrev BasisIndex (V : Type*) := V → Bool

/-- Coefficient of one output basis vector in a local product. -/
def localProductCoeff (z : R) (a b out : Bool) : R :=
  if a then
    if b then (if out then -1 else -z)
    else if out then 1 else 0
  else if b then
    if out then 1 else 0
  else if out then 0 else 1

def localRepresent (x : R) (a : Bool) : R :=
  if a then x else 1

/-- In one coordinate, summing the two output basis terms is ordinary
multiplication after `z=-(x²+x)`. -/
theorem local_product_specializes (x z : R) (a b : Bool)
    (hz : z = -(x * x + x)) :
    ∑ out : Bool,
      localProductCoeff z a b out * localRepresent x out =
      localRepresent x a * localRepresent x b := by
  cases a <;> cases b <;> simp [localProductCoeff, localRepresent, hz]

/-- Factor the sum over all output basis assignments into independent
one-coordinate sums. -/
theorem tensor_kernel_specializes {V : Type*} [Fintype V] [DecidableEq V]
    (x z : V → R) (a b : BasisIndex V)
    (hz : ∀ i, z i = -(x i * x i + x i)) :
    ∑ out : BasisIndex V,
      (∏ i : V, localProductCoeff (z i) (a i) (b i) (out i)) *
        (∏ i : V, localRepresent (x i) (out i)) =
      (∏ i : V, localRepresent (x i) (a i)) *
        (∏ i : V, localRepresent (x i) (b i)) := by
  calc
    _ = ∑ out : BasisIndex V,
        ∏ i : V, (localProductCoeff (z i) (a i) (b i) (out i) *
          localRepresent (x i) (out i)) := by
      apply Finset.sum_congr rfl
      intro out hout
      rw [Finset.prod_mul_distrib]
    _ = ∏ i : V, ∑ out : Bool,
        localProductCoeff (z i) (a i) (b i) out * localRepresent (x i) out := by
      rw [Fintype.prod_sum]
    _ = _ := by
      rw [Finset.prod_congr rfl]
      intro i hi
      exact local_product_specializes (x i) (z i) (a i) (b i) (hz i)
    _ = _ := by rw [Finset.prod_mul_distrib]

/-- Coefficient representation of the tensor product algebra. -/
abbrev TensorState (V : Type*) := BasisIndex V → R

/-- A table carries a coefficient tensor for each live selector assignment. -/
abbrev TensorTable (Key V : Type*) := Key → TensorState (R := R) V

def tensorAdd {V : Type*} (A B : TensorState (R := R) V) : TensorState (R := R) V :=
  fun q => A q + B q

/-- The all-zero basis assignment is the multiplicative unit. -/
def tensorUnit {V : Type*} [Fintype V] [DecidableEq V] : TensorState (R := R) V :=
  fun q => if q = fun _ => false then 1 else 0

/-- The basis vector with only coordinate `v` set to one. -/
def tensorVariableBasis {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    TensorState (R := R) V :=
  fun q => if q = Function.update (fun _ => false) v true then 1 else 0

/-- Literal factor `u_v` (when `useU`) or `1+u_v`. -/
def tensorLiteral {V : Type*} [Fintype V] [DecidableEq V] (v : V) (useU : Bool) :
    TensorState (R := R) V :=
  if useU then tensorVariableBasis v else
    tensorAdd tensorUnit (tensorVariableBasis v)

/-- Coordinatewise product, with each local `u²=-u-z` reduction expanded. -/
def tensorMultiply {V : Type*} [Fintype V] [DecidableEq V] (z : V → R)
    (A B : TensorState (R := R) V) : TensorState (R := R) V :=
  fun out =>
    ∑ a : BasisIndex V, ∑ b : BasisIndex V,
      (∏ i : V, localProductCoeff (z i) (a i) (b i) (out i)) *
        A a * B b

/-- Ordinary polynomial evaluation of a multilinear coefficient tensor. -/
def tensorRepresent {V : Type*} [Fintype V] [DecidableEq V] (x : V → R)
    (A : TensorState (R := R) V) : R :=
  ∑ a : BasisIndex V,
    A a * ∏ i : V, localRepresent (x i) (a i)

/-- Ordinary evaluation preserves the finite tensor product when each
coordinate relation is specialized to `z_i=-(x_i²+x_i)`. -/
theorem tensorRepresent_multiply {V : Type*} [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ i, z i = -(x i * x i + x i))
    (A B : TensorState (R := R) V) :
    tensorRepresent x (tensorMultiply z A B) =
      tensorRepresent x A * tensorRepresent x B := by
  classical
  unfold tensorRepresent tensorMultiply
  calc
    (∑ out : BasisIndex V,
      (∑ a : BasisIndex V, ∑ b : BasisIndex V,
        (∏ i : V, localProductCoeff (z i) (a i) (b i) (out i)) *
          A a * B b) *
        (∏ i : V, localRepresent (x i) (out i)))
        =
      ∑ a : BasisIndex V, ∑ b : BasisIndex V,
        A a * B b *
          ∑ out : BasisIndex V,
            (∏ i : V, localProductCoeff (z i) (a i) (b i) (out i)) *
              (∏ i : V, localRepresent (x i) (out i)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext a
        rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro out hout
      ring
    _ = ∑ a : BasisIndex V, ∑ b : BasisIndex V,
        A a * B b *
          ((∏ i : V, localRepresent (x i) (a i)) *
            (∏ i : V, localRepresent (x i) (b i))) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [tensor_kernel_specializes x z a b hz]
    _ =
      (∑ a : BasisIndex V, A a * ∏ i : V, localRepresent (x i) (a i)) *
      (∑ b : BasisIndex V, B b * ∏ i : V, localRepresent (x i) (b i)) := by
      rw [Fintype.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring



/-- Join matches selector keys and performs the coordinatewise tensor product. -/
def tensorTableJoin {Key V : Type*} [Fintype V] [DecidableEq V] (z : V → R)
    (A B : TensorTable (R := R) Key V) : TensorTable (R := R) Key V :=
  fun k => tensorMultiply z (A k) (B k)

/-- Insert one incidence factor exactly when its clause selector is active. -/
def tensorTableEdge {Key V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) (A : TensorTable (R := R) (Key → Bool) V)
    (clause : Key) (var : V) (useU : Bool) :
    TensorTable (R := R) (Key → Bool) V :=
  fun selectors =>
    if selectors clause then
      tensorMultiply z (A selectors) (tensorLiteral var useU)
    else A selectors

/-- Introducing a variable initializes its basis bit to zero. -/
def tensorIntroduceVariable {V : Type*} [Fintype V] [DecidableEq V]
    (A : TensorState (R := R) V) : TensorState (R := R) (Sum V Unit) :=
  fun out => if out (Sum.inr ()) then 0 else A (fun v => out (Sum.inl v))


/-- Forgetting a variable evaluates its basis bit as `1` or `x`, then sums. -/
def tensorForgetVariable {V : Type*} [Fintype V] [DecidableEq V] (x : R)
    (A : TensorState (R := R) (Sum V Unit)) : TensorState (R := R) V :=
  fun old =>
    A (fun i => Sum.elim old (fun _ => false) i) +
      x * A (fun i => Sum.elim old (fun _ => true) i)

theorem tensor_forget_introduce (x : R) {V : Type*}
    [Fintype V] [DecidableEq V] (A : TensorState (R := R) V) :
    tensorForgetVariable x (tensorIntroduceVariable A) = A := by
  funext old
  simp [tensorForgetVariable, tensorIntroduceVariable]

theorem tensorIntroduce_add {V : Type*} [Fintype V] [DecidableEq V]
    (A B : TensorState (R := R) V) :
    tensorIntroduceVariable (tensorAdd A B) =
      tensorAdd (tensorIntroduceVariable A) (tensorIntroduceVariable B) := by
  funext q
  by_cases h : q (Sum.inr ()) <;>
    simp [tensorIntroduceVariable, tensorAdd, h]

theorem tensorForget_add {V : Type*} [Fintype V] [DecidableEq V] (x : R)
    (A B : TensorState (R := R) (Sum V Unit)) :
    tensorForgetVariable x (tensorAdd A B) =
      tensorAdd (tensorForgetVariable x A) (tensorForgetVariable x B) := by
  funext q
  simp [tensorForgetVariable, tensorAdd]
  ring

def tableIntroduceClause {S V : Type*}
    (A : TensorTable (R := R) S V) : TensorTable (R := R) (S × Bool) V :=
  fun sb => A sb.1

def tableForgetClause {S V : Type*}
    (A : TensorTable (R := R) (S × Bool) V) : TensorTable (R := R) S V :=
  fun s => fun out => A (s, false) out + A (s, true) out

theorem forget_after_introduce_clause {S V : Type*}
    (A : TensorTable (R := R) S V) :
    tableForgetClause (tableIntroduceClause A) =
      fun s out => A s out + A s out := by
  funext s out
  rfl

end IncidenceIPS
/-! Typed finite nice-tree incidence tensor operations. -/
namespace P06IncidenceTensorTreeDP

open scoped BigOperators
open IncidenceIPS

variable {R : Type*} [CommRing R]

universe u v

/-- A finite nice-tree syntax. Variable and clause introduction/forgetting
change the corresponding index type by adjoining/removing one `Unit` bit. -/
inductive NiceTensorTree (R : Type u) : (Clause : Type v) → (Variable : Type v) →
    Type (max u v + 2)
  | leaf : NiceTensorTree R PEmpty PEmpty
  | introduceVariable {C V : Type v} :
      NiceTensorTree R C V → NiceTensorTree R C (Sum V Unit)
  | forgetVariable {C V : Type v} :
      NiceTensorTree R C (Sum V Unit) → NiceTensorTree R C V
  | introduceClause {C V : Type v} :
      NiceTensorTree R C V → NiceTensorTree R (Sum C Unit) V
  | forgetClause {C V : Type v} :
      NiceTensorTree R (Sum C Unit) V → NiceTensorTree R C V
  | introduceEdge {C V : Type v} :
      C → V → Bool → NiceTensorTree R C V → NiceTensorTree R C V
  | join {C V : Type v} :
      NiceTensorTree R C V → NiceTensorTree R C V → NiceTensorTree R C V

/-- Tables indexed by the choices of the current finite clause bag. -/
abbrev TensorTable (Clause Variable : Type*) :=
  (Clause → Bool) → IncidenceIPS.TensorState (R := R) Variable

def introduceVariableTable {C V : Type*} [Fintype V] [DecidableEq V]
    (A : TensorTable (R := R) C V) : TensorTable (R := R) C (Sum V Unit) :=
  fun s => IncidenceIPS.tensorIntroduceVariable (A s)

def forgetVariableTable {C V : Type*} [Fintype V] [DecidableEq V]
    (xNew : R) (A : TensorTable (R := R) C (Sum V Unit)) :
    TensorTable (R := R) C V :=
  fun s => IncidenceIPS.tensorForgetVariable xNew (A s)

def introduceClauseTable {C V : Type*}
    (A : TensorTable (R := R) C V) :
    TensorTable (R := R) (Sum C Unit) V :=
  fun s => A (fun c => s (Sum.inl c))

def forgetClauseTable {C V : Type*}
    (A : TensorTable (R := R) (Sum C Unit) V) :
    TensorTable (R := R) C V :=
  fun s => IncidenceIPS.tensorAdd
    (A (Sum.elim s (fun _ => false)))
    (A (Sum.elim s (fun _ => true)))

def introduceEdgeTable {C V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) (A : TensorTable (R := R) C V)
    (clause : C) (v : V) (useU : Bool) : TensorTable (R := R) C V :=
  fun s => if s clause then
    IncidenceIPS.tensorMultiply z (A s) (IncidenceIPS.tensorLiteral v useU)
    else A s

def joinTensorTables {C V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) (A B : TensorTable (R := R) C V) :
    TensorTable (R := R) C V :=
  fun s => IncidenceIPS.tensorMultiply z (A s) (B s)

/-- Evaluation is additive for tensor tables; this is the concrete
coefficient-state sum, not a postulated polynomial operation. -/
theorem tensorRepresent_add {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) (A B : IncidenceIPS.TensorState (R := R) V) :
    IncidenceIPS.tensorRepresent x (IncidenceIPS.tensorAdd A B) =
      IncidenceIPS.tensorRepresent x A + IncidenceIPS.tensorRepresent x B := by
  classical
  unfold IncidenceIPS.tensorRepresent IncidenceIPS.tensorAdd
  calc
    (∑ q : V → Bool, (A q + B q) *
        ∏ i : V, IncidenceIPS.localRepresent (x i) (q i)) =
      ∑ q : V → Bool,
        (A q * ∏ i : V, IncidenceIPS.localRepresent (x i) (q i) +
         B q * ∏ i : V, IncidenceIPS.localRepresent (x i) (q i)) := by
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ = _ := Finset.sum_add_distrib

theorem tensorRepresent_unit {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) :
    IncidenceIPS.tensorRepresent x (IncidenceIPS.tensorUnit (R := R) (V := V)) = 1 := by
  classical
  simp [IncidenceIPS.tensorRepresent, IncidenceIPS.tensorUnit,
    IncidenceIPS.localRepresent]

theorem tensorRepresent_variable {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) (v : V) :
    IncidenceIPS.tensorRepresent x
      (IncidenceIPS.tensorVariableBasis (R := R) v) = x v := by
  classical
  simp [IncidenceIPS.tensorRepresent, IncidenceIPS.tensorVariableBasis,
    IncidenceIPS.localRepresent, Function.update]
theorem tensorRepresent_literal {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) (v : V) (useU : Bool) :
    IncidenceIPS.tensorRepresent x (IncidenceIPS.tensorLiteral v useU) =
      if useU then x v else 1 + x v := by
  cases useU
  · change IncidenceIPS.tensorRepresent x
      (IncidenceIPS.tensorAdd
        (IncidenceIPS.tensorUnit (R := R) (V := V))
        (IncidenceIPS.tensorVariableBasis (R := R) v)) = 1 + x v
    rw [tensorRepresent_add, tensorRepresent_unit, tensorRepresent_variable]
  · change IncidenceIPS.tensorRepresent x
      (IncidenceIPS.tensorVariableBasis (R := R) v) = x v
    exact tensorRepresent_variable x v

/-- Splitting a Boolean basis assignment over a variable bag and one new
coordinate. -/
def assignmentSumBoolEquiv (V : Type*) :
    (Sum V Unit → Bool) ≃ ((V → Bool) × Bool) where
  toFun q := (fun v => q (Sum.inl v), q (Sum.inr ()))
  invFun p := Sum.elim p.1 (fun _ => p.2)
  left_inv q := by
    funext i
    cases i <;> rfl
  right_inv p := by
    cases p
    rfl

/-- Introducing a new variable uses the real tensor introduction and adds no
ordinary factor because its basis bit is initialized to zero. -/
theorem tensorRepresent_introduceVariable {V : Type*} [Fintype V]
    [DecidableEq V] (xNew : R) (x : V → R)
    (A : IncidenceIPS.TensorState (R := R) V) :
    IncidenceIPS.tensorRepresent (Sum.elim x (fun _ => xNew))
      (IncidenceIPS.tensorIntroduceVariable A) =
        IncidenceIPS.tensorRepresent x A := by
  classical
  unfold IncidenceIPS.tensorRepresent IncidenceIPS.tensorIntroduceVariable
  let e := assignmentSumBoolEquiv V
  calc
    _ = ∑ p : (V → Bool) × Bool,
        (if p.2 then 0 else A p.1) *
          ((∏ v : V, IncidenceIPS.localRepresent (x v) (p.1 v)) *
            IncidenceIPS.localRepresent xNew p.2) := by
      apply Fintype.sum_equiv e
      intro q
      cases h : q (Sum.inr ()) <;>
        simp [e, assignmentSumBoolEquiv, IncidenceIPS.localRepresent,
          Fintype.prod_sum_type, h]
    _ = ∑ a : V → Bool, A a *
          ∏ v : V, IncidenceIPS.localRepresent (x v) (a v) := by
      rw [Fintype.sum_prod_type]
      simp [IncidenceIPS.localRepresent, mul_assoc]

/-- Forgetting a variable is the ordinary evaluation of the extended bag
under the exact coefficient-tensor forgetting operation. -/
theorem tensorRepresent_forgetVariable {V : Type*} [Fintype V]
    [DecidableEq V] (xNew : R) (x : V → R)
    (A : IncidenceIPS.TensorState (R := R) (Sum V Unit)) :
    IncidenceIPS.tensorRepresent x (IncidenceIPS.tensorForgetVariable xNew A) =
      IncidenceIPS.tensorRepresent (Sum.elim x (fun _ => xNew)) A := by
  classical
  unfold IncidenceIPS.tensorRepresent IncidenceIPS.tensorForgetVariable
  let e := assignmentSumBoolEquiv V
  apply Eq.symm
  calc
    _ = ∑ p : (V → Bool) × Bool,
        A (Sum.elim p.1 (fun _ => p.2)) *
          ((∏ v : V, IncidenceIPS.localRepresent (x v) (p.1 v)) *
            IncidenceIPS.localRepresent xNew p.2) := by
      apply Fintype.sum_equiv e
      intro q
      have hq : q = Sum.elim (fun v => q (Sum.inl v))
          (fun _ => q (Sum.inr ())) := by
        funext i
        cases i <;> rfl
      rw [hq]
      cases hb : q (Sum.inr ()) <;>
        simp [e, assignmentSumBoolEquiv, Fintype.prod_sum_type,
          IncidenceIPS.localRepresent, hb] <;> rfl
    _ = ∑ a : V → Bool,
        (A (Sum.elim a (fun _ => false)) +
          xNew * A (Sum.elim a (fun _ => true))) *
          ∏ v : V, IncidenceIPS.localRepresent (x v) (a v) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a ha
      simp [IncidenceIPS.localRepresent]
      ring


/-- Native edge introduction evaluates to the selected literal factor. -/
theorem edgeTable_native {C V : Type*} [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ v, z v = -(x v * x v + x v))
    (A : TensorTable (R := R) C V) (s : C → Bool) (c : C) (v : V)
    (useU : Bool) :
    IncidenceIPS.tensorRepresent x
      (introduceEdgeTable z A c v useU s) =
      IncidenceIPS.tensorRepresent x (A s) *
        (if s c then if useU then x v else 1 + x v else 1) := by
  by_cases hs : s c
  · simp [introduceEdgeTable, hs, IncidenceIPS.tensorRepresent_multiply,
      hz, tensorRepresent_literal]
  · simp [introduceEdgeTable, hs]

/-- A join uses exactly the same selector function in both child tables, and
its concrete tensor multiply evaluates to ordinary multiplication natively. -/
theorem joinTable_native {C V : Type*} [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ v, z v = -(x v * x v + x v))
    (A B : TensorTable (R := R) C V) (s : C → Bool) :
    IncidenceIPS.tensorRepresent x (joinTensorTables z A B s) =
      IncidenceIPS.tensorRepresent x (A s) *
        IncidenceIPS.tensorRepresent x (B s) := by
  exact IncidenceIPS.tensorRepresent_multiply x z hz (A s) (B s)

/-- Clause forgetting is the sum of its two explicit selector extensions. -/
theorem forgetClauseTable_native {C V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) (A : TensorTable (R := R) (Sum C Unit) V)
    (s : C → Bool) :
    IncidenceIPS.tensorRepresent x (forgetClauseTable A s) =
      IncidenceIPS.tensorRepresent x (A (Sum.elim s (fun _ => false))) +
        IncidenceIPS.tensorRepresent x (A (Sum.elim s (fun _ => true))) := by
  exact tensorRepresent_add x _ _

/-- Tree fragment with fixed live bags. Its recursive table is genuine
coefficient tensor state, with one shared selector function at every join. -/
inductive EdgeJoinTree (Clause Variable : Type*) where
  | leaf : EdgeJoinTree Clause Variable
  | edge (clause : Clause) (vtx : Variable) (useU : Bool)
      (child : EdgeJoinTree Clause Variable) : EdgeJoinTree Clause Variable
  | join (left right : EdgeJoinTree Clause Variable) : EdgeJoinTree Clause Variable

def edgeJoinTable {C V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) : EdgeJoinTree C V → TensorTable (R := R) C V
  | .leaf => fun _ => IncidenceIPS.tensorUnit (R := R)
  | .edge c v useU t => introduceEdgeTable z (edgeJoinTable z t) c v useU
  | .join l r => joinTensorTables z (edgeJoinTable z l) (edgeJoinTable z r)

def edgeJoinSemantics {C V : Type*} (x : V → R) :
    EdgeJoinTree C V → (C → Bool) → R
  | .leaf, _ => 1
  | .edge c v useU t, s =>
      edgeJoinSemantics x t s *
        (if s c then if useU then x v else 1 + x v else 1)
  | .join l r, s => edgeJoinSemantics x l s * edgeJoinSemantics x r s

/-- Structural edge/join invariant for real tensor tables. The join branch
uses one common selector key and contracts by the concrete two-state tensor
product. -/
theorem edgeJoin_tensor_represents {C V : Type*} [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ v, z v = -(x v * x v + x v))
    (t : EdgeJoinTree C V) (s : C → Bool) :
    IncidenceIPS.tensorRepresent x (edgeJoinTable z t s) =
      edgeJoinSemantics x t s := by
  induction t with
  | leaf =>
      simp [edgeJoinTable, edgeJoinSemantics, tensorRepresent_unit]
  | edge c v useU t ih =>
      by_cases hs : s c
      · simp only [edgeJoinTable, introduceEdgeTable, hs, if_pos]
        rw [IncidenceIPS.tensorRepresent_multiply x z hz, ih,
          tensorRepresent_literal]
        simp [edgeJoinSemantics, hs]
      · simp [edgeJoinTable, introduceEdgeTable, hs, ih, edgeJoinSemantics]
  | join l r ihl ihr =>
      simp only [edgeJoinTable, joinTensorTables]
      rw [IncidenceIPS.tensorRepresent_multiply x z hz, ihl, ihr]
      rfl

/-- Zero-slot specialization is valid on Boolean evaluation points throughout
the full edge/join tree. -/
theorem edgeJoin_tensor_zeroSlot_boolean {C V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) (hchar2 : ∀ r : R, r + r = 0)
    (hbool : ∀ v, x v = 0 ∨ x v = 1)
    (t : EdgeJoinTree C V) (s : C → Bool) :
    IncidenceIPS.tensorRepresent x (edgeJoinTable (fun _ => 0) t s) =
      edgeJoinSemantics x t s := by
  apply edgeJoin_tensor_represents x (fun _ => 0) ?_ t s
  intro v
  rcases hbool v with h | h
  · rw [h]
    simp
  · rw [h]
    have h11 : (1 : R) + 1 = 0 := hchar2 1
    simp [h11]

/-- Both variable-bag transitions have exact ordinary evaluation semantics:
introduction initializes the new variable as the zero basis coordinate;
forgetting evaluates/sums its false and true basis branches. -/
theorem variableBag_transition_native {C V : Type*} [Fintype V]
    [DecidableEq V] (xNew : R) (x : V → R)
    (A : TensorTable (R := R) C V)
    (B : TensorTable (R := R) C (Sum V Unit))
    (s : C → Bool) :
    (IncidenceIPS.tensorRepresent (Sum.elim x (fun _ => xNew))
        (introduceVariableTable A s) =
        IncidenceIPS.tensorRepresent x (A s)) ∧
    (IncidenceIPS.tensorRepresent x (forgetVariableTable xNew B s) =
        IncidenceIPS.tensorRepresent (Sum.elim x (fun _ => xNew)) (B s)) := by
  exact ⟨tensorRepresent_introduceVariable xNew x (A s),
    tensorRepresent_forgetVariable xNew x (B s)⟩

/-- Zero-slot/Boolean instances of variable forgetting use the same exact
basis-sum identity; no variable is duplicated by the change of bag type. -/
theorem forgetVariableTable_zeroSlot_boolean {C V : Type*} [Fintype V]
    [DecidableEq V] (xNew : R) (x : V → R)
    (A : TensorTable (R := R) C (Sum V Unit)) (s : C → Bool) :
    IncidenceIPS.tensorRepresent x (forgetVariableTable xNew A s) =
      IncidenceIPS.tensorRepresent (Sum.elim x (fun _ => xNew)) (A s) :=
  tensorRepresent_forgetVariable xNew x (A s)


/-- Variable forgetting changes the tensor basis type from the extended bag
`Sum V Unit` to `V` and applies the actual weighted tensorForgetVariable. -/
theorem forgetVariableTable_is_tensorForget {C V : Type*} [Fintype V]
    [DecidableEq V] (xNew : R) (A : TensorTable (R := R) C (Sum V Unit))
    (s : C → Bool) :
    forgetVariableTable xNew A s =
      IncidenceIPS.tensorForgetVariable xNew (A s) := rfl

/-- Zero-slot tensor joins remain ordinary products on Boolean-valued points. -/
theorem joinTable_zeroSlot_boolean {C V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) (hchar2 : ∀ r : R, r + r = 0)
    (hbool : ∀ v, x v = 0 ∨ x v = 1)
    (A B : TensorTable (R := R) C V) (s : C → Bool) :
    IncidenceIPS.tensorRepresent x
      (joinTensorTables (fun _ => 0) A B s) =
      IncidenceIPS.tensorRepresent x (A s) *
        IncidenceIPS.tensorRepresent x (B s) := by
  apply IncidenceIPS.tensorRepresent_multiply x (fun _ => 0)
  intro v
  rcases hbool v with h | h
  · rw [h]
    simp
  · rw [h]
    have h11 : (1 : R) + 1 = 0 := hchar2 1
    simp [h11]

end P06IncidenceTensorTreeDP


