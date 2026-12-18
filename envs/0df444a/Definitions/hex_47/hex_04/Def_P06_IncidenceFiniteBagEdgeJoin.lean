-- Prove2me | Definitions.hex_47.hex_04.Def_P06_IncidenceFiniteBagEdgeJoin
-- name    : P06_IncidenceFiniteBagEdgeJoin
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T12:01:14.122033+00:00
-- url     : https://prove2.me/theorems/4704c5f8-5e40-5560-9440-7b388ec73528
-- title:
--   Finite-bag incidence tensor edge/join kernel
-- statement:
--   Self-contained two-state tensor algebra and finite-bag edge-stream operations for incidence-factor joins.
-- source:
--   Standalone formalization using bundled two-state tensor and TensorSlotOperations source definitions; no platform theorem dependency.

import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators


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


namespace IncidenceIPS

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The one-coordinate structure constants are associative as coefficients,
not merely after evaluating the represented polynomials. -/
theorem localProductCoeff_assoc (z : R) (a b c out : Bool) :
    (∑ m : Bool, localProductCoeff z a b m * localProductCoeff z m c out) =
      ∑ m : Bool, localProductCoeff z b c m * localProductCoeff z a m out := by
  cases a <;> cases b <;> cases c <;> cases out <;>
    simp [localProductCoeff]

#print axioms localProductCoeff_assoc
#print axioms IncidenceIPS.tensorRepresent_multiply



/-- Composition of the local tensor kernels is coefficientwise associative. -/
theorem tensorKernel_comp_assoc {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) (a b c out : BasisIndex V) :
    (∑ t : BasisIndex V,
      (∏ i : V, localProductCoeff (z i) (a i) (b i) (t i)) *
        (∏ i : V, localProductCoeff (z i) (t i) (c i) (out i))) =
    ∑ t : BasisIndex V,
      (∏ i : V, localProductCoeff (z i) (b i) (c i) (t i)) *
        (∏ i : V, localProductCoeff (z i) (a i) (t i) (out i)) := by
  classical
  calc
    _ = ∑ t : BasisIndex V,
        ∏ i : V, (localProductCoeff (z i) (a i) (b i) (t i) *
          localProductCoeff (z i) (t i) (c i) (out i)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.prod_mul_distrib]
    _ = ∏ i : V, ∑ t : Bool,
        localProductCoeff (z i) (a i) (b i) t *
          localProductCoeff (z i) t (c i) (out i) := by
      rw [Fintype.prod_sum]
    _ = ∏ i : V, ∑ t : Bool,
        localProductCoeff (z i) (b i) (c i) t *
          localProductCoeff (z i) (a i) t (out i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact localProductCoeff_assoc (z i) (a i) (b i) (c i) (out i)
    _ = _ := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.prod_mul_distrib]


/-- A product of coordinate Kronecker deltas is the delta on assignments. -/
theorem prod_bool_delta {V : Type*} [Fintype V] [DecidableEq V]
    (a b : BasisIndex V) :
    (∏ i : V, if a i = b i then (1 : R) else 0) =
      if a = b then 1 else 0 := by
  classical
  by_cases h : a = b
  · subst b
    simp
  · have hdiff : ∃ i, a i ≠ b i := by
      by_contra hn
      push_neg at hn
      apply h
      funext i
      exact hn i
    obtain ⟨i, hi⟩ := hdiff
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- A zero left or right input gives the coordinate Kronecker delta. -/
theorem localCoeff_zero_left (z : R) (b out : Bool) :
    localProductCoeff z false b out = if b = out then 1 else 0 := by
  cases b <;> cases out <;> simp [localProductCoeff]

theorem localCoeff_zero_right (z : R) (a out : Bool) :
    localProductCoeff z a false out = if a = out then 1 else 0 := by
  cases a <;> cases out <;> simp [localProductCoeff]

/-- Tensor products of coordinate deltas are deltas on assignments. -/
theorem tensorCoeff_zero_left {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) (b out : BasisIndex V) :
    (∏ i : V, localProductCoeff (z i) false (b i) (out i)) =
      if b = out then 1 else 0 := by
  classical
  simp_rw [localCoeff_zero_left]
  exact prod_bool_delta (R := R) b out

theorem tensorCoeff_zero_right {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) (a out : BasisIndex V) :
    (∏ i : V, localProductCoeff (z i) (a i) false (out i)) =
      if a = out then 1 else 0 := by
  classical
  simp_rw [localCoeff_zero_right]
  exact prod_bool_delta (R := R) a out







#print axioms IncidenceIPS.tensorKernel_comp_assoc
end IncidenceIPS


/-! Ordinary-evaluation lemmas for the concrete tensor source slots.  The
slot algebra is the `TensorState` algebra in `TwoState`; no operation identity
is postulated. -/
namespace IncidenceTreeDP.TensorBridge

open scoped BigOperators
open IncidenceIPS

variable {R : Type*} [CommRing R]

/-- Evaluation of a coefficient tensor supported on one basis assignment. -/
theorem tensorRepresent_delta {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) (q : BasisIndex V) :
    tensorRepresent x (fun r => if r = q then (1 : R) else 0) =
      ∏ i : V, localRepresent (x i) (q i) := by
  classical
  simp [tensorRepresent]

/-- The empty basis and singleton-variable basis have the expected ordinary
polynomial evaluations. -/
theorem tensorRepresent_unit {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) : tensorRepresent x (tensorUnit (R := R) (V := V)) = 1 := by
  classical
  simp [tensorRepresent, tensorUnit, localRepresent]

theorem tensorRepresent_variable {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) (v : V) :
    tensorRepresent x (tensorVariableBasis (R := R) v) = x v := by
  classical
  simp [tensorRepresent, tensorVariableBasis, localRepresent, Function.update]

theorem tensorRepresent_add {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) (A B : TensorState (R := R) V) :
    tensorRepresent x (tensorAdd A B) =
      tensorRepresent x A + tensorRepresent x B := by
  classical
  unfold tensorRepresent tensorAdd
  calc
    (∑ q : BasisIndex V, (A q + B q) *
        ∏ i : V, localRepresent (x i) (q i)) =
      ∑ q : BasisIndex V,
        (A q * ∏ i : V, localRepresent (x i) (q i) +
         B q * ∏ i : V, localRepresent (x i) (q i)) := by
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ = _ := Finset.sum_add_distrib

theorem tensorRepresent_literal {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) (v : V) (useU : Bool) :
    tensorRepresent x (tensorLiteral (R := R) v useU) =
      if useU then x v else 1 + x v := by
  cases useU
  · change tensorRepresent x
      (tensorAdd (tensorUnit (R := R) (V := V))
        (tensorVariableBasis (R := R) v)) = 1 + x v
    rw [tensorRepresent_add, tensorRepresent_unit, tensorRepresent_variable]
  · change tensorRepresent x (tensorVariableBasis (R := R) v) = x v
    exact tensorRepresent_variable x v

/-- A native slot product is exactly ordinary multiplication under the
relation `z_i=-(x_i^2+x_i)`. -/
theorem native_slot_product {V : Type*} [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ i, z i = -(x i * x i + x i))
    (A B : TensorState (R := R) V) :
    tensorRepresent x (tensorMultiply z A B) =
      tensorRepresent x A * tensorRepresent x B :=
  tensorRepresent_multiply x z hz A B

/-- At zero slot, the same ordinary product law holds on Boolean-valued
points, since `x^2+x=0` in characteristic two. -/
theorem zero_slot_product_on_bool {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) (hchar2 : ∀ r : R, r + r = 0)
    (hbool : ∀ i, x i = 0 ∨ x i = 1)
    (A B : TensorState (R := R) V) :
    tensorRepresent x (tensorMultiply (fun _ => 0) A B) =
      tensorRepresent x A * tensorRepresent x B := by
  apply tensorRepresent_multiply x (fun _ => 0)
  · intro i
    rcases hbool i with h | h
    · rw [h]
      simp
    · rw [h]
      have h11 : (1 : R) + 1 = 0 := hchar2 1
      simp [h11]

/-- Clause-selector edge operation: selected branches multiply by the
ordinary literal polynomial; unselected branches are unchanged. -/
theorem tensorTableEdge_evaluation {Key V : Type*} [Fintype V]
    [DecidableEq V] (x z : V → R)
    (hz : ∀ i, z i = -(x i * x i + x i))
    (A : TensorTable (R := R) (Key → Bool) V) (selectors : Key → Bool)
    (clause : Key) (var : V) (useU : Bool) :
    tensorRepresent x
      (tensorTableEdge z A clause var useU selectors) =
      tensorRepresent x (A selectors) *
        (if selectors clause then
          if useU then x var else 1 + x var else 1) := by
  by_cases hs : selectors clause
  · simp [tensorTableEdge, hs, tensorRepresent_multiply, hz,
      tensorRepresent_literal]
  · simp [tensorTableEdge, hs]

/-- The native ordinary polynomial for a falsified-literal occurrence. -/
def literalPolynomial {V : Type*} (x : V → R) :
    List (V × Bool) → R
  | [] => 1
  | (v, useU) :: rest =>
      (if useU then x v else 1 + x v) * literalPolynomial x rest

/-- Multiply the source-slot literal tensors for a finite occurrence list. -/
def tensorLiteralProduct {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) : List (V × Bool) → TensorState (R := R) V
  | [] => tensorUnit (R := R)
  | (v, useU) :: rest =>
      tensorMultiply z (tensorLiteralProduct z rest)
        (tensorLiteral (R := R) v useU)

theorem tensorLiteralProduct_native {V : Type*} [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ i, z i = -(x i * x i + x i))
    (lits : List (V × Bool)) :
    tensorRepresent x (tensorLiteralProduct z lits) =
      literalPolynomial x lits := by
  induction lits with
  | nil =>
      simp [tensorLiteralProduct, literalPolynomial, tensorRepresent_unit]
  | cons lit rest ih =>
      rcases lit with ⟨v, useU⟩
      simp only [tensorLiteralProduct, literalPolynomial]
      rw [tensorRepresent_multiply x z hz, ih, tensorRepresent_literal]
      ring

theorem tensorLiteralProduct_zero_slot_bool {V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) (hchar2 : ∀ r : R, r + r = 0)
    (hbool : ∀ i, x i = 0 ∨ x i = 1) (lits : List (V × Bool)) :
    tensorRepresent x (tensorLiteralProduct (fun _ => 0) lits) =
      literalPolynomial x lits := by
  induction lits with
  | nil =>
      simp [tensorLiteralProduct, literalPolynomial, tensorRepresent_unit]
  | cons lit rest ih =>
      rcases lit with ⟨v, useU⟩
      simp only [tensorLiteralProduct, literalPolynomial]
      rw [zero_slot_product_on_bool x hchar2 hbool,
        ih, tensorRepresent_literal]
      ring

/-- Apply each selected incidence literal in a clause occurrence list. -/
def tensorClauseEdges {Key V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) (A : TensorTable (R := R) (Key → Bool) V)
    (clause : Key) : List (V × Bool) →
      TensorTable (R := R) (Key → Bool) V
  | [] => A
  | (v, useU) :: rest =>
      tensorClauseEdges z (tensorTableEdge z A clause v useU) clause rest

/-- Clause-edge expansion: selector 0 contributes the unit; selector 1
contributes the ordinary product of all falsifying-literal factors. -/
theorem tensorClauseEdges_native {Key V : Type*} [Fintype V]
    [DecidableEq V] (x z : V → R)
    (hz : ∀ i, z i = -(x i * x i + x i))
    (A : TensorTable (R := R) (Key → Bool) V) (clause : Key)
    (lits : List (V × Bool)) (selectors : Key → Bool) :
    tensorRepresent x (tensorClauseEdges z A clause lits selectors) =
      tensorRepresent x (A selectors) *
        (if selectors clause then literalPolynomial x lits else 1) := by
  induction lits generalizing A with
  | nil =>
      simp [tensorClauseEdges, literalPolynomial]
  | cons lit rest ih =>
      rcases lit with ⟨v, useU⟩
      simp only [tensorClauseEdges, literalPolynomial]
      rw [ih, tensorTableEdge_evaluation x z hz A selectors clause v useU]
      by_cases h : selectors clause <;> simp [h, mul_assoc, mul_comm, mul_left_comm]

/-- Introduce a selector, apply all of its clause incidences, then forget it.
This is the ordinary `1 + product(literal factors)` clause factor. -/
def tensorClauseSelectorBranches {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) (A : TensorState (R := R) V) (lits : List (V × Bool)) :
    TensorTable (R := R) (Unit × Bool) V := fun p =>
      tensorClauseEdges z (fun _ => A) () lits (fun _ => p.2)

theorem tensorClauseSelectorFactor_native {V : Type*} [Fintype V]
    [DecidableEq V] (x z : V → R)
    (hz : ∀ i, z i = -(x i * x i + x i))
    (A : TensorState (R := R) V) (lits : List (V × Bool)) :
    tensorRepresent x
      (tableForgetClause (tensorClauseSelectorBranches z A lits) ()) =
      tensorRepresent x A * (1 + literalPolynomial x lits) := by
  change tensorRepresent x
      (tensorAdd
        (tensorClauseSelectorBranches z A lits ((), false))
        (tensorClauseSelectorBranches z A lits ((), true))) =
    tensorRepresent x A * (1 + literalPolynomial x lits)
  simp only [tensorClauseSelectorBranches]
  rw [tensorRepresent_add]
  rw [tensorClauseEdges_native x z hz (fun _ => A) () lits (fun _ => false),
    tensorClauseEdges_native x z hz (fun _ => A) () lits (fun _ => true)]
  simp [mul_add]

/-- The same selector/clause identity at the zero slot, restricted to
Boolean evaluation points. -/
theorem tensorClauseSelectorFactor_zero_slot_bool {V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) (hchar2 : ∀ r : R, r + r = 0)
    (hbool : ∀ i, x i = 0 ∨ x i = 1)
    (A : TensorState (R := R) V) (lits : List (V × Bool)) :
    tensorRepresent x
      (tableForgetClause (tensorClauseSelectorBranches (fun _ => 0) A lits) ()) =
      tensorRepresent x A * (1 + literalPolynomial x lits) := by
  change tensorRepresent x
      (tensorAdd
        (tensorClauseSelectorBranches (fun _ => 0) A lits ((), false))
        (tensorClauseSelectorBranches (fun _ => 0) A lits ((), true))) =
    tensorRepresent x A * (1 + literalPolynomial x lits)
  simp only [tensorClauseSelectorBranches]
  rw [tensorRepresent_add]
  rw [tensorClauseEdges_native x (fun _ => 0) ?_ (fun _ => A) () lits (fun _ => false),
    tensorClauseEdges_native x (fun _ => 0) ?_ (fun _ => A) () lits (fun _ => true)]
  · simp [mul_add]
  · intro i
    rcases hbool i with h | h
    · rw [h]; simp
    · rw [h]
      have h11 : (1 : R) + 1 = 0 := hchar2 1
      simp [h11]
  · intro i
    rcases hbool i with h | h
    · rw [h]; simp
    · rw [h]
      have h11 : (1 : R) + 1 = 0 := hchar2 1
      simp [h11]

/-- Joining two children at an identical selector key evaluates to ordinary
multiplication of their represented polynomials. -/
theorem tensorTableJoin_evaluation {Key V : Type*} [Fintype V]
    [DecidableEq V] (x z : V → R)
    (hz : ∀ i, z i = -(x i * x i + x i))
    (A B : TensorTable (R := R) Key V) (k : Key) :
    tensorRepresent x (tensorTableJoin z A B k) =
      tensorRepresent x (A k) * tensorRepresent x (B k) := by
  exact tensorRepresent_multiply x z hz (A k) (B k)

/-- Join at the zero slot remains ordinary multiplication on Boolean
assignment points. -/
theorem tensorTableJoin_zero_slot_bool {Key V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) (hchar2 : ∀ r : R, r + r = 0)
    (hbool : ∀ i, x i = 0 ∨ x i = 1)
    (A B : TensorTable (R := R) Key V) (k : Key) :
    tensorRepresent x (tensorTableJoin (fun _ => 0) A B k) =
      tensorRepresent x (A k) * tensorRepresent x (B k) := by
  exact zero_slot_product_on_bool x hchar2 hbool (A k) (B k)


/-- Forgetting a variable sends each coefficient basis state to its
ordinary evaluation weight times the restricted basis state. -/
theorem tensorForgetVariable_basis {V : Type*} [Fintype V] [DecidableEq V]
    (xNew : R) (q : Sum V Unit → Bool) :
    tensorForgetVariable xNew (fun r => if r = q then (1 : R) else 0) =
      fun old =>
        (if q (Sum.inr ()) then xNew else 1) *
          (if old = fun v => q (Sum.inl v) then 1 else 0) := by
  classical
  funext old
  unfold tensorForgetVariable
  have hfalse :
      (fun i : Sum V Unit => Sum.elim old (fun _ => false) i) = q ↔
        old = (fun v => q (Sum.inl v)) ∧ q (Sum.inr ()) = false := by
    constructor
    · intro h
      constructor
      · funext v
        have hv := congrFun h (Sum.inl v)
        exact hv
      · have hb := congrFun h (Sum.inr ())
        exact hb.symm
    · rintro ⟨ho, hb⟩
      subst old
      funext i
      cases i with
      | inl v => rfl
      | inr u => simpa using hb
  have htrue :
      (fun i : Sum V Unit => Sum.elim old (fun _ => true) i) = q ↔
        old = (fun v => q (Sum.inl v)) ∧ q (Sum.inr ()) = true := by
    constructor
    · intro h
      constructor
      · funext v
        have hv := congrFun h (Sum.inl v)
        exact hv
      · have hb := congrFun h (Sum.inr ())
        exact hb.symm
    · rintro ⟨ho, hb⟩
      subst old
      funext i
      cases i with
      | inl v => rfl
      | inr u => simpa using hb
  by_cases hold : old = fun v => q (Sum.inl v)
  · subst old
    cases hbit : q (Sum.inr ()) <;> simp [hfalse, htrue, hbit]
  · simp [hfalse, htrue, hold]

theorem tensorRepresent_scaled_delta {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) (q : BasisIndex V) (c : R) :
    tensorRepresent x (fun r => if r = q then c else 0) =
      c * ∏ i : V, localRepresent (x i) (q i) := by
  classical
  simp [tensorRepresent]

theorem tensorForgetVariable_basis_evaluation {V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) (xNew : R) (q : Sum V Unit → Bool) :
    tensorRepresent x (tensorForgetVariable xNew
      (fun r => if r = q then (1 : R) else 0)) =
      tensorRepresent (Sum.elim x (fun _ => xNew))
        (fun r => if r = q then (1 : R) else 0) := by
  rw [tensorForgetVariable_basis]
  have hcoeff :
      (fun old => (if q (Sum.inr ()) then xNew else 1) *
        if old = fun v => q (Sum.inl v) then (1 : R) else 0) =
      fun old => if old = fun v => q (Sum.inl v)
        then (if q (Sum.inr ()) then xNew else 1) else 0 := by
    funext old
    by_cases h : old = fun v => q (Sum.inl v) <;> simp [h]
  rw [hcoeff, tensorRepresent_scaled_delta, tensorRepresent_delta]
  rw [Fintype.prod_sum_type]
  simp [localRepresent, mul_comm]

/-- Introducing then forgetting a clause selector is the explicit sum of its
unselected and selected source slots, not an implicit idempotent shortcut. -/
theorem selector_forget_evaluation {S V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) (A : TensorTable (R := R) S V) (s : S) :
    tensorRepresent x ((tableForgetClause (tableIntroduceClause A)) s) =
      tensorRepresent x (A s) + tensorRepresent x (A s) := by
  rw [forget_after_introduce_clause]
  change tensorRepresent x (tensorAdd (A s) (A s)) =
    tensorRepresent x (A s) + tensorRepresent x (A s)
  exact tensorRepresent_add x (A s) (A s)

end IncidenceTreeDP.TensorBridge

/-! Complete two-state/tensor and TensorSlotOperations source is included above.
This module adds the finite-bag edge-stream kernel used by the release theorem. -/
namespace P06IncidenceFiniteBagEdgeJoin

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- Coefficient tensor table whose selector keys and basis coordinates are
restricted to the two finite parts of one incidence bag. -/
abbrev FiniteBagTable {Clause Variable : Type*}
    (bagClauses : Finset Clause) (bagVariables : Finset Variable) :=
  IncidenceIPS.TensorTable (R := R) (↥bagClauses → Bool) (↥bagVariables)

/-- A selected incidence event contributes its signed literal; an unselected
clause event contributes the unit. -/
def selectedIncidenceEdgeWeight {Clause Variable : Type*}
    (x : Variable → R) (selectors : Clause → Bool) :
    Clause × Variable × Bool → R
  | (clause, vtx, useU) =>
      if selectors clause then
        if useU then x vtx else 1 + x vtx
      else 1

/-- Ordinary semantic weight of an ordered incidence-edge stream. -/
def incidenceEdgeWeight {Clause Variable : Type*}
    (x : Variable → R) (selectors : Clause → Bool) :
    List (Clause × Variable × Bool) → R
  | [] => 1
  | edge :: rest =>
      selectedIncidenceEdgeWeight x selectors edge *
        incidenceEdgeWeight x selectors rest

/-- Apply every edge event once using the concrete two-state tensor edge
operation from the bundled TensorSlotOperations source. -/
def processIncidenceEdges {Clause Variable : Type*}
    [Fintype Variable] [DecidableEq Variable]
    (z : Variable → R)
    (A : IncidenceIPS.TensorTable (R := R) (Clause → Bool) Variable) :
    List (Clause × Variable × Bool) →
      IncidenceIPS.TensorTable (R := R) (Clause → Bool) Variable
  | [] => A
  | (clause, vtx, useU) :: rest =>
      processIncidenceEdges z
        (IncidenceIPS.tensorTableEdge z A clause vtx useU) rest

/-- For each fixed selector assignment, concrete edge updates represent
exactly the product of their ordinary literal weights. -/
theorem processIncidenceEdges_native {Clause Variable : Type*}
    [Fintype Variable] [DecidableEq Variable]
    (x z : Variable → R)
    (hz : ∀ v, z v = -(x v * x v + x v))
    (A : IncidenceIPS.TensorTable (R := R) (Clause → Bool) Variable)
    (edges : List (Clause × Variable × Bool))
    (selectors : Clause → Bool) :
    IncidenceIPS.tensorRepresent x
      (processIncidenceEdges z A edges selectors) =
      IncidenceIPS.tensorRepresent x (A selectors) *
        incidenceEdgeWeight x selectors edges := by
  induction edges generalizing A with
  | nil => simp [processIncidenceEdges, incidenceEdgeWeight]
  | cons edge rest ih =>
      rcases edge with ⟨clause, vtx, useU⟩
      simp only [processIncidenceEdges, incidenceEdgeWeight,
        selectedIncidenceEdgeWeight]
      rw [ih, IncidenceTreeDP.TensorBridge.tensorTableEdge_evaluation x z hz]
      by_cases hs : selectors clause <;>
        simp [hs, mul_assoc, mul_left_comm, mul_comm]

/-- Edge weights preserve the exact split of an event stream. -/
theorem incidenceEdgeWeight_append {Clause Variable : Type*}
    (x : Variable → R) (selectors : Clause → Bool)
    (left right : List (Clause × Variable × Bool)) :
    incidenceEdgeWeight x selectors (left ++ right) =
      incidenceEdgeWeight x selectors left *
        incidenceEdgeWeight x selectors right := by
  induction left with
  | nil => simp [incidenceEdgeWeight]
  | cons edge rest ih =>
      simp only [List.cons_append, incidenceEdgeWeight, ih]
      ring

/-- Ordinary evaluation of the concrete tensor join is multiplication at the
identical selector key. -/
theorem join_split_incidence_edges {Clause Variable : Type*}
    [Fintype Variable] [DecidableEq Variable]
    (x z : Variable → R)
    (hz : ∀ v, z v = -(x v * x v + x v))
    (A B : IncidenceIPS.TensorTable (R := R) (Clause → Bool) Variable)
    (whole left right : List (Clause × Variable × Bool))
    (hsplit : left ++ right = whole)
    (selectors : Clause → Bool) :
    IncidenceIPS.tensorRepresent x
      (IncidenceIPS.tensorTableJoin z
        (processIncidenceEdges z A left)
        (processIncidenceEdges z B right) selectors) =
      (IncidenceIPS.tensorRepresent x (A selectors) *
        incidenceEdgeWeight x selectors whole) *
      IncidenceIPS.tensorRepresent x (B selectors) := by
  rw [IncidenceTreeDP.TensorBridge.tensorTableJoin_evaluation x z hz]
  rw [processIncidenceEdges_native x z hz A left selectors,
    processIncidenceEdges_native x z hz B right selectors]
  rw [← hsplit, incidenceEdgeWeight_append]
  ring

/-- Finite-bag specialization of the exact no-forget edge-stream join. -/
theorem finite_bag_join_split_incidence_edges
    {Clause Variable : Type*} [Fintype Clause] [Fintype Variable]
    [DecidableEq Clause] [DecidableEq Variable]
    (bagClauses : Finset Clause) (bagVariables : Finset Variable)
    (x z : (↥bagVariables) → R)
    (hz : ∀ v, z v = -(x v * x v + x v))
    (A B : FiniteBagTable (R := R) bagClauses bagVariables)
    (whole left right :
      List ((↥bagClauses) × (↥bagVariables) × Bool))
    (hsplit : left ++ right = whole)
    (selectors : (↥bagClauses) → Bool) :
    IncidenceIPS.tensorRepresent x
      (IncidenceIPS.tensorTableJoin z
        (processIncidenceEdges z A left)
        (processIncidenceEdges z B right) selectors) =
      (IncidenceIPS.tensorRepresent x (A selectors) *
        incidenceEdgeWeight x selectors whole) *
      IncidenceIPS.tensorRepresent x (B selectors) := by
  exact join_split_incidence_edges x z hz A B whole left right hsplit selectors

#print axioms processIncidenceEdges_native
#print axioms finite_bag_join_split_incidence_edges

end P06IncidenceFiniteBagEdgeJoin


