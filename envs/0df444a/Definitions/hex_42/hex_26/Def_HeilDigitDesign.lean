-- Prove2me | Definitions.hex_42.hex_26.Def_HeilDigitDesign
-- name    : HeilDigitDesign
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:36:03.764059+00:00
-- url     : https://prove2.me/theorems/4226376c-e9d1-5e0e-85f3-436be396770c
-- title:
--   Heilbronn Giraudin module DigitDesign
-- statement:
--   Module `DigitDesign` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/DigitDesign.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Mathlib.Data.Fin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

namespace Heilbronn.FrobeniusDigits

open scoped BigOperators

/-- Value, position, and sign of one option in Giraudin's Tables 1–2. -/
structure OptionData where
  value : Nat
  height : Nat
  sign : Int

def D6₁ : List OptionData := [⟨0,1,1⟩, ⟨0,3,1⟩, ⟨1,4,-1⟩, ⟨2,0,1⟩]
def D6₂ : List OptionData := [⟨0,1,1⟩, ⟨1,2,1⟩, ⟨2,0,-1⟩]
def D6₃ : List OptionData := [⟨0,3,-1⟩, ⟨0,1,1⟩, ⟨1,4,1⟩, ⟨2,0,1⟩]

def T6₁ : List OptionData := [⟨0,1,1⟩, ⟨0,4,1⟩, ⟨2,0,1⟩, ⟨1,1,1⟩, ⟨2,1,-1⟩, ⟨2,4,-1⟩]
def T6₂ : List OptionData := [⟨0,2,-1⟩, ⟨0,3,1⟩, ⟨0,4,-1⟩, ⟨0,5,1⟩, ⟨1,2,-1⟩, ⟨1,3,-1⟩, ⟨1,4,-1⟩, ⟨2,1,1⟩, ⟨2,2,1⟩, ⟨2,3,-1⟩, ⟨2,5,-1⟩]
def T6₃ : List OptionData := [⟨0,1,-1⟩, ⟨0,3,1⟩, ⟨1,1,-1⟩, ⟨2,0,-1⟩, ⟨1,3,1⟩, ⟨1,4,-1⟩, ⟨2,1,1⟩, ⟨2,3,-1⟩]

theorem option_values_lt_three :
    (∀ i : Fin D6₁.length, D6₁[i].value < 3) ∧
    (∀ i : Fin D6₂.length, D6₂[i].value < 3) ∧
    (∀ i : Fin D6₃.length, D6₃[i].value < 3) ∧
    (∀ i : Fin T6₁.length, T6₁[i].value < 3) ∧
    (∀ i : Fin T6₂.length, T6₂[i].value < 3) ∧
    (∀ i : Fin T6₃.length, T6₃[i].value < 3) := by
  decide

def D6₁_label (i : Fin D6₁.length) : Fin 3 :=
  ⟨D6₁[i].value, option_values_lt_three.1 i⟩
def D6₂_label (i : Fin D6₂.length) : Fin 3 :=
  ⟨D6₂[i].value, option_values_lt_three.2.1 i⟩
def D6₃_label (i : Fin D6₃.length) : Fin 3 :=
  ⟨D6₃[i].value, option_values_lt_three.2.2.1 i⟩
def T6₁_label (i : Fin T6₁.length) : Fin 3 :=
  ⟨T6₁[i].value, option_values_lt_three.2.2.2.1 i⟩
def T6₂_label (i : Fin T6₂.length) : Fin 3 :=
  ⟨T6₂[i].value, option_values_lt_three.2.2.2.2.1 i⟩
def T6₃_label (i : Fin T6₃.length) : Fin 3 :=
  ⟨T6₃[i].value, option_values_lt_three.2.2.2.2.2 i⟩

@[simp] theorem D6₁_label_val (i : Fin D6₁.length) : (D6₁_label i).val = D6₁[i].value := rfl
@[simp] theorem D6₂_label_val (i : Fin D6₂.length) : (D6₂_label i).val = D6₂[i].value := rfl
@[simp] theorem D6₃_label_val (i : Fin D6₃.length) : (D6₃_label i).val = D6₃[i].value := rfl
@[simp] theorem T6₁_label_val (i : Fin T6₁.length) : (T6₁_label i).val = T6₁[i].value := rfl
@[simp] theorem T6₂_label_val (i : Fin T6₂.length) : (T6₂_label i).val = T6₂[i].value := rfl
@[simp] theorem T6₃_label_val (i : Fin T6₃.length) : (T6₃_label i).val = T6₃[i].value := rfl

theorem sum_subtype_eq_sum_ite {A R : Type*} [Fintype A] [DecidableEq A]
    [AddCommMonoid R] (p : A → Prop) [DecidablePred p] (f : A → R) :
    (∑ a : {a : A // p a}, f a.1) = ∑ a, if p a then f a else 0 := by
  classical
  have h := Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (f := f) (p := p)
  have hs : Finset.subtype p Finset.univ = Finset.univ := by
    ext a
    simp
  calc
    (∑ a : {a : A // p a}, f a.1) =
        ∑ a ∈ Finset.subtype p Finset.univ, f a.1 := by simp [hs]
    _ = ∑ a ∈ Finset.univ with p a, f a := h
    _ = ∑ a, if p a then f a else 0 := by
      rw [Finset.sum_filter]

theorem sum_mul_grouped_by_label {A K R : Type*} [Fintype A] [Fintype K]
    [DecidableEq K] [CommSemiring R] (g : A → K) (f : A → R)
    (m : K → R) :
    ∑ a, f a * m (g a) =
      ∑ k, (∑ a : {a : A // g a = k}, f a.1) * m k := by
  classical
  calc
    ∑ a, f a * m (g a) =
        ∑ k, ∑ a : {a : A // g a = k}, f a.1 * m (g a.1) :=
      (Fintype.sum_fiberwise g (fun a => f a * m (g a))).symm
    _ = ∑ k, (∑ a : {a : A // g a = k}, f a.1) * m k := by
      apply Finset.sum_congr rfl
      intro k hk
      calc
        _ = ∑ a : {a : A // g a = k}, f a.1 * m k := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [a.2]
        _ = _ := by rw [Finset.sum_mul]

abbrev D6OptionTriple := Fin D6₁.length × Fin D6₂.length × Fin D6₃.length
abbrev D6LabelTriple := Fin 3 × Fin 3 × Fin 3

def D6_option_label (t : D6OptionTriple) : D6LabelTriple :=
  (D6₁_label t.1, D6₂_label t.2.1, D6₃_label t.2.2)

def D6_option_weight (t : D6OptionTriple) : ℤ :=
  if D6₁[t.1].height + D6₂[t.2.1].height + D6₃[t.2.2].height = 5 then
    (D6₁[t.1].sign : ℤ) * D6₂[t.2.1].sign * D6₃[t.2.2].sign
  else 0

def D6_fiber_coefficient {R : Type*} [CommRing R] (q : D6LabelTriple) : R :=
  ∑ t : {t : D6OptionTriple // D6_option_label t = q},
    Int.cast (D6_option_weight t.1)

@[simp] theorem D6_option_label_val (t : D6OptionTriple) :
    (D6_option_label t).1.val = D6₁[t.1].value ∧
    (D6_option_label t).2.1.val = D6₂[t.2.1].value ∧
    (D6_option_label t).2.2.val = D6₃[t.2.2].value := by
  simp [D6_option_label]

theorem D6_option_polynomial_grouped {R : Type*} [CommRing R]
    (X Y Z : R) :
    ∑ t : D6OptionTriple,
        Int.cast (D6_option_weight t) *
          X ^ (D6_option_label t).1.val *
          Y ^ (D6_option_label t).2.1.val *
          Z ^ (D6_option_label t).2.2.val =
      ∑ q : D6LabelTriple,
        D6_fiber_coefficient q * X ^ q.1.val * Y ^ q.2.1.val * Z ^ q.2.2.val := by
  simpa [D6_fiber_coefficient, mul_assoc] using
    (sum_mul_grouped_by_label D6_option_label
      (fun t => Int.cast (D6_option_weight t))
      (fun q : D6LabelTriple => X ^ q.1.val * Y ^ q.2.1.val * Z ^ q.2.2.val))

def vandermondeSign : Nat → Nat → Nat → Int
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | _, _, _ => 0

def vandermondeEval {R : Type*} [CommRing R] (X Y Z : R) : R :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    (vandermondeSign a.val b.val c.val : R) * X ^ a.val * Y ^ b.val * Z ^ c.val

/-- The sign table is exactly the coefficient table of the source's
Vandermonde polynomial. -/
theorem vandermondeEval_eq {R : Type*} [CommRing R] (X Y Z : R) :
    vandermondeEval X Y Z = (Y - X) * (Z - X) * (Z - Y) := by
  simp [vandermondeEval, vandermondeSign, Fin.sum_univ_succ]
  ring

/-- Expand a product of three-index finite sums into independent digit
vectors. This is the finite distributive step in Giraudin's digit convolution. -/
theorem prod_sum_three_functions {I A R : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [CommSemiring R] (f : I → A → A → A → R) :
    ∏ i, ∑ a, ∑ b, ∑ c, f i a b c =
      ∑ av : I → A, ∑ bv : I → A, ∑ cv : I → A,
        ∏ i, f i (av i) (bv i) (cv i) := by
  classical
  simp only [Fintype.prod_sum]

theorem prod_sum_three_dependent_functions {I : Type*} [Fintype I]
    [DecidableEq I] {R : Type*} [CommSemiring R]
    (A B C : I → Type*) [(i : I) → Fintype (A i)]
    [(i : I) → Fintype (B i)] [(i : I) → Fintype (C i)]
    (f : (i : I) → A i → B i → C i → R) :
    ∏ i, ∑ a : A i, ∑ b : B i, ∑ c : C i, f i a b c =
      ∑ av : (i : I) → A i, ∑ bv : (i : I) → B i,
        ∑ cv : (i : I) → C i, ∏ i, f i (av i) (bv i) (cv i) := by
  classical
  simp only [Fintype.prod_sum]

/-- The three digitwise Vandermonde coefficient arrays convolve into the
product of the Vandermonde polynomials at each Frobenius position. -/
theorem digitwise_vandermonde_factorization {R : Type*} [CommRing R]
    (X Y Z : Fin 3 → R) :
    ∑ av : Fin 3 → Fin 3, ∑ bv : Fin 3 → Fin 3, ∑ cv : Fin 3 → Fin 3,
      ∏ t : Fin 3,
        ((vandermondeSign (av t).val (bv t).val (cv t).val : R) *
          (X t) ^ (av t).val * (Y t) ^ (bv t).val * (Z t) ^ (cv t).val) =
      ∏ t : Fin 3, vandermondeEval (X t) (Y t) (Z t) := by
  calc
    _ = ∏ t : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (vandermondeSign a.val b.val c.val : R) *
          (X t) ^ a.val * (Y t) ^ b.val * (Z t) ^ c.val :=
      (prod_sum_three_functions (I := Fin 3) (A := Fin 3) (R := R)
        (fun t a b c => (vandermondeSign a.val b.val c.val : R) *
          (X t) ^ a.val * (Y t) ^ b.val * (Z t) ^ c.val)).symm
    _ = ∏ t : Fin 3, vandermondeEval (X t) (Y t) (Z t) := by
      apply Finset.prod_congr rfl
      intro t ht
      rfl

def coeff (as bs cs : List OptionData) (target x y z : Nat) : Int :=
  ((as.flatMap fun a => bs.flatMap fun b => cs.map fun c =>
    if a.value = x ∧ b.value = y ∧ c.value = z ∧ a.height + b.height + c.height = target
    then a.sign * b.sign * c.sign else 0)).sum

theorem D6_coeff : ∀ x y z : Fin 3,
    coeff D6₁ D6₂ D6₃ 5 x y z = vandermondeSign x y z := by decide

set_option maxRecDepth 10000 in
theorem T6_coeff : ∀ x y z : Fin 3,
    coeff T6₁ T6₂ T6₃ 6 x y z = vandermondeSign x y z := by decide

/-- The same design identity with the option lists indexed by `Fin`, as in the
actual row-word encoding. -/
def indexedCoeff (as bs cs : List OptionData) (target x y z : ℕ) : ℤ :=
  ∑ i : Fin as.length, ∑ j : Fin bs.length, ∑ l : Fin cs.length,
    if as[i].value = x ∧ bs[j].value = y ∧ cs[l].value = z ∧
        as[i].height + bs[j].height + cs[l].height = target
    then as[i].sign * bs[j].sign * cs[l].sign else 0

theorem D6_fiber_coefficient_eq_indexedCoeff {R : Type*} [CommRing R]
    (q : D6LabelTriple) :
    D6_fiber_coefficient q =
      (indexedCoeff D6₁ D6₂ D6₃ 5 q.1.val q.2.1.val q.2.2.val : R) := by
  classical
  unfold D6_fiber_coefficient
  rw [sum_subtype_eq_sum_ite (p := fun t : D6OptionTriple => D6_option_label t = q)
    (f := fun t => Int.cast (D6_option_weight t))]
  simp only [indexedCoeff, D6_option_label, D6_option_weight, D6₁_label,
    D6₂_label, D6₃_label, Fin.ext_iff, Prod.ext_iff,
    Fintype.sum_prod_type, Int.cast_ite, Int.cast_mul]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> simp_all

theorem D6_indexed_coeff (x y z : Fin 3) :
    indexedCoeff D6₁ D6₂ D6₃ 5 x.val y.val z.val = vandermondeSign x y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

theorem D6_fiber_coefficient_eq_vandermonde {R : Type*} [CommRing R]
    (q : D6LabelTriple) :
    D6_fiber_coefficient q =
      (vandermondeSign q.1.val q.2.1.val q.2.2.val : R) := by
  rw [D6_fiber_coefficient_eq_indexedCoeff]
  exact congrArg (fun n : ℤ => (n : R))
    (D6_indexed_coeff q.1 q.2.1 q.2.2)

theorem D6_option_polynomial_eq_vandermonde {R : Type*} [CommRing R]
    (X Y Z : R) :
    ∑ t : D6OptionTriple,
        (D6_option_weight t : R) * X ^ (D6_option_label t).1.val *
          Y ^ (D6_option_label t).2.1.val * Z ^ (D6_option_label t).2.2.val =
      vandermondeEval X Y Z := by
  rw [D6_option_polynomial_grouped]
  simp_rw [D6_fiber_coefficient_eq_vandermonde]
  simp [vandermondeEval, Fintype.sum_prod_type, mul_assoc]

abbrev T6OptionTriple := Fin T6₁.length × Fin T6₂.length × Fin T6₃.length
abbrev T6LabelTriple := Fin 3 × Fin 3 × Fin 3

def T6_option_label (t : T6OptionTriple) : T6LabelTriple :=
  (T6₁_label t.1, T6₂_label t.2.1, T6₃_label t.2.2)

def T6_option_weight (t : T6OptionTriple) : ℤ :=
  if T6₁[t.1].height + T6₂[t.2.1].height + T6₃[t.2.2].height = 6 then
    (T6₁[t.1].sign : ℤ) * T6₂[t.2.1].sign * T6₃[t.2.2].sign
  else 0

def T6_fiber_coefficient {R : Type*} [CommRing R] (q : T6LabelTriple) : R :=
  ∑ t : {t : T6OptionTriple // T6_option_label t = q},
    Int.cast (T6_option_weight t.1)

theorem T7_option_polynomial_grouped {R : Type*} [CommRing R]
    (X Y Z : R) :
    ∑ t : T6OptionTriple,
        Int.cast (T6_option_weight t) * X ^ (T6_option_label t).1.val *
          Y ^ (T6_option_label t).2.1.val * Z ^ (T6_option_label t).2.2.val =
      ∑ q : T6LabelTriple,
        T6_fiber_coefficient q * X ^ q.1.val * Y ^ q.2.1.val * Z ^ q.2.2.val := by
  simpa [T6_fiber_coefficient, mul_assoc] using
    (sum_mul_grouped_by_label T6_option_label
      (fun t => Int.cast (T6_option_weight t))
      (fun q : T6LabelTriple => X ^ q.1.val * Y ^ q.2.1.val * Z ^ q.2.2.val))

theorem T6_fiber_coefficient_eq_indexedCoeff {R : Type*} [CommRing R]
    (q : T6LabelTriple) :
    T6_fiber_coefficient q =
      (indexedCoeff T6₁ T6₂ T6₃ 6 q.1.val q.2.1.val q.2.2.val : R) := by
  classical
  unfold T6_fiber_coefficient
  rw [sum_subtype_eq_sum_ite (p := fun t : T6OptionTriple => T6_option_label t = q)
    (f := fun t => Int.cast (T6_option_weight t))]
  simp only [indexedCoeff, T6_option_label, T6_option_weight, T6₁_label,
    T6₂_label, T6₃_label, Fin.ext_iff, Prod.ext_iff,
    Fintype.sum_prod_type, Int.cast_ite, Int.cast_mul]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> simp_all

theorem T6_indexed_coeff (x y z : Fin 3) :
    indexedCoeff T6₁ T6₂ T6₃ 6 x.val y.val z.val = vandermondeSign x y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

theorem T6_fiber_coefficient_eq_vandermonde {R : Type*} [CommRing R]
    (q : T6LabelTriple) :
    T6_fiber_coefficient q =
      (vandermondeSign q.1.val q.2.1.val q.2.2.val : R) := by
  rw [T6_fiber_coefficient_eq_indexedCoeff]
  exact congrArg (fun n : ℤ => (n : R))
    (T6_indexed_coeff q.1 q.2.1 q.2.2)

theorem T7_option_polynomial_eq_vandermonde {R : Type*} [CommRing R]
    (X Y Z : R) :
    ∑ t : T6OptionTriple,
        Int.cast (T6_option_weight t) * X ^ (T6_option_label t).1.val *
          Y ^ (T6_option_label t).2.1.val * Z ^ (T6_option_label t).2.2.val =
      vandermondeEval X Y Z := by
  rw [T7_option_polynomial_grouped]
  simp_rw [T6_fiber_coefficient_eq_vandermonde]
  simp [vandermondeEval, Fintype.sum_prod_type, mul_assoc]

/-- The three source digit option polynomials (two D6 digits and one T7
control digit) multiply to the three Frobenius Vandermonde evaluations. This is
the polynomial-side identity needed before inserting the field trace. -/
theorem source_three_digit_option_polynomial_product {R : Type*} [CommRing R]
    (X Y Z : Fin 3 → R) :
    (∑ t : D6OptionTriple,
        (D6_option_weight t : R) * (X 0) ^ (D6_option_label t).1.val *
          (Y 0) ^ (D6_option_label t).2.1.val * (Z 0) ^ (D6_option_label t).2.2.val) *
      (∑ t : D6OptionTriple,
        (D6_option_weight t : R) * (X 1) ^ (D6_option_label t).1.val *
          (Y 1) ^ (D6_option_label t).2.1.val * (Z 1) ^ (D6_option_label t).2.2.val) *
      (∑ t : T6OptionTriple,
        (T6_option_weight t : R) * (X 2) ^ (T6_option_label t).1.val *
          (Y 2) ^ (T6_option_label t).2.1.val * (Z 2) ^ (T6_option_label t).2.2.val) =
      vandermondeEval (X 0) (Y 0) (Z 0) *
        vandermondeEval (X 1) (Y 1) (Z 1) *
        vandermondeEval (X 2) (Y 2) (Z 2) := by
  rw [D6_option_polynomial_eq_vandermonde, D6_option_polynomial_eq_vandermonde,
    T7_option_polynomial_eq_vandermonde]

theorem indexed_digit_factor_product (x y z : Fin 3) :
    indexedCoeff D6₁ D6₂ D6₃ 5 x.val y.val z.val *
      indexedCoeff D6₁ D6₂ D6₃ 5 x.val y.val z.val *
      indexedCoeff T6₁ T6₂ T6₃ 6 x.val y.val z.val =
        vandermondeSign x y z := by
  rw [D6_indexed_coeff, T6_indexed_coeff]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

theorem indexed_digit_factor_product_zmod (p : ℕ) (x y z : Fin 3) :
    ((indexedCoeff D6₁ D6₂ D6₃ 5 x.val y.val z.val : ℤ) : ZMod p) *
      ((indexedCoeff D6₁ D6₂ D6₃ 5 x.val y.val z.val : ℤ) : ZMod p) *
      ((indexedCoeff T6₁ T6₂ T6₃ 6 x.val y.val z.val : ℤ) : ZMod p) =
        (vandermondeSign x y z : ZMod p) := by
  simpa using congrArg (fun n : ℤ => (n : ZMod p))
    (indexed_digit_factor_product x y z)

theorem sum_fin3_at_value {R : Type*} [AddCommMonoid R]
    (n : ℕ) (hn : n < 3) (f : Fin 3 → R) :
    (∑ a : Fin 3, if a.val = n then f a else 0) = f ⟨n, hn⟩ := by
  classical
  let q : Fin 3 := ⟨n, hn⟩
  rw [Fintype.sum_eq_single q]
  · simp [q]
  · intro a ha
    by_cases h : a.val = n
    · have heq : a = q := Fin.ext (by simpa [q] using h)
      exact (ha heq).elim
    · simp [h]

theorem vandermondeSign_cube (x y z : Fin 3) :
    vandermondeSign x y z ^ 3 = vandermondeSign x y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- The two D6 digits and the T7 control digit combine to one Vandermonde
sign, exactly the digitwise coefficient product used in Lemma 3.1. -/
theorem digit_factor_product (x y z : Fin 3) :
    coeff D6₁ D6₂ D6₃ 5 x y z * coeff D6₁ D6₂ D6₃ 5 x y z *
      coeff T6₁ T6₂ T6₃ 6 x y z = vandermondeSign x y z := by
  simp only [D6_coeff, T6_coeff]
  simpa [pow_succ, pow_two, mul_assoc] using vandermondeSign_cube x y z

/-- The coefficient is nonzero exactly on the six permutations of the
three labels, i.e. exactly when the labels are pairwise distinct. -/
theorem vandermondeSign_ne_zero_iff (x y z : Fin 3) :
    vandermondeSign x y z ≠ 0 ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    decide

theorem D6_coeff_ne_zero_iff (x y z : Fin 3) :
    coeff D6₁ D6₂ D6₃ 5 x y z ≠ 0 ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rw [D6_coeff, vandermondeSign_ne_zero_iff]

theorem T6_coeff_ne_zero_iff (x y z : Fin 3) :
    coeff T6₁ T6₂ T6₃ 6 x y z ≠ 0 ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rw [T6_coeff, vandermondeSign_ne_zero_iff]

theorem D6_height : ∀ (i : Fin D6₁.length) (j : Fin D6₂.length) (l : Fin D6₃.length),
    D6₁[i].height + D6₂[j].height + D6₃[l].height ≤ 10 := by decide

/-- The source design's uniform deviation estimate (D2), checked over
all choices of options. -/
theorem D6_height_deviation : ∀ (i : Fin D6₁.length) (j : Fin D6₂.length)
    (l : Fin D6₃.length),
    |(D6₁[i].height : ℤ) + D6₂[j].height + D6₃[l].height - 5| ≤ 5 := by decide

/-- Every option height in the D6 design is at most four (D3). -/
theorem D6_option_height_le_four :
    (∀ i : Fin D6₁.length, D6₁[i].height ≤ 4) ∧
    (∀ i : Fin D6₂.length, D6₂[i].height ≤ 4) ∧
    (∀ i : Fin D6₃.length, D6₃[i].height ≤ 4) := by decide

/-- Height-zero D6 options all carry the top label. -/
theorem D6_zero_height_label :
    (∀ i : Fin D6₁.length, D6₁[i].height = 0 → D6₁[i].value = 2) ∧
    (∀ i : Fin D6₂.length, D6₂[i].height = 0 → D6₂[i].value = 2) ∧
    (∀ i : Fin D6₃.length, D6₃[i].height = 0 → D6₃[i].value = 2) := by decide

/-- The T7 design's special control-column conditions (T2). -/
theorem T6_control_conditions :
    (∀ i : Fin T6₁.length, T6₁[i].height = 0 → T6₁[i].value = 2) ∧
    (∀ i : Fin T6₂.length, 0 < T6₂[i].height) ∧
    (∀ i : Fin T6₃.length, T6₃[i].height = 0 → T6₃[i].value = 2) := by decide

/-- Exact upper bounds on positions in the encoded rows, as in the source. -/
theorem row1_position_bound (μ : Fin 3)
    (i₀ i₁ : Fin D6₁.length) (i₂ : Fin T6₁.length) :
    μ.val + 5 * D6₁[i₀].height + 30 * D6₁[i₁].height +
      180 * T6₁[i₂].height ≤ 862 := by
  fin_cases μ <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> decide

theorem row2_position_bound (ν : Fin 3)
    (i₀ i₁ : Fin D6₂.length) (i₂ : Fin T6₂.length) :
    ν.val + 5 * D6₂[i₀].height + 30 * D6₂[i₁].height +
      180 * T6₂[i₂].height ≤ 972 := by
  fin_cases ν <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> decide

theorem row3_position_bound (s : Fin 5)
    (i₀ i₁ : Fin D6₃.length) (i₂ : Fin T6₃.length) :
    (4 - s.val) + 5 * D6₃[i₀].height + 30 * D6₃[i₁].height +
      180 * T6₃[i₂].height ≤ 864 := by
  fin_cases s <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> decide

/-- At row-one position zero, every nonnegative mixed-radix contribution
vanishes; the corresponding three digit labels are therefore all 2. -/
theorem row1_zero_position (μ : Fin 3)
    (i₀ i₁ : Fin D6₁.length) (i₂ : Fin T6₁.length)
    (hpos : μ.val + 5*D6₁[i₀].height + 30*D6₁[i₁].height +
      180*T6₁[i₂].height = 0) :
    μ.val = 0 ∧ D6₁[i₀].height = 0 ∧ D6₁[i₁].height = 0 ∧
      T6₁[i₂].height = 0 := by
  omega

theorem D6₁_height_zero_index (i : Fin D6₁.length)
    (h : D6₁[i].height = 0) : i.val = 3 := by
  fin_cases i <;> simp [D6₁] at h ⊢

theorem T6₁_height_zero_index (i : Fin T6₁.length)
    (h : T6₁[i].height = 0) : i.val = 2 := by
  fin_cases i <;> simp [T6₁] at h ⊢

theorem row1_zero_position_labels (μ : Fin 3)
    (i₀ i₁ : Fin D6₁.length) (i₂ : Fin T6₁.length)
    (hpos : μ.val + 5*D6₁[i₀].height + 30*D6₁[i₁].height +
      180*T6₁[i₂].height = 0) :
    μ.val = 0 ∧ i₀.val = 3 ∧ i₁.val = 3 ∧ i₂.val = 2 := by
  obtain ⟨hμ, h₀, h₁, h₂⟩ := row1_zero_position μ i₀ i₁ i₂ hpos
  exact ⟨hμ, D6₁_height_zero_index i₀ h₀,
    D6₁_height_zero_index i₁ h₁, T6₁_height_zero_index i₂ h₂⟩

theorem row1_zero_position_sign (μ : Fin 3)
    (i₀ i₁ : Fin D6₁.length) (i₂ : Fin T6₁.length)
    (hpos : μ.val + 5*D6₁[i₀].height + 30*D6₁[i₁].height +
      180*T6₁[i₂].height = 0) :
    D6₁[i₀].sign * D6₁[i₁].sign * T6₁[i₂].sign = 1 := by
  obtain ⟨_, h₀, h₁, h₂⟩ := row1_zero_position μ i₀ i₁ i₂ hpos
  have h₀' : i₀ = ⟨3, by decide⟩ := Fin.ext (D6₁_height_zero_index i₀ h₀)
  have h₁' : i₁ = ⟨3, by decide⟩ := Fin.ext (D6₁_height_zero_index i₁ h₁)
  have h₂' : i₂ = ⟨2, by decide⟩ := Fin.ext (T6₁_height_zero_index i₂ h₂)
  subst i₀
  subst i₁
  subst i₂
  norm_num [D6₁, T6₁]

theorem row2_zero_position_impossible (ν : Fin 3)
    (i₀ i₁ : Fin D6₂.length) (i₂ : Fin T6₂.length)
    (hpos : ν.val + 5*D6₂[i₀].height + 30*D6₂[i₁].height +
      180*T6₂[i₂].height = 0) : False := by
  have htop := T6_control_conditions.2.1 i₂
  omega

theorem row3_zero_position (s : Fin 5)
    (i₀ i₁ : Fin D6₃.length) (i₂ : Fin T6₃.length)
    (hpos : (4-s.val) + 5*D6₃[i₀].height + 30*D6₃[i₁].height +
      180*T6₃[i₂].height = 0) :
    s.val = 4 ∧ D6₃[i₀].height = 0 ∧ D6₃[i₁].height = 0 ∧
      T6₃[i₂].height = 0 := by
  omega

theorem D6₃_height_zero_index (i : Fin D6₃.length)
    (h : D6₃[i].height = 0) : i.val = 3 := by
  fin_cases i <;> simp [D6₃] at h ⊢

theorem T6₃_height_zero_index (i : Fin T6₃.length)
    (h : T6₃[i].height = 0) : i.val = 3 := by
  fin_cases i <;> simp [T6₃] at h ⊢

theorem row3_zero_position_labels (s : Fin 5)
    (i₀ i₁ : Fin D6₃.length) (i₂ : Fin T6₃.length)
    (hpos : (4-s.val) + 5*D6₃[i₀].height + 30*D6₃[i₁].height +
      180*T6₃[i₂].height = 0) :
    s.val = 4 ∧ i₀.val = 3 ∧ i₁.val = 3 ∧ i₂.val = 3 := by
  obtain ⟨hs, h₀, h₁, h₂⟩ := row3_zero_position s i₀ i₁ i₂ hpos
  exact ⟨hs, D6₃_height_zero_index i₀ h₀,
    D6₃_height_zero_index i₁ h₁, T6₃_height_zero_index i₂ h₂⟩

theorem row3_zero_position_sign (s : Fin 5)
    (i₀ i₁ : Fin D6₃.length) (i₂ : Fin T6₃.length)
    (hpos : (4-s.val) + 5*D6₃[i₀].height + 30*D6₃[i₁].height +
      180*T6₃[i₂].height = 0) :
    D6₃[i₀].sign * D6₃[i₁].sign * T6₃[i₂].sign = -1 := by
  obtain ⟨_, h₀, h₁, h₂⟩ := row3_zero_position s i₀ i₁ i₂ hpos
  have h₀' : i₀ = ⟨3, by decide⟩ := Fin.ext (D6₃_height_zero_index i₀ h₀)
  have h₁' : i₁ = ⟨3, by decide⟩ := Fin.ext (D6₃_height_zero_index i₁ h₁)
  have h₂' : i₂ = ⟨3, by decide⟩ := Fin.ext (T6₃_height_zero_index i₂ h₂)
  subst i₀
  subst i₁
  subst i₂
  norm_num [D6₃, T6₃]

theorem D6_pair_height : ∀ (i : Fin D6₁.length) (j : Fin D6₃.length),
    D6₁[i].height + D6₃[j].height ≤ 8 := by decide

theorem T6_no_control : ∀ (i : Fin T6₁.length) (j : Fin T6₃.length),
    T6₁[i].height + T6₃[j].height ≠ 6 := by decide

/-- Mixed-radix extraction, including signed deviations and with no bound on the
most significant digit. -/
theorem select_digits {t a b c : ℤ} (ht₁ : -4 ≤ t) (ht₂ : t ≤ 4)
    (ha₁ : -5 ≤ a) (ha₂ : a ≤ 5) (hb₁ : -5 ≤ b) (hb₂ : b ≤ 5) :
    t + 5*a + 30*b + 180*c = 0 ↔ t = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have ht : t = 0 := by omega
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    exact ⟨ht, ha, hb, by omega⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    decide

theorem target_position : 4 + 5 * 5 + 30 * 5 + 180 * 6 = (1260 : ℕ) - 1 := by decide

/-- Exact mixed-radix selection for three row terms: at total position
1259, the trace digits must sum to four, the two D6 height sums to five,
and the T7 height sum to seven. -/
theorem select_design_positions (μ ν s h₀ h₁ h₂ : ℕ)
    (hμ : μ ≤ 2) (hν : ν ≤ 2) (hs : s ≤ 4)
    (hh₀ : |(h₀ : ℤ) - 5| ≤ 5) (hh₁ : |(h₁ : ℤ) - 5| ≤ 5)
    (hpos : μ + ν + (4 - s) + 5*h₀ + 30*h₁ + 180*h₂ = 1259) :
    μ + ν = s ∧ h₀ = 5 ∧ h₁ = 5 ∧ h₂ = 6 := by
  let t : ℤ := (μ : ℤ) + ν - s
  let a : ℤ := (h₀ : ℤ) - 5
  let b : ℤ := (h₁ : ℤ) - 5
  let c : ℤ := (h₂ : ℤ) - 6
  have ht₁ : -4 ≤ t := by dsimp [t]; omega
  have ht₂ : t ≤ 4 := by dsimp [t]; omega
  have hha : -5 ≤ (h₀ : ℤ) - 5 ∧ (h₀ : ℤ) - 5 ≤ 5 := by
    by_cases h : (h₀ : ℤ) - 5 < 0
    · rw [abs_of_nonpos (le_of_lt h)] at hh₀
      omega
    · rw [abs_of_nonneg (le_of_not_gt h)] at hh₀
      omega
  have hhb : -5 ≤ (h₁ : ℤ) - 5 ∧ (h₁ : ℤ) - 5 ≤ 5 := by
    by_cases h : (h₁ : ℤ) - 5 < 0
    · rw [abs_of_nonpos (le_of_lt h)] at hh₁
      omega
    · rw [abs_of_nonneg (le_of_not_gt h)] at hh₁
      omega
  have ha₁ : -5 ≤ a := by dsimp [a]; exact hha.1
  have ha₂ : a ≤ 5 := by dsimp [a]; exact hha.2
  have hb₁ : -5 ≤ b := by dsimp [b]; exact hhb.1
  have hb₂ : b ≤ 5 := by dsimp [b]; exact hhb.2
  have heq : t + 5*a + 30*b + 180*c = 0 := by
    dsimp [t, a, b, c]
    have hs' : s ≤ 4 := hs
    omega
  obtain ⟨ht, ha, hb, hc⟩ := (select_digits ht₁ ht₂ ha₁ ha₂ hb₁ hb₂).mp heq
  dsimp [t, a, b, c] at ht ha hb hc
  omega

/-- The asymmetric digit ranges for the two-term control contribution still
make the mixed-radix representation unique. -/
theorem design_position_eq_iff (μ ν s h₀ h₁ h₂ : ℕ)
    (hμ : μ ≤ 2) (hν : ν ≤ 2) (hs : s ≤ 4)
    (hh₀ : |(h₀ : ℤ) - 5| ≤ 5) (hh₁ : |(h₁ : ℤ) - 5| ≤ 5) :
    (μ + ν + (4 - s) + 5*h₀ + 30*h₁ + 180*h₂ = 1259) ↔
      μ + ν = s ∧ h₀ = 5 ∧ h₁ = 5 ∧ h₂ = 6 := by
  constructor
  · intro hpos
    exact select_design_positions μ ν s h₀ h₁ h₂ hμ hν hs hh₀ hh₁ hpos
  · rintro ⟨htrace, rfl, rfl, rfl⟩
    omega

/-- The asymmetric mixed-radix digit ranges for the two-term control
contribution still make the representation unique. -/
theorem select_control_digits (t a b c : ℤ)
    (ht₁ : -4 ≤ t) (ht₂ : t ≤ 2)
    (ha₁ : -5 ≤ a) (ha₂ : a ≤ 3)
    (hb₁ : -5 ≤ b) (hb₂ : b ≤ 3)
    (heq : t + 5*a + 30*b + 180*c = 0) :
    t = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by omega

/-- The height-zero control in row two cannot change the target coefficient.
The trace heights here are the actual positions `μ` and `4-s`. -/
theorem control_not_selected (μ t : ℕ) (hμ : μ ≤ 2) (ht : t ≤ 4)
    (i₀ i₁ : Fin D6₁.length) (j₀ j₁ : Fin D6₃.length)
    (i₂ : Fin T6₁.length) (j₂ : Fin T6₃.length) :
    μ + t + 5*(D6₁[i₀].height + D6₃[j₀].height) +
      30*(D6₁[i₁].height + D6₃[j₁].height) +
      180*(T6₁[i₂].height + T6₃[j₂].height) ≠ 1259 := by
  generalize ha : D6₁[i₀].height + D6₃[j₀].height = a
  generalize hb : D6₁[i₁].height + D6₃[j₁].height = b
  generalize hc : T6₁[i₂].height + T6₃[j₂].height = c
  have ha' := D6_pair_height i₀ j₀
  have hb' := D6_pair_height i₁ j₁
  have hc' := T6_no_control i₂ j₂
  rw [ha] at ha'
  rw [hb] at hb'
  rw [hc] at hc'
  by_contra hne
  have heq : μ + t + 5*a + 30*b + 180*c = 1259 := by omega
  have htrace : -4 ≤ (μ : ℤ) + t - 4 ∧ (μ : ℤ) + t - 4 ≤ 2 := by omega
  have haBound : -5 ≤ (a : ℤ) - 5 ∧ (a : ℤ) - 5 ≤ 3 := by omega
  have hbBound : -5 ≤ (b : ℤ) - 5 ∧ (b : ℤ) - 5 ≤ 3 := by omega
  have hdigits : (μ : ℤ) + t - 4 + 5*((a : ℤ)-5) +
      30*((b : ℤ)-5) + 180*((c : ℤ)-6) = 0 := by omega
  have hselected := select_control_digits ((μ : ℤ) + t - 4)
    ((a : ℤ)-5) ((b : ℤ)-5) ((c : ℤ)-6)
    htrace.1 htrace.2 haBound.1 haBound.2 hbBound.1 hbBound.2 hdigits
  omega

end Heilbronn.FrobeniusDigits

#print axioms Heilbronn.FrobeniusDigits.D6_coeff
#print axioms Heilbronn.FrobeniusDigits.T6_coeff
#print axioms Heilbronn.FrobeniusDigits.D6_indexed_coeff
#print axioms Heilbronn.FrobeniusDigits.T6_indexed_coeff
#print axioms Heilbronn.FrobeniusDigits.indexed_digit_factor_product
#print axioms Heilbronn.FrobeniusDigits.vandermondeSign_cube
#print axioms Heilbronn.FrobeniusDigits.digit_factor_product
#print axioms Heilbronn.FrobeniusDigits.vandermondeEval_eq
#print axioms Heilbronn.FrobeniusDigits.prod_sum_three_functions
#print axioms Heilbronn.FrobeniusDigits.prod_sum_three_dependent_functions
#print axioms Heilbronn.FrobeniusDigits.indexed_digit_factor_product_zmod
#print axioms Heilbronn.FrobeniusDigits.sum_fin3_at_value
#print axioms Heilbronn.FrobeniusDigits.sum_mul_grouped_by_label
#print axioms Heilbronn.FrobeniusDigits.D6_option_polynomial_grouped
#print axioms Heilbronn.FrobeniusDigits.D6_fiber_coefficient_eq_indexedCoeff
#print axioms Heilbronn.FrobeniusDigits.D6_option_polynomial_eq_vandermonde
#print axioms Heilbronn.FrobeniusDigits.T7_option_polynomial_eq_vandermonde
#print axioms Heilbronn.FrobeniusDigits.source_three_digit_option_polynomial_product
#print axioms Heilbronn.FrobeniusDigits.digitwise_vandermonde_factorization
#print axioms Heilbronn.FrobeniusDigits.vandermondeSign_ne_zero_iff
#print axioms Heilbronn.FrobeniusDigits.D6_coeff_ne_zero_iff
#print axioms Heilbronn.FrobeniusDigits.T6_coeff_ne_zero_iff
#print axioms Heilbronn.FrobeniusDigits.D6_height_deviation
#print axioms Heilbronn.FrobeniusDigits.D6_option_height_le_four
#print axioms Heilbronn.FrobeniusDigits.D6_zero_height_label
#print axioms Heilbronn.FrobeniusDigits.T6_control_conditions
#print axioms Heilbronn.FrobeniusDigits.select_design_positions
#print axioms Heilbronn.FrobeniusDigits.design_position_eq_iff
#print axioms Heilbronn.FrobeniusDigits.select_control_digits
#print axioms Heilbronn.FrobeniusDigits.control_not_selected
#print axioms Heilbronn.FrobeniusDigits.row1_position_bound
#print axioms Heilbronn.FrobeniusDigits.row2_position_bound
#print axioms Heilbronn.FrobeniusDigits.row3_position_bound
#print axioms Heilbronn.FrobeniusDigits.row1_zero_position_labels
#print axioms Heilbronn.FrobeniusDigits.row1_zero_position_sign
#print axioms Heilbronn.FrobeniusDigits.row2_zero_position_impossible
#print axioms Heilbronn.FrobeniusDigits.row3_zero_position_labels
#print axioms Heilbronn.FrobeniusDigits.row3_zero_position_sign


