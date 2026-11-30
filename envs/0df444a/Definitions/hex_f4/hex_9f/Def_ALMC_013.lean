-- Prove2me | Definitions.hex_f4.hex_9f.Def_ALMC_013
-- name    : ALMC_013
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:48:03.882498+00:00
-- url     : https://prove2.me/theorems/f49ff6cd-2f96-5c8c-b20b-272ec4ec51fa
-- title:
--   Almost-linear modular composition library, part 013
-- statement:
--   Part `ALMC_013` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Polynomial.CoefficientPairing`, `Solutions.DF.Polynomial.TruncatedPairing`, `Solutions.DF.Polynomial.CoefficientMatrix`, `Solutions.DF.Polynomial.TruncatedQuotient`, `Solutions.DF.Polynomial.QuotientMatrix`, `Solutions.DF.LinearStraightLine.CoefficientTranspose`, `Solutions.DF.LinearStraightLine.QuotientTranspose` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_010`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Definitions.hex_8c.hex_48.Def_ALMC_010

section
namespace DivisionFree
namespace PolynomialArithmetic
open scoped BigOperators
def reverse {R : Type*} {n : ℕ} (x : Fin n → R) : Fin n → R :=
  fun i => x i.rev
theorem reverse_involutive {R : Type*} {n : ℕ} (x : Fin n → R) :
    reverse (reverse x) = x := by
  funext i
  simp [reverse]
theorem vectorPolynomial_mul_coeff_last_succ {R : Type*} [CommRing R]
    (m : ℕ) (a b : Fin (m + 1) → R) :
    (vectorPolynomial (m + 1) a * vectorPolynomial (m + 1) b).coeff m =
      ∑ i : Fin (m + 1), a i * b i.rev := by
  classical
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val < m + 1 := i.isLt
  have hrev : i.rev.val < m + 1 := i.rev.isLt
  have hval : i.rev.val = m - i.val := by
    simp only [Fin.rev]
    omega
  have hrevFin : (⟨m - i.val, by omega⟩ : Fin (m + 1)) = i.rev := by
    apply Fin.ext
    exact hval.symm
  rw [vectorPolynomial_coeff_of_lt (m + 1) i.val a hi,
    vectorPolynomial_coeff_of_lt (m + 1) (m - i.val) b (by omega)]
  have hiFin : (⟨i.val, hi⟩ : Fin (m + 1)) = i := Fin.ext rfl
  rw [hiFin, hrevFin]
theorem vectorPolynomial_mul_coeff_last {R : Type*} [CommRing R]
    (n : ℕ) (hn : 0 < n) (a b : Fin n → R) :
    (vectorPolynomial n a * vectorPolynomial n b).coeff (n - 1) =
      ∑ i : Fin n, a i * b i.rev := by
  cases n with
  | zero => omega
  | succ m =>
      simpa using vectorPolynomial_mul_coeff_last_succ m a b
end PolynomialArithmetic
end DivisionFree
end
section
namespace DivisionFree
namespace PolynomialArithmetic
open scoped BigOperators
noncomputable def mulVector {R : Type*} [CommRing R] {q : ℕ}
    (a b : Fin q → R) : Fin q → R :=
  fun t => (vectorPolynomial q a * vectorPolynomial q b).coeff t.val
private theorem coeff_mul_eq_of_coeff_eq {R : Type*} [CommRing R]
    (q d : ℕ) (hd : d < q) (p p' b : Polynomial R)
    (hp : ∀ i < q, p.coeff i = p'.coeff i) :
    (p * b).coeff d = (p' * b).coeff d := by
  classical
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val < q := lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hd
  rw [hp i.val hi]
theorem mulVector_pairing {R : Type*} [CommRing R] {q : ℕ}
    (hq : 0 < q) (a x y : Fin q → R) :
    mulVector a x ⬝ᵥ reverse y = x ⬝ᵥ reverse (mulVector a y) := by
  classical
  let P : (Fin q → R) → Polynomial R := vectorPolynomial q
  have hleftLow : ∀ i < q,
      (P (mulVector a x)).coeff i = (P a * P x).coeff i := by
    intro i hi
    simp [P, mulVector, vectorPolynomial_coeff_of_lt q i (mulVector a x) hi]
  have hrightLow : ∀ i < q,
      (P (mulVector a y)).coeff i = (P a * P y).coeff i := by
    intro i hi
    simp [P, mulVector, vectorPolynomial_coeff_of_lt q i (mulVector a y) hi]
  have hleft := coeff_mul_eq_of_coeff_eq q (q - 1) (by omega)
    (P (mulVector a x)) (P a * P x) (P y) hleftLow
  have hright := coeff_mul_eq_of_coeff_eq q (q - 1) (by omega)
    (P (mulVector a y)) (P a * P y) (P x) hrightLow
  have hpairLeft :
      mulVector a x ⬝ᵥ reverse y =
        ((P (mulVector a x)) * P y).coeff (q - 1) := by
    change (∑ i : Fin q, mulVector a x i * y i.rev) = _
    rw [← vectorPolynomial_mul_coeff_last q hq (mulVector a x) y]
  have hpairRight :
      x ⬝ᵥ reverse (mulVector a y) =
        ((P x) * P (mulVector a y)).coeff (q - 1) := by
    change (∑ i : Fin q, x i * mulVector a y i.rev) = _
    rw [← vectorPolynomial_mul_coeff_last q hq x (mulVector a y)]
  calc
    mulVector a x ⬝ᵥ reverse y =
        ((P (mulVector a x)) * P y).coeff (q - 1) := hpairLeft
    _ = ((P a * P x) * P y).coeff (q - 1) := hleft
    _ = ((P a * P y) * P x).coeff (q - 1) := by ring_nf
    _ = (P (mulVector a y) * P x).coeff (q - 1) := hright.symm
    _ = ((P x) * P (mulVector a y)).coeff (q - 1) := by rw [mul_comm]
    _ = x ⬝ᵥ reverse (mulVector a y) := hpairRight.symm
end PolynomialArithmetic
end DivisionFree
end
section
namespace DivisionFree.PolynomialArithmetic
open scoped BigOperators
variable {r s q : ℕ} {R : Type*} [CommRing R]
noncomputable def blockMul (A : Fin r → Fin s → Fin q → R)
    (x : Fin s → Fin q → R) : Fin r → Fin q → R :=
  fun i => ∑ j, mulVector (A i j) (x j)
def blockTranspose (A : Fin r → Fin s → Fin q → R) : Fin s → Fin r → Fin q → R :=
  fun j i => A i j
def blockReverse (x : Fin r → Fin q → R) : Fin r → Fin q → R :=
  fun i => reverse (x i)
theorem reverse_sum {ι : Type*} (t : Finset ι) (f : ι → Fin q → R) :
    reverse (∑ i ∈ t, f i) = ∑ i ∈ t, reverse (f i) := by
  funext j
  simp [reverse]
theorem blockMul_pairing (hq : 0 < q) (A : Fin r → Fin s → Fin q → R)
    (x : Fin s → Fin q → R) (y : Fin r → Fin q → R) :
    (∑ i, blockMul A x i ⬝ᵥ reverse (y i)) =
      ∑ j, x j ⬝ᵥ reverse (blockMul (blockTranspose A) y j) := by
  simp only [blockMul, blockTranspose, sum_dotProduct, reverse_sum, dotProduct_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact mulVector_pairing hq (A i j) (x j) (y i)
def flatten (x : Fin r → Fin q → R) : Fin (r * q) → R :=
  fun t => x (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
def unflatten (x : Fin (r * q) → R) : Fin r → Fin q → R :=
  fun i j => x (finProdFinEquiv (i, j))
omit [CommRing R] in
@[simp] theorem unflatten_flatten (x : Fin r → Fin q → R) : unflatten (flatten x) = x := by
  funext i j
  simp [flatten, unflatten]
omit [CommRing R] in
@[simp] theorem flatten_unflatten (x : Fin (r * q) → R) : flatten (unflatten x) = x := by
  funext i
  change x (finProdFinEquiv (finProdFinEquiv.symm i)) = x i
  rw [Equiv.apply_symm_apply]
theorem flatten_dotProduct (x y : Fin r → Fin q → R) :
    flatten x ⬝ᵥ flatten y = ∑ i, x i ⬝ᵥ y i := by
  rw [dotProduct, ← finProdFinEquiv.sum_comp]
  simp [flatten, Fintype.sum_prod_type, dotProduct]
def reverseIndex (r q : ℕ) (t : Fin (r * q)) : Fin (r * q) :=
  finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2.rev)
@[simp] theorem reverseIndex_involutive (t : Fin (r * q)) :
    reverseIndex r q (reverseIndex r q t) = t := by
  simp only [reverseIndex, Equiv.symm_apply_apply, Fin.rev_rev]
  exact finProdFinEquiv.apply_symm_apply t
def reverseFlat (x : Fin (r * q) → R) : Fin (r * q) → R :=
  fun t => x (reverseIndex r q t)
omit [CommRing R] in
@[simp] theorem reverseFlat_involutive (x : Fin (r * q) → R) :
    reverseFlat (reverseFlat x) = x := by
  funext t
  simp [reverseFlat]
omit [CommRing R] in
theorem flatten_blockReverse (x : Fin r → Fin q → R) :
    flatten (blockReverse x) = reverseFlat (flatten x) := by
  funext t
  simp [flatten, blockReverse, reverse, reverseFlat, reverseIndex]
noncomputable def coefficientMap (A : Fin r → Fin s → Fin q → R)
    (x : Fin (s * q) → R) : Fin (r * q) → R :=
  flatten (blockMul A (unflatten x))
theorem coefficientMap_pairing (hq : 0 < q) (A : Fin r → Fin s → Fin q → R)
    (x : Fin (s * q) → R) (y : Fin (r * q) → R) :
    coefficientMap A x ⬝ᵥ reverseFlat y =
      x ⬝ᵥ reverseFlat (coefficientMap (blockTranspose A) y) := by
  have h := blockMul_pairing hq A (unflatten x) (unflatten y)
  rw [← flatten_dotProduct, ← flatten_dotProduct] at h
  change flatten (blockMul A (unflatten x)) ⬝ᵥ flatten (blockReverse (unflatten y)) =
    flatten (unflatten x) ⬝ᵥ
      flatten (blockReverse (blockMul (blockTranspose A) (unflatten y))) at h
  simpa only [flatten_blockReverse, flatten_unflatten, coefficientMap] using h
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree
namespace PolynomialArithmetic
abbrev TruncatedRing (R : Type*) [CommRing R] (q : ℕ) :=
  AdjoinRoot ((Polynomial.X : Polynomial R) ^ q)
noncomputable def toTruncated {R : Type*} [CommRing R] {q : ℕ}
    (x : Fin q → R) : TruncatedRing R q :=
  AdjoinRoot.mk _ (vectorPolynomial q x)
theorem toTruncated_mulVector {R : Type*} [CommRing R] {q : ℕ}
    (a b : Fin q → R) :
    toTruncated (mulVector a b) = toTruncated a * toTruncated b := by
  classical
  change AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q)
      (vectorPolynomial q (mulVector a b)) =
    AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q) (vectorPolynomial q a) *
      AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q) (vectorPolynomial q b)
  rw [← map_mul (AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q))]
  rw [AdjoinRoot.mk_eq_mk]
  apply (Polynomial.X_pow_dvd_iff).2
  intro i hi
  have hlt : (vectorPolynomial q (mulVector a b)).coeff i =
      (vectorPolynomial q a * vectorPolynomial q b).coeff i := by
    simp [vectorPolynomial_coeff_of_lt q i (mulVector a b) hi, mulVector]
  rw [Polynomial.coeff_sub, hlt]
  exact sub_self _
theorem toTruncated_zero {R : Type*} [CommRing R] {q : ℕ} :
    toTruncated (R := R) (q := q) (fun _ => 0) = 0 := by
  classical
  change AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q)
      (vectorPolynomial q (fun _ => 0)) = 0
  rw [AdjoinRoot.mk_eq_zero]
  apply (Polynomial.X_pow_dvd_iff).2
  intro i hi
  rw [vectorPolynomial_coeff_of_lt q i (fun _ => 0) hi]
theorem toTruncated_add {R : Type*} [CommRing R] {q : ℕ}
    (x y : Fin q → R) :
    toTruncated (x + y) = toTruncated x + toTruncated y := by
  classical
  change AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q)
      (vectorPolynomial q (x + y)) =
    AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q) (vectorPolynomial q x) +
      AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q) (vectorPolynomial q y)
  rw [← map_add (AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q))]
  rw [AdjoinRoot.mk_eq_mk]
  apply (Polynomial.X_pow_dvd_iff).2
  intro i hi
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add,
    vectorPolynomial_coeff_of_lt q i (x + y) hi,
    vectorPolynomial_coeff_of_lt q i x hi,
    vectorPolynomial_coeff_of_lt q i y hi]
  simp
theorem toTruncated_sum {R : Type*} [CommRing R] {q : ℕ} {ι : Type*}
    (t : Finset ι) (f : ι → Fin q → R) :
    toTruncated (∑ i ∈ t, f i) = ∑ i ∈ t, toTruncated (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      change toTruncated (fun _ : Fin q => (0 : R)) = 0
      exact toTruncated_zero
  | @insert i t hit ih =>
      simp [hit, toTruncated_add, ih]
theorem toTruncated_injective {R : Type*} [CommRing R] (q : ℕ) :
    Function.Injective (toTruncated (R := R) (q := q)) := by
  classical
  intro x y hxy
  apply funext
  intro i
  have hdiv : (Polynomial.X : Polynomial R) ^ q ∣
      vectorPolynomial q x - vectorPolynomial q y := by
    exact (AdjoinRoot.mk_eq_mk).1 hxy
  have hcoeff := (Polynomial.X_pow_dvd_iff).1 hdiv i.val i.isLt
  rw [Polynomial.coeff_sub,
    vectorPolynomial_coeff_of_lt q i.val x i.isLt,
    vectorPolynomial_coeff_of_lt q i.val y i.isLt] at hcoeff
  exact sub_eq_zero.mp hcoeff
theorem toTruncated_surjective {R : Type*} [CommRing R] (q : ℕ) :
    Function.Surjective (toTruncated (R := R) (q := q)) := by
  classical
  intro z
  induction z using AdjoinRoot.induction_on with
  | _ p =>
      let x : Fin q → R := fun i => p.coeff i.val
      refine ⟨x, ?_⟩
      change AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q)
          (vectorPolynomial q x) = AdjoinRoot.mk _ p
      rw [AdjoinRoot.mk_eq_mk]
      apply (Polynomial.X_pow_dvd_iff).2
      intro i hi
      rw [Polynomial.coeff_sub,
        vectorPolynomial_coeff_of_lt q i x hi]
      simp [x]
end PolynomialArithmetic
end DivisionFree
end
section
namespace DivisionFree.PolynomialArithmetic
open Matrix
open scoped BigOperators
variable {r s q : ℕ} {R : Type*} [CommRing R]
noncomputable def coefficients (z : TruncatedRing R q) : Fin q → R :=
  Classical.choose (toTruncated_surjective q z)
@[simp] theorem toTruncated_coefficients (z : TruncatedRing R q) :
    toTruncated (coefficients z) = z :=
  Classical.choose_spec (toTruncated_surjective q z)
@[simp] theorem coefficients_toTruncated (x : Fin q → R) :
    coefficients (toTruncated x) = x := by
  apply toTruncated_injective q
  exact toTruncated_coefficients _
noncomputable def toBlocks (x : Fin r → Fin q → R) : Fin r → TruncatedRing R q :=
  fun i => toTruncated (x i)
@[simp] theorem toBlocks_coefficients (b : Fin r → TruncatedRing R q) :
    toBlocks (fun i => coefficients (b i)) = b := by
  funext i
  exact toTruncated_coefficients _
noncomputable def matrixCoefficients (A : Matrix (Fin r) (Fin s) (TruncatedRing R q)) :
    Fin r → Fin s → Fin q → R := fun i j => coefficients (A i j)
@[simp] theorem matrixCoefficients_transpose
    (A : Matrix (Fin r) (Fin s) (TruncatedRing R q)) :
    matrixCoefficients A.transpose = blockTranspose (matrixCoefficients A) := rfl
theorem toBlocks_blockMul (A : Matrix (Fin r) (Fin s) (TruncatedRing R q))
    (x : Fin s → Fin q → R) :
    toBlocks (blockMul (matrixCoefficients A) x) = A *ᵥ toBlocks x := by
  funext i
  simp [toBlocks, blockMul, matrixCoefficients, toTruncated_sum,
    toTruncated_mulVector, Matrix.mulVec, dotProduct]
theorem coefficientMap_quotient (A : Matrix (Fin r) (Fin s) (TruncatedRing R q))
    (x : Fin (s * q) → R) :
    toBlocks (unflatten (coefficientMap (matrixCoefficients A) x)) =
      A *ᵥ toBlocks (unflatten x) := by
  simpa only [coefficientMap, unflatten_flatten] using toBlocks_blockMul A (unflatten x)
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.LinearStraightLine
open PolynomialArithmetic
variable {r s q k : ℕ} {R : Type*} [CommRing R]
def reverseInputs (k r q : ℕ) : Circuit (Fin k ⊕ Fin (r * q)) (Fin k ⊕ Fin (r * q)) :=
  .wire (fun a => match a with
    | .inl c => .inl c
    | .inr t => .inr (reverseIndex r q t))
theorem reverseInputs_eval (p : Fin k → R) (y : Fin (r * q) → R) :
    (reverseInputs k r q).eval (Sum.elim p y) = Sum.elim p (reverseFlat y) := by
  funext a
  cases a <;> rfl
noncomputable def Program.transposeCoefficients (P : Program k (s * q) (r * q)) :
    Circuit (Fin k ⊕ Fin (r * q)) (Fin (s * q)) :=
  .comp (reverseInputs k r q) (.comp P.transposeCircuit (.wire (reverseIndex s q)))
theorem Program.transposeCoefficients_eval (P : Program k (s * q) (r * q))
    (p : Fin k → R) (y : Fin (r * q) → R) :
    P.transposeCoefficients.eval (Sum.elim p y) =
      reverseFlat (P.transposeCircuit.eval (Sum.elim p (reverseFlat y))) := by
  funext i
  simp only [transposeCoefficients, Circuit.eval_comp, Circuit.eval_wire]
  rw [reverseInputs_eval]
  rfl
theorem Program.transposeCoefficients_cost (P : Program k (s * q) (r * q)) :
    P.transposeCoefficients.cost ≤ 3 * P.operations + r * q := by
  simpa [transposeCoefficients, reverseInputs] using P.transposeCircuit_cost_le_operations
theorem Program.transposeCoefficients_correct (hq : 0 < q)
    (P : Program k (s * q) (r * q)) (p : Fin k → R)
    (A : Fin r → Fin s → Fin q → R)
    (hP : ∀ x, P.eval p x = coefficientMap A x) (y : Fin (r * q) → R) :
    P.transposeCoefficients.eval (Sum.elim p y) = coefficientMap (blockTranspose A) y := by
  have hd : P.transposeCircuit.eval (Sum.elim p (reverseFlat y)) =
      reverseFlat (coefficientMap (blockTranspose A) y) := by
    apply dotProduct_eq
    intro x
    calc
      P.transposeCircuit.eval (Sum.elim p (reverseFlat y)) ⬝ᵥ x =
          x ⬝ᵥ P.transposeCircuit.eval (Sum.elim p (reverseFlat y)) := dotProduct_comm _ _
      _ = P.eval p x ⬝ᵥ reverseFlat y :=
        (P.transposeCircuit_adjoint p x (reverseFlat y)).symm
      _ = coefficientMap A x ⬝ᵥ reverseFlat y := by rw [hP]
      _ = x ⬝ᵥ reverseFlat (coefficientMap (blockTranspose A) y) :=
        coefficientMap_pairing hq A x y
      _ = reverseFlat (coefficientMap (blockTranspose A) y) ⬝ᵥ x := dotProduct_comm _ _
  rw [transposeCoefficients_eval, hd, reverseFlat_involutive]
end DivisionFree.LinearStraightLine
end
section
namespace DivisionFree.LinearStraightLine
open PolynomialArithmetic Matrix
variable {r s q k : ℕ} {R : Type*} [CommRing R]
theorem Program.transposeQuotient_correct (hq : 0 < q)
    (P : Program k (s * q) (r * q)) (p : Fin k → R)
    (A : Matrix (Fin r) (Fin s) (TruncatedRing R q))
    (hP : ∀ x, P.eval p x = coefficientMap (matrixCoefficients A) x)
    (b : Fin r → TruncatedRing R q) :
    toBlocks (unflatten (P.transposeCoefficients.eval
      (Sum.elim p (flatten (fun i => coefficients (b i)))))) = A.transpose *ᵥ b := by
  rw [P.transposeCoefficients_correct hq p (matrixCoefficients A) hP]
  rw [← matrixCoefficients_transpose, coefficientMap_quotient]
  simp
end DivisionFree.LinearStraightLine
end


