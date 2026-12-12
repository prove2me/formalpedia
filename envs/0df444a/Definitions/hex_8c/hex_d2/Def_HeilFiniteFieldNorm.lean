-- Prove2me | Definitions.hex_8c.hex_d2.Def_HeilFiniteFieldNorm
-- name    : HeilFiniteFieldNorm
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:36:57.356463+00:00
-- url     : https://prove2.me/theorems/8cd2e53f-f70e-55dc-9627-bd77ee498a51
-- title:
--   Heilbronn Giraudin module FiniteFieldNorm
-- statement:
--   Module `FiniteFieldNorm` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/FiniteFieldNorm.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Mathlib.FieldTheory.Finite.Trace
import Definitions.hex_42.hex_26.Def_HeilDigitDesign

namespace Heilbronn.Encoding

/-- The canonical degree-three Galois field over a prime field has extension
rank three and exactly `p^3` elements. -/
theorem galoisField3_parameters (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (GaloisField p 3) = 3 ∧
      Nat.card (GaloisField p 3) = p ^ 3 := by
  exact ⟨GaloisField.finrank p (n := 3) (by decide),
    GaloisField.card p (n := 3) (by decide)⟩

/-- A nonzero element of a finite field extension has nonzero norm. The proof
uses the explicit Frobenius-product formula rather than a separability
assumption or an opaque norm characterization. -/
theorem norm_ne_zero_of_ne_zero {F K : Type*} [Field F] [Field K] [Finite K]
    [Algebra F K] (x : K) (hx : x ≠ 0) : Algebra.norm F x ≠ 0 := by
  intro hn
  have hmap := congrArg (algebraMap F K) hn
  rw [map_zero, FiniteField.algebraMap_norm_eq_prod_pow] at hmap
  have hprod : (∏ i ∈ Finset.range (Module.finrank F K), x ^ (Nat.card F ^ i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply pow_ne_zero
    exact hx
  exact hprod hmap

/-- The degree-three Vandermonde has nonzero norm whenever its three labels
are pairwise distinct. -/
theorem vandermonde_norm_ne_zero {F K : Type*} [Field F] [Field K] [Finite K]
    [Algebra F K] (x y z : K) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Algebra.norm F ((y - x) * (z - x) * (z - y)) ≠ 0 := by
  apply norm_ne_zero_of_ne_zero
  apply mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact sub_ne_zero.mpr (fun h => hxy h.symm)
  · exact sub_ne_zero.mpr (fun h => hxz h.symm)
  · exact sub_ne_zero.mpr (fun h => hyz h.symm)

/-- In a degree-three extension of a finite base field, the norm is the
product of the three Frobenius conjugates. This is the starting identity for
Giraudin's digitwise coefficient extraction. -/
theorem norm_eq_three_frobenius_factors {F K : Type*} [Field F] [Field K]
    [Finite F] [Finite K] [Algebra F K]
    (hdim : Module.finrank F K = 3) (x : K) :
    algebraMap F K (Algebra.norm F x) =
      x * x ^ Nat.card F * x ^ (Nat.card F ^ 2) := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, hdim]
  norm_num [Finset.prod_range_succ]

/-- Squaring the degree-three norm multiplies each Frobenius exponent by
`2`; this is the field identity underlying the three value-2 options in the
source's zero-position column. -/
theorem norm_sq_frobenius_formula {F K : Type*} [Field F] [Field K]
    [Finite F] [Finite K] [Algebra F K]
    (hdim : Module.finrank F K = 3) (x : K) :
    algebraMap F K (Algebra.norm F x ^ 2) =
      x ^ 2 * x ^ (2 * Nat.card F) * x ^ (2 * Nat.card F ^ 2) := by
  rw [map_pow, norm_eq_three_frobenius_factors hdim]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  simp [Nat.mul_comm]

/-- The trace of a base-field scalar in a finite extension is its degree
multiple. -/
theorem trace_base_scalar {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Module.Finite F K] (x : F) :
    Algebra.trace F K (algebraMap F K x) = (Module.finrank F K : F) • x := by
  rw [Algebra.trace_algebraMap]
  simp

/-- In a degree-three finite-field extension, the field trace is the sum of
its three Frobenius conjugates, the trace counterpart of the norm product. -/
theorem trace_eq_three_frobenius_terms {F K : Type*} [Field F] [Field K]
    [Finite K] [Algebra F K]
    (hdim : Module.finrank F K = 3) (x : K) :
    algebraMap F K (Algebra.trace F K x) =
      x + x ^ Nat.card F + x ^ (Nat.card F ^ 2) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hdim]
  norm_num [Finset.sum_range_succ]

/-- Norm and trace in the canonical cubic extension of each prime field have
these explicit Frobenius formulas. -/
theorem galoisField3_frobenius_formulas (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) :
    algebraMap (ZMod p) (GaloisField p 3)
        (Algebra.norm (ZMod p) x) =
          x * x ^ Nat.card (ZMod p) * x ^ (Nat.card (ZMod p) ^ 2) ∧
      algebraMap (ZMod p) (GaloisField p 3)
        (Algebra.trace (ZMod p) (GaloisField p 3) x) =
          x + x ^ Nat.card (ZMod p) + x ^ (Nat.card (ZMod p) ^ 2) := by
  have hd := (galoisField3_parameters p).1
  exact ⟨norm_eq_three_frobenius_factors hd x,
    trace_eq_three_frobenius_terms hd x⟩

/-- Raising a Vandermonde product to the base-field cardinality is the same
as applying that Frobenius power to each label. -/
theorem vandermonde_pow_card {F K : Type*} [Field F] [Field K] [Finite F]
    [Fintype F] [Finite K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (x y z : K) :
    (y ^ Nat.card F - x ^ Nat.card F) *
        (z ^ Nat.card F - x ^ Nat.card F) *
        (z ^ Nat.card F - y ^ Nat.card F) =
      ((y - x) * (z - x) * (z - y)) ^ Nat.card F := by
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  have hcard : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hφ (a : K) : φ a = a ^ Fintype.card F := rfl
  calc
    _ = (φ y - φ x) * (φ z - φ x) * (φ z - φ y) := by
      rw [hcard]
      rw [← hφ y, ← hφ x, ← hφ z]
    _ = φ ((y - x) * (z - x) * (z - y)) := by
      simp only [map_mul, map_sub]
    _ = _ := by
      exact congrArg (fun n : ℕ => ((y - x) * (z - x) * (z - y)) ^ n)
        hcard.symm

/-- The second Frobenius conjugate obeys the corresponding squared-cardinality
identity. -/
theorem vandermonde_pow_card_sq {F K : Type*} [Field F] [Field K] [Finite F]
    [Fintype F] [Finite K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (x y z : K) :
    (y ^ (Nat.card F ^ 2) - x ^ (Nat.card F ^ 2)) *
        (z ^ (Nat.card F ^ 2) - x ^ (Nat.card F ^ 2)) *
        (z ^ (Nat.card F ^ 2) - y ^ (Nat.card F ^ 2)) =
      ((y - x) * (z - x) * (z - y)) ^ (Nat.card F ^ 2) := by
  have h₁ := vandermonde_pow_card (F := F) (K := K) x y z
  have h₂ := vandermonde_pow_card (F := F) (K := K)
    (x ^ Nat.card F) (y ^ Nat.card F) (z ^ Nat.card F)
  calc
    _ = ((y ^ Nat.card F - x ^ Nat.card F) *
        (z ^ Nat.card F - x ^ Nat.card F) *
        (z ^ Nat.card F - y ^ Nat.card F)) ^ Nat.card F := by
      simpa only [pow_two, pow_mul] using h₂
    _ = _ := by
      rw [h₁, ← pow_mul]
      congr 1
      ring

/-- The norm of a Vandermonde is the product of its three digitwise
Frobenius-conjugate Vandermonde factors. -/
theorem norm_vandermonde_frobenius_factorization {F K : Type*}
    [Field F] [Field K] [Finite F] [Fintype F] [Finite K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (hdim : Module.finrank F K = 3)
    (x y z : K) :
    algebraMap F K (Algebra.norm F ((y - x) * (z - x) * (z - y))) =
      ((y - x) * (z - x) * (z - y)) *
        ((y ^ Nat.card F - x ^ Nat.card F) *
          (z ^ Nat.card F - x ^ Nat.card F) *
          (z ^ Nat.card F - y ^ Nat.card F)) *
        ((y ^ (Nat.card F ^ 2) - x ^ (Nat.card F ^ 2)) *
          (z ^ (Nat.card F ^ 2) - x ^ (Nat.card F ^ 2)) *
          (z ^ (Nat.card F ^ 2) - y ^ (Nat.card F ^ 2))) := by
  rw [norm_eq_three_frobenius_factors hdim]
  rw [← vandermonde_pow_card (F := F) (K := K) x y z,
    ← vandermonde_pow_card_sq (F := F) (K := K) x y z]

/-- The norm factorization is exactly the product of the three Vandermonde
polynomials used by the digit table. -/
theorem norm_vandermonde_eval_product {F K : Type*} [Field F] [Field K]
    [Finite F] [Fintype F] [Finite K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (hdim : Module.finrank F K = 3)
    (x y z : K) :
    algebraMap F K (Algebra.norm F ((y - x) * (z - x) * (z - y))) =
      Heilbronn.FrobeniusDigits.vandermondeEval x y z *
        Heilbronn.FrobeniusDigits.vandermondeEval
          (x ^ Nat.card F) (y ^ Nat.card F) (z ^ Nat.card F) *
        Heilbronn.FrobeniusDigits.vandermondeEval
          (x ^ (Nat.card F ^ 2)) (y ^ (Nat.card F ^ 2))
          (z ^ (Nat.card F ^ 2)) := by
  rw [norm_vandermonde_frobenius_factorization hdim,
    ← Heilbronn.FrobeniusDigits.vandermondeEval_eq,
    ← Heilbronn.FrobeniusDigits.vandermondeEval_eq,
    ← Heilbronn.FrobeniusDigits.vandermondeEval_eq]

/-- The Frobenius norm is also the sum over the full three-digit exponent
vectors, with the local Vandermonde coefficient at each digit. -/
theorem norm_vandermonde_digit_convolution {F K : Type*} [Field F] [Field K]
    [Finite F] [Fintype F] [Finite K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (hdim : Module.finrank F K = 3)
    (x y z : K) :
    algebraMap F K (Algebra.norm F ((y - x) * (z - x) * (z - y))) =
      ∑ av : Fin 3 → Fin 3, ∑ bv : Fin 3 → Fin 3, ∑ cv : Fin 3 → Fin 3,
        ∏ t : Fin 3,
          ((Heilbronn.FrobeniusDigits.vandermondeSign
              (av t).val (bv t).val (cv t).val : K) *
            (x ^ (Nat.card F ^ (t : ℕ))) ^ (av t).val *
            (y ^ (Nat.card F ^ (t : ℕ))) ^ (bv t).val *
            (z ^ (Nat.card F ^ (t : ℕ))) ^ (cv t).val) := by
  let X : Fin 3 → K := fun t => x ^ (Nat.card F ^ (t : ℕ))
  let Y : Fin 3 → K := fun t => y ^ (Nat.card F ^ (t : ℕ))
  let Z : Fin 3 → K := fun t => z ^ (Nat.card F ^ (t : ℕ))
  have h := Heilbronn.FrobeniusDigits.digitwise_vandermonde_factorization X Y Z
  rw [h, norm_vandermonde_eval_product hdim]
  simp [X, Y, Z, Fin.prod_univ_succ, pow_zero, pow_one, pow_two]
  ring

/-- In odd degree, the field norm changes sign under negation. This is the
alternation fact needed for the determinant/norm encoding. -/
theorem norm_neg_of_odd {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Module.Finite F K] (hodd : Odd (Module.finrank F K)) (x : K) :
    Algebra.norm F (-x) = -Algebra.norm F x := by
  rw [← neg_one_mul x, map_mul]
  rw [show (-1 : K) = algebraMap F K (-1 : F) by simp, Algebra.norm_algebraMap]
  rw [hodd.neg_one_pow]
  simp

end Heilbronn.Encoding

#print axioms Heilbronn.Encoding.galoisField3_parameters
#print axioms Heilbronn.Encoding.galoisField3_frobenius_formulas
#print axioms Heilbronn.Encoding.norm_ne_zero_of_ne_zero
#print axioms Heilbronn.Encoding.norm_sq_frobenius_formula
#print axioms Heilbronn.Encoding.vandermonde_pow_card
#print axioms Heilbronn.Encoding.vandermonde_pow_card_sq
#print axioms Heilbronn.Encoding.norm_vandermonde_frobenius_factorization
#print axioms Heilbronn.Encoding.norm_vandermonde_eval_product
#print axioms Heilbronn.Encoding.norm_vandermonde_digit_convolution
#print axioms Heilbronn.Encoding.vandermonde_norm_ne_zero
#print axioms Heilbronn.Encoding.norm_neg_of_odd
#print axioms Heilbronn.Encoding.norm_eq_three_frobenius_factors
#print axioms Heilbronn.Encoding.trace_base_scalar
#print axioms Heilbronn.Encoding.trace_eq_three_frobenius_terms


