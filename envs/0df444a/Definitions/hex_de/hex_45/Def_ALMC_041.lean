-- Prove2me | Definitions.hex_de.hex_45.Def_ALMC_041
-- name    : ALMC_041
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:38:21.72159+00:00
-- url     : https://prove2.me/theorems/de455041-d129-5af3-b108-cf1a1bfbafc7
-- title:
--   Almost-linear modular composition library, part 041
-- statement:
--   Part `ALMC_041` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.TruncatedSourceEvaluation`, `Solutions.AL.SourceBasisExtraction` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_025`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_da.hex_a7.Def_ALMC_025

section
namespace AlmostLinear
open Polynomial Matrix DivisionFree.PolynomialArithmetic Hensel
open scoped BigOperators
variable {R B : Type*} [CommRing R] [CommRing B]
noncomputable def truncatedCoefficient (B : Type*) [CommRing B] (L k : ℕ) :
    Truncated B L →ₗ[B] B :=
  (Polynomial.lcoeff B k).comp (AdjoinRoot.modByMonicHom (monic_X_pow L))
theorem truncatedCoefficient_mk (L k : ℕ) (hk : k < L) (p : B[X]) :
    truncatedCoefficient B L k (AdjoinRoot.mk (X ^ L) p) = p.coeff k :=
  coeff_remainder_X_pow p L k hk
noncomputable def sourceCoefficientMap (φ : R →+* B) (L : ℕ) :
    Truncated R L →+* Truncated B L :=
  AdjoinRoot.map φ (X ^ L) (X ^ L) (by simp)
theorem sourceCoefficientMap_mk (φ : R →+* B) (L : ℕ) (p : R[X]) :
    sourceCoefficientMap φ L (AdjoinRoot.mk (X ^ L) p) =
      AdjoinRoot.mk (X ^ L) (p.map φ) := by
  simp only [sourceCoefficientMap, AdjoinRoot.map, AdjoinRoot.lift_mk]
  rw [← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def,
    AdjoinRoot.aeval_eq]
theorem sourceCoefficientMap_constant (φ : R →+* B) (L : ℕ) (r : R) :
    sourceCoefficientMap φ L (algebraMap R (Truncated R L) r) =
      algebraMap B (Truncated B L) (φ r) := by
  simp [sourceCoefficientMap, AdjoinRoot.algebraMap_eq]
theorem sourceCoefficientMap_parameter (φ : R →+* B) (L : ℕ) :
    sourceCoefficientMap φ L (Truncated.parameter R L) = Truncated.parameter B L := by
  simp [sourceCoefficientMap, Truncated.parameter]
noncomputable def sourceEvaluation (φ : R →+* B) (L : ℕ) (x : B) :
    (Truncated R L)[X] →+* Truncated B L :=
  Polynomial.eval₂RingHom (sourceCoefficientMap φ L)
    (algebraMap B (Truncated B L) x)
theorem sourceEvaluation_C (φ : R →+* B) (L : ℕ) (x : B) (z : Truncated R L) :
    sourceEvaluation φ L x (C z) = sourceCoefficientMap φ L z :=
  Polynomial.eval₂_C _ _
theorem sourceEvaluation_map (φ : R →+* B) (L : ℕ) (x : B) (p : R[X]) :
    sourceEvaluation φ L x (p.map (algebraMap R (Truncated R L))) =
      algebraMap B (Truncated B L) (p.eval₂ φ x) := by
  change (p.map _).eval₂ (sourceCoefficientMap φ L) _ = _
  rw [Polynomial.eval₂_map]
  have hc : (sourceCoefficientMap φ L).comp (algebraMap R (Truncated R L)) =
      (algebraMap B (Truncated B L)).comp φ := by
    ext r
    exact sourceCoefficientMap_constant φ L r
  rw [hc]
  exact (Polynomial.hom_eval₂ p φ (algebraMap B (Truncated B L)) x).symm
theorem sourceEvaluation_modByMonic (φ : R →+* B) (L : ℕ) (x : B)
    (F : R[X]) (hF : F.eval₂ φ x = 0) (p : (Truncated R L)[X]) :
    sourceEvaluation φ L x (p %ₘ F.map (algebraMap R (Truncated R L))) =
      sourceEvaluation φ L x p := by
  apply Polynomial.eval₂_modByMonic_eq_self_of_root
  change sourceEvaluation φ L x (F.map _) = 0
  rw [sourceEvaluation_map, hF, map_zero]
theorem sourceEvaluation_productTarget (φ : R →+* B) (L w : ℕ) (x : B) (b : R[X]) :
    sourceEvaluation φ L x (productTarget L w b) =
      AdjoinRoot.mk (X ^ L) (deformation (x ^ w) (b.eval₂ φ x)) := by
  rw [productTarget, map_add, map_mul, map_pow, sourceEvaluation_map]
  simp only [sourceEvaluation, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
    Polynomial.eval₂_C]
  rw [sourceCoefficientMap_parameter]
  simp only [deformation, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rw [← map_pow]
  exact congrArg (fun z => algebraMap B (Truncated B L) (x ^ w) + z) (mul_comm _ _)
theorem sourceEvaluation_vector_coefficient (φ : R →+* B) (n L k : ℕ)
    (hk : k < L) (x : B) (v : Block n L → R) :
    truncatedCoefficient B L k
      (sourceEvaluation φ L x (vectorPolynomial n (quotientBlock v))) =
      (vectorPolynomial n (fun i => v (i, ⟨k, hk⟩))).eval₂ φ x := by
  classical
  change truncatedCoefficient B L k
    ((vectorPolynomial n (quotientBlock v)).eval₂ (sourceCoefficientMap φ L)
      (algebraMap B (Truncated B L) x)) = _
  rw [vectorPolynomial_eval₂, map_sum, vectorPolynomial_eval₂]
  apply Finset.sum_congr rfl
  intro i _
  change truncatedCoefficient B L k
    (sourceCoefficientMap φ L (AdjoinRoot.mk (X ^ L)
      (vectorPolynomial L (fun j => v (i, j)))) *
      (algebraMap B (Truncated B L) x) ^ i.val) = _
  rw [sourceCoefficientMap_mk, ← map_pow, AdjoinRoot.algebraMap_eq,
    ← AdjoinRoot.mk_C (f := (X : B[X]) ^ L), ← map_mul,
    truncatedCoefficient_mk L k hk, Polynomial.coeff_mul_C,
    Polynomial.coeff_map, vectorPolynomial_coeff_of_lt L k _ hk]
theorem vectorPolynomial_mulVec (n : ℕ) (E : Matrix (Fin n) (Fin n) B)
    (v : Fin n → B) :
    vectorPolynomial n (E *ᵥ v) =
      ∑ e : Fin n, C (v e) * vectorPolynomial n (fun i => E i e) := by
  classical
  ext k
  by_cases hk : k < n
  · simp only [vectorPolynomial_coeff_of_lt n k _ hk, finsetSum_coeff, coeff_C_mul,
      Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro e _
    exact mul_comm _ _
  · simp [vectorPolynomial_coeff_eq_zero_of_ge n k _ (Nat.le_of_not_gt hk)]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree.PolynomialArithmetic Hensel
open scoped BigOperators
variable {R : Type*} [CommRing R]
theorem digitDegree_lt_precision (ds : List ℕ) : digitDegree ds < digitPrecision ds :=
  Nat.lt_succ_self _
theorem eval₂_adjoinRoot (F p : R[X]) :
    p.eval₂ (algebraMap R (AdjoinRoot F)) (AdjoinRoot.root F) = AdjoinRoot.mk F p := by
  rw [← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
theorem sourceEvaluation_digitBasisColumn (n L : ℕ) (ds : List ℕ)
    (a : Fin n → R) (b : Fin ds.length → R[X]) (e : Fin n) :
    sourceEvaluation (algebraMap R (AdjoinRoot (monicPolynomial n a))) L
      (AdjoinRoot.root (monicPolynomial n a))
      (vectorPolynomial n (fun i => digitBasisMatrix n L ds a b i e)) =
      AdjoinRoot.mk (X ^ L)
        (∏ j : Fin ds.length,
          deformation (AdjoinRoot.root (monicPolynomial n a) ^ finiteWeight ds j)
            (AdjoinRoot.mk (monicPolynomial n a) (b j)) ^ finiteDigit ds e.val j) := by
  classical
  have hmodulus : (monicPolynomial n a).map (algebraMap R (Truncated R L)) =
      monicPolynomial n (fun i => algebraMap R (Truncated R L) (a i)) := by
    simp [monicPolynomial, vectorPolynomial_map]
  simp only [digitBasisMatrix, hmodulus, vectorPolynomial_remainder]
  rw [← hmodulus, sourceEvaluation_modByMonic]
  · rw [map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [map_pow, map_pow, sourceEvaluation_productTarget, eval₂_adjoinRoot]
  · rw [eval₂_adjoinRoot, AdjoinRoot.mk_self]
theorem sourceBasisExtraction (n : ℕ) (ds : List ℕ)
    (hcapacity : MixedRadix.capacity ds = n) (a : Fin n → R)
    (inner : R[X]) (b : Fin ds.length → R[X]) (g : Fin n → R)
    (out : Block n (digitPrecision ds) → R)
    (hb : ∀ j, AdjoinRoot.mk (monicPolynomial n a) (b j) =
      AdjoinRoot.mk (monicPolynomial n a) inner ^ finiteWeight ds j)
    (hout : quotientBlock out = digitBasisMatrix n (digitPrecision ds) ds a b *ᵥ
      (fun e => algebraMap R (Truncated R (digitPrecision ds)) (g e) *
        Truncated.parameter R (digitPrecision ds) ^ sourceShift ds e.val)) :
    vectorPolynomial n (fun i => out (i, ⟨digitDegree ds, digitDegree_lt_precision ds⟩)) =
      modularComposition (monicPolynomial n a) inner (vectorPolynomial n g) := by
  classical
  let F := monicPolynomial n a
  let B := AdjoinRoot F
  let φ : R →+* B := algebraMap R B
  let r : B := AdjoinRoot.root F
  let z : B := AdjoinRoot.mk F inner
  let L := digitPrecision ds
  let q : Fin n → B[X] := fun e =>
    C (φ (g e)) * (X ^ sourceShift ds e.val *
      ∏ j : Fin ds.length, deformation (r ^ finiteWeight ds j)
        (z ^ finiteWeight ds j) ^ finiteDigit ds e.val j)
  have heval : sourceEvaluation φ L r (vectorPolynomial n (quotientBlock out)) =
      AdjoinRoot.mk (X ^ L) (∑ e : Fin n, q e) := by
    rw [hout, vectorPolynomial_mulVec, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [map_mul, sourceEvaluation_C]
    change sourceCoefficientMap φ L
      (algebraMap R (Truncated R L) (g e) *
        Truncated.parameter R L ^ sourceShift ds e.val) *
      sourceEvaluation φ L r
        (vectorPolynomial n (fun i => digitBasisMatrix n L ds a b i e)) = _
    rw [map_mul, sourceCoefficientMap_constant, map_pow, sourceCoefficientMap_parameter]
    rw [sourceEvaluation_digitBasisColumn]
    simp only [hb]
    simp [q, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      Truncated.parameter, mul_assoc, F, φ, r, z, L]
  have hdigit (e : Fin n) :
      (∑ j : Fin ds.length, finiteDigit ds e.val j) ≤ digitDegree ds := by
    exact finiteDigits_sum_le ds e.val (by rw [hcapacity]; exact e.isLt)
  have htop (e : Fin n) : (q e).coeff (digitDegree ds) = φ (g e) * z ^ e.val := by
    have h : (q e).coeff (digitDegree ds) =
        φ (g e) * ∏ j : Fin ds.length, (z ^ finiteWeight ds j) ^ finiteDigit ds e.val j := by
      simpa [q, sourceShift, sourceDigitSum] using
        aligned_summand (Finset.univ : Finset (Fin ds.length))
          (fun j => r ^ finiteWeight ds j) (fun j => z ^ finiteWeight ds j)
          (fun j => finiteDigit ds e.val j) (φ (g e)) (digitDegree ds)
          (by simpa using hdigit e)
    rw [h]
    congr 1
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [finiteDigits_weighted_sum ds e.val (by rw [hcapacity]; exact e.isLt)]
  have hclass : AdjoinRoot.mk F
      (vectorPolynomial n (fun i => out (i, ⟨digitDegree ds, digitDegree_lt_precision ds⟩))) =
      AdjoinRoot.mk F ((vectorPolynomial n g).comp inner) := by
    have hc := congrArg (truncatedCoefficient B L (digitDegree ds)) heval
    rw [sourceEvaluation_vector_coefficient φ n L (digitDegree ds) (digitDegree_lt_precision ds),
      truncatedCoefficient_mk L (digitDegree ds) (digitDegree_lt_precision ds),
      finsetSum_coeff] at hc
    simp only [htop] at hc
    rw [← vectorPolynomial_eval₂ φ n g z] at hc
    change (vectorPolynomial n (fun i => out (i, ⟨digitDegree ds, digitDegree_lt_precision ds⟩))).eval₂
        (algebraMap R (AdjoinRoot F)) (AdjoinRoot.root F) =
      (vectorPolynomial n g).eval₂ (algebraMap R (AdjoinRoot F)) (AdjoinRoot.mk F inner) at hc
    rw [eval₂_adjoinRoot, eval₂_mk_eq_mk_comp] at hc
    exact hc
  nontriviality R
  dsimp only [F] at hclass
  have hdecode := congrArg (AdjoinRoot.modByMonicHom (monicPolynomial_monic n a)) hclass
  simp only [AdjoinRoot.modByMonicHom_mk] at hdecode
  rw [(Polynomial.modByMonic_eq_self_iff (monicPolynomial_monic n a)).2
    (by rw [monicPolynomial_degree]; exact Polynomial.ofFn_degree_lt _)] at hdecode
  exact hdecode
theorem sourceCircuit_basisExtraction (es : List ℕ)
    (a : Fin (2 ^ es.sum) → R) (inner : R[X])
    (b : Fin (dyadicRadices es).length → R[X]) (g : Fin (2 ^ es.sum) → R)
    (out : Block (2 ^ es.sum) (digitPrecision (dyadicRadices es)) → R)
    (hb : ∀ j, AdjoinRoot.mk (monicPolynomial (2 ^ es.sum) a) (b j) =
      AdjoinRoot.mk (monicPolynomial (2 ^ es.sum) a) inner ^ finiteWeight (dyadicRadices es) j)
    (hout : quotientBlock out =
      digitBasisMatrix (2 ^ es.sum) (digitPrecision (dyadicRadices es))
        (dyadicRadices es) a b *ᵥ quotientBlock ((sourceCircuit es).eval g)) :
    vectorPolynomial (2 ^ es.sum) (fun i =>
      out (i, ⟨digitDegree (dyadicRadices es), digitDegree_lt_precision _⟩)) =
      modularComposition (monicPolynomial (2 ^ es.sum) a) inner
        (vectorPolynomial (2 ^ es.sum) g) := by
  apply sourceBasisExtraction (2 ^ es.sum) (dyadicRadices es) (dyadicRadices_capacity es)
    a inner b g out hb
  rw [hout]
  congr 1
  funext e
  exact sourceCircuit_row es g e
end AlmostLinear
end


