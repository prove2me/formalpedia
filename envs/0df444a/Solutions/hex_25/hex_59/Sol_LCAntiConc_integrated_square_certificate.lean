-- Prove2me | solution 1 for LCAntiConc.integrated_square_certificate
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T11:33:55.544756+00:00
-- url     : https://prove2.me/submissions/832bced9-c88a-42c1-ba09-997a5b69b7f8

import Mathlib
import Definitions.hex_3a.hex_8b.Def_LCAntiConc_polyExpect
import Definitions.hex_df.hex_d6.Def_LCAntiConc_PolyIntegrable

section -- GramPolynomial


open scoped BigOperators MatrixOrder
open MvPolynomial

namespace LCAntiConc.Quadratic

/-- Every positive semidefinite Gram form in polynomials of degree at most `D`
is a sum of squares of degree at most `2 * D`. -/
theorem gram_polynomial_sos {σ : Type*} {N D : ℕ}
    (g : Fin N → MvPolynomial σ ℝ) (hg : ∀ i, (g i).totalDegree ≤ D)
    (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.PosSemidef) :
    ∃ r : Fin N → MvPolynomial σ ℝ,
      (∑ i, ∑ j, C (M i j) * (g i * g j)) = ∑ l, (r l)^2 ∧
      (∀ l, (r l ^ 2).totalDegree ≤ 2 * D) := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  let f (l j : Fin N) : MvPolynomial σ ℝ := C (B l j) * g j
  let r (l : Fin N) : MvPolynomial σ ℝ := ∑ j, f l j
  refine ⟨r, ?_, ?_⟩
  · have hcoeff (i j : Fin N) :
        C ((star B * B) i j) * (g i * g j) = ∑ l, f l i * f l j := by
      simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [map_mul, f]
      ring
    simp_rw [hcoeff]
    calc
      (∑ i, ∑ j, ∑ l, f l i * f l j) = ∑ i, ∑ l, ∑ j, f l i * f l j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ j, f l i * f l j := Finset.sum_comm
      _ = ∑ l, (r l)^2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [r, pow_two]
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
  · intro l
    refine (totalDegree_pow (r l) 2).trans (Nat.mul_le_mul_left 2 ?_)
    apply totalDegree_finsetSum_le
    intro j _
    change (C (B l j) * g j).totalDegree ≤ D
    rw [C_mul']
    exact (totalDegree_smul_le _ _).trans (hg j)

end LCAntiConc.Quadratic

end

section -- GramExpectation


open MeasureTheory MvPolynomial Matrix

namespace LCAntiConc.Quadratic

theorem polyExpect_eq_of_integral_coeff {σ Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → MvPolynomial σ ℝ) (Q : MvPolynomial σ ℝ)
    (h : ∀ a, ∫ ω, (P ω).coeff a ∂μ = Q.coeff a) : polyExpect μ P = Q := by
  classical
  have hs : (Function.support fun a => ∫ ω, (P ω).coeff a ∂μ).Finite := by
    have eq : (Function.support fun a => ∫ ω, (P ω).coeff a ∂μ) = (Q.support : Set _) := by
      ext a
      simp only [Function.mem_support, Finset.mem_coe, MvPolynomial.mem_support_iff, h]
    rw [eq]
    exact Q.support.finite_toSet
  unfold polyExpect
  rw [dif_pos hs]
  have hsupport : hs.toFinset = Q.support := by
    ext a
    simp only [Set.Finite.mem_toFinset, Function.mem_support, MvPolynomial.mem_support_iff, h]
  rw [hsupport]
  simp_rw [h]
  exact Q.as_sum.symm

theorem finite_sum_square_expand {σ : Type*} {N : ℕ} (c : Fin N → ℝ)
    (g : Fin N → MvPolynomial σ ℝ) :
    (∑ i, MvPolynomial.C (c i) * g i) ^ 2 =
      ∑ i, ∑ j, MvPolynomial.C (c i * c j) * (g i * g j) := by
  classical
  rw [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem integral_sum_products_scaled {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} (c : Ω → Fin N → ℝ) (k : Fin N → Fin N → ℝ)
    (hc : ∀ i j, Integrable (fun ω => c ω i * c ω j) μ) :
    (∫ ω, ∑ i, ∑ j, (c ω i * c ω j) * k i j ∂μ) =
      ∑ i, ∑ j, (∫ ω, c ω i * c ω j ∂μ) * k i j := by
  have hi (i j) : Integrable (fun ω => (c ω i * c ω j) * k i j) μ :=
    (hc i j).mul_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact integral_mul_const (k i j) (fun ω => c ω i * c ω j)

/-- The coefficientwise expectation of a squared linear combination of
finitely many fixed polynomials is the polynomial with the Gram matrix of
the random coefficients. -/
theorem polyExpect_square_eq_gram {Ω σ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} (c : Ω → Fin N → ℝ) (g : Fin N → MvPolynomial σ ℝ)
    (hc : ∀ i j, Integrable (fun ω => c ω i * c ω j) μ) :
    polyExpect μ (fun ω => (∑ i, MvPolynomial.C (c ω i) * g i) ^ 2) =
      ∑ i, ∑ j, MvPolynomial.C (∫ ω, c ω i * c ω j ∂μ) * (g i * g j) := by
  apply polyExpect_eq_of_integral_coeff
  intro a
  simp_rw [finite_sum_square_expand, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  exact integral_sum_products_scaled μ c (fun i j => (g i * g j).coeff a) hc

theorem polyIntegrable_square_finite_span {Ω σ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} (c : Ω → Fin N → ℝ) (g : Fin N → MvPolynomial σ ℝ)
    (hc : ∀ i j, Integrable (fun ω => c ω i * c ω j) μ) :
    PolyIntegrable μ (fun ω => (∑ i, MvPolynomial.C (c ω i) * g i) ^ 2) := by
  intro a
  simp_rw [finite_sum_square_expand, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  exact integrable_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => (hc i j).mul_const _))

theorem integral_gram_posSemidef {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} (c : Ω → Fin N → ℝ)
    (hc : ∀ i j, Integrable (fun ω => c ω i * c ω j) μ) :
    (Matrix.of fun i j => ∫ ω, c ω i * c ω j ∂μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    change star (∫ ω, c ω j * c ω i ∂μ) = _
    simp only [star_trivial, Matrix.of_apply, mul_comm (c _ j) (c _ i)]
  · intro x
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
    simp_rw [Finset.mul_sum]
    have h (i j : Fin N) : x i * ((∫ ω, c ω i * c ω j ∂μ) * x j) =
        (∫ ω, c ω i * c ω j ∂μ) * (x i * x j) := by ring
    simp_rw [h]
    rw [← integral_sum_products_scaled μ c (fun i j => x i * x j) hc]
    apply integral_nonneg
    intro ω
    have he : (∑ i, ∑ j, (c ω i * c ω j) * (x i * x j)) =
        (∑ i, c ω i * x i) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    change 0 ≤ ∑ i, ∑ j, (c ω i * c ω j) * (x i * x j)
    rw [he]
    positivity

end LCAntiConc.Quadratic

end

section -- IntegratedSquares


open MeasureTheory MvPolynomial Matrix

namespace LCAntiConc.Quadratic

/-- Coefficientwise averaging preserves a degree-bounded sum-of-squares
certificate for squares of random linear combinations in a fixed finite span. -/
theorem expected_square_sos {Ω σ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N D : ℕ} (c : Ω → Fin N → ℝ) (g : Fin N → MvPolynomial σ ℝ)
    (hc : ∀ i j, Integrable (fun ω => c ω i * c ω j) μ)
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    PolyIntegrable μ (fun ω => (∑ i, MvPolynomial.C (c ω i) * g i) ^ 2) ∧
    ∃ r : Fin N → MvPolynomial σ ℝ,
      polyExpect μ (fun ω => (∑ i, MvPolynomial.C (c ω i) * g i) ^ 2) = ∑ i, (r i) ^ 2 ∧
      (∀ i, (r i ^ 2).totalDegree ≤ 2 * D) := by
  refine ⟨polyIntegrable_square_finite_span μ c g hc, ?_⟩
  rw [polyExpect_square_eq_gram μ c g hc]
  exact gram_polynomial_sos g hg _ (integral_gram_posSemidef μ c hc)

#print axioms expected_square_sos

end LCAntiConc.Quadratic

end

namespace LCAntiConc

open MeasureTheory MvPolynomial

theorem _root_.solution {Ω σ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N D : ℕ} (c : Ω → Fin N → ℝ) (g : Fin N → MvPolynomial σ ℝ)
    (hc : ∀ i j, Integrable (fun ω => c ω i * c ω j) μ)
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    PolyIntegrable μ (fun ω => (∑ i, MvPolynomial.C (c ω i) * g i) ^ 2) ∧
    ∃ r : Fin N → MvPolynomial σ ℝ,
      polyExpect μ (fun ω => (∑ i, MvPolynomial.C (c ω i) * g i) ^ 2) = ∑ i, (r i) ^ 2 ∧
      (∀ i, (r i ^ 2).totalDegree ≤ 2 * D) := @LCAntiConc.Quadratic.expected_square_sos Ω σ _ μ N D c g hc hg

end LCAntiConc
