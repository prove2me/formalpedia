-- Prove2me | solution 1 for SYK.GaussianChaos.hermiteMulti_exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:59:44.445995+00:00
-- url     : https://prove2.me/submissions/097e02af-b152-47fe-aa67-bada6a98a8e7

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
section
public section
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem pow_le_exp_nat_mul (x : ℝ) (n : ℕ) (hx : 0 ≤ x) :
    x ^ n ≤ Real.exp ((n : ℝ) * x) := by
  have h : x ≤ Real.exp x := by
    nlinarith [Real.add_one_le_exp x]
  calc
    x ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ hx h n
    _ = Real.exp ((n : ℝ) * x) := by rw [← Real.exp_nat_mul]
private theorem polynomial_aeval_exp_bound (p : Polynomial ℤ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ x : ℝ, |Polynomial.aeval x p| ≤ C * Real.exp (c * |x|) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨Cp, cp, hCp, hcp, hp⟩ := hp
      obtain ⟨Cq, cq, hCq, hcq, hq⟩ := hq
      refine ⟨Cp + Cq, max cp cq, by positivity, by positivity, ?_⟩
      intro x
      rw [map_add]
      have hpe : Real.exp (cp * |x|) ≤ Real.exp (max cp cq * |x|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      have hqe : Real.exp (cq * |x|) ≤ Real.exp (max cp cq * |x|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      have hp' := (hp x).trans (mul_le_mul_of_nonneg_left hpe hCp)
      have hq' := (hq x).trans (mul_le_mul_of_nonneg_left hqe hCq)
      nlinarith [abs_add_le (Polynomial.aeval x p) (Polynomial.aeval x q)]
  | monomial n a =>
      refine ⟨|a|, n, abs_nonneg _, by positivity, ?_⟩
      intro x
      simp only [Polynomial.aeval_monomial, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_exp_nat_mul |x| n (abs_nonneg _)) (abs_nonneg _)
omit [DecidableEq ι] in
/-- A single coordinate is bounded by the Euclidean norm. -/
private theorem abs_coord_le_euclidean_norm (g : ι → ℝ) (i : ι) :
    |g i| ≤ ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ := by
  simpa only [Real.norm_eq_abs] using
    (PiLp.norm_apply_le (WithLp.toLp 2 g : EuclideanSpace ℝ ι) i)
omit [DecidableEq ι] in
/-- A fixed Hermite factor has exponential growth in the disorder norm. -/
private theorem hermite_factor_exp_bound (i : ι) (n : ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ g : ι → ℝ,
      |Polynomial.aeval (g i) (Polynomial.hermite n)| ≤
        C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
  obtain ⟨C, c, hC, hc, hp⟩ := polynomial_aeval_exp_bound (Polynomial.hermite n)
  refine ⟨C, c, hC, hc, ?_⟩
  intro g
  exact (hp (g i)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_coord_le_euclidean_norm g i) hc)) hC)
omit [DecidableEq ι] in
/-- A finite product of Hermite factors has exponential Euclidean growth. -/
private theorem hermite_product_exp_bound (α : ι → ℕ) (s : Finset ι) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ g : ι → ℝ,
      |∏ i ∈ s, Polynomial.aeval (g i) (Polynomial.hermite (α i))| ≤
        C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
  classical
  induction s using Finset.induction with
  | empty =>
      refine ⟨1, 0, by positivity, le_rfl, ?_⟩
      intro g
      simp
  | @insert i s his ih =>
      obtain ⟨Ci, ci, hCi, hci, hi⟩ := hermite_factor_exp_bound i (α i)
      obtain ⟨Cs, cs, hCs, hcs, hs⟩ := ih
      refine ⟨Ci * Cs, ci + cs, by positivity, by positivity, ?_⟩
      intro g
      simp only [Finset.prod_insert his]
      rw [abs_mul]
      have hprod := mul_le_mul (hi g) (hs g) (abs_nonneg _) (by positivity)
      calc
        |Polynomial.aeval (g i) (Polynomial.hermite (α i))| *
            |∏ j ∈ s, Polynomial.aeval (g j) (Polynomial.hermite (α j))| ≤
          (Ci * Real.exp (ci * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) *
            (Cs * Real.exp (cs * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) := hprod
        _ = (Ci * Cs) * Real.exp ((ci + cs) *
            ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
          rw [add_mul, Real.exp_add]
          ring
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (α : ι → ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ g : ι → ℝ,
      |hermiteMulti α g| ≤
        C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
  obtain ⟨C, c, hC, hc, hb⟩ := hermite_product_exp_bound α Finset.univ
  exact ⟨C, c, hC, hc, fun g => by simpa [hermiteMulti] using hb g⟩
end SYK.GaussianChaos
