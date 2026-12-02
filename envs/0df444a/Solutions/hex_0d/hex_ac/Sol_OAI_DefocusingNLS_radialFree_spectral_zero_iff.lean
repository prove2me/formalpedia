-- Prove2me | solution 1 for OAI.DefocusingNLS.radialFree_spectral_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:39:06.134194+00:00
-- url     : https://prove2.me/submissions/4f3463a8-1f5e-4353-a121-2fb4f1fe87a2

import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_15.hex_a3.Def_OAIQ533NLSB005
import Theorems.hex_ff.hex_f9.Thm_OAI_DefocusingNLS_closedCountingHalfPlaneZeroCount_eq_open
import Theorems.hex_a0.hex_cf.Thm_OAI_DefocusingNLS_exists_spectral_counting_boundary

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowAdjacentParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Adjacent spatial parameters and the first normalized tail value -/

open MeasureTheory Set

namespace DefocusingNLS

theorem regularizedSlowSolution_adjacent (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    regularizedSlowSolution q (m + 1) x = regularizedSlowSolution q m x +
      q * regularizedSlowSolution (q + 1) (m + 1) x := by
  rcases hx.eq_or_lt with hx | hx
  · have hxim : x.im ≠ 0 := by
      intro hi
      exact hx0 (Complex.ext hx.symm hi)
    have hslit : x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hxim)
    have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
    have hc₀ := (analyticOnNhd_regularizedSlowSolution_slit q (m + 1)
      (by linarith) x hslit).continuousAt
    have hc₁ := (analyticOnNhd_regularizedSlowSolution_slit q m
      (by linarith) x hslit).continuousAt
    have hc₂ := (analyticOnNhd_regularizedSlowSolution_slit (q + 1) (m + 1)
      hq' x hslit).continuousAt
    have he : regularizedSlowSolution q (m + 1) x -
        (regularizedSlowSolution q m x + q * regularizedSlowSolution (q + 1) (m + 1) x) = 0 := by
      apply eq_zero_on_imaginary_boundary hx.symm
      · exact hc₀.sub (hc₁.add (continuousAt_const.mul hc₂))
      · intro y hy
        exact sub_eq_zero.mpr (regularizedSlowSolution_adjacent_interior q m y hq hy)
    exact sub_eq_zero.mp he
  · exact regularizedSlowSolution_adjacent_interior q m x hq hx

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_AnalyticMatchingColumn
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The analytic boundary column and its normalized tail representation -/

open Matrix

namespace DefocusingNLS

theorem differentiableAt_slowBoundaryColumn (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => slowBoundaryColumn z m s) q := by
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => hsim (by simp [h]))
  have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
  have h₀ := differentiableAt_regularizedSlowSolution_parameter_closed q m (-s) hq
    (by simp [hsre]) hs0
  have h₁ := differentiableAt_regularizedSlowSolution_parameter_closed (q + 1) (m + 1)
    (-s) hq' (by simp [hsre]) hs0
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · change DifferentiableAt ℂ (fun z => regularizedSlowSolution z m (-s)) q
    exact h₀
  · change DifferentiableAt ℂ (fun z => z * regularizedSlowSolution (z + 1) (m + 1) (-s)) q
    convert! differentiableAt_id.mul (h₁.comp q (differentiableAt_id.add_const 1)) using 1
    all_goals try with_reducible_and_instances rfl

theorem analyticOnNhd_slowBoundaryColumn (m : ℕ) (s : ℂ)
    (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    AnalyticOnNhd ℂ (fun q => slowBoundaryColumn q m s) {q : ℂ | -1 < q.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro q hq
  exact (differentiableAt_slowBoundaryColumn q m s hq hsre hsim).differentiableWithinAt

theorem slowBoundaryColumn_ne_zero (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    slowBoundaryColumn q m s ≠ 0 := by
  rw [slowBoundaryColumn_eq_jet q m s hq hsre hsim]
  intro hz
  have h₀ := congrFun hz 0
  have h₁ := congrFun hz 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h₀ h₁
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => hsim (by simp [h]))
  exact (regularizedSlowSolution_jet_nonzero q m (-s) hq (by simp [hsre]) hs0).elim
    (fun h => h h₀) (fun h => h (neg_eq_zero.mp h₁))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_SeparatorPolynomials
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial meaning of the integer separator calculation

Interpreting the coefficient lists as polynomials identifies their recurrence
with the backward matrix product and its coefficientwise imaginary part.
-/

open Polynomial

namespace DefocusingNLS.SeparatorArithmetic

theorem toPolynomial_add (xs ys : List GaussianInt) :
    toPolynomial (addCoefficients xs ys) = toPolynomial xs + toPolynomial ys := by
  induction xs generalizing ys with
  | nil => simp [addCoefficients, toPolynomial]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCoefficients, toPolynomial]
    | cons y ys =>
      simp only [addCoefficients, toPolynomial, ih, map_add]
      ring

theorem toPolynomial_scale (a : GaussianInt) (xs : List GaussianInt) :
    toPolynomial (scaleCoefficients a xs) = C a * toPolynomial xs := by
  induction xs with
  | nil => simp [scaleCoefficients, toPolynomial]
  | cons x xs ih =>
    simp only [scaleCoefficients, List.map_cons, toPolynomial] at *
    rw [ih, map_mul]
    ring

theorem toPolynomial_mulLinear (a : GaussianInt) (xs : List GaussianInt) :
    toPolynomial (mulLinear a xs) =
      (C a + C (scale : GaussianInt) * X) * toPolynomial xs := by
  rw [mulLinear, toPolynomial_add, toPolynomial]
  simp only [map_zero, zero_add, toPolynomial_scale]
  ring

theorem coeff_toPolynomial (xs : List GaussianInt) (j : ℕ) :
    (toPolynomial xs).coeff j = xs[j]?.getD 0 := by
  induction xs generalizing j with
  | nil => simp [toPolynomial]
  | cons x xs ih =>
    cases j with
    | zero => simp [toPolynomial]
    | succ j => simp [toPolynomial, ih, coeff_X_mul]

/-- The list update for the first matching coordinate is the polynomial
matrix update specified in the appendix. -/
theorem toPolynomial_backwardStep_fst (ℓ n : ℕ)
    (xy : List GaussianInt × List GaussianInt) :
    toPolynomial (backwardStep ℓ n xy).1 =
      (C (⟨scale * n + 50000000 * ℓ - 3125000, -centerB⟩ : GaussianInt) +
        C (scale : GaussianInt) * X - C (⟨scale * (ℓ + 5), centerZ⟩ : GaussianInt)) *
        toPolynomial xy.1 - C (⟨0, centerZ⟩ : GaussianInt) * toPolynomial xy.2 := by
  simp only [backwardStep, toPolynomial_add, toPolynomial_mulLinear,
    toPolynomial_scale, map_sub]
  have h : (⟨0, -centerZ⟩ : GaussianInt) = -⟨0, centerZ⟩ := by ext <;> simp
  rw [h, map_neg]
  ring

theorem toPolynomial_backwardStep_snd (ℓ n : ℕ)
    (xy : List GaussianInt × List GaussianInt) :
    toPolynomial (backwardStep ℓ n xy).2 =
      (C (⟨scale * n + 50000000 * ℓ - 3125000, -centerB⟩ : GaussianInt) +
        C (scale : GaussianInt) * X) * (toPolynomial xy.1 + toPolynomial xy.2) := by
  simp only [backwardStep, toPolynomial_mulLinear, toPolynomial_add]

theorem imaginaryPart_apply (z : GaussianInt) : imaginaryPart z = z.im := rfl

theorem coefficients_product_im (xs ys : List GaussianInt) (j : ℕ) :
    ((List.range (j + 1)).map fun k =>
      (xs[k]?.getD 0 * star (ys[j - k]?.getD 0)).im).sum =
      ((toPolynomial xs * (toPolynomial ys).map (starRingEnd GaussianInt)).coeff j).im := by
  rw [← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_toPolynomial, coeff_map, starRingEnd_apply]
  simpa only [Nat.succ_eq_add_one, imaginaryPart_apply] using
    (map_sum imaginaryPart (fun k => xs[k]?.getD 0 * star (ys[j - k]?.getD 0))
      (Finset.range (j + 1))).symm

/-- The exact integer `pⱼ` is the imaginary part of the product coefficient
`[X^j] x(X) conj(y)(X)`; no numeric translation is assumed. -/
theorem windingCoefficient_eq (ℓ j : ℕ) :
    windingCoefficient ℓ j =
      ((toPolynomial (backwardCoefficients ℓ).1 *
        (toPolynomial (backwardCoefficients ℓ).2).map (starRingEnd GaussianInt)).coeff j).im := by
  exact coefficients_product_im _ _ _

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingPolynomialDegree
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Degree bounds for the zero-tail matching polynomial -/

open Polynomial

namespace DefocusingNLS.SeparatorArithmetic

theorem length_addCoefficients (xs ys : List GaussianInt) :
    (addCoefficients xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addCoefficients]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCoefficients]
    | cons y ys => simp [addCoefficients, ih, Nat.succ_max_succ]

theorem length_mulLinear (a : GaussianInt) (xs : List GaussianInt) :
    (mulLinear a xs).length = xs.length + 1 := by
  simp [mulLinear, length_addCoefficients, scaleCoefficients]

theorem backwardStep_lengths (ℓ n k : ℕ) (xy : List GaussianInt × List GaussianInt)
    (hx : xy.1.length = k) (hy : xy.2.length = k + 1) :
    (backwardStep ℓ n xy).1.length = k + 1 ∧
      (backwardStep ℓ n xy).2.length = k + 2 := by
  simp only [backwardStep, length_addCoefficients, length_mulLinear,
    scaleCoefficients, List.length_map, hx, hy, max_self]
  simp [Nat.add_assoc]

theorem backward_fold_lengths (ℓ : ℕ) (ns : List ℕ)
    (xy : List GaussianInt × List GaussianInt) (k : ℕ)
    (hx : xy.1.length = k) (hy : xy.2.length = k + 1) :
    (ns.foldl (fun xy n => backwardStep ℓ n xy) xy).1.length = k + ns.length ∧
      (ns.foldl (fun xy n => backwardStep ℓ n xy) xy).2.length = k + ns.length + 1 := by
  induction ns generalizing xy k with
  | nil => simp [hx, hy]
  | cons n ns ih =>
    have h := backwardStep_lengths ℓ n k xy hx hy
    simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using ih (backwardStep ℓ n xy) (k + 1) h.1 h.2

theorem backwardCoefficients_lengths (ℓ : ℕ) :
    (backwardCoefficients ℓ).1.length = 8 ∧
      (backwardCoefficients ℓ).2.length = 9 := by
  exact backward_fold_lengths ℓ [7, 6, 5, 4, 3, 2, 1, 0] ([], [1]) 0 rfl rfl

theorem toPolynomial_natDegree_le (xs : List GaussianInt) (n : ℕ)
    (h : xs.length ≤ n + 1) : (toPolynomial xs).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_toPolynomial, List.getElem?_eq_none (by omega)]
  rfl

theorem backward_polynomial_product_degree (ℓ : ℕ) :
    (toPolynomial (backwardCoefficients ℓ).1 *
      (toPolynomial (backwardCoefficients ℓ).2).map (starRingEnd GaussianInt)).natDegree ≤ 15 := by
  have h := backwardCoefficients_lengths ℓ
  exact natDegree_mul_le.trans (add_le_add
    (toPolynomial_natDegree_le _ 7 (by omega))
    (natDegree_map_le.trans (toPolynomial_natDegree_le _ 8 (by omega))))

theorem windingCoefficient_eq_zero (ℓ j : ℕ) (hj : 15 < j) :
    windingCoefficient ℓ j = 0 := by
  rw [windingCoefficient_eq,
    coeff_eq_zero_of_natDegree_lt ((backward_polynomial_product_degree ℓ).trans_lt hj)]
  rfl

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RootDiskArithmetic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Rational disk data for the degree-fifteen separator polynomials

Centers are Gaussian integers divided by one million; disk radius is
`100 / 1000000`. The coefficient bounds are exact integer inequalities.
-/

namespace DefocusingNLS.SeparatorArithmetic

theorem disk_bounds_zero : ∀ j, diskBound 0 j := by decide +kernel
theorem disk_bounds_one : ∀ j, diskBound 1 j := by decide +kernel
theorem disk_bounds_two : ∀ j, diskBound 2 j := by decide +kernel
theorem disk_bounds_three : ∀ j, diskBound 3 j := by decide +kernel

theorem disk_bound (ℓ : Fin 4) (j : Fin 15) : diskBound ℓ j := by
  fin_cases ℓ
  · exact disk_bounds_zero j
  · exact disk_bounds_one j
  · exact disk_bounds_two j
  · exact disk_bounds_three j

theorem disk_linear_nonzero (ℓ : Fin 4) : ∀ j : Fin 15,
    centeredCoefficient ℓ (diskCenters ℓ j) 1 ≠ 0 := by
  fin_cases ℓ <;> decide +kernel

theorem disk_centers_separated (ℓ : Fin 4) : ∀ i j : Fin 15, i ≠ j →
    2 * diskRadius < |(diskCenters ℓ i).re - (diskCenters ℓ j).re| ∨
    2 * diskRadius < |(diskCenters ℓ i).im - (diskCenters ℓ j).im| := by
  fin_cases ℓ <;> decide +kernel

theorem disk_centers_avoid_axis (ℓ : Fin 4) : ∀ j : Fin 15,
    diskRadius < |(diskCenters ℓ j).re| := by
  fin_cases ℓ <;> decide +kernel

theorem positive_disk_count (ℓ : Fin 4) :
    (Finset.univ.filter fun j : Fin 15 => 0 < (diskCenters ℓ j).re).card =
      positiveRootCount ℓ := by
  fin_cases ℓ <;> decide +kernel

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_CenteredPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Denominator-cleared Taylor coefficients for the disk certificates -/

open Polynomial

namespace DefocusingNLS.SeparatorArithmetic

noncomputable section

theorem coeff_windingPolynomial (ℓ j : ℕ) :
    (windingPolynomial ℓ).coeff j = windingCoefficient ℓ j := by
  classical
  by_cases hj : j < 16
  · simp [windingPolynomial, coeff_monomial, hj]
  · rw [windingCoefficient_eq_zero ℓ j (by omega)]
    simp [windingPolynomial, coeff_monomial, hj]

theorem coeff_taylor_finite (A : ℕ → GaussianInt) (c : GaussianInt)
    (i : ℕ) (hi : i ≤ 16) :
    (taylor c (∑ n ∈ Finset.range 16, monomial n (A n))).coeff i =
      ∑ j ∈ Finset.range (16 - i),
        A (j + i) * (Nat.choose (j + i) i : GaussianInt) * c ^ j := by
  rw [taylor_coeff, map_sum]
  simp only [hasseDeriv_monomial, eval_finsetSum, eval_monomial]
  conv_lhs => rw [← Nat.add_sub_of_le hi, Finset.sum_range_add]
  have hzero : ∑ n ∈ Finset.range i,
      (Nat.choose n i : GaussianInt) * A n * c ^ (n - i) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp only [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn), Nat.cast_zero,
      zero_mul]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_sub_cancel_left]
  simp only [Nat.add_comm i j]
  ring

theorem centeredCoefficient_eq (ℓ : ℕ) (c : GaussianInt) (i : ℕ) (hi : i ≤ 16) :
    centeredCoefficient ℓ c i = (taylor c (scaledSeparatorPolynomial ℓ)).coeff i := by
  rw [scaledSeparatorPolynomial, coeff_taylor_finite _ _ _ hi]
  unfold centeredCoefficient
  rw [← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

end
end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleRoucheInput
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Rouché's theorem on the spectral counting rectangle

The rectangle specialization of Rouché's theorem is formulated as a proposition.
See L. V. Ahlfors, *Complex Analysis*, third edition, McGraw-Hill, 1979,
Chapter 4, §5.2, p. 153, Corollary following Theorem 18.
The zero count uses analytic vanishing orders, including multiplicity.
-/

open Set

namespace DefocusingNLS

theorem isOpen_countingRectangle (V : ℝ) : IsOpen (countingRectangle V) := by
  convert isOpen_Ioo.reProdIm (isOpen_Ioo (a := -V) (b := V)) using 1
  all_goals try with_reducible_and_instances rfl
  ext z
  simp only [countingRectangle, Complex.mem_reProdIm, mem_ofPred_eq, mem_Ioo]
  tauto

theorem isCompact_countingRectangleBoundary (V : ℝ) :
    IsCompact (countingRectangleBoundary V) :=
  (isCompact_closedCountingRectangle V).diff (isOpen_countingRectangle V)

theorem mem_countingRectangleBoundary_iff (V : ℝ) (z : ℂ) :
    z ∈ countingRectangleBoundary V ↔
      z ∈ closedCountingRectangle V ∧
        (z.re = -(1 / 32 : ℝ) ∨ z.re = 8 ∨ z.im = -V ∨ z.im = V) := by
  simp only [countingRectangleBoundary, closedCountingRectangle, countingRectangle,
    mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz, ?_⟩
    by_contra h
    push Not at h
    exact hn ⟨lt_of_le_of_ne hz.1 h.1.symm, lt_of_le_of_ne hz.2.1 h.2.1,
      lt_of_le_of_ne hz.2.2.1 h.2.2.1.symm, lt_of_le_of_ne hz.2.2.2 h.2.2.2⟩
  · rintro ⟨hz, he⟩
    refine ⟨hz, ?_⟩
    rintro ⟨ha, hb, hc, hd⟩
    rcases he with he | he | he | he <;> linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_PolynomialAnalyticMultiplicity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial root multiplicities equal analytic vanishing orders -/

open Polynomial

namespace DefocusingNLS

theorem analyticOrderAt_polynomial_eval (p : Polynomial ℂ) (hp : p ≠ 0) (z : ℂ) :
    analyticOrderAt (fun w => p.eval w) z = (p.rootMultiplicity z : ℕ∞) := by
  obtain ⟨q, hq, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  have hnq : q.eval z ≠ 0 := by
    simpa only [dvd_iff_isRoot, Polynomial.IsRoot] using hn
  have he : (fun w => p.eval w) =
      (fun w => (w - z) ^ p.rootMultiplicity z) * (fun w => q.eval w) := by
    funext w
    conv_lhs => rw [hq]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, Pi.mul_apply]
  have hqa : AnalyticAt ℂ (fun w => q.eval w) z :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q) z (Set.mem_univ z)
  have hpow : analyticOrderAt (fun w : ℂ => (w - z) ^ p.rootMultiplicity z) z =
      (p.rootMultiplicity z : ℕ∞) := by
    convert! (analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := z)
      (n := p.rootMultiplicity z)) using 1
    all_goals try with_reducible_and_instances rfl
  rw [he, analyticOrderAt_mul (by fun_prop) hqa,
    hpow, hqa.analyticOrderAt_eq_zero.mpr hnq, add_zero]

theorem analyticOrderAt_polynomial_translate (p : Polynomial ℂ) (hp : p ≠ 0) (c z : ℂ) :
    analyticOrderAt (fun w => p.eval (w + c)) z = (p.rootMultiplicity (z + c) : ℕ∞) := by
  have ht : AnalyticAt ℂ (fun w : ℂ => w + c) z := by fun_prop
  have hd : deriv (fun w : ℂ => w + c) z ≠ 0 := by simp
  rw [show (fun w => p.eval (w + c)) = (fun w => p.eval w) ∘ (fun w => w + c) from rfl,
    analyticOrderAt_comp_of_deriv_ne_zero ht hd, analyticOrderAt_polynomial_eval p hp]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_PolynomialRectangleCount
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite rectangle counts for the certified simple polynomial roots -/

open Polynomial Set
open scoped Classical

namespace DefocusingNLS

theorem rectangleZeroCount_of_simple_orders (V : ℝ) (f : ℂ → ℂ) (S : Finset ℂ)
    (ho : ∀ z, analyticOrderAt f z = if z ∈ S then 1 else 0) :
    rectangleZeroCount V f = ((S.filter (fun z => z ∈ countingRectangle V)).card : ℕ∞) := by
  classical
  unfold rectangleZeroCount
  rw [tsum_subtype]
  rw [tsum_eq_sum (s := S)]
  · simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]
    calc
      _ = ∑ _z ∈ S.filter (fun z => z ∈ countingRectangle V), (1 : ℕ∞) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [ho, ite_eq_left (Finset.mem_filter.mp hz).1]
      _ = _ := by simp
  · intro z hz
    rw [Set.indicator_apply]
    split_ifs <;> simp [ho, hz]

theorem rectangleZeroCount_polynomial_translate (p : Polynomial ℂ) (hp : p ≠ 0)
    (hsimple : p.roots.Nodup) (c : ℂ) (V : ℝ) :
    rectangleZeroCount V (fun z => p.eval (z + c)) =
      ((p.roots.toFinset.filter (fun w => w - c ∈ countingRectangle V)).card : ℕ∞) := by
  classical
  let S := p.roots.toFinset.image (fun w => w - c)
  have hS (z : ℂ) : z ∈ S ↔ z + c ∈ p.roots := by
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      simpa using hw
    · intro hz
      exact Finset.mem_image.mpr ⟨z + c, by simpa using hz, by simp⟩
  have ho (z : ℂ) : analyticOrderAt (fun w => p.eval (w + c)) z =
      if z ∈ S then 1 else 0 := by
    rw [analyticOrderAt_polynomial_translate p hp c z, ← Polynomial.count_roots]
    by_cases hz : z ∈ S
    · rw [ite_eq_left hz, Multiset.count_eq_one_of_mem hsimple ((hS z).mp hz)]
      rfl
    · rw [ite_eq_right hz, Multiset.count_eq_zero.mpr (fun h => hz ((hS z).mpr h))]
      rfl
  rw [rectangleZeroCount_of_simple_orders V _ S ho]
  dsimp [S]
  rw [Finset.filter_image, Finset.card_image_of_injective]
  intro z w hz
  exact sub_left_inj.mp hz

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.cubical_sperner_prep
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option backward.isDefEq.respectTransparency false
open OAI

open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.mk.inj_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_setOf_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}
end

section
-- module Solutions.OAIQ533NLS.cubical_sperner
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI


open Classical



section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_setOf_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_setOf_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_setOf_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_setOf_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_setOf_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.setOf_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

set_option backward.isDefEq.respectTransparency false in
theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 := hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          rw [← h6, ← h6, ←h6, ← h6]
          exact h4 (Fin.ofNat _ j.1)
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_setOf_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact (hcomp I).mp (h4 ▸ h3)
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}
end

section
-- module Solutions.OAIQ533NLS.apply_cubical_sperner
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}
end

section
-- module Solutions.OAIQ533NLS.convex_homeos
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI


/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  haveI := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}
end

section
-- module Solutions.OAIQ533NLS.brouwer
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI



/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/


theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ParameterOpenness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Filling an open neighborhood with physical parameters

The finite-dimensional step used in the proof of Theorem `thm:blowup`.
Brouwer's theorem gives a zero for a continuous perturbation of an invertible
linear parameter map when the boundary error is sufficiently small.
-/

open Metric Set

namespace DefocusingNLS

/-- A continuous perturbation of the identity on a ball covers the smaller ball. -/
theorem continuous_perturbation_covers_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (r δ : ℝ) (hr : 0 ≤ r)
    (f : closedBall (0 : E) r → E) (hf : Continuous f)
    (herror : ∀ x, ‖f x - x.val‖ ≤ δ) :
    closedBall (0 : E) (r - δ) ⊆ Set.range f := by
  intro z hz
  have hz' : ‖z‖ ≤ r - δ := by simpa using hz
  have hmaps (x : closedBall (0 : E) r) :
      z - (f x - x.val) ∈ closedBall (0 : E) r := by
    have hbound := (norm_sub_le z (f x - x.val)).trans (add_le_add hz' (herror x))
    simpa only [mem_closedBall, dist_zero_right, sub_add_cancel] using hbound
  let T : C(closedBall (0 : E) r, closedBall (0 : E) r) :=
    ⟨fun x => ⟨z - (f x - x.val), hmaps x⟩,
      (continuous_const.sub (hf.sub continuous_subtype_val)).subtype_mk _⟩
  obtain ⟨u, hu⟩ := brouwer_fixed_point (closedBall (0 : E) r)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
    ⟨0, mem_closedBall_self hr⟩ T
  have heq := congrArg (fun x : closedBall (0 : E) r => x.val) hu
  change z - (f u - u.val) = u.val at heq
  refine ⟨u, ?_⟩
  calc
    f u = (f u - u.val) + u.val := (sub_add_cancel _ _).symm
    _ = (f u - u.val) + (z - (f u - u.val)) := by rw [heq]
    _ = z := by abel

/-- The zero-existence specialization used after preconditioning by the
invertible physical-parameter matrix. -/
theorem zero_of_small_continuous_error {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (r δ : ℝ) (hr : 0 ≤ r) (hδ : δ ≤ r)
    (f : closedBall (0 : E) r → E) (hf : Continuous f)
    (herror : ∀ x, ‖f x - x.val‖ ≤ δ) :
    ∃ x, f x = 0 := by
  apply continuous_perturbation_covers_ball r δ hr f hf herror
  simpa using (sub_nonneg.mpr hδ : 0 ≤ r - δ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_PolynomialDisk
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# A finite root certificate on a complex disk

Brouwer degree gives a root of a degree-fifteen polynomial in a prescribed
disk when the constant and higher-order terms are bounded by the linear term.
-/

open Metric

namespace DefocusingNLS

/-- A degree-fifteen polynomial has a zero in a disk if its constant and
higher-order terms are uniformly smaller than its linear term there. -/
theorem degree_fifteen_root_in_disk (a b : ℂ) (c : Fin 14 → ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hb : b ≠ 0)
    (hbound : ‖a‖ + ∑ i, ‖c i‖ * r ^ ((i : ℕ) + 2) ≤ ‖b‖ * r) :
    ∃ z : ℂ, ‖z‖ ≤ r ∧ a + b * z + ∑ i, c i * z ^ ((i : ℕ) + 2) = 0 := by
  let tail : ℂ → ℂ := fun z => ∑ i, c i * z ^ ((i : ℕ) + 2)
  let f : closedBall (0 : ℂ) r → ℂ := fun z => z.val + (a + tail z) / b
  have hf : Continuous f := by
    dsimp [f, tail]
    fun_prop
  have herror (z : closedBall (0 : ℂ) r) : ‖f z - z.val‖ ≤ r := by
    have hz : ‖z.val‖ ≤ r := by
      have hz := z.property
      change dist z.val 0 ≤ r at hz
      simpa only [dist_zero_right] using hz
    have htail : ‖tail z‖ ≤ ∑ i, ‖c i‖ * r ^ ((i : ℕ) + 2) := by
      calc
        ‖tail z‖ ≤ ∑ i, ‖c i * z.val ^ ((i : ℕ) + 2)‖ := norm_sum_le _ _
        _ ≤ ∑ i, ‖c i‖ * r ^ ((i : ℕ) + 2) := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_mul, norm_pow]
          gcongr
    calc
      ‖f z - z.val‖ = ‖a + tail z‖ / ‖b‖ := by simp [f]
      _ ≤ (‖a‖ + ∑ i, ‖c i‖ * r ^ ((i : ℕ) + 2)) / ‖b‖ :=
        div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add le_rfl htail))
          (norm_nonneg _)
      _ ≤ r := (div_le_iff₀ (norm_pos_iff.mpr hb)).mpr (by nlinarith [hbound])
  obtain ⟨z, hz⟩ := zero_of_small_continuous_error r r hr le_rfl f hf herror
  refine ⟨z, ?_, ?_⟩
  · have hz := z.property
    change dist z.val 0 ≤ r at hz
    simpa only [dist_zero_right] using hz
  change z.val + (a + tail z) / b = 0 at hz
  change a + b * z.val + tail z = 0
  calc
    a + b * z.val + tail z = b * (z.val + (a + tail z) / b) := by
      field_simp [hb]
      ring
    _ = 0 := by rw [hz, mul_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_IntegerPolynomialDisk
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!+# Interpreting integer disk bounds over the complex numbers

Integer upper and lower coefficient bounds imply
the norm inequality required by the disk root theorem.
-/

namespace DefocusingNLS.SeparatorArithmetic

theorem norm_toComplex_le_upper (z : GaussianInt) :
    ‖(z : ℂ)‖ ≤ (coefficientUpper z : ℝ) := by
  simpa only [coefficientUpper, Int.cast_add, Int.cast_abs,
    GaussianInt.intCast_re, GaussianInt.intCast_im] using
    Complex.norm_le_abs_re_add_abs_im (z : ℂ)

theorem lower_le_norm_toComplex (z : GaussianInt) :
    (coefficientLower z : ℝ) ≤ ‖(z : ℂ)‖ := by
  simp only [coefficientLower, Int.cast_max, Int.cast_abs,
    GaussianInt.intCast_re, GaussianInt.intCast_im]
  exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem root_of_integer_coefficient_bound (a b : GaussianInt)
    (c : Fin 14 → GaussianInt) (r : ℕ) (hb : b ≠ 0)
    (hbound : coefficientUpper a +
      ∑ i, coefficientUpper (c i) * (r : ℤ) ^ ((i : ℕ) + 2) ≤
        coefficientLower b * r) :
    ∃ z : ℂ, ‖z‖ ≤ r ∧
      (a : ℂ) + (b : ℂ) * z + ∑ i, (c i : ℂ) * z ^ ((i : ℕ) + 2) = 0 := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  apply degree_fifteen_root_in_disk (a : ℂ) (b : ℂ)
    (fun i => (c i : ℂ)) r hr (GaussianInt.toComplex_eq_zero.not.mpr hb)
  have hreal : (coefficientUpper a : ℝ) +
      ∑ i, (coefficientUpper (c i) : ℝ) * (r : ℝ) ^ ((i : ℕ) + 2) ≤
        (coefficientLower b : ℝ) * r := by exact_mod_cast hbound
  calc
    ‖(a : ℂ)‖ + ∑ i, ‖(c i : ℂ)‖ * (r : ℝ) ^ ((i : ℕ) + 2) ≤
        (coefficientUpper a : ℝ) +
          ∑ i, (coefficientUpper (c i) : ℝ) * (r : ℝ) ^ ((i : ℕ) + 2) := by
      apply add_le_add (norm_toComplex_le_upper a)
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (norm_toComplex_le_upper (c i))
        (pow_nonneg hr _)
    _ ≤ (coefficientLower b : ℝ) * r := hreal
    _ ≤ ‖(b : ℂ)‖ * r := mul_le_mul_of_nonneg_right (lower_le_norm_toComplex b) hr

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_PolynomialRootEnumeration
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # From disjoint disks to an exhaustive polynomial root list

Fifteen disjoint root-containing disks exhaust the roots of a nonzero
polynomial of degree at most fifteen, including multiplicities.
-/

open Polynomial

namespace DefocusingNLS

theorem roots_of_fifteen_disks (p : Polynomial ℂ) (hp : p ≠ 0)
    (hdegree : p.natDegree ≤ 15) (c : Fin 15 → ℂ) (r : ℝ)
    (hsep : ∀ i j, i ≠ j → 2 * r < ‖c i - c j‖)
    (hroot : ∀ i, ∃ z : ℂ, ‖z - c i‖ ≤ r ∧ p.IsRoot z) :
    ∃ z : Fin 15 → ℂ, Function.Injective z ∧
      (∀ i, ‖z i - c i‖ ≤ r ∧ p.IsRoot (z i)) ∧
      p.roots = (Finset.univ.image z).val := by
  classical
  choose z hz using hroot
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hle : ‖c i - c j‖ ≤ 2 * r := by
      calc
        ‖c i - c j‖ = ‖(c i - z i) + (z j - c j)‖ := by
          rw [hij]
          congr 1
          abel
        _ ≤ ‖c i - z i‖ + ‖z j - c j‖ := norm_add_le _ _
        _ ≤ r + r := by
          rw [norm_sub_rev (c i)]
          exact add_le_add (hz i).1 (hz j).1
        _ = 2 * r := by ring
    exact (not_le_of_gt (hsep i j hne)) hle
  refine ⟨z, hinj, hz, ?_⟩
  apply roots_eq_of_natDegree_le_card_of_ne_zero
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hz i).2
  · simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin] using hdegree
  · exact hp

theorem positive_real_iff_of_disk {z c : ℂ} {r : ℝ}
    (hc : r < |c.re|) (hz : ‖z - c‖ ≤ r) :
    0 < z.re ↔ 0 < c.re := by
  have h := (Complex.abs_re_le_norm (z - c)).trans hz
  rw [Complex.sub_re, abs_le] at h
  by_cases hpos : 0 < c.re
  · rw [abs_of_pos hpos] at hc
    constructor <;> intro
    · exact hpos
    · linarith [h.1]
  · rw [abs_of_nonpos (le_of_not_gt hpos)] at hc
    constructor
    · intro hzpos
      linarith [h.2]
    · exact False.elim ∘ hpos

theorem real_ne_zero_of_disk {z c : ℂ} {r : ℝ}
    (hc : r < |c.re|) (hz : ‖z - c‖ ≤ r) : z.re ≠ 0 := by
  intro hzero
  have h := (Complex.abs_re_le_norm (z - c)).trans hz
  simp only [Complex.sub_re, hzero, zero_sub, abs_neg] at h
  exact (not_le_of_gt hc) h

theorem no_axis_root_of_disks (p : Polynomial ℂ) (hp : p ≠ 0)
    (c z : Fin 15 → ℂ) (r : ℝ)
    (hroots : p.roots = (Finset.univ.image z).val)
    (haxis : ∀ i, r < |(c i).re|)
    (hdist : ∀ i, ‖z i - c i‖ ≤ r) {x : ℂ} (hx : p.IsRoot x) : x.re ≠ 0 := by
  classical
  have hmem : x ∈ p.roots := (p.mem_roots hp).mpr hx
  rw [hroots] at hmem
  have hmem' : x ∈ Finset.univ.image z := hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem'
  rw [← hi]
  exact real_ne_zero_of_disk (haxis i) (hdist i)

theorem positive_real_root_count_of_disks (p : Polynomial ℂ)
    (c z : Fin 15 → ℂ) (r : ℝ) (hinj : Function.Injective z)
    (hroots : p.roots = (Finset.univ.image z).val)
    (haxis : ∀ i, r < |(c i).re|)
    (hdist : ∀ i, ‖z i - c i‖ ≤ r) :
    (p.roots.toFinset.filter (fun x => 0 < x.re)).card =
      (Finset.univ.filter (fun i => 0 < (c i).re)).card := by
  classical
  rw [hroots, Finset.val_toFinset, Finset.filter_image]
  simp_rw [positive_real_iff_of_disk (haxis _) (hdist _)]
  exact Finset.card_image_of_injective _ hinj

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RootDiskApplication
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Applying the rational certificates to the separator polynomials -/

open Polynomial

namespace DefocusingNLS.SeparatorArithmetic

noncomputable section

theorem scaledSeparatorPolynomial_degree (ℓ : ℕ) :
    (scaledSeparatorPolynomial ℓ).natDegree ≤ 15 := by
  apply natDegree_sum_le_of_forall_le
  intro n hn
  exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hn; omega)

theorem eval_degree_fifteen (p : Polynomial ℂ) (hdegree : p.natDegree ≤ 15) (z : ℂ) :
    p.eval z = p.coeff 0 + p.coeff 1 * z +
      ∑ i : Fin 14, p.coeff ((i : ℕ) + 2) * z ^ ((i : ℕ) + 2) := by
  rw [p.eval_eq_sum_range' (lt_of_le_of_lt hdegree (by decide : 15 < 16))]
  rw [show 16 = 2 + 14 by decide, Finset.sum_range_add]
  have hfirst : ∑ n ∈ Finset.range 2, p.coeff n * z ^ n =
      p.coeff 0 + p.coeff 1 * z := by simp [Finset.sum_range_succ]
  rw [hfirst]
  simp only [Fin.sum_univ_eq_sum_range
    (fun i : ℕ => p.coeff (i + 2) * z ^ (i + 2)), Nat.add_comm 2]

theorem diskErrorBound_eq_sum (ℓ : ℕ) (c : GaussianInt) :
    diskErrorBound ℓ c = coefficientUpper (centeredCoefficient ℓ c 0) +
      ∑ i : Fin 14, coefficientUpper (centeredCoefficient ℓ c ((i : ℕ) + 2)) *
        (100 : ℤ) ^ ((i : ℕ) + 2) := by
  unfold diskErrorBound
  rw [← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range, diskRadius,
    Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      coefficientUpper (centeredCoefficient ℓ c (i + 2)) * (100 : ℤ) ^ (i + 2))]

theorem complex_taylor_coeff (ℓ : ℕ) (c : GaussianInt) (i : ℕ) (hi : i ≤ 16) :
    (taylor (c : ℂ) ((scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex)).coeff i =
      (centeredCoefficient ℓ c i : ℂ) := by
  rw [← map_taylor, coeff_map, ← centeredCoefficient_eq ℓ c i hi]

/-- Every certified disk contains an actual zero of the translated, scaled
separator polynomial. -/
theorem root_in_certified_disk (ℓ : Fin 4) (j : Fin 15) :
    ∃ z : ℂ, ‖z - (diskCenters ℓ j : ℂ)‖ ≤ 100 ∧
      ((scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex).IsRoot z := by
  let c := diskCenters ℓ j
  obtain ⟨w, hw, hzero⟩ := root_of_integer_coefficient_bound
    (centeredCoefficient ℓ c 0) (centeredCoefficient ℓ c 1)
    (fun i => centeredCoefficient ℓ c ((i : ℕ) + 2)) 100
    (disk_linear_nonzero ℓ j) (by
      have h := disk_bound ℓ j
      change diskErrorBound ℓ c ≤ coefficientLower (centeredCoefficient ℓ c 1) * 100 at h
      rwa [diskErrorBound_eq_sum] at h)
  refine ⟨w + (c : ℂ), ?_, ?_⟩
  · change ‖w + (c : ℂ) - (c : ℂ)‖ ≤ 100
    simpa only [add_sub_cancel_right, Nat.cast_ofNat] using hw
  let p := (scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex
  have hdegree : (taylor (c : ℂ) p).natDegree ≤ 15 := by
    rw [natDegree_taylor]
    exact (natDegree_map_le).trans (scaledSeparatorPolynomial_degree ℓ)
  have hcoeff (i : ℕ) (hi : i ≤ 16) :
      (taylor (c : ℂ) p).coeff i = (centeredCoefficient ℓ c i : ℂ) := by
    exact complex_taylor_coeff ℓ c i hi
  have heval := eval_degree_fifteen (taylor (c : ℂ) p) hdegree w
  rw [hcoeff 0 (by decide), hcoeff 1 (by decide)] at heval
  have hcoeff' (i : Fin 14) :
      (taylor (c : ℂ) p).coeff ((i : ℕ) + 2) =
        (centeredCoefficient ℓ c ((i : ℕ) + 2) : ℂ) := hcoeff _ (by omega)
  simp_rw [hcoeff'] at heval
  rw [hzero] at heval
  change p.eval (w + (c : ℂ)) = 0
  rwa [taylor_eval] at heval

theorem scaledSeparatorPolynomial_complex_ne_zero (ℓ : Fin 4) :
    (scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex ≠ 0 := by
  intro hzero
  have h := complex_taylor_coeff ℓ (diskCenters ℓ 0) 1 (by decide)
  rw [hzero, map_zero, coeff_zero] at h
  exact (disk_linear_nonzero ℓ 0) (GaussianInt.toComplex_eq_zero.mp h.symm)

theorem complex_disk_centers_separated (ℓ : Fin 4) (i j : Fin 15) (hij : i ≠ j) :
    2 * (100 : ℝ) < ‖(diskCenters ℓ i : ℂ) - (diskCenters ℓ j : ℂ)‖ := by
  obtain hre | him := disk_centers_separated ℓ i j hij
  · have h : 2 * (100 : ℝ) <
        |(diskCenters ℓ i : ℂ).re - (diskCenters ℓ j : ℂ).re| := by
      simp only [← GaussianInt.intCast_re]
      exact_mod_cast hre
    exact h.trans_le (by simpa only [Complex.sub_re] using
      Complex.abs_re_le_norm ((diskCenters ℓ i : ℂ) - (diskCenters ℓ j : ℂ)))
  · have h : 2 * (100 : ℝ) <
        |(diskCenters ℓ i : ℂ).im - (diskCenters ℓ j : ℂ).im| := by
      simp only [← GaussianInt.intCast_im]
      exact_mod_cast him
    exact h.trans_le (by simpa only [Complex.sub_im] using
      Complex.abs_im_le_norm ((diskCenters ℓ i : ℂ) - (diskCenters ℓ j : ℂ)))

theorem zero_tail_no_axis_zero (ℓ : Fin 4) {x : ℂ}
    (hx : ((scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex).IsRoot x) :
    x.re ≠ 0 := by
  classical
  obtain ⟨z, _, hz, hroots⟩ := roots_of_fifteen_disks
    ((scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex)
    (scaledSeparatorPolynomial_complex_ne_zero ℓ)
    (natDegree_map_le.trans (scaledSeparatorPolynomial_degree ℓ))
    (fun j => (diskCenters ℓ j : ℂ)) 100
    (complex_disk_centers_separated ℓ) (root_in_certified_disk ℓ)
  apply no_axis_root_of_disks _ (scaledSeparatorPolynomial_complex_ne_zero ℓ)
    (fun i => (diskCenters ℓ i : ℂ)) z 100 hroots _ (fun i => (hz i).1) hx
  intro i
  rw [← GaussianInt.intCast_re]
  exact_mod_cast disk_centers_avoid_axis ℓ i

/-- The zero-tail polynomial has exactly two, one, zero, zero roots in the
open right half-plane, for angular modes zero through three respectively. -/
theorem zero_tail_positive_root_count (ℓ : Fin 4) :
    (((scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex).roots.toFinset.filter
      (fun z => 0 < z.re)).card = positiveRootCount ℓ := by
  classical
  obtain ⟨z, hinj, hz, hroots⟩ := roots_of_fifteen_disks
    ((scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex)
    (scaledSeparatorPolynomial_complex_ne_zero ℓ)
    (natDegree_map_le.trans (scaledSeparatorPolynomial_degree ℓ))
    (fun j => (diskCenters ℓ j : ℂ)) 100
    (complex_disk_centers_separated ℓ) (root_in_certified_disk ℓ)
  have haxis (j : Fin 15) : (100 : ℝ) < |(diskCenters ℓ j : ℂ).re| := by
    rw [← GaussianInt.intCast_re]
    exact_mod_cast disk_centers_avoid_axis ℓ j
  rw [positive_real_root_count_of_disks _ _ z 100 hinj hroots haxis (fun i => (hz i).1)]
  convert positive_disk_count ℓ using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← GaussianInt.intCast_re]
  exact Int.cast_pos

theorem zero_tail_closed_half_plane_count (ℓ : Fin 4) :
    (((scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex).roots.toFinset.filter
      (fun z => 0 ≤ z.re)).card = positiveRootCount ℓ := by
  classical
  have heq :
      (((scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex).roots.toFinset.filter
        (fun z => 0 ≤ z.re)) =
      (((scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex).roots.toFinset.filter
        (fun z => 0 < z.re)) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hle⟩
      have hroot : ((scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex).IsRoot x :=
        (mem_roots (scaledSeparatorPolynomial_complex_ne_zero ℓ)).mp
          (Multiset.mem_toFinset.mp hx)
      exact ⟨hx, lt_of_le_of_ne hle (zero_tail_no_axis_zero ℓ hroot).symm⟩
    · exact fun h => ⟨h.1, h.2.le⟩
  rw [heq, zero_tail_positive_root_count]

end
end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_SeparatorScaling
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Scaling between the integer certificate and the zero-tail polynomial -/

open Polynomial

namespace DefocusingNLS.SeparatorArithmetic

noncomputable section

theorem scaled_monomial (a D : ℂ) (hD : D ≠ 0) (n : ℕ) (hn : n ≤ 15) :
    monomial n (a * D ^ (15 - n)) =
      C (D ^ 15) * (monomial n a).comp (C D⁻¹ * X) := by
  rw [← C_mul_X_pow_eq_monomial, monomial_comp, mul_pow, ← C_pow,
    pow_sub₀ D hD hn, ← inv_pow]
  simp only [map_mul]
  ring

theorem scaledSeparatorPolynomial_identity (ℓ : ℕ) :
    (scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex =
      C ((diskScale : ℂ) ^ 15) *
        ((windingPolynomial ℓ).map (Int.castRingHom ℂ)).comp
          (C (diskScale : ℂ)⁻¹ * X) := by
  classical
  simp only [scaledSeparatorPolynomial, windingPolynomial, Polynomial.map_sum, map_monomial,
    Int.cast_mul, Int.cast_pow, sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simpa using scaled_monomial (windingCoefficient ℓ n : ℂ) (diskScale : ℂ)
    (by norm_num [diskScale]) n (by
    have := Finset.mem_range.mp hn
    omega)

theorem scaledSeparatorPolynomial_roots (ℓ : ℕ) :
    ((scaledSeparatorPolynomial ℓ).map GaussianInt.toComplex).roots =
      (((windingPolynomial ℓ).map (Int.castRingHom ℂ)).roots.map
        (fun z => (diskScale : ℂ) * z)) := by
  rw [scaledSeparatorPolynomial_identity, roots_C_mul _ (by norm_num [diskScale])]
  have h := roots_comp_C_mul_X_add_C
    ((windingPolynomial ℓ).map (Int.castRingHom ℂ)) (diskScale : ℂ)⁻¹ 0
    (isUnit_iff_ne_zero.mpr (by norm_num [diskScale]))
  simpa only [map_zero, add_zero, sub_zero, Ring.inverse_eq_inv, inv_inv] using h

theorem closed_half_plane_count_image_pos (S : Finset ℂ) (d : ℝ) (hd : 0 < d) :
    ((S.image (fun z => (d : ℂ) * z)).filter (fun z => 0 ≤ z.re)).card =
      (S.filter (fun z => 0 ≤ z.re)).card := by
  classical
  rw [Finset.filter_image]
  have hinj : Function.Injective (fun z : ℂ => (d : ℂ) * z) := by
    intro z w h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne') h
  rw [Finset.card_image_of_injective _ hinj]
  congr 1
  ext z
  simp only [Finset.mem_filter, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_nonneg_iff_of_pos_left hd]

/-- Exact half-plane count for the unscaled polynomial appearing in the
manuscript's zero-tail winding argument. -/
theorem windingPolynomial_closed_half_plane_count (ℓ : Fin 4) :
    ((((windingPolynomial ℓ).map (Int.castRingHom ℂ)).roots.toFinset).filter
      (fun z => 0 ≤ z.re)).card = positiveRootCount ℓ := by
  have h := zero_tail_closed_half_plane_count ℓ
  rw [scaledSeparatorPolynomial_roots, Multiset.toFinset_map] at h
  rw [show (diskScale : ℂ) = ((diskScale : ℝ) : ℂ) by norm_cast] at h
  rw [closed_half_plane_count_image_pos _ (diskScale : ℝ)
    (by norm_num [diskScale])] at h
  exact h

end
end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleHomotopyCount
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.mem_countingDivisorPoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Root-count transport along the tail homotopy

Only the explicit published Rouché input is conditional. Compactness gives
local Rouché comparison and connectedness gives equality of endpoint counts.
-/

open Set Filter Topology

namespace DefocusingNLS

theorem rectangleZeroCount_homotopy (hR : RectangleRouche) (V : ℝ) (hV : 0 < V)
    (F : ℝ → ℂ → ℂ)
    (ha : ∀ a ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (F a) (closedCountingRectangle V))
    (hc : ∀ a ∈ Icc (0 : ℝ) 1, ∀ z ∈ countingRectangleBoundary V,
      ContinuousAt (fun x : ℝ × ℂ => F x.1 x.2) (a, z))
    (hn : ∀ a ∈ Icc (0 : ℝ) 1, ∀ z ∈ countingRectangleBoundary V, F a z ≠ 0) :
    rectangleZeroCount V (F 0) = rectangleZeroCount V (F 1) := by
  let G : Icc (0 : ℝ) 1 → ℕ∞ := fun a => rectangleZeroCount V (F a.1)
  have hG : IsLocallyConstant G := by
    apply (IsLocallyConstant.iff_eventually_eq G).mpr
    intro a
    have he : ∀ᶠ b : Icc (0 : ℝ) 1 in 𝓝 a,
        ∀ z ∈ countingRectangleBoundary V, ‖F b.1 z - F a.1 z‖ < ‖F a.1 z‖ := by
      apply (isCompact_countingRectangleBoundary V).eventually_forall_of_forall_eventually
      intro z hz
      have hj : ContinuousAt
          (fun x : Icc (0 : ℝ) 1 × ℂ => F x.1.1 x.2) (a, z) :=
        ContinuousAt.comp
          (f := fun x : Icc (0 : ℝ) 1 × ℂ => (x.1.1, x.2))
          (g := fun x : ℝ × ℂ => F x.1 x.2) (hc a.1 a.2 z hz)
          ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk continuousAt_snd)
      have hf : ContinuousAt (F a.1) z := (ha a.1 a.2 z hz.1).continuousAt
      have hd : ContinuousAt
          (fun x : Icc (0 : ℝ) 1 × ℂ => ‖F x.1.1 x.2 - F a.1 x.2‖) (a, z) :=
        (hj.sub (hf.comp continuousAt_snd)).norm
      have hr : ContinuousAt
          (fun x : Icc (0 : ℝ) 1 × ℂ => ‖F a.1 x.2‖) (a, z) :=
        (hf.comp continuousAt_snd).norm
      have hneg : ‖F a.1 z - F a.1 z‖ - ‖F a.1 z‖ < 0 := by
        simpa using neg_lt_zero.mpr (norm_pos_iff.mpr (hn a.1 a.2 z hz))
      have hev := (hd.sub hr).eventually (eventually_lt_nhds hneg)
      exact hev.mono fun x hx => sub_lt_zero.mp hx
    filter_upwards [he] with b hb
    exact (hR V hV (F a.1) (F b.1) (ha a.1 a.2) (ha b.1 b.2) hb).symm
  exact hG.apply_eq_of_preconnectedSpace ⟨0, by constructor <;> norm_num⟩
    ⟨1, by constructor <;> norm_num⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowUniformGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.slowLaguerreB_zero _root_.OAI.DefocusingNLS.slowLaguerreC_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform spatial growth on compact parameter sets -/

open MeasureTheory

namespace DefocusingNLS

theorem norm_cpow_uniform_lower_bound (x q : ℂ) (δ A : ℝ)
    (hδ : 0 < δ) (hx : δ ≤ ‖x‖) (hA : 0 ≤ A) (hq : ‖q‖ ≤ A) :
    ‖x ^ (-q)‖ ≤ Real.exp (Real.pi * A) * (1 + δ ^ (-A)) * (1 + ‖x‖) ^ A := by
  have hxpos : 0 < ‖x‖ := hδ.trans_le hx
  have hqa : -A ≤ q.re ∧ q.re ≤ A := by
    have h := (Complex.abs_re_le_norm q).trans hq
    exact abs_le.mp h
  have hp : ‖x‖ ^ (-q.re) ≤ (1 + δ ^ (-A)) * (1 + ‖x‖) ^ A := by
    rcases le_total 1 ‖x‖ with hn | hn
    · have h₁ := Real.rpow_le_rpow_of_exponent_le hn (show -q.re ≤ A by linarith)
      have h₂ := Real.rpow_le_rpow (norm_nonneg x) (by linarith : ‖x‖ ≤ 1 + ‖x‖) hA
      exact (h₁.trans h₂).trans (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_right (Real.rpow_nonneg hδ.le _)))
    · have h₁ := Real.rpow_le_rpow_of_exponent_ge hxpos hn (show -A ≤ -q.re by linarith)
      have h₂ := Real.rpow_le_rpow_of_nonpos hδ hx (neg_nonpos.mpr hA)
      have h₃ : 1 ≤ (1 + ‖x‖) ^ A := Real.one_le_rpow (by linarith [norm_nonneg x]) hA
      calc
        _ ≤ δ ^ (-A) := h₁.trans h₂
        _ ≤ 1 + δ ^ (-A) := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h₃
  have hi : -(x.arg * (-q).im) ≤ Real.pi * A := by
    calc
      _ ≤ |x.arg * (-q).im| := neg_le_abs _
      _ = |x.arg| * |q.im| := by simp only [Complex.neg_im, abs_mul, abs_neg]
      _ ≤ Real.pi * A := mul_le_mul (Complex.abs_arg_le_pi x)
        ((Complex.abs_im_le_norm q).trans hq) (abs_nonneg _) Real.pi_pos.le
  calc
    _ ≤ ‖x‖ ^ (-q.re) * Real.exp (-(x.arg * (-q).im)) := by
      simpa only [Complex.neg_re, div_eq_mul_inv, ← Real.exp_neg] using Complex.norm_cpow_le x (-q)
    _ ≤ ((1 + δ ^ (-A)) * (1 + ‖x‖) ^ A) * Real.exp (Real.pi * A) :=
      mul_le_mul hp (Real.exp_le_exp.mpr hi) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem integrable_slowParameterMajorant (a b M : ℝ)
    (ha : -1 < a) (hab : a ≤ b) (hM : 0 ≤ M) :
    IntegrableOn (slowParameterMajorant a b M) (Set.Ioi 0) := by
  exact (((integrable_exp_neg_mul_rpow a ha).add
    (integrable_exp_neg_mul_rpow b (ha.trans_le hab))).add
      (integrable_exp_neg_mul_rpow (a + (M + 1)) (by linarith))).add
        (integrable_exp_neg_mul_rpow (b + (M + 1)) (by linarith))

theorem regularizedSlowKernel_uniform_spatial_bound (q : ℂ) (m : ℕ) (x : ℂ)
    (a b M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ) (hqa : a ≤ q.re) (hqb : q.re ≤ b)
    (hqm : ‖(m : ℂ) - 1 - q‖ ≤ M) (hx : 0 ≤ x.re) (hxδ : δ ≤ ‖x‖)
    {u : ℝ} (hu : 0 < u) :
    ‖regularizedSlowKernel q m x u‖ ≤
      (M * Real.exp (Real.pi * M) / δ * (1 + δ⁻¹) ^ (M + 1)) *
        slowParameterMajorant a b M u := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hδ.trans_le hxδ).ne'
  apply (regularizedSlowKernel_bounded_parameters q m x a b M hM hqa hqb hqm hx hx0 hu).trans
  change _ ≤ _ * (Real.exp (-u) * u ^ a + Real.exp (-u) * u ^ b +
    Real.exp (-u) * u ^ (a + (M + 1)) + Real.exp (-u) * u ^ (b + (M + 1)))
  gcongr

/-- Bounded parameters and a spatial distance from zero give one polynomial
bound valid on the whole closed right half-plane. -/
theorem exists_regularizedSlowSolution_uniform_bound (m : ℕ) (a b M δ A G : ℝ)
    (ha : -1 < a) (hab : a ≤ b) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hA : 0 ≤ A) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q x : ℂ,
      a ≤ q.re → q.re ≤ b → ‖(m : ℂ) - 1 - q‖ ≤ M → ‖q‖ ≤ A →
      ‖(Complex.Gamma q)⁻¹‖ ≤ G → 0 ≤ x.re → δ ≤ ‖x‖ →
        ‖regularizedSlowSolution q m x‖ ≤ C * (1 + ‖x‖) ^ A := by
  let K := M * Real.exp (Real.pi * M) / δ * (1 + δ⁻¹) ^ (M + 1)
  let I := ‖∫ u : ℝ in Set.Ioi 0, slowParameterMajorant a b M u‖
  have hK : 0 ≤ K := by dsimp [K] <;> positivity
  have hI : 0 ≤ I := norm_nonneg _
  refine ⟨Real.exp (Real.pi * A) * (1 + δ ^ (-A)) * (1 + G * (K * I)), by positivity, ?_⟩
  intro q x hqa hqb hqm hq hγ hx hxδ
  have hi : ‖∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u‖ ≤ K * I := by
    calc
      _ ≤ ∫ u : ℝ in Set.Ioi 0, K * slowParameterMajorant a b M u := by
        apply norm_integral_le_of_norm_le ((integrable_slowParameterMajorant a b M ha hab hM).const_mul K)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact regularizedSlowKernel_uniform_spatial_bound q m x a b M δ hM hδ hqa hqb hqm hx hxδ hu
      _ = K * ∫ u : ℝ in Set.Ioi 0, slowParameterMajorant a b M u := integral_const_mul _ _
      _ ≤ K * I := mul_le_mul_of_nonneg_left (by dsimp only [I]; rw [Real.norm_eq_abs]; exact le_abs_self _) hK
  have hb : ‖1 + (Complex.Gamma q)⁻¹ *
      ∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u‖ ≤ 1 + G * (K * I) := by
    apply (norm_add_le _ _).trans
    rw [norm_one, norm_mul]
    exact add_le_add le_rfl (mul_le_mul hγ hi (norm_nonneg _) hG)
  unfold regularizedSlowSolution
  rw [norm_mul]
  calc
    _ ≤ (Real.exp (Real.pi * A) * (1 + δ ^ (-A)) * (1 + ‖x‖) ^ A) *
        (1 + G * (K * I)) :=
      mul_le_mul (norm_cpow_uniform_lower_bound x q δ A hδ hxδ hA hq) hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowLaguerreParameterBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A common integrable bound for parameter-dependent Laguerre coefficients -/

open MeasureTheory Set Polynomial

namespace DefocusingNLS

theorem exists_slowLaguerre_parameter_majorant (q : ℂ) (m n : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
      ∀ z ∈ Metric.closedBall q (2 * ρ), -1 < z.re ∧
        ∀ t : ℝ, 0 < t →
          ‖laguerreIntegrand (shiftedSlowDerivative 0 z m s) n t‖ ≤ bound t := by
  let ρ : ℝ := (q.re + 1) / 4
  let a : ℝ := q.re - 2 * ρ
  let b : ℝ := q.re + 2 * ρ
  let M : ℝ := ‖(m : ℂ) - 1 - q‖ + 2 * ρ
  let A : ℝ := ‖q‖ + 2 * ρ
  let δ : ℝ := |s.im|
  have hρ : 0 < ρ := by dsimp [ρ] <;> linarith
  have ha : -1 < a := by dsimp [a, ρ] <;> linarith
  have hab : a ≤ b := by dsimp [a, b] <;> linarith
  have hM : 0 ≤ M := by dsimp [M] <;> positivity
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  have hδ : 0 < δ := abs_pos.mpr hsim
  have hparams (z : ℂ) (hz : z ∈ Metric.closedBall q (2 * ρ)) :
      a ≤ z.re ∧ z.re ≤ b ∧ ‖(m : ℂ) - 1 - z‖ ≤ M ∧ ‖z‖ ≤ A := by
    have hn : ‖z - q‖ ≤ 2 * ρ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hu := (Complex.re_le_norm (z - q)).trans hn
    have hl : (q - z).re ≤ 2 * ρ := by
      apply (Complex.re_le_norm (q - z)).trans
      simpa only [norm_sub_rev] using hn
    have hr : ‖(m : ℂ) - 1 - z‖ ≤ ‖(m : ℂ) - 1 - q‖ + ‖z - q‖ := by
      calc
        _ = ‖((m : ℂ) - 1 - q) - (z - q)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have hnq : ‖z‖ ≤ ‖q‖ + ‖z - q‖ := by
      calc
        _ = ‖q + (z - q)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    simp only [Complex.sub_re] at hu hl
    exact ⟨by dsimp [a] <;> linarith, by dsimp [b] <;> linarith,
      by dsimp [M] <;> linarith, by dsimp [A] <;> linarith⟩
  have hγcont : Continuous (fun z : ℂ => (Complex.Gamma z)⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous
  obtain ⟨G, hG⟩ := (isCompact_closedBall q (2 * ρ)).exists_bound_of_continuousOn hγcont.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG q (Metric.mem_closedBall_self (by positivity)))
  obtain ⟨C, hC, hb⟩ := exists_regularizedSlowSolution_uniform_bound m a b M δ A G
    ha hab hM hδ hA hG0
  obtain ⟨N, hN⟩ := exists_nat_gt A
  let P : ℂ[X] := (1 + X) ^ N * laguerrePolynomial n
  let D : ℝ := C * (1 + ‖s‖) ^ A
  refine ⟨ρ, hρ, fun t => D * ‖(Real.exp (-t) : ℂ) * P.eval (t : ℂ)‖,
    (integrableOn_exp_neg_polynomial P).norm.const_mul D, ?_⟩
  intro z hz
  obtain ⟨hza, hzb, hzm, hzA⟩ := hparams z hz
  refine ⟨ha.trans_le hza, ?_⟩
  intro t ht
  have hxδ : δ ≤ ‖(t : ℂ) - s‖ := by
    simpa only [δ, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      Complex.abs_im_le_norm ((t : ℂ) - s)
  have hxre : 0 ≤ ((t : ℂ) - s).re := by simp [hsre, ht.le]
  have hxn : 1 + ‖(t : ℂ) - s‖ ≤ (1 + ‖s‖) * (1 + t) := by
    have h := norm_sub_le (t : ℂ) s
    rw [Complex.norm_of_nonneg ht.le] at h
    nlinarith [norm_nonneg s]
  have hbound : ‖regularizedSlowSolution z m ((t : ℂ) - s)‖ ≤ D * (1 + t) ^ N := by
    calc
      _ ≤ C * (1 + ‖(t : ℂ) - s‖) ^ A := hb z _ hza hzb hzm hzA (hG z hz) hxre hxδ
      _ ≤ C * ((1 + ‖s‖) * (1 + t)) ^ A := by gcongr
      _ = D * (1 + t) ^ A := by rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp [D] <;> ring
      _ ≤ D * (1 + t) ^ N := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [D] <;> positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hN.le
  have hnorm : ‖(1 : ℂ) + (t : ℂ)‖ = 1 + t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg (by linarith)]
  simp only [laguerreIntegrand, shiftedSlowDerivative, iteratedDeriv_zero, laguerreValue,
    P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, norm_mul, norm_pow, hnorm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-t) * ‖regularizedSlowSolution z m ((t : ℂ) - s)‖ *
        ‖(laguerrePolynomial n).eval (t : ℂ)‖ ≤
      Real.exp (-t) * (D * (1 + t) ^ N) * ‖(laguerrePolynomial n).eval (t : ℂ)‖ := by gcongr
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowLaguerreHolomorphy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Parameter holomorphy of the actual Laguerre coefficients -/

open MeasureTheory Filter Topology Set

namespace DefocusingNLS

theorem differentiableAt_laguerreIntegrand_parameter (q : ℂ) (m n : ℕ) (s : ℂ) (t : ℝ)
    (hq : -1 < q.re) (hsre : s.re = 0) (ht : 0 < t) :
    DifferentiableAt ℂ (fun z => laguerreIntegrand (shiftedSlowDerivative 0 z m s) n t) q := by
  have hx : 0 < ((t : ℂ) - s).re := by simpa [hsre] using ht
  have h := differentiableAt_regularizedSlowSolution_parameter_closed q m ((t : ℂ) - s) hq hx.le
    (by intro hz; simp [hz] at hx)
  exact (h.const_mul (Real.exp (-t) : ℂ)).mul_const (laguerreValue n t)

theorem aestronglyMeasurable_slowLaguerreParameterDerivative (q : ℂ) (m n : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    AEStronglyMeasurable (slowLaguerreParameterDerivative q m n s) (volume.restrict (Ioi 0)) := by
  let ε : ℕ → ℂ := fun j => ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)
  have hε : Tendsto ε atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall ?_⟩
    · simpa only [ε, Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · intro j
      change ε j ≠ 0
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  have hmeas (j : ℕ) : AEStronglyMeasurable
      (fun t => (ε j)⁻¹ • (laguerreIntegrand (shiftedSlowDerivative 0 (q + ε j) m s) n t -
        laguerreIntegrand (shiftedSlowDerivative 0 q m s) n t)) (volume.restrict (Ioi 0)) := by
    have hqj : -1 < (q + ε j).re := by
      change -1 < q.re + 1 / ((j : ℝ) + 1)
      have hp : 0 < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    convert! ((integrableOn_laguerreIntegrand_shiftedSlowDerivative 0 n (q + ε j) m s hqj hsre hsim).aestronglyMeasurable.sub
      (integrableOn_laguerreIntegrand_shiftedSlowDerivative 0 n q m s hq hsre hsim).aestronglyMeasurable).const_smul ((ε j)⁻¹) using 1
    all_goals try with_reducible_and_instances rfl
  apply aestronglyMeasurable_of_tendsto_ae atTop hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (differentiableAt_laguerreIntegrand_parameter q m n s t hq hsre ht).hasDerivAt.tendsto_slope_zero.comp hε

theorem differentiableAt_slowLaguerreCoefficient (q : ℂ) (m n : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => slowLaguerreCoefficient z m s n) q := by
  obtain ⟨ρ, hρ, bound, hbound, hb⟩ := exists_slowLaguerre_parameter_majorant q m n s hq hsre hsim
  have hinc (z : ℂ) (hz : z ∈ Metric.ball q ρ) :
      Metric.closedBall z ρ ⊆ Metric.closedBall q (2 * ρ) := by
    intro w hw
    have ht := dist_triangle w z q
    have h₁ := Metric.mem_closedBall.mp hw
    have h₂ := Metric.mem_ball.mp hz
    apply Metric.mem_closedBall.mpr
    linarith
  have hd (t : ℝ) (ht : 0 < t) (z : ℂ) (hz : z ∈ Metric.ball q ρ) :
      ‖slowLaguerreParameterDerivative z m n s t‖ ≤ bound t / ρ := by
    have hf : DifferentiableOn ℂ
        (fun w => laguerreIntegrand (shiftedSlowDerivative 0 w m s) n t)
        (Metric.closedBall q (2 * ρ)) := by
      intro w hw
      exact (differentiableAt_laguerreIntegrand_parameter w m n s t (hb w hw).1 hsre ht).differentiableWithinAt
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
      (hf.diffContOnCl_ball (hinc z hz))
    intro w hw
    exact (hb w (hinc z hz (Metric.sphere_subset_closedBall hw))).2 t ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z t => laguerreIntegrand (shiftedSlowDerivative 0 z m s) n t)
    (F' := fun z t => slowLaguerreParameterDerivative z m n s t)
    (bound := fun t => bound t / ρ) (Metric.ball_mem_nhds q hρ)
    (by
      filter_upwards [Metric.ball_mem_nhds q hρ] with z hz
      exact (integrableOn_laguerreIntegrand_shiftedSlowDerivative 0 n z m s
        (hb z (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))).1 hsre hsim).aestronglyMeasurable)
    (integrableOn_laguerreIntegrand_shiftedSlowDerivative 0 n q m s hq hsre hsim)
    (aestronglyMeasurable_slowLaguerreParameterDerivative q m n s hq hsre hsim)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      exact hd t ht z hz)
    (hbound.div_const ρ)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      exact (differentiableAt_laguerreIntegrand_parameter z m n s t
        (hb z (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))).1 hsre ht).hasDerivAt)).2.differentiableAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_NormalizedTailHolomorphy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphy of the normalized tail and its disk-valued ratio -/

open Set Polynomial

namespace DefocusingNLS

theorem differentiableAt_slowLaguerreB (q : ℂ) (m n : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => slowLaguerreB z m s n) q := by
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => hsim (by simp [h]))
  have hb := differentiableAt_regularizedSlowSolution_parameter_closed q m (-s) hq
    (by simp [hsre]) hs0
  have hsum : DifferentiableAt ℂ
      (fun z => ∑ j ∈ Finset.range n, slowLaguerreCoefficient z m s j) q :=
    DifferentiableAt.fun_sum fun j _ => differentiableAt_slowLaguerreCoefficient q m j s hq hsre hsim
  convert! hb.sub hsum using 1
  all_goals try with_reducible_and_instances rfl
  funext z
  simp [slowLaguerreB, shiftedSlowDerivative]

theorem differentiableAt_normalizedSlowB (q : ℂ) (m n : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => normalizedSlowB z m s n) q := by
  have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
  have h : DifferentiableAt ℂ (fun z => slowLaguerreCoefficient z (m + 1) s (n - 1)) (q + 1) :=
    differentiableAt_slowLaguerreCoefficient (q + 1) (m + 1) (n - 1) s hq' hsre hsim
  have hs : DifferentiableAt ℂ (fun z : ℂ => z + 1) q := differentiableAt_id.add_const 1
  convert! h.comp q hs using 1
  all_goals try with_reducible_and_instances rfl

theorem differentiableAt_normalizedSlowC (q : ℂ) (m n : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => normalizedSlowC z m s n) q := by
  have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
  exact (differentiableAt_slowLaguerreB (q + 1) (m + 1) n s hq' hsre hsim).comp q
    (differentiableAt_id.add_const 1)

theorem differentiableAt_normalizedMatchingB (q : ℂ) (m K : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => normalizedMatchingB z m s K) q := by
  have hp := ((ascPochhammer ℂ (K - 1)).hasDerivAt (q + 1)).differentiableAt.comp q
    (differentiableAt_id.add_const 1)
  exact (differentiableAt_normalizedSlowB q m K s hq hsre hsim).div hp
    (shiftedPochhammer_ne_zero q (K - 1) hq)

theorem differentiableAt_normalizedMatchingC (q : ℂ) (m K : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => normalizedMatchingC z m s K) q := by
  have hp := ((ascPochhammer ℂ (K - 1)).hasDerivAt (q + 1)).differentiableAt.comp q
    (differentiableAt_id.add_const 1)
  exact (differentiableAt_normalizedSlowC q m K s hq hsre hsim).div hp
    (shiftedPochhammer_ne_zero q (K - 1) hq)

theorem analyticOnNhd_normalizedMatchingB (m K : ℕ) (s : ℂ)
    (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    AnalyticOnNhd ℂ (fun q => normalizedMatchingB q m s K) {q : ℂ | -1 < q.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro q hq
  exact (differentiableAt_normalizedMatchingB q m K s hq hsre hsim).differentiableWithinAt

theorem analyticOnNhd_normalizedMatchingC (m K : ℕ) (s : ℂ)
    (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    AnalyticOnNhd ℂ (fun q => normalizedMatchingC q m s K) {q : ℂ | -1 < q.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro q hq
  exact (differentiableAt_normalizedMatchingC q m K s hq hsre hsim).differentiableWithinAt

/-- Holomorphy includes the boundary of the counting half-plane and q=0. -/
theorem analyticAt_slowTailRatio (q : ℂ) (ℓ K : ℕ) (s : ℂ)
    (hK : 3 ≤ K) (hq : -(1 / 32 : ℝ) ≤ q.re - (ℓ : ℝ) / 2)
    (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    AnalyticAt ℂ (fun z => slowTailRatio z (ℓ + 6) K s) q := by
  have hq' : -1 < q.re := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hC := (normalizedMatching_tail_disk (q.re - (ℓ : ℝ) / 2) ℓ K q s hq hK
    (by ring) hsre hsim).1
  exact ((analyticOnNhd_normalizedMatchingB (ℓ + 6) K s hsre hsim) q hq').div
    ((analyticOnNhd_normalizedMatchingC (ℓ + 6) K s hsre hsim) q hq') hC

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingHomotopy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphic matching columns along the straight tail homotopy -/

open Matrix

namespace DefocusingNLS

theorem analyticAt_backwardMatrix_entry (M s q : ℂ) (n : ℕ) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => backwardMatrix M s (z + n) i j) q := by
  fin_cases i <;> fin_cases j
  · change AnalyticAt ℂ (fun z : ℂ => z + n - M - s) q
    exact ((analyticAt_id.add analyticAt_const).sub analyticAt_const).sub analyticAt_const
  · change AnalyticAt ℂ (fun _ : ℂ => -s) q
    exact analyticAt_const
  · change AnalyticAt ℂ (fun z : ℂ => z + n) q
    exact analyticAt_id.add analyticAt_const
  · change AnalyticAt ℂ (fun z : ℂ => z + n) q
    exact analyticAt_id.add analyticAt_const

theorem analyticAt_backwardProduct_entry (M s q : ℂ) (K : ℕ) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => backwardProduct M s z K i j) q := by
  induction K generalizing i j with
  | zero =>
      change AnalyticAt ℂ (fun _ : ℂ => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) q
      exact analyticAt_const
  | succ K ih =>
      simp only [backwardProduct, Matrix.mul_apply, Fin.sum_univ_two]
      exact ((ih i 0).mul (analyticAt_backwardMatrix_entry M s q K 0 j)).add
        ((ih i 1).mul (analyticAt_backwardMatrix_entry M s q K 1 j))

theorem analyticAt_matchingHomotopyColumn (ℓ K : ℕ) (s q : ℂ) (ρ : ℝ)
    (hK : 3 ≤ K) (hq : -(1 / 32 : ℝ) ≤ q.re - (ℓ : ℝ) / 2)
    (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    AnalyticAt ℂ (matchingHomotopyColumn (ℓ + 5) K s ρ) q := by
  have hr := analyticAt_slowTailRatio q ℓ K s hK hq hsre hsim
  apply AnalyticAt.pi
  intro i
  have he : ℓ + 5 + 1 = ℓ + 6 := by omega
  convert ((analyticAt_backwardProduct_entry (ℓ + 5) s q K i 0).mul
    ((show AnalyticAt ℂ (fun _ : ℂ => (ρ : ℂ)) q from analyticAt_const).mul hr)).add (analyticAt_backwardProduct_entry (ℓ + 5) s q K i 1) using 1
  all_goals try with_reducible_and_instances rfl
  funext z
  simp [matchingHomotopyColumn, he, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matchingHomotopyColumn_zero (M K : ℕ) (s q : ℂ) :
    matchingHomotopyColumn M K s 0 q = backwardProduct M s q K *ᵥ ![0, 1] := by
  simp [matchingHomotopyColumn]

/-- The scalar identifying the endpoint with the actual column is holomorphic
and nonzero throughout the counting half-plane, including q=0. -/
theorem analyticAt_matchingTailScalar (ℓ K : ℕ) (s q : ℂ)
    (hK : 3 ≤ K) (hq : -(1 / 32 : ℝ) ≤ q.re - (ℓ : ℝ) / 2)
    (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    AnalyticAt ℂ (fun z => (normalizedMatchingC z (ℓ + 6) s K)⁻¹) q ∧
      (normalizedMatchingC q (ℓ + 6) s K)⁻¹ ≠ 0 := by
  have hq' : -1 < q.re := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hC := (normalizedMatching_tail_disk (q.re - (ℓ : ℝ) / 2) ℓ K q s hq hK
    (by ring) hsre hsim).1
  exact ⟨((analyticOnNhd_normalizedMatchingC (ℓ + 6) K s hsre hsim) q hq').inv hC,
    inv_ne_zero hC⟩

theorem matchingColumnDeterminant_smul (a b : ℂ) (u v : Fin 2 → ℂ) :
    matchingColumnDeterminant (a • u) (b • v) = a * b * matchingColumnDeterminant u v := by
  simp only [matchingColumnDeterminant, Pi.smul_apply, smul_eq_mul]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A finite-dimensional criterion excluding matching zeros

Positivity of the sum of forward cone forms excludes two dependent nonzero
matching columns with nonpositive individual forms.
-/

open Matrix

namespace DefocusingNLS

theorem matchingColumnDeterminant_eq_zero_imp_smul (u v : Fin 2 → ℂ)
    (hu : u ≠ 0) (hdet : matchingColumnDeterminant u v = 0) :
    ∃ a : ℂ, v = a • u := by
  change u 0 * v 1 - u 1 * v 0 = 0 at hdet
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro hz
      apply hu
      ext i
      fin_cases i <;> simp [h₀, hz]
    have hv₀ : v 0 = 0 := by
      rw [h₀, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left h₁
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i <;> simp [h₀, hv₀, h₁]
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · simp [h₀]
    · change v 1 = (v 0 / u 0) * u 1
      field_simp [h₀]
      linear_combination hdet

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHomotopyHolomorphy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphy in the actual spectral variable -/

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn spectralHomotopyDeterminant

theorem analyticAt_spectralQ (ell : ℕ) (h b : ℝ) (z : ℂ) :
    AnalyticAt ℂ (spectralQ ell h b) z := by
  unfold spectralQ
  fun_prop

theorem spectralQ_re (ell : ℕ) (h b : ℝ) (z : ℂ) :
    (spectralQ ell h b z).re = z.re + (ell : ℝ) / 2 := by simp [spectralQ]

theorem analyticAt_spectralHomotopyColumn (ell : ℕ) (h b Z ρ : ℝ) (z : ℂ)
    (hh : h ≠ 0) (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    AnalyticAt ℂ (fun w => matchingHomotopyColumn (ell + 5) 8
      ((h : ℂ) * Complex.I * Z) ρ (spectralQ ell h b w)) z := by
  have hs : ((h : ℂ) * Complex.I * Z).re = 0 := by simp
  have hsim : ((h : ℂ) * Complex.I * Z).im ≠ 0 := by simpa using mul_ne_zero hh hZ
  have hq : -(1 / 32 : ℝ) ≤ (spectralQ ell h b z).re - (ell : ℝ) / 2 := by
    rw [spectralQ_re]
    linarith
  exact (analyticAt_matchingHomotopyColumn ell 8 ((h : ℂ) * Complex.I * Z)
    (spectralQ ell h b z) ρ (by decide) hq hs hsim).comp (analyticAt_spectralQ ell h b z)

/-- Every member of the tail homotopy is holomorphic on a neighborhood of the
closed counting half-plane. -/
theorem analyticAt_spectralHomotopyDeterminant (ell : ℕ) (b Z ρ : ℝ) (z : ℂ)
    (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    AnalyticAt ℂ (spectralHomotopyDeterminant ell b Z ρ) z := by
  have hp := analyticAt_spectralHomotopyColumn ell 1 b Z ρ z (by norm_num) hZ hz
  have hm := analyticAt_spectralHomotopyColumn ell (-1) b Z ρ z (by norm_num) hZ hz
  have hp₀ := (analyticAt_pi_iff.mp hp) 0
  have hp₁ := (analyticAt_pi_iff.mp hp) 1
  have hm₀ := (analyticAt_pi_iff.mp hm) 0
  have hm₁ := (analyticAt_pi_iff.mp hm) 1
  have hd := (hp₀.mul hm₁).sub (hp₁.mul hm₀)
  unfold spectralHomotopyDeterminant
  convert! hd using 1
  all_goals try with_reducible_and_instances rfl
  funext w
  simp only [matchingColumnDeterminant, Pi.mul_apply, Pi.sub_apply,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHomotopyContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint continuity in the tail homotopy and spectral parameters -/

open Matrix

namespace DefocusingNLS

attribute [local irreducible] slowTailRatio backwardProduct

theorem continuousAt_joint_matchingHomotopyColumn (ell : ℕ) (s q : ℂ) (ρ : ℝ)
    (hq : -(1 / 32 : ℝ) ≤ q.re - (ell : ℝ) / 2)
    (hs : s.re = 0) (hi : s.im ≠ 0) :
    ContinuousAt (fun x : ℝ × ℂ => matchingHomotopyColumn (ell + 5) 8 s x.1 x.2) (ρ, q) := by
  have hr := (analyticAt_slowTailRatio q ell 8 s (by decide) hq hs hi).continuousAt.comp
    (continuous_snd.continuousAt : ContinuousAt (fun x : ℝ × ℂ => x.2) (ρ, q))
  have hP (i j : Fin 2) :=
    (analyticAt_backwardProduct_entry (ell + 5) s q 8 i j).continuousAt.comp
      (continuous_snd.continuousAt : ContinuousAt (fun x : ℝ × ℂ => x.2) (ρ, q))
  apply continuousAt_pi.mpr
  intro i
  simp only [matchingHomotopyColumn, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have he : ell + 5 + 1 = ell + 6 := by omega
  rw [he]
  have hc := ((hP i 0).mul
    ((Complex.continuous_ofReal.comp continuous_fst).continuousAt.mul hr)).add
      ((hP i 1).mul (show ContinuousAt (fun _ : ℝ × ℂ => (1 : ℂ)) (ρ, q) from
        continuousAt_const))
  convert! hc using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Nat.cast_add, Nat.cast_ofNat]

theorem continuousAt_joint_spectralHomotopyColumn (ell : ℕ) (h b Z ρ : ℝ) (z : ℂ)
    (hh : h ≠ 0) (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    ContinuousAt (fun x : ℝ × ℂ => matchingHomotopyColumn (ell + 5) 8
      ((h : ℂ) * Complex.I * Z) x.1 (spectralQ ell h b x.2)) (ρ, z) := by
  have hq : -(1 / 32 : ℝ) ≤ (spectralQ ell h b z).re - (ell : ℝ) / 2 := by
    rw [spectralQ_re]
    linarith
  have hj := continuousAt_joint_matchingHomotopyColumn ell ((h : ℂ) * Complex.I * Z)
    (spectralQ ell h b z) ρ hq (by simp) (by simpa using mul_ne_zero hh hZ)
  have hc : ContinuousAt (fun x : ℝ × ℂ => (x.1, spectralQ ell h b x.2)) (ρ, z) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd)
      (g := spectralQ ell h b) (analyticAt_spectralQ ell h b z).continuousAt continuousAt_snd)
  exact ContinuousAt.comp
    (f := fun x : ℝ × ℂ => (x.1, spectralQ ell h b x.2))
    (g := fun x : ℝ × ℂ => matchingHomotopyColumn (ell + 5) 8
      ((h : ℂ) * Complex.I * Z) x.1 x.2) hj hc

theorem continuousAt_joint_spectralHomotopyDeterminant (ell : ℕ) (b Z ρ : ℝ) (z : ℂ)
    (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    ContinuousAt (fun x : ℝ × ℂ => spectralHomotopyDeterminant ell b Z x.1 x.2) (ρ, z) := by
  have hp := continuousAt_joint_spectralHomotopyColumn ell 1 b Z ρ z (by norm_num) hZ hz
  have hm := continuousAt_joint_spectralHomotopyColumn ell (-1) b Z ρ z (by norm_num) hZ hz
  have h := ((continuousAt_pi.mp hp 0).mul (continuousAt_pi.mp hm 1)).sub
    ((continuousAt_pi.mp hp 1).mul (continuousAt_pi.mp hm 0))
  unfold spectralHomotopyDeterminant
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  simp only [matchingColumnDeterminant, Pi.mul_apply, Pi.sub_apply,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEndpointMultiplicity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outgoing normalization preserves zero multiplicities -/

open Filter Topology

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn normalizedMatchingC slowBoundaryColumn

theorem analyticAt_matchingColumnDeterminant {u v : ℂ → Fin 2 → ℂ} {z : ℂ}
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => matchingColumnDeterminant (u w) (v w)) z := by
  have h := (((analyticAt_pi_iff.mp hu) 0).mul ((analyticAt_pi_iff.mp hv) 1)).sub
    (((analyticAt_pi_iff.mp hu) 1).mul ((analyticAt_pi_iff.mp hv) 0))
  convert! h using 1
  all_goals try with_reducible_and_instances rfl

theorem spectralTailNormalization_analytic_ne_zero (ell : ℕ) (h b Z : ℝ) (z : ℂ)
    (hh : h ≠ 0) (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    AnalyticAt ℂ (spectralTailNormalization ell h b Z) z ∧
      spectralTailNormalization ell h b Z z ≠ 0 := by
  have hq : -(1 / 32 : ℝ) ≤ (spectralQ ell h b z).re - (ell : ℝ) / 2 := by
    rw [spectralQ_re]
    linarith
  have h := analyticAt_matchingTailScalar ell 8 ((h : ℂ) * Complex.I * Z)
    (spectralQ ell h b z) (by decide) hq (by simp) (by simpa using mul_ne_zero hh hZ)
  exact ⟨h.1.comp (analyticAt_spectralQ ell _ b z), h.2⟩

theorem analyticAt_spectralSlowColumn (ell : ℕ) (h b Z : ℝ) (z : ℂ)
    (hh : h ≠ 0) (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    AnalyticAt ℂ (fun w => slowBoundaryColumn (spectralQ ell h b w) (ell + 6)
      ((h : ℂ) * Complex.I * Z)) z := by
  have hq : -1 < (spectralQ ell h b z).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  exact ((analyticOnNhd_slowBoundaryColumn (ell + 6) ((h : ℂ) * Complex.I * Z)
    (by simp) (by simpa using mul_ne_zero hh hZ)) _ hq).comp
      (analyticAt_spectralQ ell h b z)

theorem analyticAt_spectralSlowDeterminant (ell : ℕ) (b Z : ℝ) (z : ℂ)
    (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    AnalyticAt ℂ (spectralSlowDeterminant ell b Z) z := by
  have hp := analyticAt_spectralSlowColumn ell 1 b Z z (by norm_num) hZ hz
  have hm := analyticAt_spectralSlowColumn ell (-1) b Z z (by norm_num) hZ hz
  have hd := analyticAt_matchingColumnDeterminant hp hm
  unfold spectralSlowDeterminant
  simpa only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul] using hd

theorem spectralHomotopy_endpoint_factor (ell : ℕ) (b Z : ℝ) (z : ℂ)
    (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    spectralHomotopyDeterminant ell b Z 1 z =
      (spectralTailNormalization ell 1 b Z z * spectralTailNormalization ell (-1) b Z z) *
        spectralSlowDeterminant ell b Z z := by
  have he : ell + 5 + 1 = ell + 6 := by omega
  have hq (h : ℝ) : -1 < (spectralQ ell h b z).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have hp : normalizedMatchingC (spectralQ ell 1 b z) (ell + 6)
      ((1 : ℂ) * Complex.I * Z) 8 ≠ 0 := by
    intro h
    have hn := (spectralTailNormalization_analytic_ne_zero ell 1 b Z z
      (by norm_num) hZ hz).2
    exact hn (by simp only [spectralTailNormalization, Complex.ofReal_one, h, inv_zero])
  have hm : normalizedMatchingC (spectralQ ell (-1) b z) (ell + 6)
      ((-1 : ℂ) * Complex.I * Z) 8 ≠ 0 := by
    intro h
    have hn := (spectralTailNormalization_analytic_ne_zero ell (-1) b Z z
      (by norm_num) hZ hz).2
    exact hn (by simp only [spectralTailNormalization, Complex.ofReal_neg,
      Complex.ofReal_one, h, inv_zero])
  simp only [one_mul, neg_one_mul] at hp hm
  unfold spectralHomotopyDeterminant
  rw [matchingHomotopyColumn_one (ell + 5) 8 (Complex.I * Z)
    (spectralQ ell 1 b z) (by decide) (hq 1) (by simp) (by simpa using hZ)
    (by simpa only [he] using hp)]
  rw [matchingHomotopyColumn_one (ell + 5) 8 (-Complex.I * Z)
    (spectralQ ell (-1) b z) (by decide) (hq (-1)) (by simp) (by simpa using hZ)
    (by simpa only [he] using hm), matchingColumnDeterminant_smul]
  simp only [spectralSlowDeterminant, spectralTailNormalization, he,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]

theorem analyticOrderAt_spectralHomotopy_endpoint (ell : ℕ) (b Z : ℝ) (z : ℂ)
    (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) < z.re) :
    analyticOrderAt (spectralHomotopyDeterminant ell b Z 1) z =
      analyticOrderAt (spectralSlowDeterminant ell b Z) z := by
  let a : ℂ → ℂ := fun w =>
    spectralTailNormalization ell 1 b Z w * spectralTailNormalization ell (-1) b Z w
  have hp := spectralTailNormalization_analytic_ne_zero ell 1 b Z z (by norm_num) hZ hz.le
  have hm := spectralTailNormalization_analytic_ne_zero ell (-1) b Z z (by norm_num) hZ hz.le
  have ha : AnalyticAt ℂ a z := hp.1.mul hm.1
  have han : a z ≠ 0 := mul_ne_zero hp.2 hm.2
  have hf := analyticAt_spectralSlowDeterminant ell b Z z hZ hz.le
  have he : spectralHomotopyDeterminant ell b Z 1 =ᶠ[𝓝 z]
      a * spectralSlowDeterminant ell b Z := by
    have hre := Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hz)
    filter_upwards [hre] with w hw
    exact spectralHomotopy_endpoint_factor ell b Z w hZ hw.le
  rw [analyticOrderAt_congr he, analyticOrderAt_mul ha hf,
    ha.analyticOrderAt_eq_zero.mpr han, zero_add]

theorem rectangleZeroCount_spectralHomotopy_endpoint (ell : ℕ) (b Z V : ℝ)
    (hZ : Z ≠ 0) :
    rectangleZeroCount V (spectralHomotopyDeterminant ell b Z 1) =
      rectangleZeroCount V (spectralSlowDeterminant ell b Z) := by
  unfold rectangleZeroCount
  apply tsum_congr
  intro z
  exact analyticOrderAt_spectralHomotopy_endpoint ell b Z z hZ z.2.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ZeroTailRecurrenceLink
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The integer zero-tail recurrence is the actual backward matching column -/

open Polynomial Matrix

namespace DefocusingNLS.SeparatorArithmetic

attribute [local irreducible] backwardProduct backwardCoefficients matchingHomotopyColumn

theorem affine_coefficient_eval (ell n : ℕ) (z : ℂ) :
    GaussianInt.toComplex ⟨scale * n + 50000000 * ell - 3125000, -centerB⟩ +
      GaussianInt.toComplex (scale : GaussianInt) * z =
        (100000000 : ℂ) * (zeroTailQ ell z + n) := by
  have hD : GaussianInt.toComplex (scale : GaussianInt) = (100000000 : ℂ) := by
    rw [GaussianInt.toComplex_def]
    norm_num [scale]
  rw [hD]
  change ((⟨scale * n + 50000000 * ell - 3125000, -centerB⟩ : GaussianInt) : ℂ) +
    (100000000 : ℂ) * z = _
  rw [GaussianInt.toComplex_def']
  simp only [scale, centerB, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_neg, zeroTailQ, spectralQ,
    Complex.ofReal_one, one_mul]
  push_cast
  ring

theorem mass_coefficient_eval (ell : ℕ) :
    GaussianInt.toComplex ⟨scale * (ell + 5), centerZ⟩ =
      (100000000 : ℂ) * ((ell + 5 : ℕ) + zeroTailS) := by
  rw [GaussianInt.toComplex_def']
  simp only [scale, centerZ, zeroTailS]
  push_cast
  ring

theorem coupling_coefficient_eval :
    GaussianInt.toComplex ⟨0, centerZ⟩ = (100000000 : ℂ) * zeroTailS := by
  rw [GaussianInt.toComplex_def']
  norm_num [centerZ, zeroTailS]
  ring

theorem evaluatePair_backwardStep (ell n : ℕ)
    (xy : List GaussianInt × List GaussianInt) (z : ℂ) :
    evaluatePair (backwardStep ell n xy) z = (100000000 : ℂ) •
      (backwardMatrix (ell + 5) zeroTailS (zeroTailQ ell z + n) *ᵥ evaluatePair xy z) := by
  have ht := affine_coefficient_eval ell n z
  have hm := mass_coefficient_eval ell
  have hs := coupling_coefficient_eval
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [evaluatePair, Matrix.cons_val_zero, toPolynomial_backwardStep_fst,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, map_C, map_X,
      eval_sub, eval_mul, eval_add, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]
    rw [ht, hm, hs]
    simp [backwardMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · have hi1 : i = 1 := by omega
    subst i
    simp only [evaluatePair, Matrix.cons_val_one, toPolynomial_backwardStep_snd,
      Polynomial.map_mul, Polynomial.map_add, map_C, map_X,
      eval_mul, eval_add, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]
    rw [ht]
    simp [backwardMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

theorem backward_fold_smul (M s q a : ℂ) (ns : List ℕ) (v : Fin 2 → ℂ) :
    ns.foldl (fun w (n : ℕ) => backwardMatrix M s (q + n) *ᵥ w) (a • v) =
      a • ns.foldl (fun w (n : ℕ) => backwardMatrix M s (q + n) *ᵥ w) v := by
  induction ns generalizing v with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.foldl_cons, Matrix.mulVec_smul, ih]

theorem evaluatePair_backwardFold (ell : ℕ) (ns : List ℕ)
    (xy : List GaussianInt × List GaussianInt) (z : ℂ) :
    evaluatePair (ns.foldl (fun v n => backwardStep ell n v) xy) z =
      (100000000 : ℂ) ^ ns.length •
        ns.foldl (fun v (n : ℕ) => backwardMatrix (ell + 5) zeroTailS (zeroTailQ ell z + n) *ᵥ v)
          (evaluatePair xy z) := by
  induction ns generalizing xy with
  | nil => simp
  | cons n ns ih =>
    simp only [List.foldl_cons, List.length_cons, ih, evaluatePair_backwardStep,
      backward_fold_smul, smul_smul, pow_succ]

theorem reverse_range_backwardProduct (M s q : ℂ) (N : ℕ) (v : Fin 2 → ℂ) :
    (List.range N).reverse.foldl (fun w (n : ℕ) => backwardMatrix M s (q + n) *ᵥ w) v =
      backwardProduct M s q N *ᵥ v := by
  induction N generalizing v with
  | zero => simp [backwardProduct]
  | succ N ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.foldl_cons, ih, Matrix.mulVec_mulVec, backwardProduct]

theorem evaluatePair_backwardCoefficients (ell : ℕ) (z : ℂ) :
    evaluatePair (backwardCoefficients ell) z = (100000000 : ℂ) ^ 8 •
      matchingHomotopyColumn (ell + 5) 8 zeroTailS 0 (zeroTailQ ell z) := by
  rw [matchingHomotopyColumn_zero]
  have h := evaluatePair_backwardFold ell (List.range 8).reverse ([], [1]) z
  rw [reverse_range_backwardProduct] at h
  have hn : (List.range 8).reverse = [7, 6, 5, 4, 3, 2, 1, 0] := by decide
  have hi : evaluatePair ([], [1]) z = ![0, 1] := by
    simp [evaluatePair, toPolynomial]
  rw [List.length_reverse, List.length_range, hn, hi] at h
  simpa only [backwardCoefficients, Nat.cast_add, Nat.cast_ofNat] using h

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ZeroTailConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Conjugation of the two zero-tail matching channels -/

open Polynomial Matrix

namespace DefocusingNLS.SeparatorArithmetic

attribute [local irreducible] backwardProduct backwardCoefficients toPolynomial windingPolynomial matchingHomotopyColumn

theorem backwardProduct_conjugate (M : ℝ) (s q : ℂ) (N : ℕ) (i j : Fin 2) :
    star (backwardProduct (M : ℂ) s q N i j) =
      backwardProduct (M : ℂ) (star s) (star q) N i j := by
  induction N generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [backwardProduct]
  | succ N ih =>
    simp only [backwardProduct, Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul, ih]
    have hs (a b : Fin 2) : star (backwardMatrix (M : ℂ) s (q + N) a b) =
        backwardMatrix (M : ℂ) (star s) (star q + N) a b := by
      fin_cases a <;> fin_cases b <;> simp [backwardMatrix]
    rw [hs, hs]
    ring

theorem zeroTailQ_conjugate (ell : ℕ) (z : ℂ) :
    star (zeroTailQ ell (star z)) =
      spectralQ ell (-1) (33477607 / 100000000) (z - 1 / 32) := by
  apply Complex.ext <;>
    simp [zeroTailQ, spectralQ, Complex.mul_re, Complex.mul_im]

theorem zeroTailS_conjugate : star zeroTailS = -zeroTailS := by
  simp [zeroTailS]

theorem evaluate_conjugate_polynomial (p : Polynomial ℂ) (z : ℂ) :
    (p.map (starRingEnd ℂ)).eval z = star (p.eval (star z)) := by
  simpa only [starRingEnd_apply, star_star] using
    (Polynomial.eval_map_apply (p := p) (starRingEnd ℂ) (star z))

theorem evaluatePair_conjugate (ell : ℕ) (z : ℂ) (i : Fin 2) :
    star (evaluatePair (backwardCoefficients ell) (star z) i) =
      (100000000 : ℂ) ^ 8 *
        matchingHomotopyColumn (ell + 5) 8 (-zeroTailS) 0
          (spectralQ ell (-1) (33477607 / 100000000) (z - 1 / 32)) i := by
  rw [evaluatePair_backwardCoefficients, Pi.smul_apply, smul_eq_mul, star_mul]
  simp only [star_pow, star_ofNat]
  rw [matchingHomotopyColumn_zero, matchingHomotopyColumn_zero]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add]
  have h := backwardProduct_conjugate (ell + 5 : ℕ) zeroTailS (zeroTailQ ell (star z)) 8 i 1
  simp only [Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_ofNat] at h ⊢
  rw [h, zeroTailQ_conjugate, zeroTailS_conjugate]
  ring

/-- The imaginary-part coefficients encode the full determinant polynomial,
not merely its values on the real axis. -/
theorem windingPolynomial_complex_identity (ell : ℕ) :
    C (2 * Complex.I) * (windingPolynomial ell).map (Int.castRingHom ℂ) =
      (toPolynomial (backwardCoefficients ell).1 *
        (toPolynomial (backwardCoefficients ell).2).map (starRingEnd GaussianInt)).map
          GaussianInt.toComplex -
      ((toPolynomial (backwardCoefficients ell).1 *
        (toPolynomial (backwardCoefficients ell).2).map (starRingEnd GaussianInt)).map
          GaussianInt.toComplex).map (starRingEnd ℂ) := by
  ext n
  simp only [coeff_C_mul, coeff_map, coeff_sub, coeff_windingPolynomial, windingCoefficient_eq,
    starRingEnd_apply]
  generalize (toPolynomial (backwardCoefficients ell).1 *
    (toPolynomial (backwardCoefficients ell).2).map (starRingEnd GaussianInt)).coeff n = a
  change (2 * Complex.I) * (a.im : ℂ) = (a : ℂ) - star (a : ℂ)
  rw [GaussianInt.toComplex_def₂]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re,
      Complex.star_def, Complex.conj_re, Complex.intCast_re, Complex.intCast_im]
    norm_num
  · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_im,
      Complex.star_def, Complex.conj_im, Complex.intCast_re, Complex.intCast_im]
    (norm_num <;> ring)

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ZeroTailDeterminantPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact polynomial identity for the zero-tail determinant -/

open Polynomial Matrix

namespace DefocusingNLS.SeparatorArithmetic

attribute [local irreducible] backwardCoefficients toPolynomial matchingHomotopyColumn

theorem map_gaussian_conjugate (p : Polynomial GaussianInt) :
    (p.map (starRingEnd GaussianInt)).map GaussianInt.toComplex =
      (p.map GaussianInt.toComplex).map (starRingEnd ℂ) := by
  ext n
  simp only [coeff_map, starRingEnd_apply]
  exact GaussianInt.toComplex_star (p.coeff n)

/-- The central certificate polynomial is exactly the entire zero-tail matching
determinant, with its documented spectral translation and integer scaling. -/
theorem windingPolynomial_eval_zeroTailDeterminant (ell : ℕ) (z : ℂ) :
    (2 * Complex.I) * ((windingPolynomial ell).map (Int.castRingHom ℂ)).eval z =
      (100000000 : ℂ) ^ 16 * spectralHomotopyDeterminant ell
        (33477607 / 100000000) (270506819 / 100000000) 0 (z - 1 / 32) := by
  let X := (toPolynomial (backwardCoefficients ell).1).map GaussianInt.toComplex
  let Y := (toPolynomial (backwardCoefficients ell).2).map GaussianInt.toComplex
  have hm : (toPolynomial (backwardCoefficients ell).1 *
      (toPolynomial (backwardCoefficients ell).2).map (starRingEnd GaussianInt)).map
        GaussianInt.toComplex = X * Y.map (starRingEnd ℂ) := by
    rw [Polynomial.map_mul, map_gaussian_conjugate]
  have h := congrArg (fun p : Polynomial ℂ => p.eval z)
    (windingPolynomial_complex_identity ell)
  rw [hm] at h
  simp only [eval_mul, eval_C, eval_sub, evaluate_conjugate_polynomial,
    star_mul, star_star] at h
  have hp0 : X.eval z = (100000000 : ℂ) ^ 8 *
      matchingHomotopyColumn (ell + 5) 8 zeroTailS 0 (zeroTailQ ell z) 0 := by
    simpa only [X, evaluatePair, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] using
      congrFun (evaluatePair_backwardCoefficients ell z) 0
  have hp1 : Y.eval z = (100000000 : ℂ) ^ 8 *
      matchingHomotopyColumn (ell + 5) 8 zeroTailS 0 (zeroTailQ ell z) 1 := by
    simpa only [Y, evaluatePair, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] using
      congrFun (evaluatePair_backwardCoefficients ell z) 1
  have hm0 : star (X.eval (star z)) = (100000000 : ℂ) ^ 8 *
      matchingHomotopyColumn (ell + 5) 8 (-zeroTailS) 0
        (spectralQ ell (-1) (33477607 / 100000000) (z - 1 / 32)) 0 := by
    simpa only [X, evaluatePair, Matrix.cons_val_zero] using evaluatePair_conjugate ell z 0
  have hm1 : star (Y.eval (star z)) = (100000000 : ℂ) ^ 8 *
      matchingHomotopyColumn (ell + 5) 8 (-zeroTailS) 0
        (spectralQ ell (-1) (33477607 / 100000000) (z - 1 / 32)) 1 := by
    simpa only [Y, evaluatePair, Matrix.cons_val_one, Matrix.cons_val_zero] using evaluatePair_conjugate ell z 1
  rw [hp0, hp1, hm0, hm1] at h
  rw [h]
  simp only [spectralHomotopyDeterminant, matchingColumnDeterminant, zeroTailQ, zeroTailS,
    Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul]
  ring

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ZeroTailPolynomialRoots
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Simplicity and axis exclusion for the unscaled certificate polynomial -/

open Polynomial

namespace DefocusingNLS.SeparatorArithmetic

attribute [local irreducible] scaledSeparatorPolynomial windingPolynomial

theorem windingPolynomial_complex_ne_zero (ell : Fin 4) :
    (windingPolynomial ell).map (Int.castRingHom ℂ) ≠ 0 := by
  intro h
  apply scaledSeparatorPolynomial_complex_ne_zero ell
  rw [scaledSeparatorPolynomial_identity, h, zero_comp, mul_zero]

theorem scaledSeparatorPolynomial_roots_nodup (ell : Fin 4) :
    ((scaledSeparatorPolynomial ell).map GaussianInt.toComplex).roots.Nodup := by
  obtain ⟨z, _, _, hz⟩ := roots_of_fifteen_disks
    ((scaledSeparatorPolynomial ell).map GaussianInt.toComplex)
    (scaledSeparatorPolynomial_complex_ne_zero ell)
    (natDegree_map_le.trans (scaledSeparatorPolynomial_degree ell))
    (fun j => (diskCenters ell j : ℂ)) 100
    (complex_disk_centers_separated ell) (root_in_certified_disk ell)
  rw [hz]
  exact Finset.nodup _

theorem windingPolynomial_roots_nodup (ell : Fin 4) :
    ((windingPolynomial ell).map (Int.castRingHom ℂ)).roots.Nodup := by
  have h := scaledSeparatorPolynomial_roots_nodup ell
  rw [scaledSeparatorPolynomial_roots] at h
  exact Multiset.Nodup.of_map _ h

theorem windingPolynomial_no_axis_root (ell : Fin 4) {z : ℂ}
    (hz : ((windingPolynomial ell).map (Int.castRingHom ℂ)).IsRoot z) : z.re ≠ 0 := by
  have hscaled : ((scaledSeparatorPolynomial ell).map GaussianInt.toComplex).IsRoot
      ((diskScale : ℂ) * z) := by
    rw [Polynomial.IsRoot, scaledSeparatorPolynomial_identity]
    simp only [eval_mul, eval_C, eval_comp, eval_X]
    rw [inv_mul_cancel_left₀ (by norm_num [diskScale]), hz.eq_zero, mul_zero]
  have hn := zero_tail_no_axis_zero ell hscaled
  intro h
  apply hn
  simp [Complex.mul_re, h]

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ZeroTailAnalyticCount
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Analytic zero counts for the central zero-tail determinant -/

open Polynomial
open scoped Classical

namespace DefocusingNLS

theorem analyticOrderAt_const_mul (c : ℂ) (hc : c ≠ 0) (f : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) :
    analyticOrderAt (fun w => c * f w) z = analyticOrderAt f z := by
  have h := analyticOrderAt_mul (f := fun _ : ℂ => c) (g := f) analyticAt_const hf
  have hcz : analyticOrderAt (fun _ : ℂ => c) z = 0 :=
    (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => c) z).analyticOrderAt_eq_zero.mpr hc
  rw [hcz, zero_add] at h
  convert! h using 1
  all_goals try with_reducible_and_instances rfl

namespace SeparatorArithmetic

attribute [local irreducible] spectralHomotopyDeterminant windingPolynomial

theorem central_zeroTail_order (ell : ℕ) (z : ℂ) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    analyticOrderAt
      (spectralHomotopyDeterminant ell (33477607 / 100000000) (270506819 / 100000000) 0) z =
    analyticOrderAt (fun w => ((windingPolynomial ell).map (Int.castRingHom ℂ)).eval
      (w + 1 / 32)) z := by
  let p := (windingPolynomial ell).map (Int.castRingHom ℂ)
  let f := spectralHomotopyDeterminant ell (33477607 / 100000000) (270506819 / 100000000) 0
  have he : (fun w : ℂ => (2 * Complex.I) * p.eval (w + 1 / 32)) =
      (fun w => (100000000 : ℂ) ^ 16 * f w) := by
    funext w
    simpa only [add_sub_cancel_right] using
      windingPolynomial_eval_zeroTailDeterminant ell (w + 1 / 32)
  have hp : AnalyticAt ℂ (fun w => p.eval (w + 1 / 32)) z :=
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p) _ (Set.mem_univ _)).comp
      (analyticAt_id.add analyticAt_const)
  have hf : AnalyticAt ℂ f z :=
    analyticAt_spectralHomotopyDeterminant ell _ _ 0 z (by norm_num) hz
  have h := congrArg (fun g : ℂ → ℂ => analyticOrderAt g z) he
  rw [analyticOrderAt_const_mul _ (by norm_num) _ z hp,
    analyticOrderAt_const_mul _ (by norm_num) _ z hf] at h
  exact h.symm

theorem central_zeroTail_rectangle_count (ell : Fin 4) (V : ℝ) :
    rectangleZeroCount V
      (spectralHomotopyDeterminant ell (33477607 / 100000000) (270506819 / 100000000) 0) =
    ((((windingPolynomial ell).map (Int.castRingHom ℂ)).roots.toFinset.filter
      (fun w => w - 1 / 32 ∈ countingRectangle V)).card : ℕ∞) := by
  rw [← rectangleZeroCount_polynomial_translate _ (windingPolynomial_complex_ne_zero ell)
    (windingPolynomial_roots_nodup ell) (1 / 32) V]
  unfold rectangleZeroCount
  apply tsum_congr
  intro z
  exact central_zeroTail_order ell z z.2.1.le

end SeparatorArithmetic
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_CentralZeroTailCount
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The numerical central zero-tail count in a counting rectangle -/

open Polynomial

namespace DefocusingNLS.SeparatorArithmetic

attribute [local irreducible] spectralHomotopyDeterminant windingPolynomial

theorem central_zeroTail_zero_of_polynomial_root (ell : ℕ) (w : ℂ)
    (hw : ((windingPolynomial ell).map (Int.castRingHom ℂ)).IsRoot w) :
    spectralHomotopyDeterminant ell (33477607 / 100000000) (270506819 / 100000000)
      0 (w - 1 / 32) = 0 := by
  have h := windingPolynomial_eval_zeroTailDeterminant ell w
  rw [hw.eq_zero, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

/-- Every sufficiently tall counting rectangle contains exactly the certified
number of zero-tail zeros, counted by their analytic orders. -/
theorem exists_central_zeroTail_rectangle_count (ell : Fin 4) :
    ∃ V : ℝ, 0 < V ∧ ∀ W : ℝ, V < W →
      rectangleZeroCount W
        (spectralHomotopyDeterminant ell (33477607 / 100000000) (270506819 / 100000000) 0) =
          (positiveRootCount ell : ℕ∞) := by
  classical
  obtain ⟨V, hV, hboundary⟩ := exists_spectral_counting_boundary ell
  refine ⟨V, hV, ?_⟩
  intro W hW
  rw [central_zeroTail_rectangle_count]
  have hfilter :
      (((windingPolynomial ell).map (Int.castRingHom ℂ)).roots.toFinset.filter
        (fun w => w - 1 / 32 ∈ countingRectangle W)) =
      (((windingPolynomial ell).map (Int.castRingHom ℂ)).roots.toFinset.filter
        (fun w => 0 ≤ w.re)) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, hrect⟩
      refine ⟨hw, ?_⟩
      have hlo := hrect.1
      simp only [Complex.sub_re] at hlo
      norm_num at hlo
      linarith
    · rintro ⟨hw, hre⟩
      have hroot : ((windingPolynomial ell).map (Int.castRingHom ℂ)).IsRoot w :=
        (Polynomial.mem_roots (windingPolynomial_complex_ne_zero ell)).mp
          (Multiset.mem_toFinset.mp hw)
      have haxis := windingPolynomial_no_axis_root ell hroot
      have hwpos : 0 < w.re := lt_of_le_of_ne hre (Ne.symm haxis)
      have hz0 := central_zeroTail_zero_of_polynomial_root ell w hroot
      have hlo : -(1 / 32 : ℝ) < (w - (1 / 32 : ℂ)).re := by
        simp only [Complex.sub_re]
        norm_num
        linarith
      have hn := fun (he : (w - (1 / 32 : ℂ)).re = -(1 / 32 : ℝ) ∨
          8 ≤ (w - (1 / 32 : ℂ)).re ∨
          (-(1 / 32 : ℝ) ≤ (w - (1 / 32 : ℂ)).re ∧ V < |(w - (1 / 32 : ℂ)).im|)) =>
        (hboundary (33477607 / 100000000) (270506819 / 100000000) 0
          (w - 1 / 32) (by norm_num) (by norm_num) le_rfl (by norm_num) he) hz0
      have hright : (w - (1 / 32 : ℂ)).re < 8 :=
        lt_of_not_ge (fun h => hn (Or.inr (Or.inl h)))
      have hheight : |(w - (1 / 32 : ℂ)).im| < W :=
        (le_of_not_gt (fun h => hn (Or.inr (Or.inr ⟨hlo.le, h⟩)))).trans_lt hW
      exact ⟨hw, hlo, hright, (abs_lt.mp hheight).1, (abs_lt.mp hheight).2⟩
  rw [hfilter, windingPolynomial_closed_half_plane_count]

end DefocusingNLS.SeparatorArithmetic

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_OutgoingHalfPlaneCount
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Numerical outgoing counts in the full counting half-plane -/

open Set

namespace DefocusingNLS

theorem countingHalfPlaneZeroCount_eq_rectangle (f : ℂ → ℂ) (V : ℝ)
    (hn : ∀ z : ℂ, -(1 / 32 : ℝ) < z.re → z ∉ countingRectangle V → f z ≠ 0) :
    countingHalfPlaneZeroCount f = rectangleZeroCount V f := by
  classical
  unfold countingHalfPlaneZeroCount rectangleZeroCount
  rw [tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro z
  by_cases hz : z ∈ countingRectangle V
  · have hr : -(1 / 32 : ℝ) < z.re := hz.1
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left hz, ite_eq_left hr]
  · by_cases hr : -(1 / 32 : ℝ) < z.re
    · have ho : analyticOrderAt f z = 0 := analyticOrderAt_eq_zero.mpr (Or.inr (hn z hr hz))
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right hz, ite_eq_left hr, ho]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right hz, ite_eq_right hr]

theorem spectralSlowDeterminant_ne_zero_of_endpoint (ell : ℕ) (b Z : ℝ) (z : ℂ)
    (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re)
    (hn : spectralHomotopyDeterminant ell b Z 1 z ≠ 0) :
    spectralSlowDeterminant ell b Z z ≠ 0 := by
  intro h
  exact hn (by rw [spectralHomotopy_endpoint_factor ell b Z z hZ hz, h, mul_zero])

theorem exists_countingHalfPlaneZeroCount_eq_rectangle (ell : Fin 4) :
    ∃ V : ℝ, 0 < V ∧ ∀ W : ℝ, V < W → ∀ b Z : ℝ,
      |100000000 * b - 33477607| ≤ 2 → |100000000 * Z - 270506819| ≤ 2 →
      countingHalfPlaneZeroCount (spectralSlowDeterminant ell b Z) =
        rectangleZeroCount W (spectralSlowDeterminant ell b Z) := by
  obtain ⟨V, hV, hb⟩ := exists_spectral_counting_boundary ell
  refine ⟨V, hV, ?_⟩
  intro W hW b Z hb0 hZ0
  have hZ : Z ≠ 0 := by intro h; norm_num [h] at hZ0
  apply countingHalfPlaneZeroCount_eq_rectangle
  intro z hz hnrect
  apply spectralSlowDeterminant_ne_zero_of_endpoint ell b Z z hZ hz.le
  apply hb b Z 1 z hb0 hZ0 (by norm_num) le_rfl
  by_cases hright : 8 ≤ z.re
  · exact Or.inr (Or.inl hright)
  · have hRe : z.re < 8 := lt_of_not_ge hright
    have hheight : W ≤ |z.im| := by
      by_contra h
      have hlt : |z.im| < W := lt_of_not_ge h
      exact hnrect ⟨hz, hRe, (abs_lt.mp hlt).1, (abs_lt.mp hlt).2⟩
    exact Or.inr (Or.inr ⟨hz.le, hW.trans_le hheight⟩)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ZeroTailParameterContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint parameter continuity of the finite zero-tail determinant

At tail parameter zero the matching column is the second column of the finite
backward matrix product. Its continuity therefore holds for all parameters,
without any integral-kernel continuity or nonvanishing hypothesis.
-/

open Matrix

namespace DefocusingNLS

attribute [local irreducible] backwardProduct matchingHomotopyColumn

theorem continuous_backwardMatrix_entry (M : ℂ) (n : ℕ) (i j : Fin 2) :
    Continuous (fun x : ℂ × ℂ => backwardMatrix M x.1 (x.2 + n) i j) := by
  fin_cases i <;> fin_cases j
  · change Continuous (fun x : ℂ × ℂ => x.2 + n - M - x.1)
    fun_prop
  · change Continuous (fun x : ℂ × ℂ => -x.1)
    fun_prop
  · change Continuous (fun x : ℂ × ℂ => x.2 + n)
    fun_prop
  · change Continuous (fun x : ℂ × ℂ => x.2 + n)
    fun_prop

theorem continuous_backwardProduct_entry (M : ℂ) (K : ℕ) (i j : Fin 2) :
    Continuous (fun x : ℂ × ℂ => backwardProduct M x.1 x.2 K i j) := by
  induction K generalizing i j with
  | zero =>
      simp only [backwardProduct]
      exact continuous_const
  | succ K ih =>
      simp only [backwardProduct, Matrix.mul_apply, Fin.sum_univ_two]
      exact ((ih i 0).mul (continuous_backwardMatrix_entry M K 0 j)).add
        ((ih i 1).mul (continuous_backwardMatrix_entry M K 1 j))

theorem matchingHomotopyColumn_zero_entry (M K : ℕ) (s q : ℂ) (i : Fin 2) :
    matchingHomotopyColumn M K s 0 q i = backwardProduct M s q K i 1 := by
  rw [matchingHomotopyColumn_zero]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem continuous_zeroTail_spectralColumn (ell : ℕ) (h : ℝ) (i : Fin 2) :
    Continuous (fun x : ZeroTailParameters =>
      matchingHomotopyColumn (ell + 5) 8 ((h : ℂ) * Complex.I * x.2.1) 0
        (spectralQ ell h x.1 x.2.2) i) := by
  have hc : Continuous (fun x : ZeroTailParameters =>
      ((h : ℂ) * Complex.I * x.2.1, spectralQ ell h x.1 x.2.2)) := by
    unfold spectralQ
    fun_prop
  have hp := (continuous_backwardProduct_entry (ell + 5) 8 i 1).comp hc
  simpa only [matchingHomotopyColumn_zero_entry, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using hp

theorem continuous_zeroTail_spectralDeterminant (ell : ℕ) :
    Continuous (fun x : ZeroTailParameters =>
      spectralHomotopyDeterminant ell x.1 x.2.1 0 x.2.2) := by
  have hp0 := continuous_zeroTail_spectralColumn ell 1 0
  have hp1 := continuous_zeroTail_spectralColumn ell 1 1
  have hm0 := continuous_zeroTail_spectralColumn ell (-1) 0
  have hm1 := continuous_zeroTail_spectralColumn ell (-1) 1
  have hc := (hp0.mul hm1).sub (hp1.mul hm0)
  unfold spectralHomotopyDeterminant
  convert! hc using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  simp only [matchingColumnDeterminant, Pi.mul_apply, Pi.sub_apply,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ParameterBoxHomotopy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.mem_countingDivisorPoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite zero-tail count throughout the certified parameter box -/

open Set

namespace DefocusingNLS

attribute [local irreducible] spectralHomotopyDeterminant matchingHomotopyColumn backwardProduct

theorem certifiedParameterSegment_bound (C center value t : ℝ)
    (hc : 100000000 * center = C) (hb : |100000000 * value - C| ≤ 2)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |100000000 * certifiedParameterSegment center value t - C| ≤ 2 := by
  have he : 100000000 * certifiedParameterSegment center value t - C =
      t * (100000000 * value - C) := by
    calc
      100000000 * certifiedParameterSegment center value t - C =
          (1 - t) * (100000000 * center - C) + t * (100000000 * value - C) := by
        unfold certifiedParameterSegment
        ring
      _ = t * (100000000 * value - C) := by rw [sub_eq_zero.mpr hc]; ring
  rw [he, abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hb

theorem continuous_zeroTail_parameterSegment (ell : ℕ) (b Z : ℝ) :
    Continuous (fun x : ℝ × ℂ => spectralHomotopyDeterminant ell
      (certifiedParameterSegment (33477607 / 100000000) b x.1)
      (certifiedParameterSegment (270506819 / 100000000) Z x.1) 0 x.2) := by
  have hc : Continuous (fun x : ℝ × ℂ =>
      (certifiedParameterSegment (33477607 / 100000000) b x.1,
       certifiedParameterSegment (270506819 / 100000000) Z x.1, x.2)) := by
    unfold certifiedParameterSegment
    fun_prop
  simpa only [Function.comp_def] using (continuous_zeroTail_spectralDeterminant ell).comp hc

/-- The certified boundary stays zero-free along the straight parameter segment.
Only the published rectangle Rouché input is assumed. -/
theorem exists_zeroTail_parameter_count (hR : RectangleRouche) (ell : Fin 4) :
    ∃ V : ℝ, 0 < V ∧ ∀ W : ℝ, V < W → ∀ b Z : ℝ,
      |100000000 * b - 33477607| ≤ 2 → |100000000 * Z - 270506819| ≤ 2 →
      rectangleZeroCount W
          (spectralHomotopyDeterminant ell (33477607 / 100000000)
            (270506819 / 100000000) 0) =
        rectangleZeroCount W (spectralHomotopyDeterminant ell b Z 0) := by
  obtain ⟨V, hV, he⟩ := exists_spectral_counting_boundary ell
  refine ⟨V, hV, ?_⟩
  intro W hW b Z hb hZ
  let B := certifiedParameterSegment (33477607 / 100000000) b
  let C := certifiedParameterSegment (270506819 / 100000000) Z
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |100000000 * B t - 33477607| ≤ 2 :=
    certifiedParameterSegment_bound _ _ b t (by norm_num) hb ht
  have hC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |100000000 * C t - 270506819| ≤ 2 :=
    certifiedParameterSegment_bound _ _ Z t (by norm_num) hZ ht
  have hC0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : C t ≠ 0 := by
    have hh := hC t ht
    intro hz
    norm_num [hz] at hh
  have hc := rectangleZeroCount_homotopy hR W (hV.trans hW)
    (fun t => spectralHomotopyDeterminant ell (B t) (C t) 0) ?_ ?_ ?_
  · simpa only [B, C, certifiedParameterSegment_zero, certifiedParameterSegment_one] using hc
  · intro t ht z hz
    exact analyticAt_spectralHomotopyDeterminant ell (B t) (C t) 0 z (hC0 t ht) hz.1
  · intro t ht z hz
    exact (continuous_zeroTail_parameterSegment ell b Z).continuousAt
  · intro t ht z hz
    apply he (B t) (C t) 0 z (hB t ht) (hC t ht) (by norm_num) (by norm_num)
    rcases (mem_countingRectangleBoundary_iff W z).mp hz with ⟨hrect, hedge⟩
    rcases hedge with hleft | hright | hbottom | htop
    · exact Or.inl hleft
    · exact Or.inr (Or.inl hright.ge)
    · exact Or.inr (Or.inr ⟨hrect.1, by
        rw [hbottom, abs_neg, abs_of_pos (hV.trans hW)]
        exact hW⟩)
    · exact Or.inr (Or.inr ⟨hrect.1, by
        rw [htop, abs_of_pos (hV.trans hW)]
        exact hW⟩)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_UniformOutgoingCount
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.mem_countingDivisorPoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Certified outgoing determinant counts throughout the parameter box -/

open Set

namespace DefocusingNLS

attribute [local irreducible] spectralHomotopyDeterminant spectralSlowDeterminant

/-- Tail homotopy transport works in every sufficiently tall counting rectangle,
uniformly over the certified real parameter box. -/
theorem exists_spectral_rectangle_homotopy_count_above (hR : RectangleRouche)
    (ell : Fin 4) :
    ∃ V : ℝ, 0 < V ∧ ∀ W : ℝ, V < W → ∀ b Z : ℝ,
      |100000000 * b - 33477607| ≤ 2 → |100000000 * Z - 270506819| ≤ 2 →
      rectangleZeroCount W (spectralHomotopyDeterminant ell b Z 0) =
        rectangleZeroCount W (spectralHomotopyDeterminant ell b Z 1) := by
  obtain ⟨V, hV, he⟩ := exists_spectral_counting_boundary ell
  refine ⟨V, hV, ?_⟩
  intro W hW b Z hb hZ
  have hZ0 : Z ≠ 0 := by intro h; norm_num [h] at hZ
  apply rectangleZeroCount_homotopy hR W (hV.trans hW)
  · intro a ha z hz
    exact analyticAt_spectralHomotopyDeterminant ell b Z a z hZ0 hz.1
  · intro a ha z hz
    exact continuousAt_joint_spectralHomotopyDeterminant ell b Z a z hZ0 hz.1.1
  · intro a ha z hz
    apply he b Z a z hb hZ ha.1 ha.2
    rcases (mem_countingRectangleBoundary_iff W z).mp hz with ⟨hrect, hedge⟩
    rcases hedge with hleft | hright | hbottom | htop
    · exact Or.inl hleft
    · exact Or.inr (Or.inl hright.ge)
    · exact Or.inr (Or.inr ⟨hrect.1, by
        rw [hbottom, abs_neg, abs_of_pos (hV.trans hW)]
        exact hW⟩)
    · exact Or.inr (Or.inr ⟨hrect.1, by
        rw [htop, abs_of_pos (hV.trans hW)]
        exact hW⟩)

/-- The full outgoing determinant count is 2, 1, 0, 0 for every parameter pair
in the manuscript's certified box. The only hypothesis is the precisely cited
rectangle specialization of the published Rouché theorem. -/
theorem outgoing_halfPlane_count (hR : RectangleRouche) (ell : Fin 4)
    (b Z : ℝ) (hb : |100000000 * b - 33477607| ≤ 2)
    (hZ : |100000000 * Z - 270506819| ≤ 2) :
    countingHalfPlaneZeroCount (spectralSlowDeterminant ell b Z) =
      (SeparatorArithmetic.positiveRootCount ell : ℕ∞) := by
  obtain ⟨V₁, hV₁, hfull⟩ := exists_countingHalfPlaneZeroCount_eq_rectangle ell
  obtain ⟨V₂, hV₂, hzero⟩ := SeparatorArithmetic.exists_central_zeroTail_rectangle_count ell
  obtain ⟨V₃, hV₃, hpar⟩ := exists_zeroTail_parameter_count hR ell
  obtain ⟨V₄, hV₄, htail⟩ := exists_spectral_rectangle_homotopy_count_above hR ell
  let W := max (max V₁ V₂) (max V₃ V₄) + 1
  have hW₁ : V₁ < W := by
    dsimp [W]
    linarith [le_max_left V₁ V₂, le_max_left (max V₁ V₂) (max V₃ V₄)]
  have hW₂ : V₂ < W := by
    dsimp [W]
    linarith [le_max_right V₁ V₂, le_max_left (max V₁ V₂) (max V₃ V₄)]
  have hW₃ : V₃ < W := by
    dsimp [W]
    linarith [le_max_left V₃ V₄, le_max_right (max V₁ V₂) (max V₃ V₄)]
  have hW₄ : V₄ < W := by
    dsimp [W]
    linarith [le_max_right V₃ V₄, le_max_right (max V₁ V₂) (max V₃ V₄)]
  have hZ0 : Z ≠ 0 := by intro h; norm_num [h] at hZ
  have hc : rectangleZeroCount W (spectralHomotopyDeterminant ell b Z 0) =
      (SeparatorArithmetic.positiveRootCount ell : ℕ∞) :=
    (hpar W hW₃ b Z hb hZ).symm.trans (hzero W hW₂)
  calc
    countingHalfPlaneZeroCount (spectralSlowDeterminant ell b Z) =
        rectangleZeroCount W (spectralSlowDeterminant ell b Z) := hfull W hW₁ b Z hb hZ
    _ = rectangleZeroCount W (spectralHomotopyDeterminant ell b Z 1) :=
      (rectangleZeroCount_spectralHomotopy_endpoint ell b Z W hZ0).symm
    _ = rectangleZeroCount W (spectralHomotopyDeterminant ell b Z 0) :=
      (htail W hW₄ b Z hb hZ).symm
    _ = (SeparatorArithmetic.positiveRootCount ell : ℕ∞) := hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeLowAngularSpectrum
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The low angular outgoing counts on the manuscript's parameter disk -/

open Set

namespace DefocusingNLS

theorem freeMatchingDisk_subset_certificate_box {b Z : ℝ}
    (h : (b, Z) ∈ freeMatchingDisk) :
    |100000000 * b - 33477607| ≤ 2 ∧ |100000000 * Z - 270506819| ≤ 2 := by
  change (b - 33477606871236 / 100000000000000) ^ 2 +
    (Z - 270506819293654 / 100000000000000) ^ 2 ≤ (1 / 100000000 : ℝ) ^ 2 at h
  have hb : |b - 33477606871236 / 100000000000000| ≤ (1 / 100000000 : ℝ) := by
    nlinarith [sq_nonneg (Z - 270506819293654 / 100000000000000),
      sq_abs (b - 33477606871236 / 100000000000000),
      abs_nonneg (b - 33477606871236 / 100000000000000)]
  have hZ : |Z - 270506819293654 / 100000000000000| ≤ (1 / 100000000 : ℝ) := by
    nlinarith [sq_nonneg (b - 33477606871236 / 100000000000000),
      sq_abs (Z - 270506819293654 / 100000000000000),
      abs_nonneg (Z - 270506819293654 / 100000000000000)]
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hZ₁, hZ₂⟩ := abs_le.mp hZ
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- The low modes of Proposition `free:main`, on its exact disk and closed
counting half-plane. -/
theorem free_low_angular_count (hR : RectangleRouche) (ell : Fin 4) (b Z : ℝ)
    (h : (b, Z) ∈ freeMatchingDisk) :
    closedCountingHalfPlaneZeroCount (spectralSlowDeterminant ell b Z) =
      (SeparatorArithmetic.positiveRootCount ell : ℕ∞) := by
  obtain ⟨hb, hZ⟩ := freeMatchingDisk_subset_certificate_box h
  exact (closedCountingHalfPlaneZeroCount_eq_open ell b Z hb hZ).trans
    (outgoing_halfPlane_count hR ell b Z hb hZ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularCertificate
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The high angular degree polynomial certificate

Exact rational comparisons from Appendix `cert:high-angular` of
*Stable self-similar blowup for a supercritical defocusing Schrödinger equation
on the torus* (September 2026) give positivity of the multiplier polynomial.
-/

namespace DefocusingNLS

/-- All seven coefficients of the difference, checked as a polynomial identity. -/
theorem highAngular_difference (t : ℝ) :
    highAngularPolynomial t - highAngularComparison t =
      142518401 / 500000000 + 325932989 / 1000000000 * t +
      15777215591 / 200000000000 * t ^ 2 +
      8728703679 / 200000000000 * t ^ 3 +
      34209914771 / 800000000000 * t ^ 4 +
      16113799 / 3125000000 * t ^ 5 +
      60018849 / 40000000000 * t ^ 6 := by
  unfold highAngularPolynomial highAngularComparison
  ring

/-- The first quadratic is strictly positive, by completing the square. -/
theorem highAngular_first_quadratic_pos (t : ℝ) :
    0 < 33 - 361 / 5 * t + 224 / 5 * t ^ 2 := by
  nlinarith [sq_nonneg (448 * t - 361)]

/-- The second quadratic is strictly positive, by completing the square. -/
theorem highAngular_second_quadratic_pos (t : ℝ) :
    0 < 179 / 10 - 461 / 100 * t + 27 / 50 * t ^ 2 := by
  nlinarith [sq_nonneg (108 * t - 461)]

/-- The comparison polynomial is at least two on the positive half-line. -/
theorem highAngularComparison_ge_two {t : ℝ} (ht : 0 ≤ t) :
    2 ≤ highAngularComparison t := by
  have h₁ := mul_nonneg ht (highAngular_first_quadratic_pos t).le
  have h₂ := mul_nonneg (pow_nonneg ht 4) (highAngular_second_quadratic_pos t).le
  unfold highAngularComparison
  linarith

/-- The manuscript's exact polynomial lower bound is strictly positive. -/
theorem highAngularPolynomial_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < highAngularPolynomial t := by
  have hdiff : 0 < highAngularPolynomial t - highAngularComparison t := by
    rw [highAngular_difference]
    positivity
  have hcomp := highAngularComparison_ge_two ht
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularRay
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive multiplier potential on the straight part of the high-angular contour. -/

namespace DefocusingNLS

theorem highRay_bounds (Z t : ℝ) (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000)
    (ht : 0 ≤ t) :
    99/1000+(98/100)*t ≤ highRayU t ∧
    highRayU t ≤ 1/10+(981/1000)*t ∧
    0 < highRayV Z t ∧ highRayV Z t ≤ 272/100+(1/5)*t ∧
    113/100+(98/100)*t ≤ highRayL Z t := by
  dsimp only [highRayU,highRayV,highRayL]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem highRayPotential_pos (σ M Z t : ℝ)
    (hσ : -(1/32 : ℝ) ≤ σ) (hM : 9 ≤ M)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) (ht : 0 ≤ t) :
    0 < highRayPotential σ M Z t := by
  let u₀ : ℝ := 99/1000+(98/100)*t
  let L₀ : ℝ := 113/100+(98/100)*t
  let d₀ : ℝ := (1/10+(981/1000)*t)^2+(272/100+(1/5)*t)^2
  let q₀ : ℝ := 1+(3/2)*t
  let A : ℝ := -3/2+(11/4)*t
  obtain ⟨hu,hu',hv,hv',hL⟩ := highRay_bounds Z t hZ hZ' ht
  have huBound : u₀ ≤ highRayU t := hu
  have hu₀ : 0 < u₀ := by dsimp [u₀] <;> positivity
  have hL₀ : 0 < L₀ := by dsimp [L₀] <;> positivity
  have hd₀ : 0 < d₀ := by dsimp [d₀] <;> positivity
  have hq₀ : 0 < q₀ := by dsimp [q₀] <;> positivity
  have huPos : 0 < highRayU t := lt_of_lt_of_le hu₀ hu
  have hD : 0 < highRayU t^2+highRayV Z t^2 := by positivity
  have hDb : highRayU t^2+highRayV Z t^2 ≤ d₀ := by
    have huSq := (sq_le_sq₀ huPos.le (by positivity : 0 ≤ 1/10+(981/1000)*t)).mpr hu'
    have hvSq := (sq_le_sq₀ hv.le (by positivity : 0 ≤ 272/100+(1/5)*t)).mpr hv'
    exact add_le_add huSq hvSq
  have hLPos : 0 < highRayL Z t := lt_of_lt_of_le hL₀ hL
  have hM2 : 81 ≤ M^2 := by nlinarith
  have hAngular : 81*u₀/(4*d₀) ≤
      M^2*highRayU t/(4*(highRayU t^2+highRayV Z t^2)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hnum : 81*u₀ ≤ M^2*highRayU t :=
      mul_le_mul hM2 hu hu₀.le (sq_nonneg M)
    have hprod := mul_le_mul (show 4*(highRayU t^2+highRayV Z t^2) ≤ 4*d₀ by linarith)
      hnum (by positivity) (by positivity)
    nlinarith
  have hNegative : A^2/(highRayL Z t*q₀^2) ≤ A^2/(L₀*q₀^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (sq_nonneg _))
      (sq_nonneg A)
  let V₀ : ℝ := -3-1/32+u₀/4+81*u₀/(4*d₀)+5/q₀^2-A^2/(L₀*q₀^2)
  have hV : V₀ ≤ highRayPotential σ M Z t := by
    change -3-1/32+u₀/4+81*u₀/(4*d₀)+5/q₀^2-A^2/(L₀*q₀^2) ≤
      σ-3+highRayU t/4+M^2*highRayU t/(4*(highRayU t^2+highRayV Z t^2))+
        5/q₀^2-A^2/(highRayL Z t*q₀^2)
    linarith
  have hP : V₀*L₀*d₀*q₀^2 = highAngularPolynomial t := by
    dsimp only [V₀,highAngularPolynomial,u₀,L₀,d₀,q₀,A]
    field_simp [ne_of_gt hd₀,ne_of_gt hL₀,ne_of_gt hq₀]
  have hpos := highAngularPolynomial_pos ht
  rw [← hP] at hpos
  have hV₀ : 0 < V₀ := by
    have h₃ := (mul_pos_iff_of_pos_right (sq_pos_of_pos hq₀)).mp hpos
    have h₂ := (mul_pos_iff_of_pos_right hd₀).mp h₃
    exact (mul_pos_iff_of_pos_right hL₀).mp h₂
  exact lt_of_lt_of_le hV₀ hV

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularArc
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Geometry and positivity on the initial arc of the high-angular contour. -/

namespace DefocusingNLS

private theorem highArc_sin_cos (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ highArcAngle) :
    0 ≤ Real.sin θ ∧ Real.sin θ ≤ 20/101 ∧
      99/101 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := by
  have hA : highArcAngle ≤ Real.pi/2 := Real.arccos_le_pi_div_two.mpr (by norm_num)
  have hsin : Real.sin highArcAngle = 20/101 := by
    rw [highArcAngle,Real.sin_arccos]
    norm_num
  have hcos : Real.cos highArcAngle = 99/101 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hθ
      (hθ'.trans (Real.arccos_le_pi _)), ?_, ?_, Real.cos_le_one θ⟩
  · rw [← hsin]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hA hθ'
  · rw [← hcos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ (Real.arccos_le_pi _) hθ'

theorem highArc_geometry (Z θ : ℝ) (hZ : 2704/1000 ≤ Z)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ highArcAngle) :
    0 ≤ highArcU θ ∧ 0 < highArcV Z θ ∧
      0 ≤ highArcL Z θ ∧ highArcN Z θ ≤ -(2444/1000) ∧
      107/10 < Real.cos θ-4*highArcN Z θ := by
  obtain ⟨hs,hs',hc,hc'⟩ := highArc_sin_cos θ hθ hθ'
  have hc0 : 0 ≤ Real.cos θ := by linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  have hS0 : 0 ≤ 2*Real.sin θ*Real.cos θ := by positivity
  have hS1 : 2*Real.sin θ*Real.cos θ ≤ 2/5 := by
    have hm := mul_le_mul_of_nonneg_left hc' hs
    nlinarith
  have hC0 : 92/100 ≤ Real.cos θ^2-Real.sin θ^2 := by
    have hsq : Real.sin θ^2 ≤ (20/101 : ℝ)^2 :=
      (sq_le_sq₀ hs (by norm_num)).mpr hs'
    nlinarith
  have hu : 0 ≤ highArcU θ := by dsimp [highArcU] <;> positivity
  have hu' : highArcU θ ≤ 1/10 := by dsimp [highArcU] <;> linarith
  have hv : 27/10 < highArcV Z θ := by dsimp [highArcV] <;> linarith
  have hv0 : 0 < highArcV Z θ := by linarith
  have hL : 0 ≤ highArcL Z θ := by
    unfold highArcL
    exact add_nonneg (mul_nonneg hu (by linarith)) (mul_nonneg hv0.le hS0)
  have hN : highArcN Z θ ≤ -(2444/1000) := by
    have hfirst := mul_le_mul hu' hS1 hS0 (by norm_num)
    have hsecond := mul_le_mul (le_of_lt hv) hC0 (by norm_num) hv0.le
    unfold highArcN
    nlinarith
  exact ⟨hu,hv0,hL,hN,by linarith⟩

theorem highArcPotential_pos (σ M Z θ : ℝ) (hσ : -(1/32 : ℝ) ≤ σ)
    (hZ : 2704/1000 ≤ Z)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ highArcAngle) :
    0 < highArcPotential σ M Z θ := by
  obtain ⟨hu,hv,hL,_,hL'⟩ := highArc_geometry Z θ hZ hθ hθ'
  have hs := (highArc_sin_cos θ hθ hθ').1
  have hterm : 0 ≤ M^2*highArcU θ/(4*(highArcU θ^2+highArcV Z θ^2)) := by positivity
  unfold highArcPotential
  linarith

theorem highArc_join_L (Z : ℝ) : highArcL Z highArcAngle = highRayL Z 0 := by
  norm_num [highArcL,highArcU,highArcV,highArcAngle,Real.sin_arccos,
    highRayL,highRayU,highRayV]
  rw [Real.cos_arccos (by norm_num) (by norm_num)]
  ring

theorem highArc_join_jump_pos (Z : ℝ) (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) :
    0 < -3/2-(3/10)*highArcL Z highArcAngle-highArcN Z highArcAngle := by
  have hN := (highArc_geometry Z highArcAngle hZ (Real.arccos_nonneg _) le_rfl).2.2.2.1
  have hL : highArcL Z highArcAngle < 119/100 := by
    rw [highArc_join_L]
    norm_num [highRayL,highRayU,highRayV]
    linarith
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularContour
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two actual pieces of the high-angular contour and their tangent vectors. -/

namespace DefocusingNLS

theorem hasDerivAt_highArcPoint (Z h t : ℝ) :
    HasDerivAt (highArcPoint Z h) (highArcTangent h t) t := by
  have hu : HasDerivAt (fun r : ℝ => highArcU (2*r)) (Real.cos (2*t)) t := by
    convert! ((((hasDerivAt_id t).const_mul 2).sin).div_const 2) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [id_eq,mul_one]
    ring
  have hv : HasDerivAt (fun r : ℝ => highArcV Z (2*r)) (Real.sin (2*t)) t := by
    convert! (((((hasDerivAt_id t).const_mul 2).cos).const_sub 1).div_const 2).const_add Z using 1
    all_goals try with_reducible_and_instances rfl
    simp only [id_eq,mul_one]
    ring
  convert! hu.ofReal_comp.sub (hv.ofReal_comp.const_mul (Complex.I*(h : ℂ))) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [highArcTangent,Complex.ofReal_mul]
  ring

theorem hasDerivAt_highRayPoint (Z h t : ℝ) :
    HasDerivAt (highRayPoint Z h) (highRayTangent h) t := by
  have hu : HasDerivAt highRayU (99/101) t := by
    convert! ((hasDerivAt_id t).const_mul (99/101)).const_add (10/101) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [mul_one]
  have hv : HasDerivAt (highRayV Z) (20/101) t := by
    convert! ((hasDerivAt_id t).const_mul (20/101)).const_add (Z+1/101) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [mul_one]
  convert! hu.ofReal_comp.sub (hv.ofReal_comp.const_mul (Complex.I*(h : ℂ))) using 1
  all_goals try with_reducible_and_instances rfl
  norm_num [highRayTangent,Complex.ofReal_mul]
  ring

theorem highArcTangent_normSq (h t : ℝ) (hh : h=1 ∨ h= -1) :
    Complex.normSq (highArcTangent h t) = 1 := by
  rcases hh with rfl | rfl <;>
    simp only [highArcTangent,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im] <;> nlinarith [Real.sin_sq_add_cos_sq (2*t)]

theorem highRayTangent_normSq (h : ℝ) (hh : h=1 ∨ h= -1) :
    Complex.normSq (highRayTangent h) = 1 := by
  rcases hh with rfl | rfl <;> norm_num [highRayTangent,Complex.normSq_apply]

theorem highContour_join (Z h : ℝ) :
    highArcPoint Z h (highArcAngle/2) = highRayPoint Z h 0 ∧
      highArcTangent h (highArcAngle/2) = highRayTangent h := by
  have hc : Real.cos highArcAngle = 99/101 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs : Real.sin highArcAngle = 20/101 := by
    norm_num [highArcAngle,Real.sin_arccos]
  have ht : 2*(highArcAngle/2)=highArcAngle := by ring
  constructor
  · simp only [highArcPoint,highRayPoint,highArcU,highArcV,highRayU,highRayV,ht,hc,hs]
    push_cast
    ring
  · norm_num [highArcTangent,highRayTangent,ht,hc,hs]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularGeometry
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex kinetic coefficient of the two actual contour pieces. -/

namespace DefocusingNLS

private theorem inv_eq_star_of_normSq (z : ℂ) (hz : Complex.normSq z = 1) : z⁻¹=star z := by
  apply Complex.inv_eq_conj
  rw [Complex.normSq_eq_norm_sq] at hz
  nlinarith [norm_nonneg z]

theorem highArc_kinetic_coefficient (Z h t : ℝ) (hh : h=1 ∨ h= -1) :
    highArcPoint Z h t/(highArcTangent h t)^2 =
      (highArcL Z (2*t) : ℂ)+Complex.I*(h*highArcN Z (2*t) : ℝ) := by
  rw [div_eq_mul_inv,← inv_pow,inv_eq_star_of_normSq _ (highArcTangent_normSq h t hh)]
  rcases hh with rfl | rfl <;> apply Complex.ext <;>
    simp only [highArcPoint,highArcTangent,highArcL,highArcN,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      pow_two,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_mul,
      Complex.I_re,Complex.I_im,Complex.star_def,Complex.conj_re,Complex.conj_im] <;> ring

theorem highRay_kinetic_coefficient (Z h t : ℝ) (hh : h=1 ∨ h= -1) :
    highRayPoint Z h t/(highRayTangent h)^2 =
      (highRayL Z t : ℂ)+Complex.I*(h*highRayN Z t : ℝ) := by
  rw [div_eq_mul_inv,← inv_pow,inv_eq_star_of_normSq _ (highRayTangent_normSq h hh)]
  rcases hh with rfl | rfl <;> apply Complex.ext <;>
    norm_num [highRayPoint,highRayTangent,highRayL,highRayN,Complex.mul_re,
      Complex.mul_im,pow_two,Complex.star_def] <;> ring

theorem hasDerivAt_highArcTangent (h t : ℝ) (hh : h=1 ∨ h= -1) :
    HasDerivAt (highArcTangent h) (-Complex.I*(h*2 : ℝ)*highArcTangent h t) t := by
  have hc := (((hasDerivAt_id t).const_mul 2).cos).ofReal_comp
  have hs := ((((hasDerivAt_id t).const_mul 2).sin).const_mul h).ofReal_comp
  convert! hc.sub (hs.const_mul Complex.I) using 1
  all_goals try with_reducible_and_instances rfl
  rcases hh with rfl | rfl <;> apply Complex.ext <;>
    norm_num [highArcTangent,Complex.mul_re,Complex.mul_im] <;> ring

theorem highRayPoint_re (Z h t : ℝ) : (highRayPoint Z h t).re = highRayU t := by
  simp [highRayPoint]

theorem highArcPoint_re (Z h t : ℝ) : (highArcPoint Z h t).re = highArcU (2*t) := by
  simp [highArcPoint]

theorem highRayPoint_ne_zero (Z h t : ℝ) (ht : 0 ≤ t) : highRayPoint Z h t ≠ 0 := by
  intro hz
  have hr := congrArg Complex.re hz
  rw [highRayPoint_re] at hr
  simp only [Complex.zero_re] at hr
  dsimp [highRayU] at hr
  linarith

theorem highArcPoint_ne_zero (Z h t : ℝ) (hh : h=1 ∨ h= -1)
    (hZ : 2704/1000 ≤ Z) (ht : 0 ≤ 2*t) (ht' : 2*t ≤ highArcAngle) :
    highArcPoint Z h t ≠ 0 := by
  have hv := (highArc_geometry Z (2*t) hZ ht ht').2.1
  intro hz
  have hi := congrArg Complex.im hz
  rcases hh with rfl | rfl <;> simp [highArcPoint] at hi <;> linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularKineticDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Derivatives of the kinetic coefficient and of its real and imaginary parts. -/

namespace DefocusingNLS

theorem hasDerivAt_kineticCoefficient (γ g : ℝ → ℂ) (t : ℝ) (C : ℂ)
    (hγ : HasDerivAt γ (g t) t) (hg : HasDerivAt g (-C*g t) t) (hg0 : g t ≠ 0) :
    HasDerivAt (fun s => γ s/(g s)^2)
      (1/g t+2*C*(γ t/(g t)^2)) t := by
  convert! hγ.div (hg.pow 2) (pow_ne_zero 2 hg0) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [Pi.pow_apply]
  field_simp [hg0]
  ring

theorem hasDerivAt_highArcKinetic (Z h t : ℝ) (hh : h=1 ∨ h= -1) :
    HasDerivAt (fun s => highArcPoint Z h s/(highArcTangent h s)^2)
      ((Real.cos (2*t)-4*highArcN Z (2*t) : ℝ)+
        Complex.I*(h*(Real.sin (2*t)+4*highArcL Z (2*t)) : ℝ)) t := by
  have hn := highArcTangent_normSq h t hh
  have hg0 : highArcTangent h t ≠ 0 := by
    intro hz
    rw [hz,Complex.normSq_zero] at hn
    norm_num at hn
  have hd := hasDerivAt_kineticCoefficient (highArcPoint Z h) (highArcTangent h) t
    (Complex.I*(h*2 : ℝ)) (hasDerivAt_highArcPoint Z h t)
    (by convert! hasDerivAt_highArcTangent h t hh using 1; ring) hg0
  convert! hd using 1
  all_goals try with_reducible_and_instances rfl
  rw [highArc_kinetic_coefficient Z h t hh,one_div]
  have hinv : (highArcTangent h t)⁻¹=star (highArcTangent h t) := by
    apply Complex.inv_eq_conj
    rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith [norm_nonneg (highArcTangent h t)]
  rw [hinv]
  rcases hh with rfl | rfl <;> apply Complex.ext <;>
    simp only [highArcTangent,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.star_def,Complex.conj_re,Complex.conj_im] <;> norm_num <;> ring

theorem hasDerivAt_highArcL (Z t : ℝ) :
    HasDerivAt (fun s => highArcL Z (2*s))
      (Real.cos (2*t)-4*highArcN Z (2*t)) t := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_highArcKinetic Z 1 t (Or.inl rfl))
  convert! hd using 1
  · ext s
    change highArcL Z (2*s) = (highArcPoint Z 1 s/(highArcTangent 1 s)^2).re
    rw [highArc_kinetic_coefficient Z 1 s (Or.inl rfl)]
    simp
  · simp only [Complex.reCLM_apply,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring

theorem hasDerivAt_highArcN (Z t : ℝ) :
    HasDerivAt (fun s => highArcN Z (2*s))
      (Real.sin (2*t)+4*highArcL Z (2*t)) t := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_highArcKinetic Z 1 t (Or.inl rfl))
  convert! hd using 1
  · ext s
    change highArcN Z (2*s) = (highArcPoint Z 1 s/(highArcTangent 1 s)^2).im
    rw [highArc_kinetic_coefficient Z 1 s (Or.inl rfl)]
    simp
  · simp only [Complex.imCLM_apply,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularCorrections
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two correction terms in the actual high-angular boundary flux. -/

namespace DefocusingNLS

theorem hasDerivAt_highArcCorrection (Z t : ℝ) :
    HasDerivAt (highArcCorrection Z)
      ((3/10)*(Real.cos (2*t)-4*highArcN Z (2*t))+
        Real.sin (2*t)+4*highArcL Z (2*t)) t := by
  convert! ((hasDerivAt_highArcL Z t).const_mul (3/10)).add
    (hasDerivAt_highArcN Z t) using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem hasDerivAt_highRayCorrection (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt highRayCorrection (5/(1+(3/2)*t)^2) t := by
  have hd : 1+(3/2)*t ≠ 0 := by positivity
  have h := (((hasDerivAt_id t).const_mul 5).div
    (((hasDerivAt_id t).const_mul (3/2)).const_add 1) hd).const_add (-3/2)
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  simp only [id_eq,mul_one]
  field_simp [hd]
  ring

theorem highRayCorrection_quotient (t : ℝ) (ht : 0 ≤ t) :
    highRayCorrection t = (-3/2+(11/4)*t)/(1+(3/2)*t) := by
  unfold highRayCorrection
  field_simp [show 1+(3/2)*t ≠ 0 by positivity]
  ring

theorem highCorrection_join (Z : ℝ) (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) :
    0 < highRayCorrection 0-highArcCorrection Z (highArcAngle/2) := by
  have h := highArc_join_jump_pos Z hZ hZ'
  simpa only [highRayCorrection,highArcCorrection,mul_zero,add_zero,zero_div,
    show 2*(highArcAngle/2)=highArcAngle by ring,sub_add_eq_sub_sub] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularSquare
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The square completion in the high-angular multiplier identity. -/

namespace DefocusingNLS

theorem highAngular_completed_square (L N α θ' h : ℝ) (U V : ℂ)
    (hh : h=1 ∨ h= -1) :
    L*Complex.normSq V+
      ((Complex.I*(h*θ' : ℝ))*((L : ℂ)+Complex.I*(h*N : ℝ))*star U*V).re =
      L*Complex.normSq (V+((α : ℂ)-Complex.I*(h*θ'/2 : ℝ))*U)-
        (α*L+θ'*N/2)*(2*(star U*V).re)-
        L*(α^2+θ'^2/4)*Complex.normSq U := by
  rcases hh with rfl | rfl <;>
    simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.star_def,Complex.conj_re,
      Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;>
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Algebraic flux identities underlying the high-angular exclusion. -/

namespace DefocusingNLS

/-- The real flux derivative before completing the kinetic square. -/
theorem highAngular_raw_flux (A A' C V E U U' U'' : ℂ)
    (hODE : -A*U''-(A'-C*A)*U'+V*U=E*U) :
    (A'*star U*U'+A*star U'*U'+A*star U*U'').re =
      A.re*Complex.normSq U'+(C*A*star U*U').re+
        (V.re-E.re)*Complex.normSq U := by
  have h := congrArg (fun z : ℂ => (star U*z).re) hODE
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply] at h ⊢
  linear_combination -h

/-- Adding the correction to the boundary flux produces exactly the bulk
potential from the manuscript. -/
theorem highAngular_corrected_flux (L N α αL' θ' N' h : ℝ)
    (A' V E U U' U'' : ℂ) (hh : h=1 ∨ h= -1)
    (hODE : -((L : ℂ)+Complex.I*(h*N : ℝ))*U''-
      (A'-Complex.I*(h*θ' : ℝ)*((L : ℂ)+Complex.I*(h*N : ℝ)))*U'+V*U=E*U) :
    (A'*star U*U'+((L : ℂ)+Complex.I*(h*N : ℝ))*star U'*U'+
      ((L : ℂ)+Complex.I*(h*N : ℝ))*star U*U'').re+
      (αL'+θ'*N'/2)*Complex.normSq U+
      (α*L+θ'*N/2)*(2*(star U*U').re) =
    L*Complex.normSq (U'+((α : ℂ)-Complex.I*(h*θ'/2 : ℝ))*U)+
      (V.re-E.re+αL'+θ'*N'/2-L*(α^2+θ'^2/4))*Complex.normSq U := by
  rw [highAngular_raw_flux _ _ _ _ _ _ _ _ hODE]
  have hA : ((L : ℂ)+Complex.I*(h*N : ℝ)).re = L := by simp
  rw [hA,highAngular_completed_square L N α θ' h U U' hh]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularFluxDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differential form of the high-angular multiplier identity. -/

namespace DefocusingNLS

theorem hasDerivAt_highAngularFlux (A : ℝ → ℂ) (B : ℝ → ℝ) (U : ℝ → ℂ)
    (t : ℝ) (A' U' U'' : ℂ) (B' : ℝ)
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t)
    (hU : HasDerivAt U U' t) (hU' : HasDerivAt (deriv U) U'' t) :
    HasDerivAt (highAngularFlux A B U)
      ((A'*star (U t)*U'+A t*star U'*U'+A t*star (U t)*U'').re+
        B'*Complex.normSq (U t)+B t*(2*(star (U t)*U').re)) t := by
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((hA.mul hU.star).mul hU')).add (hB.mul (hasDerivAt_complex_normSq hU))
  rw [hU.deriv] at h
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  simp only [Complex.reCLM_apply,Pi.mul_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im]
  ring

/-- A local ODE yields the positive-square flux derivative with no integration
or unproved endpoint assertion. -/
theorem hasDerivAt_highAngularFlux_completed
    (A : ℝ → ℂ) (B : ℝ → ℝ) (U : ℝ → ℂ) (t : ℝ)
    (L N α αL' θ' N' h : ℝ) (A' V E U' U'' : ℂ)
    (hh : h=1 ∨ h= -1)
    (hAval : A t=(L : ℂ)+Complex.I*(h*N : ℝ))
    (hBval : B t=α*L+θ'*N/2)
    (hA : HasDerivAt A A' t)
    (hB : HasDerivAt B (αL'+θ'*N'/2) t)
    (hU : HasDerivAt U U' t) (hU' : HasDerivAt (deriv U) U'' t)
    (hODE : -A t*U''-(A'-Complex.I*(h*θ' : ℝ)*A t)*U'+V*U t=E*U t) :
    HasDerivAt (highAngularFlux A B U)
      (L*Complex.normSq (U'+((α : ℂ)-Complex.I*(h*θ'/2 : ℝ))*U t)+
        (V.re-E.re+αL'+θ'*N'/2-L*(α^2+θ'^2/4))*Complex.normSq (U t)) t := by
  have hd := hasDerivAt_highAngularFlux A B U t A' U' U'' (αL'+θ'*N'/2) hA hB hU hU'
  rw [hAval,hBval] at hd
  rw [hAval] at hODE
  rw [highAngular_corrected_flux L N α αL' θ' N' h A' V E (U t) U' U'' hh hODE] at hd
  exact hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowGauge
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The gauge used in the high-angular multiplier identity. -/

namespace DefocusingNLS

theorem hasDerivAt_slowGauge (M : ℕ) (x : ℂ) (hx : x ∈ Complex.slitPlane) :
    HasDerivAt (slowGauge M) (((M : ℂ)/(2*x)-1/2)*slowGauge M x) x := by
  have hx0 := Complex.slitPlane_ne_zero hx
  have he := (((hasDerivAt_id x).neg).div_const 2).cexp
  have hp := (hasDerivAt_id x).cpow_const (c := (M : ℂ)/2) hx
  convert! he.mul hp using 1
  all_goals try with_reducible_and_instances rfl
  simp only [slowGauge,Pi.neg_apply,id_eq,mul_one]
  rw [Complex.cpow_sub _ _ hx0,Complex.cpow_one]
  field_simp [hx0]
  ring

theorem hasDerivAt_gaugedSlowSolution (q : ℂ) (M : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    HasDerivAt (gaugedSlowSolution q M)
      (slowGauge M x*(deriv (regularizedSlowSolution q (M+1)) x+
        ((M : ℂ)/(2*x)-1/2)*regularizedSlowSolution q (M+1) x)) x := by
  have hslit : x ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases hx.eq_or_lt with he | he
    · right
      intro hi
      exact hx0 (Complex.ext he.symm hi)
    · exact Or.inl he
  have hH := (hasDerivAt_regularizedSlowSolution_shift_closed q (M+1) x hq hx hx0)
  have hd := (hasDerivAt_slowGauge M x hslit).mul hH
  rw [← hH.deriv] at hd
  convert! hd using 1
  · ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowGaugedEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.slowLaguerreB_zero _root_.OAI.DefocusingNLS.slowLaguerreC_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual gauged Kummer equation used in the high-angular multiplier proof. -/

open Filter Topology
namespace DefocusingNLS

private theorem gauged_hasDerivAt_slit (q : ℂ) (M : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : x ∈ Complex.slitPlane) :
    HasDerivAt (gaugedSlowSolution q M)
      (slowGauge M x*(deriv (regularizedSlowSolution q (M+1)) x+
        ((M : ℂ)/(2*x)-1/2)*regularizedSlowSolution q (M+1) x)) x := by
  have hH := ((analyticOnNhd_regularizedSlowSolution_slit q (M+1) hq) x hx).differentiableAt.hasDerivAt
  convert! (hasDerivAt_slowGauge M x hx).mul hH using 1
  · ring

theorem gaugedSlowSolution_equation (q : ℂ) (M : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    -x*deriv (deriv (gaugedSlowSolution q M)) x-deriv (gaugedSlowSolution q M) x+
      (x/4+(M : ℂ)^2/(4*x))*gaugedSlowSolution q M x =
      (((M : ℂ)+1)/2-q)*gaugedSlowSolution q M x := by
  have hs : x ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases hx.eq_or_lt with he | he
    · exact Or.inr (fun hi => hx0 (Complex.ext he.symm hi))
    · exact Or.inl he
  let H := regularizedSlowSolution q (M+1)
  let G := slowGauge M
  let A : ℂ → ℂ := fun z => (M : ℂ)/(2*z)-1/2
  have hA : HasDerivAt A (-(M : ℂ)/(2*x^2)) x := by
    have h := ((hasDerivAt_const x (M : ℂ)).div
      ((hasDerivAt_id x).const_mul 2) (mul_ne_zero (by norm_num) hx0)).sub_const (1/2)
    simp only [id_eq] at h
    convert! h using 1
    all_goals try with_reducible_and_instances rfl
    field_simp [hx0]
    ring
  have hH := ((analyticOnNhd_regularizedSlowSolution_slit q (M+1) hq) x hs).differentiableAt.hasDerivAt
  have hH' := ((analyticOnNhd_regularizedSlowSolution_slit q (M+1) hq).deriv x hs).differentiableAt.hasDerivAt
  have hG := hasDerivAt_slowGauge M x hs
  have hF := hG.mul (hH'.add (hA.mul hH))
  have heq : deriv (gaugedSlowSolution q M) =ᶠ[𝓝 x]
      (fun z => G z*(deriv H z+A z*H z)) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hs] with z hz
    exact (gauged_hasDerivAt_slit q M z hq hz).deriv
  have hD₂ := (hF.congr_of_eventuallyEq heq).deriv
  have hD₁ := (gauged_hasDerivAt_slit q M x hq hs).deriv
  rw [hD₂,hD₁]
  change -x*(A x*G x*(deriv H x+A x*H x)+
      G x*(deriv (deriv H) x+(-(M : ℂ)/(2*x^2)*H x+A x*deriv H x)))-
      G x*(deriv H x+A x*H x)+(x/4+(M : ℂ)^2/(4*x))*(G x*H x) =
      (((M : ℂ)+1)/2-q)*(G x*H x)
  have hODE := regularizedSlowSolution_kummer_equation_closed q (M+1) x hq hx hx0
  change x*deriv (deriv H) x+(((M+1 : ℕ) : ℂ)-x)*deriv H x-q*H x=0 at hODE
  push_cast at hODE
  have he : (-x*(A x*G x*(deriv H x+A x*H x)+
        G x*(deriv (deriv H) x+(-(M : ℂ)/(2*x^2)*H x+A x*deriv H x)))-
        G x*(deriv H x+A x*H x)+(x/4+(M : ℂ)^2/(4*x))*(G x*H x))-
        ((((M : ℂ)+1)/2-q)*(G x*H x)) =
      -G x*(x*deriv (deriv H) x+((M : ℂ)+1-x)*deriv H x-q*H x) := by
    dsimp only [A]
    field_simp [hx0]
    ring
  apply sub_eq_zero.mp
  rw [he,hODE,mul_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularPathEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Chain rules and the actual gauged equation along a complex contour. -/

open Filter Topology
namespace DefocusingNLS

theorem analyticOnNhd_slowGauge (M : ℕ) :
    AnalyticOnNhd ℂ (slowGauge M) Complex.slitPlane := by
  apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
  intro x hx
  exact (hasDerivAt_slowGauge M x hx).differentiableAt.differentiableWithinAt

theorem analyticOnNhd_gaugedSlowSolution (q : ℂ) (M : ℕ) (hq : -1 < q.re) :
    AnalyticOnNhd ℂ (gaugedSlowSolution q M) Complex.slitPlane :=
  (analyticOnNhd_slowGauge M).mul
    (analyticOnNhd_regularizedSlowSolution_slit q (M+1) hq)

/-- The Kummer gauge equation after changing to an arc-length contour. -/
theorem gaugedSlowSolution_path_equation (q : ℂ) (M : ℕ) (γ g : ℝ → ℂ)
    (s : ℝ) (C : ℂ) (hq : -1 < q.re)
    (hx : 0 ≤ (γ s).re) (hx0 : γ s ≠ 0) (hg0 : g s ≠ 0)
    (hγ : ∀ t, HasDerivAt γ (g t) t) (hg : HasDerivAt g (-C*g s) s) :
    -(γ s/(g s)^2)*deriv (deriv (fun t => gaugedSlowSolution q M (γ t))) s-
      (1/g s+C*(γ s/(g s)^2))*deriv (fun t => gaugedSlowSolution q M (γ t)) s+
      (γ s/4+(M : ℂ)^2/(4*γ s))*gaugedSlowSolution q M (γ s) =
      (((M : ℂ)+1)/2-q)*gaugedSlowSolution q M (γ s) := by
  have hs : γ s ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases hx.eq_or_lt with he | he
    · exact Or.inr (fun hi => hx0 (Complex.ext he.symm hi))
    · exact Or.inl he
  obtain ⟨h₁,h₂⟩ := analytic_path_derivatives (gaugedSlowSolution q M) γ g s
    (analyticOnNhd_gaugedSlowSolution q M hq (γ s) hs) hγ (-C*g s) hg
  rw [h₁,h₂]
  have hODE := gaugedSlowSolution_equation q M (γ s) hq hx hx0
  convert! hODE using 1
  all_goals try with_reducible_and_instances rfl
  field_simp [hg0]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularActualFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive multiplier identity for the actual gauged outgoing solution. -/

namespace DefocusingNLS

theorem highAngular_radialPotential_re (u v h M : ℝ) (hh : h=1 ∨ h= -1) (hv : v ≠ 0) :
    (((u : ℂ)-Complex.I*(h*v : ℝ))/4+
      (M : ℂ)^2/(4*((u : ℂ)-Complex.I*(h*v : ℝ)))).re =
      u/4+M^2*u/(4*(u^2+v^2)) := by
  have hd : u^2+v^2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv))
  rcases hh with rfl | rfl <;>
    simp only [Complex.add_re,Complex.div_re,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,pow_two,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.normSq_apply] <;> norm_num <;> field_simp <;> ring

theorem highArcWave_deriv (q : ℂ) (M : ℕ) (Z h t : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1) (hZ : 2704/1000 ≤ Z)
    (ht : 0 ≤ 2*t) (ht' : 2*t ≤ highArcAngle) :
    deriv (highArcWave q M Z h) t =
      highArcTangent h t*deriv (gaugedSlowSolution q M) (highArcPoint Z h t) := by
  have hx : 0 ≤ (highArcPoint Z h t).re := by
    rw [highArcPoint_re]
    exact (highArc_geometry Z (2*t) hZ ht ht').1
  have hd := (hasDerivAt_gaugedSlowSolution q M (highArcPoint Z h t) hq hx
    (highArcPoint_ne_zero Z h t hh hZ ht ht')).differentiableAt.hasDerivAt
  change deriv (fun s : ℝ => gaugedSlowSolution q M (highArcPoint Z h s)) t =
    highArcTangent h t*deriv (gaugedSlowSolution q M) (highArcPoint Z h t)
  simpa only [Function.comp_def,smul_eq_mul] using
    (hd.scomp t (hasDerivAt_highArcPoint Z h t)).deriv

theorem hasDerivAt_highArcActualFlux (q : ℂ) (M : ℕ) (Z h t : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1) (hZ : 2704/1000 ≤ Z)
    (ht : 0 ≤ 2*t) (ht' : 2*t ≤ highArcAngle) :
    HasDerivAt (highArcActualFlux q M Z h)
      (highArcL Z (2*t)*Complex.normSq
          (deriv (highArcWave q M Z h) t+
            ((3/10 : ℂ)-Complex.I*(h : ℂ))*highArcWave q M Z h t)+
        highArcPotential (3-(((M : ℂ)+1)/2-q).re) (M : ℝ) Z (2*t)*
          Complex.normSq (highArcWave q M Z h t)) t := by
  let γ := highArcPoint Z h
  let g := highArcTangent h
  let U := highArcWave q M Z h
  let A := fun s => γ s/(g s)^2
  let C : ℂ := Complex.I*(h*2 : ℝ)
  let E : ℂ := ((M : ℂ)+1)/2-q
  let V : ℂ := γ t/4+(M : ℂ)^2/(4*γ t)
  have hgeo := highArc_geometry Z (2*t) hZ ht ht'
  have hx : 0 ≤ (γ t).re := by rw [highArcPoint_re]; exact hgeo.1
  have hx0 : γ t ≠ 0 := highArcPoint_ne_zero Z h t hh hZ ht ht'
  have hs : γ t ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases hx.eq_or_lt with he | he
    · exact Or.inr (fun hi => hx0 (Complex.ext he.symm hi))
    · exact Or.inl he
  have hg0 : g t ≠ 0 := by
    intro hz
    have hn := highArcTangent_normSq h t hh
    change Complex.normSq (g t)=1 at hn
    rw [hz,Complex.normSq_zero] at hn
    norm_num at hn
  have hg : HasDerivAt g (-C*g t) t := by
    convert! hasDerivAt_highArcTangent h t hh using 1
    all_goals try with_reducible_and_instances rfl
    dsimp [C]
    ring
  have hF := analyticOnNhd_gaugedSlowSolution q M hq (γ t) hs
  have hU : HasDerivAt U (deriv U t) t := by
    have h := hF.differentiableAt.hasDerivAt.scomp t (hasDerivAt_highArcPoint Z h t)
    exact h.differentiableAt.hasDerivAt
  have hU' : HasDerivAt (deriv U) (deriv (deriv U) t) t :=
    (analytic_path_hasDerivAt_deriv (gaugedSlowSolution q M) γ g t hF
      (hasDerivAt_highArcPoint Z h) (-C*g t) hg).differentiableAt.hasDerivAt
  have hA := hasDerivAt_kineticCoefficient γ g t C
    (hasDerivAt_highArcPoint Z h t) hg hg0
  have hODE := gaugedSlowSolution_path_equation q M γ g t C hq hx hx0 hg0
    (hasDerivAt_highArcPoint Z h) hg
  have hODE' : -A t*deriv (deriv U) t-
      (1/g t+2*C*A t-C*A t)*deriv U t+V*U t=E*U t := by
    change -A t*deriv (deriv U) t-(1/g t+C*A t)*deriv U t+V*U t=E*U t at hODE
    linear_combination hODE
  have hB := hasDerivAt_highArcCorrection Z t
  have hd := hasDerivAt_highAngularFlux_completed A (highArcCorrection Z) U t
    (highArcL Z (2*t)) (highArcN Z (2*t)) (3/10)
    ((3/10)*(Real.cos (2*t)-4*highArcN Z (2*t))) 2
    (Real.sin (2*t)+4*highArcL Z (2*t)) h
    (1/g t+2*C*A t) V E (deriv U t) (deriv (deriv U) t) hh
    (highArc_kinetic_coefficient Z h t hh) (by dsimp [highArcCorrection] <;> ring)
    hA (by convert! hB using 1; ring) hU hU' (by
      convert! hODE' using 1)
  have hV : V.re = highArcU (2*t)/4+
      (M : ℝ)^2*highArcU (2*t)/(4*(highArcU (2*t)^2+highArcV Z (2*t)^2)) := by
    convert! highAngular_radialPotential_re (highArcU (2*t)) (highArcV Z (2*t)) h M hh hgeo.2.1.ne' using 1
    all_goals try with_reducible_and_instances rfl
    simp only [V,γ,highArcPoint,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring_nf
  convert! hd using 1
  all_goals try with_reducible_and_instances rfl
  rw [hV]
  dsimp only [highArcPotential,E,U,highArcWave]
  push_cast
  ring_nf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowGaugeGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exponential envelope of the actual gauged slow solution. -/

namespace DefocusingNLS

theorem slowGauge_norm (M : ℕ) (x : ℂ) :
    ‖slowGauge M x‖ = Real.exp (-x.re/2)*‖x‖^((M : ℝ)/2) := by
  rw [slowGauge,norm_mul,Complex.norm_exp]
  have hM : (M : ℂ)/2 = (((M : ℝ)/2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hM,Complex.norm_cpow_real]
  congr 2
  norm_num [Complex.div_re]

theorem gaugedSlowSolution_polynomial_envelope (q : ℂ) (M : ℕ) (hq : -1 < q.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, 0 ≤ x.re → 1 ≤ ‖x‖ →
      ‖gaugedSlowSolution q M x‖ ≤
        C*Real.exp (-x.re/2)*‖x‖^((M : ℝ)/2+max (-q.re) 0) := by
  obtain ⟨C,hC,hbound⟩ := regularizedSlowSolution_polynomial_bound q (M+1) hq
  refine ⟨C,hC,?_⟩
  intro x hx hn
  rw [gaugedSlowSolution,norm_mul,slowGauge_norm]
  calc
    _ ≤ (Real.exp (-x.re/2)*‖x‖^((M : ℝ)/2))*(C*‖x‖^(max (-q.re) 0)) :=
      mul_le_mul_of_nonneg_left (hbound x hx hn) (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by linarith : 0 < ‖x‖)]
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowGaugeDerivativeGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.slowLaguerreB_zero _root_.OAI.DefocusingNLS.slowLaguerreC_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A polynomial envelope for the derivative, retaining the exponential gauge. -/

namespace DefocusingNLS

theorem gaugedSlowSolution_derivative_polynomial_envelope (q : ℂ) (M : ℕ)
    (hq : -1 < q.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, 0 ≤ x.re → 1 ≤ ‖x‖ →
      ‖deriv (gaugedSlowSolution q M) x‖ ≤
        C*Real.exp (-x.re/2)*
          ‖x‖^((M : ℝ)/2+max (-q.re) 0+max (-(q+1).re) 0) := by
  obtain ⟨A,hA,hH⟩ := regularizedSlowSolution_polynomial_bound q (M+1) hq
  obtain ⟨B,hB,hD⟩ := iteratedDeriv_regularizedSlowSolution_polynomial_bound 1 q (M+1) hq
  refine ⟨B+((M : ℝ)+1)*A,by positivity,?_⟩
  intro x hx hn
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hn).ne'
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hfac : ‖(M : ℂ)/(2*x)-1/2‖ ≤ (M : ℝ)+1 := by
    calc
      _ ≤ ‖(M : ℂ)/(2*x)‖+‖(1/2 : ℂ)‖ := norm_sub_le _ _
      _ = (M : ℝ)/(2*‖x‖)+1/2 := by norm_num [norm_div,norm_mul]
      _ ≤ (M : ℝ)+1 := by
        have hh : (M : ℝ)/(2*‖x‖) ≤ (M : ℝ)/2 := by
          apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
          nlinarith
        linarith
  have hp₀ : ‖x‖^(max (-q.re) 0) ≤ ‖x‖^(max (-q.re) 0+max (-(q+1).re) 0) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith [le_max_right (-(q+1).re) 0])
  have hp₁ : ‖x‖^(max (-(q+1).re) 0) ≤ ‖x‖^(max (-q.re) 0+max (-(q+1).re) 0) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith [le_max_right (-q.re) 0])
  have hH' : ‖regularizedSlowSolution q (M+1) x‖ ≤
      A*‖x‖^(max (-q.re) 0+max (-(q+1).re) 0) :=
    (hH x hx hn).trans (mul_le_mul_of_nonneg_left hp₀ hA)
  have hD' : ‖deriv (regularizedSlowSolution q (M+1)) x‖ ≤
      B*‖x‖^(max (-q.re) 0+max (-(q+1).re) 0) := by
    have hd := hD x hx hn
    norm_num only [iteratedDeriv_one,Nat.cast_one] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left hp₁ hB)
  rw [(hasDerivAt_gaugedSlowSolution q M x hq hx hx0).deriv,norm_mul,slowGauge_norm]
  calc
    _ ≤ (Real.exp (-x.re/2)*‖x‖^((M : ℝ)/2))*
        ((B+((M : ℝ)+1)*A)*‖x‖^(max (-q.re) 0+max (-(q+1).re) 0)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ‖deriv (regularizedSlowSolution q (M+1)) x‖+
            ‖(M : ℂ)/(2*x)-1/2‖*‖regularizedSlowSolution q (M+1) x‖ := by
          simpa only [norm_mul] using norm_add_le
            (deriv (regularizedSlowSolution q (M+1)) x)
            (((M : ℂ)/(2*x)-1/2)*regularizedSlowSolution q (M+1) x)
        _ ≤ B*‖x‖^(max (-q.re) 0+max (-(q+1).re) 0)+
            ((M : ℝ)+1)*(A*‖x‖^(max (-q.re) 0+max (-(q+1).re) 0)) :=
          add_le_add hD' (mul_le_mul hfac hH' (norm_nonneg _) (by positivity))
        _ = _ := by ring
    _ = _ := by
      simp only [Real.rpow_add (by linarith : 0 < ‖x‖)]
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularRayDecay
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exponential decay on the actual outgoing rays, with a polynomial weight. -/

open Filter Topology
namespace DefocusingNLS

theorem highRay_norm_bounds (Z h t : ℝ) (hh : h=1 ∨ h= -1)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) (ht : 2 ≤ t) :
    1 ≤ ‖highRayPoint Z h t‖ ∧ ‖highRayPoint Z h t‖ ≤ 5*t ∧
      (98/100)*t ≤ (highRayPoint Z h t).re := by
  obtain ⟨hu,hu',hv,hv',_⟩ := highRay_bounds Z t hZ hZ' (by linarith)
  have hure : (highRayPoint Z h t).re=highRayU t := highRayPoint_re Z h t
  have hlower : (highRayPoint Z h t).re ≤ ‖highRayPoint Z h t‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  refine ⟨by linarith,?_,by linarith⟩
  have hn := Complex.norm_le_abs_re_add_abs_im (highRayPoint Z h t)
  have hu0 : 0 ≤ highRayU t := by linarith
  rcases hh with rfl | rfl <;>
    simp [highRayPoint,abs_of_nonneg hu0,abs_of_pos hv] at hn ⊢ <;> linarith

theorem highRay_envelope_tendsto_zero (f : ℂ → ℂ) (p C : ℝ) (k : ℕ)
    (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hbound : ∀ x : ℂ, 0 ≤ x.re → 1 ≤ ‖x‖ →
      ‖f x‖ ≤ C*Real.exp (-x.re/2)*‖x‖^p)
    (Z h : ℝ) (hh : h=1 ∨ h= -1)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) :
    Tendsto (fun t : ℝ => (t : ℂ)^k*f (highRayPoint Z h t)) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((k : ℝ)+p) (49/100) (by norm_num)).const_mul (C*5^p)
  simp only [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  obtain ⟨hn,hn',hr⟩ := highRay_norm_bounds Z h t hh hZ hZ' ht
  have ht0 : 0 ≤ t := by linarith
  have hx0 : 0 ≤ (highRayPoint Z h t).re := by linarith
  have hexp : Real.exp (-(highRayPoint Z h t).re/2) ≤ Real.exp (-(49/100)*t) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpbound := Real.rpow_le_rpow (norm_nonneg (highRayPoint Z h t)) hn' hp
  calc
    _ = t^k*‖f (highRayPoint Z h t)‖ := by
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht0]
    _ ≤ t^k*(C*Real.exp (-(highRayPoint Z h t).re/2)*‖highRayPoint Z h t‖^p) :=
      mul_le_mul_of_nonneg_left (hbound _ hx0 hn) (pow_nonneg ht0 k)
    _ ≤ t^k*(C*Real.exp (-(49/100)*t)*(5*t)^p) := by
      gcongr
    _ = C*5^p*(t^((k : ℝ)+p)*Real.exp (-(49/100)*t)) := by
      rw [Real.mul_rpow (by norm_num) ht0,Real.rpow_add (by linarith : 0 < t),
        Real.rpow_natCast]
      ring

theorem highRay_gaugedSlowSolution_decay (q : ℂ) (M k : ℕ) (hq : -1 < q.re)
    (Z h : ℝ) (hh : h=1 ∨ h= -1)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) :
    Tendsto (fun t : ℝ => (t : ℂ)^k*gaugedSlowSolution q M (highRayPoint Z h t))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := gaugedSlowSolution_polynomial_envelope q M hq
  exact highRay_envelope_tendsto_zero _ _ C k (by positivity) hC hbound Z h hh hZ hZ'

theorem highRay_gaugedSlowSolution_derivative_decay (q : ℂ) (M k : ℕ)
    (hq : -1 < q.re) (Z h : ℝ) (hh : h=1 ∨ h= -1)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) :
    Tendsto (fun t : ℝ => (t : ℂ)^k*deriv (gaugedSlowSolution q M) (highRayPoint Z h t))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := gaugedSlowSolution_derivative_polynomial_envelope q M hq
  exact highRay_envelope_tendsto_zero _ _ C k (by positivity) hC hbound Z h hh hZ hZ'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularRayFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual positive flux on the straight outgoing contour. -/

namespace DefocusingNLS

theorem highRayWave_deriv (q : ℂ) (M : ℕ) (Z h t : ℝ)
    (hq : -1 < q.re) (ht : 0 ≤ t) :
    deriv (highRayWave q M Z h) t =
      highRayTangent h*deriv (gaugedSlowSolution q M) (highRayPoint Z h t) := by
  have hx : 0 ≤ (highRayPoint Z h t).re := by
    rw [highRayPoint_re]
    dsimp [highRayU]
    positivity
  have hd := (hasDerivAt_gaugedSlowSolution q M (highRayPoint Z h t) hq hx
    (highRayPoint_ne_zero Z h t ht)).differentiableAt.hasDerivAt
  change deriv (fun s : ℝ => gaugedSlowSolution q M (highRayPoint Z h s)) t =
    highRayTangent h*deriv (gaugedSlowSolution q M) (highRayPoint Z h t)
  simpa only [Function.comp_def,smul_eq_mul] using
    (hd.scomp t (hasDerivAt_highRayPoint Z h t)).deriv

theorem hasDerivAt_highRayActualFlux (q : ℂ) (M : ℕ) (Z h t : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) (ht : 0 ≤ t) :
    HasDerivAt (highRayActualFlux q M Z h)
      (highRayL Z t*Complex.normSq
          (deriv (highRayWave q M Z h) t+
            (highRayCorrection t/highRayL Z t : ℝ)*highRayWave q M Z h t)+
        highRayPotential (3-(((M : ℂ)+1)/2-q).re) (M : ℝ) Z t*
          Complex.normSq (highRayWave q M Z h t)) t := by
  let γ := highRayPoint Z h
  let g := fun _ : ℝ => highRayTangent h
  let U := highRayWave q M Z h
  let A := fun s => γ s/(g s)^2
  let E : ℂ := ((M : ℂ)+1)/2-q
  let V : ℂ := γ t/4+(M : ℂ)^2/(4*γ t)
  obtain ⟨hu,_,hv,_,hL⟩ := highRay_bounds Z t hZ hZ' ht
  have hu0 : 0 < highRayU t := by linarith
  have hL0 : highRayL Z t ≠ 0 := by linarith
  have hx : 0 ≤ (γ t).re := by rw [highRayPoint_re]; exact hu0.le
  have hx0 : γ t ≠ 0 := highRayPoint_ne_zero Z h t ht
  have hs : γ t ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [highRayPoint_re]
    exact hu0
  have hg0 : g t ≠ 0 := by
    intro hz
    have hn := highRayTangent_normSq h hh
    change Complex.normSq (g t)=1 at hn
    rw [hz,Complex.normSq_zero] at hn
    norm_num at hn
  have hg : HasDerivAt g (-(0 : ℂ)*g t) t := by simpa using hasDerivAt_const t (highRayTangent h)
  have hF := analyticOnNhd_gaugedSlowSolution q M hq (γ t) hs
  have hU : HasDerivAt U (deriv U t) t :=
    (hF.differentiableAt.hasDerivAt.scomp t (hasDerivAt_highRayPoint Z h t)).differentiableAt.hasDerivAt
  have hU' : HasDerivAt (deriv U) (deriv (deriv U) t) t :=
    (analytic_path_hasDerivAt_deriv (gaugedSlowSolution q M) γ g t hF
      (hasDerivAt_highRayPoint Z h) (-(0 : ℂ)*g t) hg).differentiableAt.hasDerivAt
  have hA := hasDerivAt_kineticCoefficient γ g t 0 (hasDerivAt_highRayPoint Z h t) hg hg0
  have hODE := gaugedSlowSolution_path_equation q M γ g t 0 hq hx hx0 hg0
    (hasDerivAt_highRayPoint Z h) hg
  change -A t*deriv (deriv U) t-(1/g t+0*A t)*deriv U t+V*U t=E*U t at hODE
  have hd := hasDerivAt_highAngularFlux_completed A highRayCorrection U t
    (highRayL Z t) (highRayN Z t) (highRayCorrection t/highRayL Z t)
    (5/(1+(3/2)*t)^2) 0 0 h (1/g t) V E (deriv U t) (deriv (deriv U) t) hh
    (highRay_kinetic_coefficient Z h t hh)
    (by field_simp [hL0] <;> ring)
    (by simpa using hA) (by simpa using hasDerivAt_highRayCorrection t ht)
    hU hU' (by simpa only [mul_zero,zero_mul,sub_zero,add_zero,Complex.ofReal_zero] using hODE)
  have hV : V.re = highRayU t/4+
      (M : ℝ)^2*highRayU t/(4*(highRayU t^2+highRayV Z t^2)) := by
    convert! highAngular_radialPotential_re (highRayU t) (highRayV Z t) h M hh hv.ne' using 1
    all_goals try with_reducible_and_instances rfl
    simp only [V,γ,highRayPoint,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring_nf
  norm_num only [mul_zero,zero_mul,zero_div,Complex.ofReal_zero,sub_zero,add_zero,pow_two] at hd
  have hc : V.re-E.re+5/(1+(3/2)*t)^2-
      highRayL Z t*(highRayCorrection t/highRayL Z t)^2 =
      highRayPotential (3-E.re) (M : ℝ) Z t := by
    rw [hV]
    dsimp only [highRayPotential]
    rw [highRayCorrection_quotient t ht]
    have hden : 1+(3/2)*t ≠ 0 := by positivity
    field_simp [hL0,hden]
    ring
  simp only [pow_two] at hc
  rw [hc] at hd
  exact hd


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularFluxLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Vanishing of the actual outgoing flux at infinity. -/

open Filter Topology
namespace DefocusingNLS

theorem highRayPoint_affine (Z h t : ℝ) :
    highRayPoint Z h t = highRayPoint Z h 0+(t : ℂ)*highRayTangent h := by
  apply Complex.ext <;>
    norm_num [highRayPoint,highRayTangent,highRayU,highRayV,Complex.mul_re,
      Complex.mul_im] <;> ring

theorem highRayCorrection_tendsto :
    Tendsto highRayCorrection atTop (𝓝 (11/6)) := by
  have htop : Tendsto (fun t : ℝ => 1+(3/2)*t) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<3/2) tendsto_id)
  have hi := tendsto_inv_atTop_zero.comp htop
  have he : Tendsto (fun t : ℝ => (11/6)-(10/3)*(1+(3/2)*t)⁻¹) atTop (𝓝 (11/6)) := by
    simpa only [mul_zero,sub_zero,Function.comp_def] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (11/6 : ℝ)) atTop (𝓝 (11/6))).sub
        (hi.const_mul (10/3))
  apply he.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp [highRayCorrection]
  field_simp [show 1+(3/2)*t ≠ 0 by positivity]
  ring

theorem highRayActualFlux_tendsto_zero (q : ℂ) (M : ℕ) (Z h : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) :
    Tendsto (highRayActualFlux q M Z h) atTop (𝓝 0) := by
  let U := highRayWave q M Z h
  let g := highRayTangent h
  have hU : Tendsto U atTop (𝓝 0) := by
    change Tendsto (fun t => gaugedSlowSolution q M (highRayPoint Z h t)) atTop (𝓝 0)
    simpa only [pow_zero,one_mul] using highRay_gaugedSlowSolution_decay q M 0 hq Z h hh hZ hZ'
  have htU : Tendsto (fun t : ℝ => (t : ℂ)*U t) atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ => (t : ℂ)*gaugedSlowSolution q M (highRayPoint Z h t)) atTop (𝓝 0)
    simpa only [pow_one] using highRay_gaugedSlowSolution_decay q M 1 hq Z h hh hZ hZ'
  have hD : Tendsto (deriv U) atTop (𝓝 0) := by
    have hl := (highRay_gaugedSlowSolution_derivative_decay q M 0 hq Z h hh hZ hZ').const_mul g
    simp only [pow_zero,one_mul,mul_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (highRayWave_deriv q M Z h t hq ht).symm
  have hg0 : g ≠ 0 := by
    have hn := highRayTangent_normSq h hh
    change Complex.normSq g=1 at hn
    intro hz
    rw [hz,Complex.normSq_zero] at hn
    norm_num at hn
  have hAU : Tendsto (fun t : ℝ => (highRayPoint Z h t/g^2)*star (U t)) atTop (𝓝 0) := by
    have hl := ((hU.star).const_mul (highRayPoint Z h 0/g^2)).add
      ((htU.star).const_mul (1/g))
    simp only [star_zero,mul_zero,add_zero] at hl
    apply hl.congr'
    filter_upwards with t
    conv_rhs => rw [highRayPoint_affine]
    change highRayPoint Z h 0/g^2*star (U t)+1/g*star ((t : ℂ)*U t) =
      ((highRayPoint Z h 0+(t : ℂ)*g)/g^2)*star (U t)
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
    field_simp [hg0]
  have hp := hAU.mul hD
  simp only [mul_zero] at hp
  have hraw := Complex.continuous_re.tendsto 0 |>.comp hp
  have hsquare := Complex.continuous_normSq.tendsto 0 |>.comp hU
  have hcor := highRayCorrection_tendsto.mul hsquare
  change Tendsto (fun t => (highRayPoint Z h t/g^2*star (U t)*deriv U t).re+
    highRayCorrection t*Complex.normSq (U t)) atTop (𝓝 0)
  simpa only [Function.comp_def,mul_zero,Complex.zero_re,Complex.normSq_zero,add_zero]
    using hraw.add hcor

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularFluxSign
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing ray has strictly negative initial flux in high angular degree. -/

open Set Filter Topology
namespace DefocusingNLS

theorem highRayActualFlux_deriv_nonneg (q : ℂ) (M : ℕ) (Z h t : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1) (hM : 9 ≤ M)
    (hσ : -(1/32 : ℝ) ≤ 3-(((M : ℂ)+1)/2-q).re)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) (ht : 0 ≤ t) :
    0 ≤ deriv (highRayActualFlux q M Z h) t := by
  rw [(hasDerivAt_highRayActualFlux q M Z h t hq hh hZ hZ' ht).deriv]
  have hL := (highRay_bounds Z t hZ hZ' ht).2.2.2.2
  have hV := highRayPotential_pos _ (M : ℝ) Z t hσ (by exact_mod_cast hM) hZ hZ' ht
  exact add_nonneg (mul_nonneg (by linarith) (Complex.normSq_nonneg _))
    (mul_nonneg hV.le (Complex.normSq_nonneg _))

theorem highRayActualFlux_monotoneOn (q : ℂ) (M : ℕ) (Z h : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1) (hM : 9 ≤ M)
    (hσ : -(1/32 : ℝ) ≤ 3-(((M : ℂ)+1)/2-q).re)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) :
    MonotoneOn (highRayActualFlux q M Z h) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · intro t ht
    exact (hasDerivAt_highRayActualFlux q M Z h t hq hh hZ hZ' ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hasDerivAt_highRayActualFlux q M Z h t hq hh hZ hZ'
      (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    exact highRayActualFlux_deriv_nonneg q M Z h t hq hh hM hσ hZ hZ' (interior_subset ht)

theorem highRayActualFlux_nonpos (q : ℂ) (M : ℕ) (Z h t : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1) (hM : 9 ≤ M)
    (hσ : -(1/32 : ℝ) ≤ 3-(((M : ℂ)+1)/2-q).re)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) (ht : 0 ≤ t) :
    highRayActualFlux q M Z h t ≤ 0 := by
  apply ge_of_tendsto (highRayActualFlux_tendsto_zero q M Z h hq hh hZ hZ')
  filter_upwards [eventually_ge_atTop t] with s hs
  exact highRayActualFlux_monotoneOn q M Z h hq hh hM hσ hZ hZ' ht (ht.trans hs) hs

theorem highRayActualFlux_initial_neg (q : ℂ) (M : ℕ) (Z h : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1) (hM : 9 ≤ M)
    (hσ : -(1/32 : ℝ) ≤ 3-(((M : ℂ)+1)/2-q).re)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) :
    highRayActualFlux q M Z h 0 < 0 := by
  by_contra hn
  have hzero : highRayActualFlux q M Z h 0 = 0 := le_antisymm
    (highRayActualFlux_nonpos q M Z h 0 hq hh hM hσ hZ hZ' le_rfl) (le_of_not_gt hn)
  have hz (t : ℝ) (ht : 0 ≤ t) : highRayActualFlux q M Z h t = 0 := by
    apply le_antisymm (highRayActualFlux_nonpos q M Z h t hq hh hM hσ hZ hZ' ht)
    rw [← hzero]
    exact highRayActualFlux_monotoneOn q M Z h hq hh hM hσ hZ hZ' (by simp only [mem_Ici, le_refl]) ht ht
  obtain ⟨R,hR,hH⟩ := regularizedSlowSolution_nonzero_at_large_norm q (M+1) hq
  let t : ℝ := 2*R+2
  have ht : 0 < t := by dsimp [t] <;> linarith
  have hx : 0 ≤ (highRayPoint Z h t).re := by
    rw [highRayPoint_re]
    dsimp [highRayU]
    positivity
  have hnR : R ≤ ‖highRayPoint Z h t‖ := by
    have hle := (le_abs_self (highRayPoint Z h t).re).trans (Complex.abs_re_le_norm _)
    rw [highRayPoint_re] at hle
    dsimp [highRayU,t] at hle
    linarith
  have hG : slowGauge M (highRayPoint Z h t) ≠ 0 := by
    unfold slowGauge
    apply mul_ne_zero (Complex.exp_ne_zero _)
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (highRayPoint_ne_zero Z h t ht.le))
  have hU : highRayWave q M Z h t ≠ 0 := by
    change slowGauge M (highRayPoint Z h t)*regularizedSlowSolution q (M+1) (highRayPoint Z h t) ≠ 0
    exact mul_ne_zero hG (hH _ hx hnR)
  have hderiv : 0 < deriv (highRayActualFlux q M Z h) t := by
    rw [(hasDerivAt_highRayActualFlux q M Z h t hq hh hZ hZ' ht.le).deriv]
    have hL := (highRay_bounds Z t hZ hZ' ht.le).2.2.2.2
    have hV := highRayPotential_pos _ (M : ℝ) Z t hσ (by exact_mod_cast hM) hZ hZ' ht.le
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (Complex.normSq_nonneg _))
      (mul_pos hV (Complex.normSq_pos.mpr hU))
  have he : highRayActualFlux q M Z h =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hz s hs.le
  have hd0 := he.deriv_eq
  rw [deriv_const] at hd0
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularArcFluxSign
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The negative outgoing flux propagates across the corner and the initial arc. -/

open Set
namespace DefocusingNLS

theorem highAngular_actualFlux_join (q : ℂ) (M : ℕ) (Z h : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1) (hZ : 2704/1000 ≤ Z) :
    highRayActualFlux q M Z h 0-highArcActualFlux q M Z h (highArcAngle/2) =
      (highRayCorrection 0-highArcCorrection Z (highArcAngle/2))*
        Complex.normSq (highRayWave q M Z h 0) := by
  have ha : 0 ≤ highArcAngle := Real.arccos_nonneg _
  have hj := highContour_join Z h
  have hU : highArcWave q M Z h (highArcAngle/2)=highRayWave q M Z h 0 := by
    dsimp only [highArcWave,highRayWave]
    rw [hj.1]
  have hD : deriv (highArcWave q M Z h) (highArcAngle/2)=deriv (highRayWave q M Z h) 0 := by
    rw [highArcWave_deriv q M Z h _ hq hh hZ (by linarith) (by linarith),
      highRayWave_deriv q M Z h 0 hq le_rfl,hj.1,hj.2]
  unfold highRayActualFlux highArcActualFlux highAngularFlux
  dsimp only
  rw [hU,hD,hj.1,hj.2]
  ring

theorem highArcActualFlux_monotoneOn (q : ℂ) (M : ℕ) (Z h : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1)
    (hσ : -(1/32 : ℝ) ≤ 3-(((M : ℂ)+1)/2-q).re) (hZ : 2704/1000 ≤ Z) :
    MonotoneOn (highArcActualFlux q M Z h) (Icc 0 (highArcAngle/2)) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 (highArcAngle/2)) :=
    hasDerivAt_highArcActualFlux q M Z h t hq hh hZ (by linarith [ht.1]) (by linarith [ht.2])
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (highArcAngle/2))
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have hti := interior_subset ht
    rw [(hd t hti).deriv]
    have hgeo := highArc_geometry Z (2*t) hZ (by linarith [hti.1]) (by linarith [hti.2])
    have hV := highArcPotential_pos _ (M : ℝ) Z (2*t) hσ hZ
      (by linarith [hti.1]) (by linarith [hti.2])
    exact add_nonneg (mul_nonneg hgeo.2.2.1 (Complex.normSq_nonneg _))
      (mul_nonneg hV.le (Complex.normSq_nonneg _))

theorem highArcActualFlux_initial_neg (q : ℂ) (M : ℕ) (Z h : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1) (hM : 9 ≤ M)
    (hσ : -(1/32 : ℝ) ≤ 3-(((M : ℂ)+1)/2-q).re)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000) :
    highArcActualFlux q M Z h 0 < 0 := by
  have ha : 0 ≤ highArcAngle/2 := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have hmono := highArcActualFlux_monotoneOn q M Z h hq hh hσ hZ
    (show (0 : ℝ) ∈ Icc 0 (highArcAngle/2) from ⟨le_rfl,ha⟩)
    (show highArcAngle/2 ∈ Icc 0 (highArcAngle/2) from ⟨ha,le_rfl⟩) ha
  have hjump : 0 ≤ highRayActualFlux q M Z h 0-highArcActualFlux q M Z h (highArcAngle/2) := by
    rw [highAngular_actualFlux_join q M Z h hq hh hZ]
    exact mul_nonneg (highCorrection_join Z hZ hZ').le (Complex.normSq_nonneg _)
  have hneg := highRayActualFlux_initial_neg q M Z h hq hh hM hσ hZ hZ'
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularBoundaryFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Cancellation of the two matched jets at the initial contour endpoint. -/

namespace DefocusingNLS

theorem gaugedFlux_product_identity (x G H D A : ℂ) :
    (x*star (G*H)*(G*(D+A*H))).re =
      Complex.normSq G*((x*star H*D).re+(x*A).re*Complex.normSq H) := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

theorem gaugedFlux_at_imaginary_boundary (x G H D : ℂ) (M : ℕ)
    (hx : x.re=0) (hx0 : x ≠ 0) :
    (x*star (G*H)*(G*(D+((M : ℂ)/(2*x)-1/2)*H))).re =
      Complex.normSq G*((x*star H*D).re+(M : ℝ)/2*Complex.normSq H) := by
  rw [gaugedFlux_product_identity]
  have he : x*((M : ℂ)/(2*x)-1/2)=(M : ℂ)/2-x/2 := by
    field_simp [hx0]
  rw [he]
  norm_num [Complex.div_re,hx]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularInitialFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual initial flux is a scaled cone form of the ungauged boundary jet. -/

namespace DefocusingNLS

theorem highArcActualFlux_initial (q : ℂ) (M : ℕ) (Z h : ℝ)
    (hq : -1 < q.re) (hh : h=1 ∨ h= -1) (hZ : 2704/1000 ≤ Z) :
    let x : ℂ := -Complex.I*(h*Z : ℝ)
    highArcActualFlux q M Z h 0 = Complex.normSq (slowGauge M x)*
      coneForm ((M : ℝ)-2*Z) x (regularizedSlowSolution q (M+1) x)
        (deriv (regularizedSlowSolution q (M+1)) x) := by
  intro x
  have hx : x.re=0 := by simp [x]
  have hx0 : x ≠ 0 := by
    intro hz
    have hi := congrArg Complex.im hz
    rcases hh with rfl | rfl <;> norm_num [x] at hi <;> linarith
  have hpoint : highArcPoint Z h 0=x := by
    simp [highArcPoint,highArcU,highArcV,x]
    ring
  have htangent : highArcTangent h 0=1 := by simp [highArcTangent]
  have hcorrection : highArcCorrection Z 0= -Z := by
    simp [highArcCorrection,highArcL,highArcN,highArcU,highArcV]
  unfold highArcActualFlux highAngularFlux
  dsimp only
  rw [highArcWave_deriv q M Z h 0 hq hh hZ (by norm_num)
      (by simpa only [mul_zero,highArcAngle] using Real.arccos_nonneg (99/101 : ℝ)),hpoint,htangent,hcorrection]
  simp only [one_pow,div_one,one_mul]
  dsimp only [highArcWave]
  rw [hpoint,(hasDerivAt_gaugedSlowSolution q M x hq hx.ge hx0).deriv]
  unfold gaugedSlowSolution
  rw [gaugedFlux_at_imaginary_boundary x (slowGauge M x)
    (regularizedSlowSolution q (M+1) x) (deriv (regularizedSlowSolution q (M+1)) x) M hx hx0,
    Complex.normSq_mul]
  dsimp only [coneForm]
  ring

theorem conjugate_boundary_gauge_normSq (M : ℕ) (Z : ℝ) :
    Complex.normSq (slowGauge M (-Complex.I*(Z : ℂ))) =
      Complex.normSq (slowGauge M (Complex.I*(Z : ℂ))) := by
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    slowGauge_norm,slowGauge_norm]
  simp only [Complex.neg_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,neg_zero,
    zero_div,Real.exp_zero,one_mul,neg_mul,norm_neg]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HighAngularMatching
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Matched nonzero outgoing jets are incompatible with the high-angular flux sign. -/

namespace DefocusingNLS

theorem highAngular_matched_jets_impossible (qp qm : ℂ) (M : ℕ) (Z : ℝ)
    (hqp : -1 < qp.re) (hqm : -1 < qm.re) (hM : 9 ≤ M)
    (hσp : -(1/32 : ℝ) ≤ 3-(((M : ℂ)+1)/2-qp).re)
    (hσm : -(1/32 : ℝ) ≤ 3-(((M : ℂ)+1)/2-qm).re)
    (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000)
    (c : ℂ)
    (hH : regularizedSlowSolution qm (M+1) (Complex.I*Z) =
      c*regularizedSlowSolution qp (M+1) (-Complex.I*Z))
    (hD : deriv (regularizedSlowSolution qm (M+1)) (Complex.I*Z) =
      c*deriv (regularizedSlowSolution qp (M+1)) (-Complex.I*Z)) : False := by
  have hpneg := highArcActualFlux_initial_neg qp M Z 1 hqp (Or.inl rfl) hM hσp hZ hZ'
  have hmneg := highArcActualFlux_initial_neg qm M Z (-1) hqm (Or.inr rfl) hM hσm hZ hZ'
  have hp := highArcActualFlux_initial qp M Z 1 hqp (Or.inl rfl) hZ
  have hm := highArcActualFlux_initial qm M Z (-1) hqm (Or.inr rfl) hZ
  dsimp only at hp hm
  simp only [one_mul,Complex.ofReal_neg,mul_neg,neg_mul,neg_neg] at hp hm
  have hG := conjugate_boundary_gauge_normSq M Z
  simp only [neg_mul] at hG hH hD
  rw [hG] at hp
  let K : ℝ := (M : ℝ)-2*Z
  let H := regularizedSlowSolution qm (M+1) (Complex.I*Z)
  let D := deriv (regularizedSlowSolution qm (M+1)) (Complex.I*Z)
  have he : Complex.normSq c*highArcActualFlux qp M Z 1 0+highArcActualFlux qm M Z (-1) 0 =
      Complex.normSq (slowGauge M (Complex.I*Z))*
        (coneForm K (-Complex.I*Z) H D+coneForm K (Complex.I*Z) H D) := by
    dsimp only [K,H,D]
    simp only [neg_mul]
    rw [hp,hm,hH,hD]
    simp only [coneForm_scale]
    ring
  have hsum : coneForm K (-Complex.I*Z) H D+coneForm K (Complex.I*Z) H D =
      K*Complex.normSq H := by
    simp only [coneForm,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [hsum] at he
  have hK : 0 ≤ K := by
    have hMr : (9 : ℝ) ≤ M := by exact_mod_cast hM
    dsimp [K]
    linarith
  have hnonneg : 0 ≤ Complex.normSq c*highArcActualFlux qp M Z 1 0+
      highArcActualFlux qm M Z (-1) 0 := by
    rw [he]
    exact mul_nonneg (Complex.normSq_nonneg _) (mul_nonneg hK (Complex.normSq_nonneg _))
  have hneg : Complex.normSq c*highArcActualFlux qp M Z 1 0+
      highArcActualFlux qm M Z (-1) 0 < 0 :=
    add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hpneg.le) hmneg
  exact (not_lt_of_ge hnonneg) hneg

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeHighAngularSpectrum
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! High-angular exclusion for the actual outgoing matching determinant. -/

open Matrix
namespace DefocusingNLS

theorem free_high_angular_nonzero (ell : ℕ) (b Z : ℝ) (z : ℂ)
    (hell : 4 ≤ ell) (hZ : 2704/1000 ≤ Z) (hZ' : Z ≤ 2706/1000)
    (hz : -(1/32 : ℝ) ≤ z.re) : spectralSlowDeterminant ell b Z z ≠ 0 := by
  let qp := spectralQ ell 1 b z
  let qm := spectralQ ell (-1) b z
  have hq (h : ℝ) : -1 < (spectralQ ell h b z).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have hZ0 : Z ≠ 0 := by linarith
  intro hdet
  obtain ⟨c,hc⟩ := matchingColumnDeterminant_eq_zero_imp_smul
    (slowBoundaryColumn qp (ell+6) (Complex.I*Z))
    (slowBoundaryColumn qm (ell+6) (-Complex.I*Z))
    (slowBoundaryColumn_ne_zero qp (ell+6) (Complex.I*Z) (hq 1) (by simp) (by simpa using hZ0)) hdet
  rw [slowBoundaryColumn_eq_jet qp (ell+6) (Complex.I*Z) (hq 1) (by simp) (by simpa using hZ0),
    slowBoundaryColumn_eq_jet qm (ell+6) (-Complex.I*Z) (hq (-1)) (by simp) (by simpa using hZ0)] at hc
  have hH := congrFun hc 0
  have hD := congrFun hc 1
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Pi.smul_apply,smul_eq_mul,neg_neg,
    neg_mul] at hH hD
  have hD' : deriv (regularizedSlowSolution qm (ell+6)) (Complex.I*Z) =
      c*deriv (regularizedSlowSolution qp (ell+6)) (-Complex.I*Z) := by
    simpa only [neg_mul,mul_neg,neg_inj] using hD
  have hσ (h : ℝ) : -(1/32 : ℝ) ≤ 3-((((ell+5 : ℕ) : ℂ)+1)/2-spectralQ ell h b z).re := by
    simp only [Complex.sub_re,Complex.div_re,Complex.add_re,Complex.natCast_re,
      spectralQ_re]
    norm_num
    linarith
  apply highAngular_matched_jets_impossible qp qm (ell+5) Z (hq 1) (hq (-1)) (by omega)
    (hσ 1) (hσ (-1)) hZ hZ' c
  · simpa only [show ell+5+1=ell+6 by omega,neg_mul] using hH
  · simpa only [show ell+5+1=ell+6 by omega] using hD'

theorem free_high_angular_nonzero_on_disk (ell : ℕ) (b Z : ℝ) (z : ℂ)
    (hell : 4 ≤ ell) (hD : (b,Z) ∈ freeMatchingDisk)
    (hz : -(1/32 : ℝ) ≤ z.re) : spectralSlowDeterminant ell b Z z ≠ 0 := by
  obtain ⟨_,hZ⟩ := freeMatchingDisk_subset_certificate_box hD
  obtain ⟨hlo,hhi⟩ := abs_le.mp hZ
  exact free_high_angular_nonzero ell b Z z hell (by linarith) (by linarith) hz

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeOutgoingSpectrum
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complete free outgoing count on the manuscript's parameter disk. -/

namespace DefocusingNLS

theorem free_high_angular_count (ell : ℕ) (b Z : ℝ) (hell : 4 ≤ ell)
    (hD : (b,Z) ∈ freeMatchingDisk) :
    closedCountingHalfPlaneZeroCount (spectralSlowDeterminant ell b Z)=0 := by
  unfold closedCountingHalfPlaneZeroCount
  have hz : ∀ z : {z : ℂ | -(1/32 : ℝ) ≤ z.re},
      analyticOrderAt (spectralSlowDeterminant ell b Z) z.1 = 0 := by
    intro z
    exact analyticOrderAt_eq_zero.mpr (Or.inr
      (free_high_angular_nonzero_on_disk ell b Z z hell hD z.2))
  simp only [hz,tsum_zero]

theorem free_outgoing_count (hR : RectangleRouche) (ell : ℕ) (b Z : ℝ)
    (hD : (b,Z) ∈ freeMatchingDisk) :
    closedCountingHalfPlaneZeroCount (spectralSlowDeterminant ell b Z)=
      (freeOutgoingCount ell : ℕ∞) := by
  by_cases hl : ell < 4
  · have h := free_low_angular_count hR ⟨ell,hl⟩ b Z hD
    interval_cases ell <;> simpa [freeOutgoingCount,SeparatorArithmetic.positiveRootCount] using h
  · have he : 4 ≤ ell := by omega
    rw [free_high_angular_count ell b Z he hD]
    simp [freeOutgoingCount,show ell≠0 by omega,show ell≠1 by omega]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeOutgoingNonvanishing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The zero outgoing count excludes every free zero in angular degree at
least two, including the boundary of the counting half-plane. -/

namespace DefocusingNLS

theorem free_outgoing_nonzero (hR : RectangleRouche) (ell : ℕ) (hell : 2 ≤ ell)
    (b Z : ℝ) (hD : (b,Z) ∈ freeMatchingDisk) (lam : ℂ)
    (hhalf : -(1/32 : ℝ)≤lam.re) : spectralSlowDeterminant ell b Z lam≠0 := by
  have hZ : Z≠0 := by
    have hh := (abs_le.mp (freeMatchingDisk_subset_certificate_box hD).2).1
    intro hz
    norm_num [hz] at hh
  have hc := free_outgoing_count hR ell b Z hD
  have hcount : closedCountingHalfPlaneZeroCount (spectralSlowDeterminant ell b Z)=0 := by
    simpa only [freeOutgoingCount,ite_eq_right (show ell≠0 by omega),
      ite_eq_right (show ell≠1 by omega),Nat.cast_zero] using hc
  let f := fun z : {z : ℂ | -(1/32 : ℝ)≤z.re} =>
    analyticOrderAt (spectralSlowDeterminant ell b Z) z.val
  have hs : Summable f := ⟨_,hasSum_of_isLUB _ (isLUB_sSup (Set.range
    (fun s : Finset {z : ℂ | -(1/32 : ℝ)≤z.re} => ∑ z ∈ s, f z)))⟩
  have ho : analyticOrderAt (spectralSlowDeterminant ell b Z) lam=0 :=
    hs.tsum_eq_zero_iff.mp hcount ⟨lam,hhalf⟩
  exact (analyticAt_spectralSlowDeterminant ell b Z lam hZ hhalf).analyticOrderAt_eq_zero.mp ho

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileQuotientAlgebra
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Denominator and quotient estimates used by the free profile certificate. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

theorem matched_denominator_ne_zero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (r s : ℂ) (ρ : ℝ) (hr : ‖r+s‖ ≤ ρ)
    (hgap : ρ*‖A 0 0‖ < ‖A 0 1-s*A 0 0‖) : A 0 0*r+A 0 1 ≠ 0 := by
  have h := matched_denominator_lower A r s ρ hr
  intro hz
  rw [hz, norm_zero] at h
  linarith

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileNonvanishing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The computed denominator gap proves that the actual free slow profile is nonzero. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

attribute [local irreducible] backwardProduct normalizedMatchingB normalizedMatchingC
  profileProduct

/-- No zero of H occurs anywhere in the certificate's full parameter square. -/
theorem free_profile_nonzero (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) :
    regularizedSlowSolution (-Complex.I*(((centerB : ℝ)+b : ℝ) : ℂ)) 6
      (-(Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ))) ≠ 0 := by
  let q : ℂ := -Complex.I*(((centerB : ℝ)+b : ℝ) : ℂ)
  let s : ℂ := Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ)
  let R := normalizedMatchingB q 6 s 34/normalizedMatchingC q 6 s 34
  let A : Matrix (Fin 2) (Fin 2) ℂ := normalizedProfile b z
  obtain ⟨hC, hR⟩ := profile_tail_disk b z hz
  have hg := normalized_denominator_gap b z hb hz
  simp only [← Complex.ofReal_add] at hg
  have hn : A 0 0*R+A 0 1 ≠ 0 := by
    apply matched_denominator_ne_zero A R (s/5) (((centerZ : ℝ)+z)/5) hR
    dsimp only [A, s]
    linarith
  have hq : -1 < q.re := by dsimp [q] <;> norm_num
  have hsre : s.re = 0 := by simp [s]
  have hsim : s.im ≠ 0 := by simpa [s] using (actualZ_pos z hz).ne'
  have hc := congrFun (normalizedMatching_ratio_column q 5 34 s (by decide)
    hq hsre hsim hC) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul, slowBoundaryColumn] at hc
  intro hH
  have he : A 0 0*R+A 0 1 = 0 := by
    dsimp only [A, normalizedProfile]
    unfold profileProduct
    simp only [Matrix.smul_apply, smul_eq_mul]
    have he0 : regularizedSlowSolution q 6 (-s) = 0 := hH
    rw [he0, mul_zero] at hc
    change backwardProduct 5 s q 34 0 0*R+backwardProduct 5 s q 34 0 1 = 0 at hc
    calc
      _ = ((Nat.factorial 34 : ℂ)⁻¹/centralM)*
        (backwardProduct 5 s q 34 0 0*R+backwardProduct 5 s q 34 0 1) := by
          change (((Nat.factorial 34 : ℂ)⁻¹*backwardProduct 5 s q 34 0 0)/centralM)*R+
            ((Nat.factorial 34 : ℂ)⁻¹*backwardProduct 5 s q 34 0 1)/centralM = _
          ring
      _ = 0 := by rw [hc]; ring
  exact hn he

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeSpectralDisk
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual limiting shooting parameters lie in the same exact disk used
by the free spectral certificates. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingR_sq (w : RadialShootingDisk) :
    (radialShootingR w)^2/4=radialShootingZ w := by
  have hz := (disk_coordinates w).2
  have hzpos : 0 ≤ radialShootingZ w := by
    have hh := (abs_le.mp hz).1
    norm_num [radius,centerZ] at hh
    dsimp only [radialShootingZ]
    norm_num [centerZ]
    linarith
  dsimp only [radialShootingR]
  rw [mul_pow,Real.sq_sqrt hzpos]
  ring

theorem radialShooting_freeMatchingDisk (w : RadialShootingDisk) :
    (radialShootingB w,(radialShootingR w)^2/4)∈freeMatchingDisk := by
  rw [radialShootingR_sq]
  have hw : ‖w.val‖≤(radius : ℝ) := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using w.property
  have hs := (sq_le_sq₀ (norm_nonneg w.val) (by norm_num [radius] : (0 : ℝ) ≤ radius)).mpr hw
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hs
  simpa [freeMatchingDisk,radialShootingB,radialShootingZ,centerB,centerZ,radius,pow_two] using hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Schwarz conjugation of the actual regularized H integral and its boundary column. -/

open MeasureTheory
namespace DefocusingNLS

theorem star_cpow_of_mem_slit (x q : ℂ) (hx : x ∈ Complex.slitPlane) :
    star (x^q)=(star x)^(star q) := by
  simpa only [Complex.star_def,Complex.conj_conj] using
    (Complex.conj_cpow x (star q) (Complex.slitPlane_arg_ne_pi hx)).symm

theorem regularizedSlowKernel_star (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : x ∈ Complex.slitPlane) (u : ℝ) (hu : 0 < u) :
    star (regularizedSlowKernel q m x u)=regularizedSlowKernel (star q) m (star x) u := by
  have hp := star_cpow_of_mem_slit (u : ℂ) (q-1) (Complex.ofReal_mem_slitPlane.mpr hu)
  have hb := star_cpow_of_mem_slit (1+(u : ℂ)/x) ((m : ℂ)-1-q)
    (one_add_real_div_mem_slitPlane_of_slit x hx hu.le)
  simp only [regularizedSlowKernel,regularizingBracket,star_mul,star_sub,star_one,hp,hb]
  simp only [star_natCast,star_one,star_add,star_div₀,Complex.star_def,
    Complex.conj_ofReal,← Complex.exp_conj,map_neg]
  ring

theorem regularizedSlowSolution_star (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : x ∈ Complex.slitPlane) :
    star (regularizedSlowSolution q m x)=regularizedSlowSolution (star q) m (star x) := by
  have hi : star (∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u)=
      ∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel (star q) m (star x) u := by
    rw [Complex.star_def,← integral_conj]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact regularizedSlowKernel_star q m x hx u hu
  simp only [regularizedSlowSolution,star_mul,star_add,star_one,star_inv₀,hi,
    star_cpow_of_mem_slit x (-q) hx,star_neg]
  rw [Complex.star_def,← Complex.Gamma_conj]
  ring

theorem slowBoundaryColumn_star (q : ℂ) (m : ℕ) (s : ℂ)
    (hs : -s ∈ Complex.slitPlane) :
    star (slowBoundaryColumn q m s)=slowBoundaryColumn (star q) m (star s) := by
  ext i
  fin_cases i
  · change star (regularizedSlowSolution q m (-s))=regularizedSlowSolution (star q) m (-star s)
    simpa only [star_neg] using regularizedSlowSolution_star q m (-s) hs
  · change star (q*regularizedSlowSolution (q+1) (m+1) (-s))=
      star q*regularizedSlowSolution (star q+1) (m+1) (-star s)
    rw [star_mul,regularizedSlowSolution_star (q+1) (m+1) (-s) hs]
    simp only [star_add,star_one,star_neg]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeSymmetryZeros
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The free matching condition forces the phase, translation and scaling
zeros at 0, 1/2 and 1. These identities use the actual H columns. -/

namespace DefocusingNLS
open ProfileCertificate

private theorem stationary_column_shifts (q s : ℂ) (hq : q.re=0) (hq0 : q≠0)
    (hs : s.re=0) (hs0 : s≠0) (hd : slowBoundaryColumn q 6 s 1=0) :
    slowBoundaryColumn (q+1) 7 s 0=0 ∧
      slowBoundaryColumn (q+1) 6 s 1 = -slowBoundaryColumn (q+1) 6 s 0 := by
  have hH : regularizedSlowSolution (q+1) 7 (-s)=0 := by
    change q*regularizedSlowSolution (q+1) 7 (-s)=0 at hd
    exact (mul_eq_zero.mp hd).resolve_left hq0
  refine ⟨hH,?_⟩
  have ha := regularizedSlowSolution_adjacent (q+1) 6 (-s)
    (by simp [hq]) (by simp [hs]) (neg_ne_zero.mpr hs0)
  rw [hH] at ha
  change (q+1)*regularizedSlowSolution (q+1+1) 7 (-s) =
    -regularizedSlowSolution (q+1) 6 (-s)
  linear_combination -ha

private theorem stationary_column_pair_zeros (q s : ℂ) (hq : q.re=0) (hq0 : q≠0)
    (hs : s.re=0) (hs0 : s≠0) (hd : slowBoundaryColumn q 6 s 1=0) :
    matchingColumnDeterminant (slowBoundaryColumn q 6 s)
      (slowBoundaryColumn (star q) 6 (star s))=0 ∧
    matchingColumnDeterminant (slowBoundaryColumn (q+1) 7 s)
      (slowBoundaryColumn (star q+1) 7 (star s))=0 ∧
    matchingColumnDeterminant (slowBoundaryColumn (q+1) 6 s)
      (slowBoundaryColumn (star q+1) 6 (star s))=0 := by
  have hsim : s.im≠0 := by
    intro hi
    exact hs0 (Complex.ext hs hi)
  have hslit : -s∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hsim))
  have hstar := congrFun (slowBoundaryColumn_star q 6 s hslit) 1
  change star (slowBoundaryColumn q 6 s 1) = slowBoundaryColumn (star q) 6 (star s) 1 at hstar
  rw [hd,star_zero] at hstar
  have hqm : (star q).re=0 := by simpa only [Complex.star_def,Complex.conj_re] using hq
  have hsm : (star s).re=0 := by simpa only [Complex.star_def,Complex.conj_re] using hs
  have hp := stationary_column_shifts q s hq hq0 hs hs0 hd
  have hm := stationary_column_shifts (star q) (star s) hqm
    (star_ne_zero.mpr hq0) hsm (star_ne_zero.mpr hs0) hstar.symm
  refine ⟨?_,?_,?_⟩
  · simp only [matchingColumnDeterminant,hd,hstar.symm,mul_zero,zero_mul,sub_self]
  · simp only [matchingColumnDeterminant,hp.1,hm.1,zero_mul,mul_zero,sub_self]
  · rw [matchingColumnDeterminant,hp.2,hm.2]
    ring

theorem free_spectral_symmetry_zeros (b Z : ℝ) (hb : b≠0) (hZ : Z≠0)
    (hd : deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6)
      (-Complex.I*(Z : ℂ))=0) :
    spectralSlowDeterminant 0 b Z 0=0 ∧
      spectralSlowDeterminant 1 b Z (1/2)=0 ∧
      spectralSlowDeterminant 0 b Z 1=0 := by
  let q := -Complex.I*(b : ℂ)
  let s := Complex.I*(Z : ℂ)
  have hq : q.re=0 := by simp [q]
  have hs : s.re=0 := by simp [s]
  have hq0 : q≠0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast hb)
  have hs0 : s≠0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hZ)
  have hsim : s.im≠0 := by simpa [s] using hZ
  have hcol : slowBoundaryColumn q 6 s 1=0 := by
    rw [slowBoundaryColumn_eq_jet q 6 s (by simp [hq]) hs hsim]
    simpa only [Matrix.cons_val_one,Matrix.cons_val_zero,neg_mul,neg_zero,q,s] using congrArg Neg.neg hd
  have hz := stationary_column_pair_zeros q s hq hq0 hs hs0 hcol
  have hqm : star q=Complex.I*(b : ℂ) := by
    simp only [q,star_mul,star_neg,Complex.star_def,Complex.conj_I,Complex.conj_ofReal,neg_neg]
    ring
  have hsm : star s= -Complex.I*(Z : ℂ) := by
    simp only [s,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    ring
  have hq0p : spectralQ 0 1 b 0=q := by simp [spectralQ,q]
  have hq0m : spectralQ 0 (-1) b 0=star q := by rw [hqm]; simp [spectralQ]
  have hqtp : spectralQ 1 1 b (1/2)=q+1 := by simp [spectralQ,q] <;> ring
  have hqtm : spectralQ 1 (-1) b (1/2)=star q+1 := by rw [hqm]; simp [spectralQ] <;> ring
  have hqsp : spectralQ 0 1 b 1=q+1 := by simp [spectralQ,q] <;> ring
  have hqsm : spectralQ 0 (-1) b 1=star q+1 := by rw [hqm]; simp [spectralQ] <;> ring
  simpa only [spectralSlowDeterminant,hq0p,hq0m,hqtp,hqtm,hqsp,hqsm,
    hsm,s,Nat.reduceAdd,neg_mul] using hz

theorem radialShooting_stationary_of_matching (w : RadialShootingDisk)
    (hw : diskProfile w=0) :
    deriv (regularizedSlowSolution (-Complex.I*(radialShootingB w : ℂ)) 6)
      (-Complex.I*(radialShootingZ w : ℂ))=0 := by
  obtain ⟨hb,hz⟩ := disk_coordinates w
  have hZ : 0 < radialShootingZ w := by
    have hh := (abs_le.mp hz).1
    norm_num [radius,centerZ] at hh
    dsimp only [radialShootingZ]
    norm_num [centerZ]
    linarith
  have hn : regularizedSlowSolution (-Complex.I*(radialShootingB w : ℂ)) 6
      (-Complex.I*(radialShootingZ w : ℂ))≠0 := by
    simpa only [radialShootingB,radialShootingZ,neg_mul] using
      free_profile_nonzero w.val.re w.val.im hb hz
  change freeProfileJ (radialShootingB w) (radialShootingZ w)=0 at hw
  rw [freeProfileJ_eq_log_derivative _ _ hZ] at hw
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp hw).resolve_right hn)

theorem radialFree_spectral_symmetry_zeros (w : RadialShootingDisk)
    (hw : diskProfile w=0) :
    spectralSlowDeterminant 0 (radialShootingB w) ((radialShootingR w)^2/4) 0=0 ∧
      spectralSlowDeterminant 1 (radialShootingB w) ((radialShootingR w)^2/4) (1/2)=0 ∧
      spectralSlowDeterminant 0 (radialShootingB w) ((radialShootingR w)^2/4) 1=0 := by
  rw [radialShootingR_sq]
  have hb : radialShootingB w≠0 := by
    have hh := (radialShooting_geometry w).1.1
    linarith
  have hZ : radialShootingZ w≠0 := by
    have hR := (radialShooting_geometry w).2.1
    have hh := radialShootingR_sq w
    intro hz
    rw [hz] at hh
    nlinarith [sq_nonneg (radialShootingR w)]
  exact free_spectral_symmetry_zeros _ _ hb hZ (radialShooting_stationary_of_matching w hw)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeRootClassification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The counted free zeros are exactly the three symmetry values. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem free_spectral_zero_card_bound (hR : RectangleRouche) (ell : ℕ) (b Z : ℝ)
    (hD : (b,Z)∈freeMatchingDisk)
    (S : Finset {z : ℂ | -(1/32 : ℝ)≤z.re})
    (hz : ∀ z ∈ S, spectralSlowDeterminant ell b Z z.val=0) :
    (S.card : ℕ∞)≤(freeOutgoingCount ell : ℕ∞) := by
  classical
  let f := fun z : {z : ℂ | -(1/32 : ℝ)≤z.re} =>
    analyticOrderAt (spectralSlowDeterminant ell b Z) z.val
  have hs : Summable f := ⟨_,hasSum_of_isLUB _ (isLUB_sSup (Set.range
    (fun s : Finset {z : ℂ | -(1/32 : ℝ)≤z.re} => ∑ z ∈ s, f z)))⟩
  have hZ : Z≠0 := by
    have hh := (abs_le.mp (freeMatchingDisk_subset_certificate_box hD).2).1
    intro he
    norm_num [he] at hh
  calc
    (S.card : ℕ∞) = ∑ _z ∈ S, (1 : ℕ∞) := by simp
    _ ≤ ∑ z ∈ S, f z := by
      apply Finset.sum_le_sum
      intro z hzs
      apply Order.one_le_iff_ne_zero.mpr
      exact (analyticAt_spectralSlowDeterminant ell b Z z hZ z.property).analyticOrderAt_ne_zero.mpr
        (hz z hzs)
    _ ≤ ∑' z, f z := hs.sum_le_tsum S (fun _ _ => zero_le)
    _ = (freeOutgoingCount ell : ℕ∞) := free_outgoing_count hR ell b Z hD

theorem radialFree_phase_scaling_zeros (hR : RectangleRouche) (w : RadialShootingDisk)
    (hw : diskProfile w=0) (lam : ℂ) (hhalf : -(1/32 : ℝ)≤lam.re) :
    spectralSlowDeterminant 0 (radialShootingB w) ((radialShootingR w)^2/4) lam=0 ↔
      lam=0 ∨ lam=1 := by
  classical
  obtain ⟨h0,_ht,h1⟩ := radialFree_spectral_symmetry_zeros w hw
  constructor
  · intro hz
    by_contra h
    push Not at h
    let a : {z : ℂ | -(1/32 : ℝ)≤z.re} := ⟨0,by norm_num⟩
    let b : {z : ℂ | -(1/32 : ℝ)≤z.re} := ⟨1,by norm_num⟩
    let c : {z : ℂ | -(1/32 : ℝ)≤z.re} := ⟨lam,hhalf⟩
    have hc := free_spectral_zero_card_bound hR 0 _ _ (radialShooting_freeMatchingDisk w)
      {a,b,c} (by
        intro z hzS
        simp only [Finset.mem_insert,Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact hz)
    have hab : a≠b := by intro he; have := congrArg Subtype.val he; norm_num [a,b] at this
    have hac : a≠c := by intro he; exact h.1 (congrArg Subtype.val he).symm
    have hbc : b≠c := by intro he; exact h.2 (congrArg Subtype.val he).symm
    norm_num [Finset.card_insert_of_notMem,hab,hac,hbc,freeOutgoingCount] at hc
  · rintro (rfl | rfl)
    · exact h0
    · exact h1

theorem radialFree_translation_zero (hR : RectangleRouche) (w : RadialShootingDisk)
    (hw : diskProfile w=0) (lam : ℂ) (hhalf : -(1/32 : ℝ)≤lam.re) :
    spectralSlowDeterminant 1 (radialShootingB w) ((radialShootingR w)^2/4) lam=0 ↔
      lam=1/2 := by
  classical
  have ht := (radialFree_spectral_symmetry_zeros w hw).2.1
  constructor
  · intro hz
    by_contra h
    let a : {z : ℂ | -(1/32 : ℝ)≤z.re} := ⟨1/2,by norm_num⟩
    let b : {z : ℂ | -(1/32 : ℝ)≤z.re} := ⟨lam,hhalf⟩
    have hc := free_spectral_zero_card_bound hR 1 _ _ (radialShooting_freeMatchingDisk w)
      {a,b} (by
        intro z hzS
        simp only [Finset.mem_insert,Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl
        · exact ht
        · exact hz)
    have hab : a≠b := by intro he; exact h (congrArg Subtype.val he).symm
    norm_num [Finset.card_insert_of_notMem,hab,freeOutgoingCount] at hc
  · rintro rfl
    exact ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeSpectralClassification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact free spectral classification at every matched limiting profile. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialFree_spectral_zero_iff_oai (hR : RectangleRouche) (w : RadialShootingDisk)
    (hw : diskProfile w=0) (ell : ℕ) (lam : ℂ) (hhalf : -(1/32 : ℝ)≤lam.re) :
    spectralSlowDeterminant ell (radialShootingB w) ((radialShootingR w)^2/4) lam=0 ↔
      (ell=0 ∧ (lam=0 ∨ lam=1)) ∨ (ell=1 ∧ lam=1/2) := by
  by_cases h0 : ell=0
  · subst ell
    simpa only [true_and,zero_ne_one,false_and,or_false] using
      radialFree_phase_scaling_zeros hR w hw lam hhalf
  by_cases h1 : ell=1
  · subst ell
    simpa only [one_ne_zero,false_and,true_and,false_or] using
      radialFree_translation_zero hR w hw lam hhalf
  have hn := free_outgoing_nonzero hR ell (by omega) _ _
    (radialShooting_freeMatchingDisk w) lam hhalf
  simp only [h0,h1,false_and,false_or,hn,iff_self]

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialFree_spectral_zero_iff_oai := @OAI.DefocusingNLS.radialFree_spectral_zero_iff_oai
