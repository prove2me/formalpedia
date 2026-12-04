-- Prove2me | Definitions.hex_8d.hex_92.Def_QED_E109_counterexample_lemmas
-- name    : QED_E109_counterexample_lemmas
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T15:30:50.354662+00:00
-- url     : https://prove2.me/theorems/8d929a40-6be6-542e-ae44-2110f6c8b427
-- title:
--   Lemmas for the dimension-three counterexample to QED-E109
-- statement:
--   Analytic lemmas for a counterexample to QED-E109 in dimension three.
--
--   QED-E109 asks whether, for $n\ge3$, $1<p<\frac{n+2}{n-2}$ and $e\ne0$, there is no positive $u\in C^2(\mathbb R^n)$ with
--
--   $$-\Delta u(x)=u(x+e)^p .$$
--
--   This bundle contains the first half of a construction of such a solution for $n=3$ and every $p$ with $3<p<5$ (between the Serrin and the Sobolev exponents). It provides: coordinates and the Newtonian potential in $\mathbb R^3$ with its derivative estimates; the Fowler (Emden) profile and the inverse of its linearized operator on weighted spaces; a fast decaying dilation profile of the shifted equation; and the analysis of a critical core where these profiles are glued. The remaining steps (core splitting, a damped bilateral train of profiles, its estimates and the final fixed point) and the proof of $\neg\,\mathrm{Claim}$ are in the disproof submitted to the theorem `OpenProblems.QEDE109.claim`, which imports this bundle.
--
--   The file contains theorems as well as definitions because a disproof may import only definitions.
-- source:
--   QED open problem QED-E109, https://floration.github.io/QED/#QED-E109 (construction for n = 3, 3 < p < 5)

import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Logic.Function.Iterate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Definitions.hex_e9.hex_0f.Def_QED_E109

section
-- source module QED.E109.Coordinates

/-!
# Euclidean coordinates and fast decay

The Euclidean domain and the coordinate domain are related by a continuous linear equivalence.
The critical bubble identifies the space of continuous functions with inverse linear decay
with the standard Banach space of bounded continuous functions.
-/

set_option autoImplicit false

noncomputable section

open scoped BoundedContinuousFunction

namespace QED.E109

/-- Euclidean three dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Euclidean four dimensional space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Bounded continuous coordinates for the fast decay space. -/
abbrev Core := E3 →ᵇ ℝ

/-- The scaling exponent of the nonlinear equation. -/
def alpha (p : ℝ) : ℝ := 2 / (p - 1)

/-- The exponent of the Newtonian tail under dilation. -/
def beta (p : ℝ) : ℝ := 1 - alpha p

/-- The excess of the exponent over the integrability threshold. -/
def tau (p : ℝ) : ℝ := p - 3

/-- The first coordinate vector in the coordinate domain. -/
def piShift : Fin 3 → ℝ := Pi.single 0 1

/-- The first coordinate vector in the Euclidean domain. -/
def shift : E3 := EuclideanSpace.single 0 1

/-- The standard Euclidean coordinate vectors. -/
def coordinateVector (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The identity of coordinates as a continuous linear equivalence. -/
def coordinateEquiv : E3 ≃L[ℝ] (Fin 3 → ℝ) :=
  EuclideanSpace.equiv (Fin 3) ℝ

/-- Transport of a Euclidean function to the coordinate domain. -/
def toPi (u : E3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  u (coordinateEquiv.symm x)

/-- The positive radial critical bubble. -/
def criticalBubble (x : E3) : ℝ :=
  (3 : ℝ) ^ (1 / 4 : ℝ) / (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)

/-- Physical functions represented by bounded critical bubble quotients. -/
def decodeCore (q : Core) (x : E3) : ℝ := criticalBubble x * q x

/-- A coordinate derivative in the Euclidean orthonormal basis. -/
def coordinateDerivative (f : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ f x (coordinateVector i)

/-- The scaling exponents satisfy the dimension three identities. -/
theorem scaling_identities (p : ℝ) (hp : 1 < p) :
    alpha p * (p - 1) = 2 ∧ alpha p + beta p = 1 ∧
      beta p * p - beta p = tau p := by
  have ha : alpha p * (p - 1) = 2 := by
    unfold alpha
    have hden : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
    exact div_mul_cancel₀ 2 hden
  refine ⟨ha, ?_, ?_⟩
  · unfold beta
    ring
  · unfold beta tau
    nlinarith only [ha]

/-- The critical bubble is positive. -/
theorem criticalBubble_pos (x : E3) : 0 < criticalBubble x := by
  unfold criticalBubble
  positivity

/-- The critical bubble is smooth. -/
theorem criticalBubble_smooth : ContDiff ℝ ⊤ criticalBubble := by
  have hb : ContDiff ℝ ⊤ (fun x : E3 => 1 + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hd : ContDiff ℝ ⊤ (fun x : E3 => (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) :=
    hb.rpow_const_of_ne (fun x => by positivity)
  unfold criticalBubble
  exact contDiff_const.div hd (fun x => by positivity)

/-- The critical bubble and the inverse linear weight are uniformly comparable. -/
theorem criticalBubble_bounds (x : E3) :
    (3 : ℝ) ^ (1 / 4 : ℝ) / (1 + ‖x‖) ≤ criticalBubble x ∧
      criticalBubble x ≤
        Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) / (1 + ‖x‖) := by
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  have ha : 0 < 1 + ‖x‖ := by positivity
  have hb : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hb
  have hc : 0 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h₁ : Real.sqrt (1 + ‖x‖ ^ 2) ≤ 1 + ‖x‖ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨ha.le, by nlinarith only [hn]⟩
  have h₂ : 1 + ‖x‖ ≤ Real.sqrt 2 * Real.sqrt (1 + ‖x‖ ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [sq_nonneg (‖x‖ - 1)]
  unfold criticalBubble
  rw [← Real.sqrt_eq_rpow]
  constructor
  · exact div_le_div_of_nonneg_left hc hs h₁
  · apply (div_le_div_iff₀ hs ha).mpr
    calc
      (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + ‖x‖) ≤
          (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt 2 * Real.sqrt (1 + ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h₂ hc
      _ = Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (1 + ‖x‖ ^ 2) := by ring

/-- A bounded quotient gives the exact critical bubble weighted estimate. -/
theorem decodeCore_bound (q : Core) (x : E3) :
    |decodeCore q x| ≤ ‖q‖ * criticalBubble x := by
  have hq : |q x| ≤ ‖q‖ := by
    rw [← Real.norm_eq_abs]
    exact q.norm_coe_le_norm x
  rw [decodeCore, abs_mul, abs_of_pos (criticalBubble_pos x), mul_comm (criticalBubble x)]
  exact mul_le_mul_of_nonneg_right hq (criticalBubble_pos x).le

/-- The norm of bounded core coordinates is their uniform physical quotient norm. -/
theorem core_norm_characterization (q : Core) (M : ℝ) (hM : 0 ≤ M) :
    ‖q‖ ≤ M ↔ ∀ x, |decodeCore q x| ≤ M * criticalBubble x := by
  rw [BoundedContinuousFunction.norm_le hM]
  constructor
  · intro h x
    have hx := h x
    rw [Real.norm_eq_abs] at hx
    rw [decodeCore, abs_mul, abs_of_pos (criticalBubble_pos x), mul_comm (criticalBubble x)]
    exact mul_le_mul_of_nonneg_right hx (criticalBubble_pos x).le
  · intro h x
    have hx := h x
    rw [decodeCore, abs_mul, abs_of_pos (criticalBubble_pos x),
      mul_comm (criticalBubble x)] at hx
    rw [Real.norm_eq_abs]
    by_contra! hlt
    exact (not_lt_of_ge hx) (mul_lt_mul_of_pos_right hlt (criticalBubble_pos x))

/-- Physical core functions are continuous. -/
theorem decodeCore_continuous (q : Core) : Continuous (decodeCore q) := by
  exact criticalBubble_smooth.continuous.mul q.continuous

/-- The coordinate shift is nonzero. -/
theorem piShift_ne_zero : piShift ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 3)
  simp [piShift] at h0

/-- The Euclidean shift is nonzero. -/
theorem shift_ne_zero : shift ≠ 0 := by
  simp [shift]

/-- Coordinate transport identifies the two shifts. -/
theorem coordinateEquiv_shift : coordinateEquiv shift = piShift := by
  rfl

/-- Coordinate transport commutes with translation by the fixed shift. -/
theorem toPi_translate (u : E3 → ℝ) (x : Fin 3 → ℝ) :
    toPi u (x + piShift) = u (coordinateEquiv.symm x + shift) := by
  unfold toPi
  rw [map_add, ← coordinateEquiv_shift, coordinateEquiv.symm_apply_apply]

/-- Composition with the coordinate equivalence preserves twice continuous differentiability. -/
theorem toPi_contDiff {u : E3 → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (toPi u) := by
  exact hu.comp coordinateEquiv.symm.contDiff

/-- Composition with the coordinate equivalence preserves strict positivity. -/
theorem toPi_pos {u : E3 → ℝ} (hu : ∀ x, 0 < u x) :
    ∀ x, 0 < toPi u x := by
  intro x
  exact hu (coordinateEquiv.symm x)

/-- The published second derivative trace equals the Euclidean Laplacian under transport. -/
theorem laplacian_transport {u : E3 → ℝ} (hu : ContDiff ℝ 2 u)
    (x : Fin 3 → ℝ) :
    OpenProblems.QEDE109.laplacian (toPi u) x =
      Laplacian.laplacian u (coordinateEquiv.symm x) := by
  let L : (Fin 3 → ℝ) →L[ℝ] E3 := coordinateEquiv.symm.toContinuousLinearMap
  have hcomp : iteratedFDeriv ℝ 2 (toPi u) x =
      (iteratedFDeriv ℝ 2 u (coordinateEquiv.symm x)).compContinuousLinearMap
        (fun _ => L) := by
    exact L.iteratedFDeriv_comp_right hu x (by norm_num)
  rw [OpenProblems.QEDE109.laplacian,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hs : L (Pi.single i (1 : ℝ)) = EuclideanSpace.basisFun (Fin 3) ℝ i := by
    rw [EuclideanSpace.basisFun_apply]; rfl
  have hv : (fun j : Fin 2 => L (![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] j)) =
      ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] := by
    funext j
    fin_cases j <;> simp [hs]
  calc
    _ = iteratedFDeriv ℝ 2 (toPi u) x ![Pi.single i 1, Pi.single i 1] := by
      simp [iteratedFDeriv_two_apply]
    _ = _ := by
      rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply, hv]

/-- A Euclidean solution yields a solution for the published coordinate Laplacian. -/
theorem solution_transport {p : ℝ} {u : E3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x)
    (heq : ∀ x, -(Laplacian.laplacian u x) = u (x + shift) ^ p) :
    ContDiff ℝ 2 (toPi u) ∧ (∀ x, 0 < toPi u x) ∧
      ∀ x, -(OpenProblems.QEDE109.laplacian (toPi u) x) =
        toPi u (x + piShift) ^ p := by
  refine ⟨toPi_contDiff hu, toPi_pos hpos, ?_⟩
  intro x
  rw [laplacian_transport hu x, toPi_translate]
  exact heq (coordinateEquiv.symm x)

end QED.E109
end

end

section
-- source module QED.E109.NewtonKernel

/-!
# Newtonian potentials in dimension three

The inverse distance kernel, radial shell identities, weighted estimates, and elementary
regularization lemmas give the regularity of positive integral equation solutions.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace QED.E109

/-- The Newtonian kernel, with value zero at the origin. -/
def kernel (x : E3) : ℝ := (4 * Real.pi * ‖x‖)⁻¹

/-- The Newtonian potential with respect to Euclidean volume. -/
def newton (f : E3 → ℝ) (x : E3) : ℝ :=
  ∫ y : E3, kernel (x - y) * f y

/-- The Newtonian potential evaluated one unit forward in the first coordinate. -/
def shiftedNewton (f : E3 → ℝ) (x : E3) : ℝ := newton f (x + shift)

/-- The radius of the disjoint core cells. -/
def cellRadius : ℝ := 1 / 16

/-- The radial source with inverse power decay at infinity. -/
def decaySource (q : ℝ) (x : E3) : ℝ := (1 + ‖x‖) ^ (-q)

/-- A truncated inverse power singularity around the origin. -/
def innerPowerSource (q : ℝ) (x : E3) : ℝ :=
  if ‖x‖ < cellRadius then ‖x‖ ^ (-q) else 0

/-- An inverse power source outside the fixed cell. -/
def outerPowerSource (q : ℝ) (x : E3) : ℝ :=
  if cellRadius < ‖x‖ then ‖x‖ ^ (-q) else 0

/-- The mass integral of a radial source inside a radius. -/
def radialMass (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, s ^ 2 * q s

/-- The radial tail integral of a source. -/
def radialTail (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Ioi r, s * q s

/-- The smooth inverse distance regularization. -/
def regularizedKernel (δ : ℝ) (x : E3) : ℝ :=
  (4 * Real.pi * Real.sqrt (‖x‖ ^ 2 + δ ^ 2))⁻¹

/-- The potential of the smooth regularized kernel. -/
def regularizedNewton (δ : ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  ∫ y : E3, regularizedKernel δ (x - y) * f y

/-- The positive Poisson approximate identity obtained from the regularized kernel. -/
def poissonApprox (δ : ℝ) (x : E3) : ℝ :=
  3 * δ ^ 2 / (4 * Real.pi * (‖x‖ ^ 2 + δ ^ 2) ^ (5 / 2 : ℝ))

/-- Convolution against the explicit Poisson approximate identity. -/
def poissonConvolution (δ : ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  ∫ y : E3, poissonApprox δ (x - y) * f y

/-- The Newtonian kernel is nonnegative. -/
theorem kernel_nonneg (x : E3) : 0 ≤ kernel x := by
  unfold kernel
  positivity

/-- The Newtonian kernel is smooth away from the origin. -/
theorem kernel_smooth :
    ContDiffOn ℝ ⊤ kernel ({0}ᶜ : Set E3) := by
  intro x hx
  have hn : x ≠ 0 := by simpa using hx
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hn
  have hd : ContDiffAt ℝ ⊤ (fun z : E3 => 4 * Real.pi * ‖z‖) x :=
    contDiffAt_const.mul (contDiffAt_norm ℝ hn)
  exact (hd.inv (by positivity)).contDiffWithinAt

/-- The regularization at zero is the original kernel, including its value at zero. -/
theorem regularizedKernel_zero_eq : regularizedKernel 0 = kernel := by
  funext x
  simp [regularizedKernel, kernel, Real.sqrt_sq (norm_nonneg x)]

/-- Express the regularized kernel by a real power of its nonnegative squared radius. -/
theorem regularizedKernel_rpow_eq (δ : ℝ) :
    regularizedKernel δ =
      fun x : E3 => (4 * Real.pi)⁻¹ * (‖x‖ ^ 2 + δ ^ 2) ^ (-1 / 2 : ℝ) := by
  funext x
  rw [regularizedKernel, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    Real.rpow_neg (by positivity : 0 ≤ ‖x‖ ^ 2 + δ ^ 2), ← Real.sqrt_eq_rpow]
  simp [mul_inv_rev, mul_comm]

/-- The first Fréchet derivative, at any point with positive squared regularized radius. -/
theorem regularizedKernel_fderiv (δ : ℝ) (x : E3)
    (hx : 0 < ‖x‖ ^ 2 + δ ^ 2) :
    fderiv ℝ (regularizedKernel δ) x =
      (-((4 * Real.pi)⁻¹ * (‖x‖ ^ 2 + δ ^ 2) ^ (-3 / 2 : ℝ))) • innerSL ℝ x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (δ ^ 2)
  have hd := (h.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hx.ne')).const_mul
    ((4 * Real.pi)⁻¹)
  have he : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
  rw [regularizedKernel_rpow_eq, hd.fderiv, he]
  ext v
  simp only [two_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The squared-radius power occurring in the singular gradient. -/
theorem norm_sq_neg_three_halves (x : E3) :
    (‖x‖ ^ 2) ^ (-3 / 2 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast_mul (norm_nonneg x) 2 (-3 / 2)]
  norm_num [Real.rpow_neg (norm_nonneg x)]

/-- The norm of the regularized derivative before estimating the radial power. -/
theorem regularizedKernel_fderiv_norm (δ : ℝ) (x : E3)
    (hx : 0 < ‖x‖ ^ 2 + δ ^ 2) :
    ‖fderiv ℝ (regularizedKernel δ) x‖ =
      (4 * Real.pi)⁻¹ * (‖x‖ ^ 2 + δ ^ 2) ^ (-3 / 2 : ℝ) * ‖x‖ := by
  rw [regularizedKernel_fderiv δ x hx, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]

/-- The Euclidean norm of the first derivative of the kernel is explicit. -/
theorem kernel_derivative_norm (x : E3) (hx : x ≠ 0) :
    ‖fderiv ℝ kernel x‖ = (4 * Real.pi * ‖x‖ ^ 2)⁻¹ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [← regularizedKernel_zero_eq,
    regularizedKernel_fderiv_norm 0 x (by positivity)]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, norm_sq_neg_three_halves]
  field_simp [Real.pi_ne_zero, hn.ne']

/-- The trace of the Hessian of the regularized inverse distance in dimension three. -/
theorem regularized_kernel_laplacian_formula (δ : ℝ) (x : E3)
    (hx : 0 < ‖x‖ ^ 2 + δ ^ 2) :
    Laplacian.laplacian (regularizedKernel δ) x =
      -(3 * δ ^ 2 * (4 * Real.pi)⁻¹ * (‖x‖ ^ 2 + δ ^ 2) ^ (-5 / 2 : ℝ)) := by
  let c : ℝ := (4 * Real.pi)⁻¹
  let A : ℝ := ‖x‖ ^ 2 + δ ^ 2
  have hA : 0 < A := hx
  let g : E3 → ℝ := fun z => -(c * (‖z‖ ^ 2 + δ ^ 2) ^ (-3 / 2 : ℝ))
  let L : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  let B : ℝ := 3 * c * A ^ (-5 / 2 : ℝ)
  have hcont : Continuous (fun z : E3 => ‖z‖ ^ 2 + δ ^ 2) := by fun_prop
  have hp : ∀ᶠ z in nhds x, 0 < ‖z‖ ^ 2 + δ ^ 2 :=
    (isOpen_lt continuous_const hcont).mem_nhds hx
  have he : fderiv ℝ (regularizedKernel δ) =ᶠ[nhds x] (fun z => g z • L z) := by
    filter_upwards [hp] with z hz
    exact regularizedKernel_fderiv δ z hz
  have hg : HasFDerivAt g (B • L x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (δ ^ 2)
    have hd := ((h.rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hx.ne')).const_mul c).neg
    have hexp : (-3 / 2 : ℝ) - 1 = -5 / 2 := by norm_num
    rw [hexp] at hd
    have hd' : HasFDerivAt g
        (-(c • (((-3 / 2 : ℝ) * A ^ (-5 / 2 : ℝ)) • (2 • L x)))) x := hd
    have hD : -(c • (((-3 / 2 : ℝ) * A ^ (-5 / 2 : ℝ)) • (2 • L x))) =
        B • L x := by
      ext v
      simp only [B, two_smul, neg_apply, smul_apply, add_apply, smul_eq_mul]
      ring
    rw [hD] at hd'
    exact hd'
  have hder := hg.smul L.hasFDerivAt
  have hessian : fderiv ℝ (fderiv ℝ (regularizedKernel δ)) x =
      g x • L + (B • L x).smulRight (L x) := by
    rw [he.fderiv_eq]
    exact hder.fderiv
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hterm (i : Fin 3) :
      iteratedFDeriv ℝ 2 (regularizedKernel δ) x ![b i, b i] =
        g x + B * (L x (b i)) ^ 2 := by
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ (regularizedKernel δ)) x (b i) (b i) = _
    rw [hessian]
    have hnorm : L (b i) (b i) = 1 := by
      change innerSL ℝ (b i) (b i) = 1
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i]
      norm_num
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, hnorm, mul_one]
    ring
  have hsum : (∑ i : Fin 3, (L x (b i)) ^ 2) = ‖x‖ ^ 2 := by
    calc
      _ = ∑ i : Fin 3, ‖L x (b i)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Real.norm_eq_abs, sq_abs]
      _ = _ := by
        change (∑ i : Fin 3, ‖inner ℝ x (b i)‖ ^ 2) = ‖x‖ ^ 2
        exact b.sum_sq_norm_inner_left x
  have htrace : Laplacian.laplacian (regularizedKernel δ) x =
      3 * g x + B * ‖x‖ ^ 2 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    change (∑ i : Fin 3, iteratedFDeriv ℝ 2 (regularizedKernel δ) x ![b i, b i]) = _
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    norm_num
  have hpow : A ^ (-3 / 2 : ℝ) = A ^ (-5 / 2 : ℝ) * A := by
    calc
      _ = A ^ ((-5 / 2 : ℝ) + 1) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_add hA, Real.rpow_one]
  rw [htrace]
  change 3 * (-(c * A ^ (-3 / 2 : ℝ))) + B * ‖x‖ ^ 2 =
    -(3 * δ ^ 2 * c * A ^ (-5 / 2 : ℝ))
  rw [hpow]
  dsimp [B, A]
  ring

/-- The Newtonian kernel is harmonic away from the origin. -/
theorem kernel_harmonic (x : E3) (hx : x ≠ 0) :
    Laplacian.laplacian kernel x = 0 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [← regularizedKernel_zero_eq,
    regularized_kernel_laplacian_formula 0 x (by positivity)]
  simp

/-- The kernel and its first derivative are locally integrable. -/
theorem kernel_local_integrability (R : ℝ) :
    IntegrableOn kernel (Metric.ball (0 : E3) R) ∧
      IntegrableOn (fderiv ℝ kernel) (Metric.ball (0 : E3) R) := by
  have h1 : IntegrableOn (fun t : ℝ => (4 * Real.pi)⁻¹ * t) (Ioo 0 R) :=
    ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h2 : IntegrableOn (fun _ : ℝ => (4 * Real.pi)⁻¹) (Ioo 0 R) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hrad1 : IntegrableOn (fun z : E3 => (4 * Real.pi * ‖z‖)⁻¹)
      (Metric.ball 0 R) := by
    apply (MeasureTheory.integrableOn_fun_norm_addHaar (volume : Measure E3)
      (f := fun t : ℝ => (4 * Real.pi * t)⁻¹)).2
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
    refine IntegrableOn.congr_fun h1 ?_ measurableSet_Ioo
    intro t ht
    field_simp [Real.pi_ne_zero, ht.1.ne']
  have hrad2 : IntegrableOn (fun z : E3 => (4 * Real.pi * ‖z‖ ^ 2)⁻¹)
      (Metric.ball 0 R) := by
    apply (MeasureTheory.integrableOn_fun_norm_addHaar (volume : Measure E3)
      (f := fun t : ℝ => (4 * Real.pi * t ^ 2)⁻¹)).2
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
    refine IntegrableOn.congr_fun h2 ?_ measurableSet_Ioo
    intro t ht
    field_simp [Real.pi_ne_zero, ht.1.ne']
  refine ⟨hrad1, hrad2.mono' (measurable_fderiv ℝ kernel).aestronglyMeasurable ?_⟩
  have hzero : ∀ᵐ z : E3 ∂(volume : Measure E3), z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae hzero] with z hz
  exact (kernel_derivative_norm z hz).le

/-- Angular integration of the inverse distance kernel gives Newton's shell factor. -/
theorem angular_shell_integral (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (1 / 2 : ℝ) * (∫ t in (-1 : ℝ)..1,
      (r ^ 2 + s ^ 2 - 2 * r * s * t) ^ (-1 / 2 : ℝ)) =
        (max r s)⁻¹ := by
  let J : ℝ := ∫ t in (-1 : ℝ)..1,
    (r ^ 2 + s ^ 2 - 2 * r * s * t) ^ (-1 / 2 : ℝ)
  have he := intervalIntegral.mul_integral_comp_sub_mul
    (f := fun t : ℝ => t ^ (-1 / 2 : ℝ)) (a := -1) (b := 1)
    (2 * r * s) (r ^ 2 + s ^ 2)
  rw [show r ^ 2 + s ^ 2 - 2 * r * s * 1 = (r - s) ^ 2 by ring,
    show r ^ 2 + s ^ 2 - 2 * r * s * (-1) = (r + s) ^ 2 by ring,
    integral_rpow (by left; norm_num : -1 < (-1 / 2 : ℝ) ∨
      (-1 / 2 : ℝ) ≠ -1 ∧ (0 : ℝ) ∉ Set.uIcc ((r - s) ^ 2) ((r + s) ^ 2))] at he
  simp only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs] at he
  rw [abs_of_nonneg (by positivity : 0 ≤ r + s)] at he
  change (2 * r * s) * J = (r + s - |r - s|) / (1 / 2) at he
  change (1 / 2 : ℝ) * J = (max r s)⁻¹
  rcases le_total r s with hrs | hsr
  · rw [max_eq_right hrs, abs_of_nonpos (sub_nonpos.mpr hrs)] at *
    have hz : r * (s * J - 2) = 0 := by nlinarith only [he]
    have hv := (mul_eq_zero.mp hz).resolve_left hr.ne'
    field_simp [hs.ne']
    nlinarith only [hv]
  · rw [max_eq_left hsr, abs_of_nonneg (sub_nonneg.mpr hsr)] at *
    have hz : s * (r * J - 2) = 0 := by nlinarith only [he]
    have hv := (mul_eq_zero.mp hz).resolve_left hs.ne'
    field_simp [hr.ne']
    nlinarith only [hv]

/-- The cylindrical radius substitution preserves the weighted radial integral. -/
theorem axial_radius_change (a : ℝ) (h : ℝ → ℝ) :
    (IntegrableOn (fun t => t * h (Real.sqrt (a ^ 2 + t ^ 2))) (Ioi 0) ↔
      IntegrableOn (fun s => s * h s) (Ioi |a|)) ∧
      (∫ t in Ioi (0 : ℝ), t * h (Real.sqrt (a ^ 2 + t ^ 2))) =
        ∫ s in Ioi |a|, s * h s := by
  let v : ℝ → ℝ := fun t => Real.sqrt (a ^ 2 + t ^ 2)
  have hsq (t : ℝ) : v t ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hvpos (t : ℝ) (ht : 0 < t) : 0 < v t := by
    apply Real.sqrt_pos.2
    exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_pos ht)
  have himage : v '' Ioi (0 : ℝ) = Ioi |a| := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : 0 < t := ht
      change |a| < v t
      by_contra! hle
      have hh := (sq_le_sq₀ (hvpos t ht').le (abs_nonneg a)).2 hle
      nlinarith only [hh, hsq t, sq_abs a, sq_pos_of_pos ht']
    · intro hs
      have hs' : |a| < s := hs
      have hs0 : 0 < s := (abs_nonneg a).trans_lt hs'
      have hh : 0 < s ^ 2 - a ^ 2 := by
        have hh' := mul_pos (sub_pos.mpr hs') (add_pos_of_pos_of_nonneg
          hs0 (abs_nonneg a))
        nlinarith only [hh', sq_abs a]
      refine ⟨Real.sqrt (s ^ 2 - a ^ 2), Real.sqrt_pos.2 hh, ?_⟩
      have he : a ^ 2 + (s ^ 2 - a ^ 2) = s ^ 2 := by ring
      dsimp [v]
      rw [Real.sq_sqrt hh.le, he, Real.sqrt_sq hs0.le]
  have hinj : InjOn v (Ioi 0) := by
    intro t ht u hu htu
    have ht' : 0 < t := ht
    have hu' : 0 < u := hu
    have he := congrArg (fun z : ℝ => z ^ 2) htu
    change v t ^ 2 = v u ^ 2 at he
    rw [hsq t, hsq u] at he
    exact (sq_eq_sq₀ ht'.le hu'.le).1 (by linarith only [he])
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt v (t / v t) (Ioi 0) t := by
    have ht' : 0 < t := ht
    have hbase : 0 < a ^ 2 + t ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_pos ht')
    have hpoly : HasDerivAt (fun z : ℝ => a ^ 2 + z ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id t).pow 2).const_add (a ^ 2)
    have hder := hpoly.sqrt hbase.ne'
    have he : (2 * t) / (2 * v t) = t / v t := by
      field_simp [(hvpos t ht').ne']
    change HasDerivAt v ((2 * t) / (2 * v t)) t at hder
    rw [he] at hder
    exact hder.hasDerivWithinAt
  have hweight : EqOn (fun t => |t / v t| • (v t * h (v t)))
      (fun t => t * h (v t)) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have hv := hvpos t ht'
    change |t / v t| • (v t * h (v t)) = t * h (v t)
    rw [abs_of_nonneg (div_nonneg ht'.le hv.le), smul_eq_mul,
      ← mul_assoc, div_mul_cancel₀ _ hv.ne']
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hd hinj (fun s => s * h s)
  have he := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hd hinj (fun s => s * h s)
  rw [himage] at hi he
  change (IntegrableOn (fun t => t * h (v t)) (Ioi 0) ↔
    IntegrableOn (fun s => s * h s) (Ioi |a|)) ∧
    (∫ t in Ioi (0 : ℝ), t * h (v t)) = ∫ s in Ioi |a|, s * h s
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hI
    exact hi.mpr (hI.congr_fun hweight.symm measurableSet_Ioi)
  · intro hI
    exact (hi.mp hI).congr_fun hweight measurableSet_Ioi
  · exact (setIntegral_congr_fun measurableSet_Ioi hweight).symm.trans he.symm

/-- A density depending on an axial coordinate and the full Euclidean radius. -/
def cylindricalDensity (H : ℝ → ℝ → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  H z.1 (Real.sqrt (z.1 ^ 2 + ‖z.2‖ ^ 2))

/-- The same density after substitution of the full radius for the transverse radius. -/
def axialDensity (H : ℝ → ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.1| < z.2 then z.2 * H z.1 z.2 else 0

/-- Measurability is preserved when passing to the axial density. -/
theorem axialDensity_measurable (H : ℝ → ℝ → ℝ)
    (hH : Measurable (fun z : ℝ × ℝ => H z.1 z.2)) :
    Measurable (axialDensity H) := by
  exact Measurable.ite (measurableSet_lt measurable_fst.abs measurable_snd)
    (measurable_snd.mul hH) measurable_const

/-- Transverse radial integration reduces a two-dimensional slice to one dimension. -/
theorem cylindrical_density_slice (H : ℝ → ℝ → ℝ) (a : ℝ) :
    (Integrable (fun z : EuclideanSpace ℝ (Fin 2) => cylindricalDensity H (a, z)) ↔
      Integrable (fun s : ℝ => axialDensity H (a, s))) ∧
      (∫ z : EuclideanSpace ℝ (Fin 2), cylindricalDensity H (a, z)) =
        (2 * Real.pi) * ∫ s : ℝ, axialDensity H (a, s) := by
  have he : (fun s : ℝ => axialDensity H (a, s)) =
      (Ioi |a|).indicator (fun s => s * H a s) := by
    funext s
    by_cases hs : |a| < s
    · simp [axialDensity, hs]
    · simp [axialDensity, hs]
  have hrad := axial_radius_change a (H a)
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  let f : ℝ → ℝ := fun t => H a (Real.sqrt (a ^ 2 + t ^ 2))
  have hi := integrable_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (f := f)
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul] at hi
  have hI := integral_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) f
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, nsmul_eq_mul,
    smul_eq_mul] at hI
  constructor
  · rw [he, integrable_indicator_iff measurableSet_Ioi]
    change Integrable (fun z : EuclideanSpace ℝ (Fin 2) => f ‖z‖) ↔ _
    exact hi.trans hrad.1
  · rw [he, integral_indicator measurableSet_Ioi]
    change (∫ z : EuclideanSpace ℝ (Fin 2), f ‖z‖) = _
    calc
      _ = 2 * (Real.pi * ∫ t in Ioi (0 : ℝ), t * f t) := by
        rw [hvol] at hI
        exact hI
      _ = _ := by
        have hh : (∫ t in Ioi (0 : ℝ), t * f t) =
            ∫ s in Ioi |a|, s * H a s := hrad.2
        rw [hh]
        ring

/-- Integration of a nonnegative cylindrical density by two applications of Fubini. -/
theorem cylindrical_density_integral (H : ℝ → ℝ → ℝ)
    (hH : Measurable (fun z : ℝ × ℝ => H z.1 z.2))
    (hn : ∀ a s, 0 ≤ s → 0 ≤ H a s) (hG : Integrable (axialDensity H)) :
    Integrable (cylindricalDensity H) ∧
      (∫ z : ℝ × EuclideanSpace ℝ (Fin 2), cylindricalDensity H z) =
        (2 * Real.pi) * ∫ z : ℝ × ℝ, axialDensity H z := by
  have hG' : Integrable (axialDensity H) ((volume : Measure ℝ).prod volume) := hG
  have hFmeas : Measurable (cylindricalDensity H) := by
    exact hH.comp (measurable_fst.prodMk
      (by fun_prop : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
        Real.sqrt (z.1 ^ 2 + ‖z.2‖ ^ 2))))
  have hnorm (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
      ‖cylindricalDensity H (a, z)‖ = cylindricalDensity H (a, z) := by
    exact Real.norm_of_nonneg (hn a _ (Real.sqrt_nonneg _))
  have hF : Integrable (cylindricalDensity H)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    apply (integrable_prod_iff hFmeas.aestronglyMeasurable).2
    constructor
    · filter_upwards [hG'.prod_right_ae] with a ha
      exact (cylindrical_density_slice H a).1.mpr ha
    · have he : (fun a : ℝ => ∫ z : EuclideanSpace ℝ (Fin 2),
          ‖cylindricalDensity H (a, z)‖) =
          fun a => (2 * Real.pi) * ∫ s : ℝ, axialDensity H (a, s) := by
        funext a
        simp_rw [hnorm]
        exact (cylindrical_density_slice H a).2
      rw [he]
      exact hG'.integral_prod_left.const_mul _
  refine ⟨hF, ?_⟩
  change (∫ z, cylindricalDensity H z ∂((volume : Measure ℝ).prod
      (volume : Measure (EuclideanSpace ℝ (Fin 2))))) =
    (2 * Real.pi) * ∫ z, axialDensity H z ∂((volume : Measure ℝ).prod volume)
  rw [integral_prod _ hF, integral_prod _ hG', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with a
  exact (cylindrical_density_slice H a).2

/-- The inverse distance angular integral in axial coordinates, away from equal radii. -/
theorem inverse_distance_axial_integral (r s : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hrs : s ≠ r) :
    IntegrableOn (fun a => (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * a))⁻¹) (Ioo (-s) s) ∧
      (∫ a in Ioo (-s) s, (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * a))⁻¹) =
        2 * s * (max r s)⁻¹ := by
  let A : ℝ → ℝ := fun a => (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * a))⁻¹
  have hp (a : ℝ) (ha : a ∈ Icc (-s) s) : 0 < r ^ 2 + s ^ 2 - 2 * r * a := by
    have h₁ : 0 < (r - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hrs.symm)
    have h₂ := mul_nonneg (by positivity : 0 ≤ 2 * r) (sub_nonneg.mpr ha.2)
    nlinarith only [h₁, h₂]
  have hc : Continuous (fun a : ℝ => Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * a)) := by
    fun_prop
  have hA : ContinuousOn A (Icc (-s) s) :=
    hc.continuousOn.inv₀ (fun a ha => (Real.sqrt_pos.2 (hp a ha)).ne')
  refine ⟨hA.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  have hlin : s * (∫ t in (-1 : ℝ)..1, A (s * t)) = ∫ a in (-s)..s, A a := by
    simpa only [smul_eq_mul, mul_neg, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (-1 : ℝ)) (b := 1) A s)
  have he : (∫ t in (-1 : ℝ)..1, A (s * t)) =
      ∫ t in (-1 : ℝ)..1, (r ^ 2 + s ^ 2 - 2 * r * s * t) ^ (-1 / 2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have ha : s * t ∈ Icc (-s) s := by
      constructor
      · have hh := mul_le_mul_of_nonneg_left ht.1 hs.le
        linarith only [hh]
      · have hh := mul_le_mul_of_nonneg_left ht.2 hs.le
        linarith only [hh]
    have hb : 0 ≤ r ^ 2 + s ^ 2 - 2 * r * (s * t) := (hp _ ha).le
    have hexp : -(1 / 2 : ℝ) = -1 / 2 := by ring
    dsimp [A]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hb, hexp]
    congr 1
    ring
  have hJ : (∫ t in (-1 : ℝ)..1,
      (r ^ 2 + s ^ 2 - 2 * r * s * t) ^ (-1 / 2 : ℝ)) = 2 * (max r s)⁻¹ := by
    linarith only [angular_shell_integral r s hr hs]
  change (∫ a in Ioo (-s) s, A a) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    ← hlin, he, hJ]
  ring

/-- The unnormalized inverse distance shell density in axial coordinates. -/
def shellAxialProfile (r : ℝ) (q : ℝ → ℝ) (a s : ℝ) : ℝ :=
  (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * a))⁻¹ * q s

/-- Measurability of the shell density on the axial-radius plane. -/
theorem shellAxialProfile_measurable (r : ℝ) (q : ℝ → ℝ) (hq : Measurable q) :
    Measurable (fun z : ℝ × ℝ => shellAxialProfile r q z.1 z.2) := by
  have h : Measurable (fun z : ℝ × ℝ =>
      (Real.sqrt (r ^ 2 + z.2 ^ 2 - 2 * r * z.1))⁻¹) := by fun_prop
  exact h.mul (hq.comp measurable_snd)

/-- The integral over an axial interval is the radial mass density divided by the larger radius. -/
theorem shell_axial_slice (r : ℝ) (q : ℝ → ℝ) (hr : 0 < r)
    (s : ℝ) (hs : 0 < s) (hrs : s ≠ r) :
    Integrable (fun a : ℝ => axialDensity (shellAxialProfile r q) (a, s)) ∧
      (∫ a : ℝ, axialDensity (shellAxialProfile r q) (a, s)) =
        2 * s ^ 2 * q s * (max r s)⁻¹ := by
  let A : ℝ → ℝ := fun a => (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * a))⁻¹
  have he : (fun a : ℝ => axialDensity (shellAxialProfile r q) (a, s)) =
      (Ioo (-s) s).indicator (fun a => (s * q s) * A a) := by
    funext a
    by_cases ha : |a| < s
    · have ha' : a ∈ Ioo (-s) s := abs_lt.mp ha
      simp [axialDensity, shellAxialProfile, A, ha, ha']; ring
    · have ha' : a ∉ Ioo (-s) s := fun hh => ha (abs_lt.mpr hh)
      simp [axialDensity, ha, ha']
  have hA := inverse_distance_axial_integral r s hr hs hrs
  constructor
  · rw [he, integrable_indicator_iff measurableSet_Ioo]
    exact hA.1.const_mul (s * q s)
  · rw [he, integral_indicator measurableSet_Ioo, integral_const_mul]
    change (s * q s) * (∫ a in Ioo (-s) s, A a) = _
    rw [hA.2]
    ring

/-- Radial moment hypotheses give absolute integrability of the axial shell density. -/
theorem shell_axial_integral (r : ℝ) (q : ℝ → ℝ) (hr : 0 < r)
    (hq : Measurable q) (hn : ∀ s, 0 ≤ s → 0 ≤ q s)
    (hm : IntegrableOn (fun s => s ^ 2 * q s) (Icc 0 r))
    (ht : IntegrableOn (fun s => s * q s) (Ioi r)) :
    Integrable (axialDensity (shellAxialProfile r q)) ∧
      (∫ z : ℝ × ℝ, axialDensity (shellAxialProfile r q) z) =
        2 * (radialMass q r / r + radialTail q r) := by
  let G := axialDensity (shellAxialProfile r q)
  let m₁ : ℝ → ℝ := (Ioc 0 r).indicator (fun s => (2 / r) * (s ^ 2 * q s))
  let m₂ : ℝ → ℝ := (Ioi r).indicator (fun s => 2 * (s * q s))
  let m : ℝ → ℝ := m₁ + m₂
  have hm₁ : Integrable m₁ := by
    apply (integrable_indicator_iff measurableSet_Ioc).2
    exact (hm.mono_set Ioc_subset_Icc_self).const_mul _
  have hm₂ : Integrable m₂ := by
    apply (integrable_indicator_iff measurableSet_Ioi).2
    exact ht.const_mul _
  have hm' : Integrable m := hm₁.add hm₂
  have hmval : (∫ s, m s) = 2 * (radialMass q r / r + radialTail q r) := by
    change (∫ s, (m₁ + m₂) s) = _
    rw [integral_add' hm₁ hm₂]
    unfold m₁ m₂ radialMass radialTail
    rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi,
      integral_const_mul, integral_const_mul, intervalIntegral.integral_of_le hr.le]
    ring
  have hslic (s : ℝ) (hsr : s ≠ r) :
      Integrable (fun a : ℝ => G (a, s)) ∧ (∫ a : ℝ, G (a, s)) = m s := by
    by_cases hs : 0 < s
    · have h := shell_axial_slice r q hr s hs hsr
      refine ⟨h.1, ?_⟩
      change (∫ a : ℝ, axialDensity (shellAxialProfile r q) (a, s)) = _
      rw [h.2]
      by_cases hsr' : s ≤ r
      · have hI : s ∈ Ioc 0 r := ⟨hs, hsr'⟩
        have hJ : s ∉ Ioi r := not_lt_of_ge hsr'
        simp [m, m₁, m₂, hI, hJ, max_eq_left hsr', div_eq_mul_inv]; ring
      · have hsr'' : r < s := lt_of_not_ge hsr'
        have hI : s ∉ Ioc 0 r := fun hh => hsr' hh.2
        have hJ : s ∈ Ioi r := hsr''
        simp [m, m₁, m₂, hI, hJ, max_eq_right hsr''.le]
        field_simp [hs.ne']
    · have he : (fun a : ℝ => G (a, s)) = 0 := by
        funext a
        have h : ¬ |a| < s := fun hh => hs ((abs_nonneg a).trans_lt hh)
        simp [G, axialDensity, h]
      have hI : s ∉ Ioc 0 r := fun hh => hs hh.1
      have hJ : s ∉ Ioi r := fun hh => hs (hr.trans hh)
      rw [he]
      simp [m, m₁, m₂, hI, hJ]
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ r := by
    rw [ae_iff]
    simp
  have hGnon (a s : ℝ) : 0 ≤ G (a, s) := by
    by_cases h : |a| < s
    · have hs : 0 ≤ s := ((abs_nonneg a).trans_lt h).le
      simp only [G, axialDensity, if_pos h, shellAxialProfile]
      exact mul_nonneg hs (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hn s hs))
    · simp [G, axialDensity, h]
  have hGmeas : Measurable G :=
    axialDensity_measurable _ (shellAxialProfile_measurable r q hq)
  have hsliceval : (fun s : ℝ => ∫ a : ℝ, G (a, s)) =ᵐ[volume] m := by
    filter_upwards [hne] with s hs
    exact (hslic s hs).2
  have hG : Integrable G ((volume : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff' hGmeas.aestronglyMeasurable).2
    constructor
    · filter_upwards [hne] with s hs
      exact (hslic s hs).1
    · have he (s : ℝ) (a : ℝ) : ‖G (a, s)‖ = G (a, s) :=
        Real.norm_of_nonneg (hGnon a s)
      simp_rw [he]
      exact hm'.congr hsliceval.symm
  refine ⟨hG, ?_⟩
  change (∫ z, G z ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod_symm _ hG, integral_congr_ae hsliceval]
  exact hmval

/-- A linear isometry identifies a chosen vector with the positive axial vector. -/
theorem exists_axial_isometry (x : E3) :
    ∃ L : E3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)),
      L x = WithLp.toLp 2 (‖x‖, 0) := by
  let b := (OrthonormalBasis.singleton (Fin 1) ℝ).prod
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  let L₀ : E3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).equiv b
      (finSumFinEquiv (m := 1) (n := 2)).symm
  let w : E3 := L₀.symm (WithLp.toLp 2 (‖x‖, 0))
  have hw : ‖w‖ = ‖x‖ := by
    dsimp [w]
    rw [L₀.symm.norm_map, WithLp.norm_toLp_fst, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg x)]
  let R : E3 ≃ₗᵢ[ℝ] E3 := (Submodule.span ℝ {x - w}).orthogonal.reflection
  have hR : R x = w := Submodule.reflection_sub hw.symm
  refine ⟨R.trans L₀, ?_⟩
  change L₀ (R x) = _
  rw [hR]
  exact L₀.apply_symm_apply _

/-- The radial shell formula holds under explicit absolute integrability hypotheses. -/
theorem radial_shell_formula (q : ℝ → ℝ) (hq : Measurable q)
    (hn : ∀ r, 0 ≤ r → 0 ≤ q r) (x : E3) (hx : 0 < ‖x‖)
    (hm : IntegrableOn (fun s => s ^ 2 * q s) (Icc 0 ‖x‖))
    (ht : IntegrableOn (fun s => s * q s) (Ioi ‖x‖)) :
    Integrable (fun y : E3 => kernel (x - y) * q ‖y‖) ∧
      newton (fun y => q ‖y‖) x =
        radialMass q ‖x‖ / ‖x‖ + radialTail q ‖x‖ := by
  let r := ‖x‖
  have hr : 0 < r := hx
  let H := shellAxialProfile r q
  have hH : Measurable (fun z : ℝ × ℝ => H z.1 z.2) :=
    shellAxialProfile_measurable r q hq
  have hHnon (a s : ℝ) (hs : 0 ≤ s) : 0 ≤ H a s :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hn s hs)
  have hG := shell_axial_integral r q hr hq hn hm ht
  have hF := cylindrical_density_integral H hH hHnon hG.1
  obtain ⟨L, hL⟩ := exists_axial_isometry x
  let e : ℝ × EuclideanSpace ℝ (Fin 2) ≃ᵐ E3 :=
    (MeasurableEquiv.toLp 2 _).trans L.symm.toMeasurableEquiv
  have hpres : MeasurePreserving e :=
    (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin 2))).trans
      L.symm.measurePreserving
  have hy (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
      L (e z) = WithLp.toLp 2 z := L.apply_symm_apply _
  have hnorm (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
      ‖WithLp.toLp 2 (a, z)‖ ^ 2 = a ^ 2 + ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hny (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
      ‖e z‖ = Real.sqrt (z.1 ^ 2 + ‖z.2‖ ^ 2) := by
    rw [← L.norm_map (e z), hy, ← hnorm, Real.sqrt_sq (norm_nonneg _)]
  have hdist (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
      ‖x - e z‖ =
        Real.sqrt (r ^ 2 + (Real.sqrt (z.1 ^ 2 + ‖z.2‖ ^ 2)) ^ 2 -
          2 * r * z.1) := by
    have hs : ‖x - e z‖ ^ 2 = (r - z.1) ^ 2 + ‖z.2‖ ^ 2 := by
      rw [← L.norm_map (x - e z), map_sub, hL, hy, ← WithLp.toLp_sub]
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [r, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg (x - e z)), hs]
    congr 1
    rw [Real.sq_sqrt (by positivity : 0 ≤ z.1 ^ 2 + ‖z.2‖ ^ 2)]
    ring
  have hpoint (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
      kernel (x - e z) * q ‖e z‖ =
        (4 * Real.pi)⁻¹ * cylindricalDensity H z := by
    simp only [kernel, cylindricalDensity, H, shellAxialProfile, hny, hdist,
      mul_inv_rev]; ring
  have hcomp : Integrable ((fun y : E3 => kernel (x - y) * q ‖y‖) ∘ e) :=
    (hF.1.const_mul ((4 * Real.pi)⁻¹)).congr
      (Filter.Eventually.of_forall fun z => (hpoint z).symm)
  refine ⟨(hpres.integrable_comp_emb e.measurableEmbedding).mp hcomp, ?_⟩
  unfold newton
  calc
    _ = ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), kernel (x - e z) * q ‖e z‖ :=
      (hpres.integral_comp' (fun y : E3 => kernel (x - y) * q ‖y‖)).symm
    _ = ∫ z : ℝ × EuclideanSpace ℝ (Fin 2),
          (4 * Real.pi)⁻¹ * cylindricalDensity H z := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = radialMass q ‖x‖ / ‖x‖ + radialTail q ‖x‖ := by
      rw [integral_const_mul, hF.2, hG.2]
      change (4 * Real.pi)⁻¹ * (2 * Real.pi *
        (2 * (radialMass q r / r + radialTail q r))) = _
      change (4 * Real.pi)⁻¹ * (2 * Real.pi *
        (2 * (radialMass q r / r + radialTail q r))) =
          radialMass q r / r + radialTail q r
      field_simp [Real.pi_ne_zero, hr.ne']; ring

/-- The radial shell formula at the origin is the radial tail integral. -/
theorem radial_shell_formula_zero (q : ℝ → ℝ) (_hq : Measurable q)
    (_hn : ∀ r, 0 ≤ r → 0 ≤ q r)
    (ht : IntegrableOn (fun s => s * q s) (Ioi 0)) :
    Integrable (fun y : E3 => kernel (-y) * q ‖y‖) ∧
      newton (fun y => q ‖y‖) 0 = radialTail q 0 := by
  let a : ℝ → ℝ := fun s => (4 * Real.pi * s)⁻¹ * q s
  have he : EqOn (fun s : ℝ => (4 * Real.pi)⁻¹ * (s * q s))
      (fun s => s ^ 2 * a s) (Ioi 0) := by
    intro s hs
    have hp : 0 < s := hs
    dsimp [a]
    field_simp [Real.pi_ne_zero, hp.ne']
  have hi : IntegrableOn (fun s => s ^ 2 * a s) (Ioi 0) :=
    IntegrableOn.congr_fun (ht.const_mul ((4 * Real.pi)⁻¹)) he measurableSet_Ioi
  have hrad : Integrable (fun y : E3 => a ‖y‖) := by
    apply (MeasureTheory.integrable_fun_norm_addHaar (volume : Measure E3) (f := a)).2
    simpa only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul] using hi
  constructor
  · simpa only [a, kernel, norm_neg] using hrad
  · simp only [newton, zero_sub, kernel, norm_neg]
    change (∫ y : E3, a ‖y‖) = radialTail q 0
    rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure E3) a]
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
    have hvol : (volume : Measure E3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
      rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
      simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    rw [hvol, setIntegral_congr_fun measurableSet_Ioi he.symm, integral_const_mul]
    unfold radialTail
    field_simp [Real.pi_ne_zero]; ring

/-- Real powers are measurable, since their only possible discontinuity is at zero. -/
theorem e109_measurable_rpow (a : ℝ) : Measurable (fun t : ℝ => t ^ a) := by
  apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
  intro t ht
  exact (Real.continuousAt_rpow_const t a (Or.inl (by simpa using ht))).continuousWithinAt

/-- A nonnegative radial density with two finite moments admits the shell identity. -/
theorem radial_shell_of_moments (q : ℝ → ℝ) (hq : Measurable q)
    (hn : ∀ r, 0 ≤ r → 0 ≤ q r)
    (h₁ : IntegrableOn (fun t => t * q t) (Ioi 0))
    (h₂ : IntegrableOn (fun t => t ^ 2 * q t) (Ioi 0))
    (x : E3) (hx : 0 < ‖x‖) :
    newton (fun y => q ‖y‖) x = radialMass q ‖x‖ / ‖x‖ + radialTail q ‖x‖ := by
  apply (radial_shell_formula q hq hn x hx ?_ ?_).2
  · rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact h₂.mono_set (fun _ ht => ht.1)
  · exact h₁.mono_set (Ioi_subset_Ioi hx.le)

/-- The first and second radial moments control the potential uniformly. -/
theorem radial_potential_le_moments (q : ℝ → ℝ) (hq : Measurable q)
    (hn : ∀ r, 0 ≤ r → 0 ≤ q r)
    (h₁ : IntegrableOn (fun t => t * q t) (Ioi 0))
    (h₂ : IntegrableOn (fun t => t ^ 2 * q t) (Ioi 0)) (x : E3) :
    newton (fun y => q ‖y‖) x ≤
      (2 * ((∫ t in Ioi (0 : ℝ), t * q t) + (∫ t in Ioi (0 : ℝ), t ^ 2 * q t))) /
        (1 + ‖x‖) := by
  let A : ℝ := ∫ t in Ioi (0 : ℝ), t * q t
  let B : ℝ := ∫ t in Ioi (0 : ℝ), t ^ 2 * q t
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi
    (fun t ht => mul_nonneg (le_of_lt ht) (hn t (le_of_lt ht)))
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi
    (fun t ht => mul_nonneg (sq_nonneg t) (hn t (le_of_lt ht)))
  change newton (fun y => q ‖y‖) x ≤ 2 * (A + B) / (1 + ‖x‖)
  by_cases hx : x = 0
  · subst x
    rw [(radial_shell_formula_zero q hq hn h₁).2]
    change A ≤ _
    simp only [norm_zero, add_zero, div_one]
    linarith
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let r := ‖x‖
  have hr' : 0 < r := hr
  have hI : Ioc (0 : ℝ) r ⊆ Ioi 0 := fun _ ht => ht.1
  have hJ : Ioi r ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hr.le
  have h₁I := h₁.mono_set hI
  have h₂I := h₂.mono_set hI
  have h₁J := h₁.mono_set hJ
  have h₂J := h₂.mono_set hJ
  have hA₁ : (∫ t in Ioc (0 : ℝ) r, t * q t) ≤ A := by
    apply setIntegral_mono_set h₁ _ (Filter.Eventually.of_forall hI)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (le_of_lt ht) (hn t (le_of_lt ht))
  have hA₂ : (∫ t in Ioi r, t * q t) ≤ A := by
    apply setIntegral_mono_set h₁ _ (Filter.Eventually.of_forall hJ)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (le_of_lt ht) (hn t (le_of_lt ht))
  have hB₁ : (∫ t in Ioc (0 : ℝ) r, t ^ 2 * q t) ≤ B := by
    apply setIntegral_mono_set h₂ _ (Filter.Eventually.of_forall hI)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (sq_nonneg t) (hn t (le_of_lt ht))
  have hB₂ : (∫ t in Ioi r, t ^ 2 * q t) ≤ B := by
    apply setIntegral_mono_set h₂ _ (Filter.Eventually.of_forall hJ)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (sq_nonneg t) (hn t (le_of_lt ht))
  have hmass : radialMass q r = ∫ t in Ioc (0 : ℝ) r, t ^ 2 * q t :=
    intervalIntegral.integral_of_le hr.le
  have hmassA : radialMass q r ≤ r * A := by
    rw [hmass]
    calc
      _ ≤ ∫ t in Ioc (0 : ℝ) r, r * (t * q t) := by
        apply setIntegral_mono_on h₂I (h₁I.const_mul r) measurableSet_Ioc
        intro t ht
        calc
          t ^ 2 * q t = t * (t * q t) := by ring
          _ ≤ r * (t * q t) :=
            mul_le_mul_of_nonneg_right ht.2
              (mul_nonneg ht.1.le (hn t ht.1.le))
      _ = r * (∫ t in Ioc (0 : ℝ) r, t * q t) := integral_const_mul _ _
      _ ≤ r * A := mul_le_mul_of_nonneg_left hA₁ hr.le
  have htailB : r * radialTail q r ≤ B := by
    unfold radialTail
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ t in Ioi r, t ^ 2 * q t := by
        apply setIntegral_mono_on (h₁J.const_mul r) h₂J measurableSet_Ioi
        intro t ht
        have ht0 : 0 ≤ t := (hr.trans ht).le
        calc
          r * (t * q t) ≤ t * (t * q t) :=
            mul_le_mul_of_nonneg_right ht.le (mul_nonneg ht0 (hn t ht0))
          _ = t ^ 2 * q t := by ring
      _ ≤ B := hB₂
  have hnA : newton (fun y => q ‖y‖) x ≤ 2 * A := by
    rw [radial_shell_of_moments q hq hn h₁ h₂ x hr]
    change radialMass q r / r + radialTail q r ≤ 2 * A
    have hle : radialMass q r / r ≤ A :=
      (div_le_iff₀ hr').mpr (by simpa only [mul_comm A r] using hmassA)
    change radialTail q r ≤ A at hA₂
    linarith
  have hnB : r * newton (fun y => q ‖y‖) x ≤ 2 * B := by
    rw [radial_shell_of_moments q hq hn h₁ h₂ x hr]
    change r * (radialMass q r / r + radialTail q r) ≤ 2 * B
    have hmB : radialMass q r ≤ B := by rw [hmass]; exact hB₁
    have he : r * (radialMass q r / r) = radialMass q r := by
      field_simp [hr'.ne']
    rw [mul_add, he]
    linarith
  apply (le_div_iff₀ (by positivity : 0 < 1 + ‖x‖)).mpr
  change newton (fun y => q ‖y‖) x * (1 + r) ≤ 2 * (A + B)
  rw [mul_add, mul_one, mul_comm (newton (fun y => q ‖y‖) x) r]
  linarith

/-- Polynomial radial weights against an inverse power of one plus the radius are integrable. -/
theorem radial_decay_moment_integrable (q k : ℝ) (hk : 0 ≤ k) (hq : k + 1 < q) :
    IntegrableOn (fun t : ℝ => t ^ k * (1 + t) ^ (-q)) (Ioi 0) := by
  have hq0 : 0 < q := by linarith
  have hm : Measurable (fun t : ℝ => t ^ k * (1 + t) ^ (-q)) :=
    (e109_measurable_rpow k).mul ((e109_measurable_rpow (-q)).comp
      (continuous_const.add continuous_id).measurable)
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
      continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    apply hconst.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg ht0 _) (Real.rpow_nonneg (by linarith) _))]
    have ha : t ^ k ≤ 1 := by
      calc
        t ^ k ≤ (1 : ℝ) ^ k := Real.rpow_le_rpow ht0 ht.2 hk
        _ = 1 := Real.one_rpow _
    have hb : (1 + t) ^ (-q) ≤ 1 := by
      calc
        _ ≤ (1 : ℝ) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by linarith)
        _ = 1 := Real.one_rpow _
    exact (mul_le_mul ha hb (Real.rpow_nonneg (by linarith) _) zero_le_one).trans_eq
      (one_mul _)
  · have hi : IntegrableOn (fun t : ℝ => t ^ (k - q)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (by linarith) _))]
    calc
      _ ≤ t ^ k * t ^ (-q) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht0
          (by linarith) (by linarith)) (Real.rpow_nonneg ht0.le _)
      _ = _ := by rw [← Real.rpow_add ht0, ← sub_eq_add_neg]

/-- A radial inverse power restricted to a measurable set of radii. -/
def radialCutPower (T : Set ℝ) (a : ℝ) (t : ℝ) : ℝ :=
  T.indicator (fun s : ℝ => s ^ (-a)) t

/-- Restricted radial powers are measurable. -/
theorem radial_cut_power_measurable (T : Set ℝ) (hT : MeasurableSet T) (a : ℝ) :
    Measurable (radialCutPower T a) := by
  exact (e109_measurable_rpow (-a)).indicator hT

/-- Restricted radial powers are nonnegative on nonnegative radii. -/
theorem radial_cut_power_nonneg (T : Set ℝ) (a t : ℝ) (ht : 0 ≤ t) :
    0 ≤ radialCutPower T a t := by
  classical
  by_cases hm : t ∈ T
  · simpa [radialCutPower, Set.indicator_of_mem hm] using Real.rpow_nonneg ht (-a)
  · simp [radialCutPower, Set.indicator_of_notMem hm]

/-- A radial moment of a restricted power simplifies on positive radii. -/
theorem radial_cut_power_mul (T : Set ℝ) (a k t : ℝ) (ht : 0 < t) :
    t ^ k * radialCutPower T a t = T.indicator (fun s : ℝ => s ^ (k - a)) t := by
  classical
  by_cases hm : t ∈ T
  · simp only [radialCutPower, Set.indicator_of_mem hm]
    rw [← Real.rpow_add ht, ← sub_eq_add_neg]
  · simp [radialCutPower, Set.indicator_of_notMem hm]

/-- Absolute integrability of a restricted radial moment reduces to the intersection. -/
theorem radial_cut_moment_integrable (T S : Set ℝ) (hT : MeasurableSet T)
    (hS : MeasurableSet S) (hpos : S ⊆ Ioi 0) (a k : ℝ)
    (h : IntegrableOn (fun t : ℝ => t ^ (k - a)) (S ∩ T)) :
    IntegrableOn (fun t : ℝ => t ^ k * radialCutPower T a t) S := by
  have hi : IntegrableOn (T.indicator (fun t : ℝ => t ^ (k - a))) S := by
    apply (integrableOn_indicator_iff hT).2
    rw [inter_comm]
    exact h
  exact hi.congr_fun (fun t ht => (radial_cut_power_mul T a k t (hpos ht)).symm) hS

/-- Integration of a radial cut moment reduces to integrating an ordinary power. -/
theorem radial_cut_moment_integral (T S : Set ℝ) (hT : MeasurableSet T)
    (hS : MeasurableSet S) (hpos : S ⊆ Ioi 0) (a k : ℝ) :
    (∫ t in S, t ^ k * radialCutPower T a t) =
      ∫ t in S ∩ T, t ^ (k - a) := by
  calc
    _ = ∫ t in S, T.indicator (fun t : ℝ => t ^ (k - a)) t :=
      setIntegral_congr_fun hS (fun t ht => radial_cut_power_mul T a k t (hpos ht))
    _ = _ := setIntegral_indicator hT

/-- The first two moments of an inner cut power are finite. -/
theorem inner_radial_moments (a : ℝ) (ha : a < 2) :
    IntegrableOn (fun t => t * radialCutPower (Iio cellRadius) a t) (Ioi 0) ∧
      IntegrableOn (fun t => t ^ 2 * radialCutPower (Iio cellRadius) a t) (Ioi 0) := by
  have hR : 0 < cellRadius := by norm_num [cellRadius]
  have hi (k : ℝ) (hk : -1 < k - a) :
      IntegrableOn (fun t => t ^ k * radialCutPower (Iio cellRadius) a t) (Ioi 0) := by
    apply radial_cut_moment_integrable _ _ measurableSet_Iio measurableSet_Ioi
      (fun _ ht => ht)
    change IntegrableOn (fun t : ℝ => t ^ (k - a)) (Ioo 0 cellRadius)
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 hk
  constructor
  · simpa only [Real.rpow_one] using hi 1 (by linarith)
  · simpa only [Real.rpow_two] using hi 2 (by linarith)

/-- The first two moments of an outer cut power are finite. -/
theorem outer_radial_moments (a : ℝ) (ha : 3 < a) :
    IntegrableOn (fun t => t * radialCutPower (Ioi cellRadius) a t) (Ioi 0) ∧
      IntegrableOn (fun t => t ^ 2 * radialCutPower (Ioi cellRadius) a t) (Ioi 0) := by
  have hR : 0 < cellRadius := by norm_num [cellRadius]
  have hi (k : ℝ) (hk : k - a < -1) :
      IntegrableOn (fun t => t ^ k * radialCutPower (Ioi cellRadius) a t) (Ioi 0) := by
    apply radial_cut_moment_integrable _ _ measurableSet_Ioi measurableSet_Ioi
      (fun _ ht => ht)
    have he : Ioi (0 : ℝ) ∩ Ioi cellRadius = Ioi cellRadius :=
      inter_eq_right.mpr (Ioi_subset_Ioi hR.le)
    rw [he]
    exact integrableOn_Ioi_rpow_of_lt hk hR
  constructor
  · simpa only [Real.rpow_one] using hi 1 (by linarith)
  · simpa only [Real.rpow_two] using hi 2 (by linarith)

/-- The shell expression for a cut power consists of two ordinary power integrals. -/
theorem radial_cut_potential (T : Set ℝ) (hT : MeasurableSet T) (a : ℝ)
    (h₁ : IntegrableOn (fun t => t * radialCutPower T a t) (Ioi 0))
    (h₂ : IntegrableOn (fun t => t ^ 2 * radialCutPower T a t) (Ioi 0))
    (x : E3) (hx : 0 < ‖x‖) :
    newton (fun y => radialCutPower T a ‖y‖) x =
      (∫ t in Ioo (0 : ℝ) ‖x‖ ∩ T, t ^ (2 - a)) / ‖x‖ +
        ∫ t in Ioi ‖x‖ ∩ T, t ^ (1 - a) := by
  rw [radial_shell_of_moments _ (radial_cut_power_measurable T hT a)
    (radial_cut_power_nonneg T a) h₁ h₂ x hx]
  unfold radialMass radialTail
  rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
  have hm := radial_cut_moment_integral T (Ioo 0 ‖x‖) hT measurableSet_Ioo
    (fun _ ht => ht.1) a 2
  have ht := radial_cut_moment_integral T (Ioi ‖x‖) hT measurableSet_Ioi
    (Ioi_subset_Ioi hx.le) a 1
  simp only [Real.rpow_two] at hm
  simp only [Real.rpow_one] at ht
  rw [hm, ht]

/-- At the origin only the first moment of the cut power enters the potential. -/
theorem radial_cut_potential_zero (T : Set ℝ) (hT : MeasurableSet T) (a : ℝ)
    (h₁ : IntegrableOn (fun t => t * radialCutPower T a t) (Ioi 0)) :
    newton (fun y => radialCutPower T a ‖y‖) 0 =
      ∫ t in Ioi (0 : ℝ) ∩ T, t ^ (1 - a) := by
  rw [(radial_shell_formula_zero _ (radial_cut_power_measurable T hT a)
    (radial_cut_power_nonneg T a) h₁).2]
  unfold radialTail
  have h := radial_cut_moment_integral T (Ioi 0) hT measurableSet_Ioi
    (fun _ ht => ht) a 1
  simpa only [Real.rpow_one] using h

/-- The inner source is the corresponding radial cut power. -/
theorem inner_power_source_radial (a : ℝ) :
    innerPowerSource a = fun y => radialCutPower (Iio cellRadius) a ‖y‖ := by
  funext y
  classical
  by_cases h : ‖y‖ < cellRadius
  · simp [innerPowerSource, radialCutPower, h]
  · simp [innerPowerSource, radialCutPower, h]

/-- The outer source is the corresponding radial cut power. -/
theorem outer_power_source_radial (a : ℝ) :
    outerPowerSource a = fun y => radialCutPower (Ioi cellRadius) a ‖y‖ := by
  funext y
  classical
  by_cases h : cellRadius < ‖y‖
  · simp [outerPowerSource, radialCutPower, h]
  · simp [outerPowerSource, radialCutPower, h]

/-- The power integral between nonnegative endpoints, with the endpoints omitted. -/
theorem radial_integral_Ioo_rpow (a b k : ℝ) (hab : a ≤ b) (hk : -1 < k) :
    (∫ t in Ioo a b, t ^ k) = (b ^ (k + 1) - a ^ (k + 1)) / (k + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl hk)]

/-- An inner radial moment has its explicit finite value. -/
theorem inner_radial_moment_integral (a k : ℝ) (hk : -1 < k - a) :
    (∫ t in Ioi (0 : ℝ), t ^ k * radialCutPower (Iio cellRadius) a t) =
      cellRadius ^ (k - a + 1) / (k - a + 1) := by
  rw [radial_cut_moment_integral _ _ measurableSet_Iio measurableSet_Ioi
    (fun _ ht => ht)]
  change (∫ t in Ioo (0 : ℝ) cellRadius, t ^ (k - a)) = _
  rw [radial_integral_Ioo_rpow 0 cellRadius (k - a) (by norm_num [cellRadius]) hk,
    Real.zero_rpow (by linarith : k - a + 1 ≠ 0), sub_zero]

/-- The inner cut moments stay bounded over the prescribed exponent interval. -/
theorem inner_radial_moment_le (a k : ℝ) (ha : a ≤ 5 / 3) (hk : 1 ≤ k) :
    (∫ t in Ioi (0 : ℝ), t ^ k * radialCutPower (Iio cellRadius) a t) ≤ 3 := by
  have h : 0 < k - a + 1 := by linarith
  rw [inner_radial_moment_integral a k (by linarith)]
  apply (div_le_iff₀ h).2
  have hR : 0 ≤ cellRadius ∧ cellRadius ≤ 1 := by norm_num [cellRadius]
  have hp : cellRadius ^ (k - a + 1) ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ (k - a + 1) := Real.rpow_le_rpow hR.1 hR.2 h.le
      _ = 1 := Real.one_rpow _
  linarith

/-- Integrable inverse powers at infinity have inverse linear potentials. -/
theorem decay_source_bound (q : ℝ) (hq : 3 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E3,
      newton (decaySource q) x ≤ C / (1 + ‖x‖) := by
  let f : ℝ → ℝ := fun t => (1 + t) ^ (-q)
  have hf : Measurable f :=
    (e109_measurable_rpow (-q)).comp (continuous_const.add continuous_id).measurable
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := Real.rpow_nonneg (by linarith) _
  have h₁ : IntegrableOn (fun t => t * f t) (Ioi 0) := by
    simpa only [f, Real.rpow_one] using
      radial_decay_moment_integrable q 1 zero_le_one (by linarith)
  have h₂ : IntegrableOn (fun t => t ^ 2 * f t) (Ioi 0) := by
    simpa only [f, Real.rpow_two] using
      radial_decay_moment_integrable q 2 (by norm_num) (by linarith)
  let A : ℝ := ∫ t in Ioi (0 : ℝ), t * f t
  let B : ℝ := ∫ t in Ioi (0 : ℝ), t ^ 2 * f t
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi
    (fun t ht => mul_nonneg ht.le (hn t ht.le))
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi
    (fun t ht => mul_nonneg (sq_nonneg t) (hn t ht.le))
  refine ⟨1 + 2 * (A + B), by linarith, ?_⟩
  intro x
  exact (radial_potential_le_moments f hf hn h₁ h₂ x).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Truncated singular powers have a uniform bound over the required exponent interval. -/
theorem inner_power_source_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 1 / 3 ≤ γ → γ ≤ 5 / 3 →
      ∀ x : E3, newton (innerPowerSource γ) x ≤ C / (1 + ‖x‖) := by
  refine ⟨12, by norm_num, ?_⟩
  intro γ hγ₁ hγ₂ x
  obtain ⟨h₁, h₂⟩ := inner_radial_moments γ (by linarith)
  rw [inner_power_source_radial]
  have hA := inner_radial_moment_le γ 1 hγ₂ le_rfl
  have hB := inner_radial_moment_le γ 2 hγ₂ (by norm_num)
  simp only [Real.rpow_one] at hA
  simp only [Real.rpow_two] at hB
  refine (radial_potential_le_moments _ (radial_cut_power_measurable _ measurableSet_Iio γ)
    (radial_cut_power_nonneg _ γ) h₁ h₂ x).trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Truncated singular powers have explicit potentials inside the cell. -/
theorem inner_power_source_formula_inside (γ : ℝ)
    (_hγ₁ : 1 / 3 ≤ γ) (hγ₂ : γ ≤ 5 / 3)
    (x : E3) (hx : 0 < ‖x‖) (hr : ‖x‖ ≤ cellRadius) :
    newton (innerPowerSource γ) x =
      ‖x‖ ^ (2 - γ) / (3 - γ) +
        (cellRadius ^ (2 - γ) - ‖x‖ ^ (2 - γ)) / (2 - γ) := by
  have hR : 0 < cellRadius := by norm_num [cellRadius]
  obtain ⟨h₁, h₂⟩ := inner_radial_moments γ (by linarith)
  rw [inner_power_source_radial, radial_cut_potential _ measurableSet_Iio γ h₁ h₂ x hx]
  have hm : Ioo (0 : ℝ) ‖x‖ ∩ Iio cellRadius = Ioo 0 ‖x‖ :=
    inter_eq_left.mpr (fun _ ht => ht.2.trans_le hr)
  rw [hm]
  change (∫ t in Ioo (0 : ℝ) ‖x‖, t ^ (2 - γ)) / ‖x‖ +
    (∫ t in Ioo ‖x‖ cellRadius, t ^ (1 - γ)) = _
  rw [radial_integral_Ioo_rpow _ _ _ hx.le (by linarith),
    radial_integral_Ioo_rpow _ _ _ hr (by linarith),
    Real.zero_rpow (by linarith : 2 - γ + 1 ≠ 0), sub_zero]
  have he₁ : (2 - γ + 1 : ℝ) = 3 - γ := by ring
  have he₂ : (1 - γ + 1 : ℝ) = 2 - γ := by ring
  rw [he₁, he₂]
  have hpow : ‖x‖ ^ (3 - γ) = ‖x‖ ^ (2 - γ) * ‖x‖ := by
    calc
      _ = ‖x‖ ^ ((2 - γ) + (1 : ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  rw [hpow]
  field_simp [hx.ne', (by linarith : 3 - γ ≠ 0), (by linarith : 2 - γ ≠ 0)]

/-- Truncated singular powers have explicit inverse linear potentials outside the cell. -/
theorem inner_power_source_formula_outside (γ : ℝ)
    (_hγ₁ : 1 / 3 ≤ γ) (hγ₂ : γ ≤ 5 / 3)
    (x : E3) (hx : cellRadius ≤ ‖x‖) :
    newton (innerPowerSource γ) x =
      cellRadius ^ (3 - γ) / ((3 - γ) * ‖x‖) := by
  have hR : 0 < cellRadius := by norm_num [cellRadius]
  have hr : 0 < ‖x‖ := hR.trans_le hx
  obtain ⟨h₁, h₂⟩ := inner_radial_moments γ (by linarith)
  rw [inner_power_source_radial, radial_cut_potential _ measurableSet_Iio γ h₁ h₂ x hr]
  have hm : Ioo (0 : ℝ) ‖x‖ ∩ Iio cellRadius = Ioo 0 cellRadius := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.trans_le hx⟩, h.2⟩
  have ht : Ioi ‖x‖ ∩ Iio cellRadius = ∅ := by
    ext t
    constructor
    · intro h
      exact False.elim ((not_lt_of_ge hx) (h.1.trans h.2))
    · simp
  rw [hm, ht, setIntegral_empty, add_zero,
    radial_integral_Ioo_rpow _ _ _ hR.le (by linarith),
    Real.zero_rpow (by linarith : 2 - γ + 1 ≠ 0), sub_zero]
  have he : (2 - γ + 1 : ℝ) = 3 - γ := by ring
  rw [he, div_div]

/-- Exterior inverse powers have inverse linear potentials. -/
theorem outer_power_source_bound (p : ℝ) (hp : 3 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E3,
      newton (outerPowerSource p) x ≤ C / (1 + ‖x‖) := by
  let f := radialCutPower (Ioi cellRadius) p
  obtain ⟨h₁, h₂⟩ := outer_radial_moments p hp
  let A : ℝ := ∫ t in Ioi (0 : ℝ), t * f t
  let B : ℝ := ∫ t in Ioi (0 : ℝ), t ^ 2 * f t
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := radial_cut_power_nonneg _ _ _ ht
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi
    (fun t ht => mul_nonneg ht.le (hn t ht.le))
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi
    (fun t ht => mul_nonneg (sq_nonneg t) (hn t ht.le))
  refine ⟨1 + 2 * (A + B), by linarith, ?_⟩
  intro x
  rw [outer_power_source_radial]
  exact (radial_potential_le_moments f (radial_cut_power_measurable _ measurableSet_Ioi p)
    hn h₁ h₂ x).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Exterior inverse powers have constant potential in the inner cell. -/
theorem outer_power_source_formula_inside (p : ℝ) (hp : 3 < p)
    (x : E3) (hx : ‖x‖ ≤ cellRadius) :
    newton (outerPowerSource p) x = cellRadius ^ (2 - p) / (p - 2) := by
  have hR : 0 < cellRadius := by norm_num [cellRadius]
  obtain ⟨h₁, h₂⟩ := outer_radial_moments p hp
  rw [outer_power_source_radial]
  have hi : (∫ t in Ioi cellRadius, t ^ (1 - p)) =
      cellRadius ^ (2 - p) / (p - 2) := by
    have he : (1 - p + 1 : ℝ) = 2 - p := by ring
    rw [integral_Ioi_rpow_of_lt (by linarith : 1 - p < -1) hR, he]
    have hne : 2 - p ≠ 0 := by linarith
    have hne' : p - 2 ≠ 0 := by linarith
    field_simp [hne, hne']; ring
  by_cases hz : x = 0
  · subst x
    rw [radial_cut_potential_zero _ measurableSet_Ioi p h₁,
      inter_eq_right.mpr (Ioi_subset_Ioi hR.le)]
    exact hi
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hz
  rw [radial_cut_potential _ measurableSet_Ioi p h₁ h₂ x hr]
  have hm : Ioo (0 : ℝ) ‖x‖ ∩ Ioi cellRadius = ∅ := by
    ext t
    constructor
    · intro h
      exact False.elim ((not_lt_of_ge hx) (h.2.trans h.1.2))
    · simp
  rw [hm, setIntegral_empty, zero_div, zero_add,
    inter_eq_right.mpr (Ioi_subset_Ioi hx)]
  exact hi

/-- Multiplying a locally integrable kernel by a translated continuous integrable density. -/
theorem integrable_smul_of_local_kernel {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : E3 → V} {f : E3 → ℝ}
    (hk : AEStronglyMeasurable k (volume : Measure E3))
    (hlocal : IntegrableOn k (Metric.ball 0 1)) (D : ℝ)
    (hfar : ∀ z : E3, 1 ≤ ‖z‖ → ‖k z‖ ≤ D)
    (hf : Continuous f) (hi : Integrable f) (x : E3) :
    Integrable (fun y => f y • k (x - y)) := by
  let g : E3 → ℝ := fun z => f (x - z)
  have hg : Continuous g := hf.comp (continuous_const.sub continuous_id)
  have hgi : Integrable g := hi.comp_sub_left x
  have hm : AEStronglyMeasurable (fun z => g z • k z) (volume : Measure E3) :=
    hgi.aestronglyMeasurable.smul hk
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) 1).bddAbove_image
    hg.norm.continuousOn
  have hnear : IntegrableOn (fun z => g z • k z) (Metric.ball 0 1) := by
    apply (hlocal.norm.const_mul C).mono' hm.restrict
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (hC ⟨z, Metric.ball_subset_closedBall hz, rfl⟩) (norm_nonneg _)
  have hremote : IntegrableOn (fun z => g z • k z) (Metric.ball 0 1)ᶜ := by
    apply (hgi.norm.mul_const D).integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with z hz
    have hz' : 1 ≤ ‖z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hfar z hz') (norm_nonneg _)
  have h : Integrable (fun z => g z • k z) := by
    rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : E3) 1),
      integrableOn_union]
    exact ⟨hnear, hremote⟩
  simpa only [g, sub_sub_cancel] using h.comp_sub_left x

/-- A continuous integrable source gives absolutely convergent Newtonian integrals. -/
theorem newton_integrable {f : E3 → ℝ} (hf : Continuous f) (hi : Integrable f)
    (x : E3) :
    Integrable (fun y => kernel (x - y) * f y) ∧
      Integrable (fun y => f y • fderiv ℝ kernel (x - y)) := by
  have hk : AEStronglyMeasurable kernel (volume : Measure E3) := by
    unfold kernel
    exact ((continuous_const.mul continuous_norm).measurable.inv).aestronglyMeasurable
  have hD : 0 < 4 * Real.pi := by positivity
  have hfar (z : E3) (hz : 1 ≤ ‖z‖) : ‖kernel z‖ ≤ (4 * Real.pi)⁻¹ := by
    have hz0 : 0 < ‖z‖ := zero_lt_one.trans_le hz
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg z), kernel]
    apply (inv_le_inv₀ (mul_pos hD hz0) hD).2
    calc
      4 * Real.pi = (4 * Real.pi) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hz hD.le
  have hgrad (z : E3) (hz : 1 ≤ ‖z‖) :
      ‖fderiv ℝ kernel z‖ ≤ (4 * Real.pi)⁻¹ := by
    have hz0 : 0 < ‖z‖ := zero_lt_one.trans_le hz
    rw [kernel_derivative_norm z (norm_pos_iff.mp hz0)]
    apply (inv_le_inv₀ (by positivity : 0 < 4 * Real.pi * ‖z‖ ^ 2) hD).2
    have hsq : 1 ≤ ‖z‖ ^ 2 := by nlinarith
    calc
      4 * Real.pi = (4 * Real.pi) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq hD.le
  obtain ⟨h₁, h₂⟩ := kernel_local_integrability 1
  refine ⟨?_, integrable_smul_of_local_kernel
    (measurable_fderiv ℝ kernel).aestronglyMeasurable h₂ _ hgrad hf hi x⟩
  simpa only [smul_eq_mul, mul_comm] using
    integrable_smul_of_local_kernel hk h₁ _ hfar hf hi x

/-- Smooth inverse distance regularizations are dominated by locally integrable kernels. -/
theorem regularized_kernel_bounds (δ : ℝ) (hδ : 0 < δ)
    (x : E3) (hx : x ≠ 0) :
    0 ≤ regularizedKernel δ x ∧ regularizedKernel δ x ≤ kernel x ∧
      ‖fderiv ℝ (regularizedKernel δ) x‖ ≤ (4 * Real.pi * ‖x‖ ^ 2)⁻¹ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ha : 0 < ‖x‖ ^ 2 + δ ^ 2 := by positivity
  have hs : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + δ ^ 2) := by
    calc
      ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq hn.le).symm
      _ ≤ Real.sqrt (‖x‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  refine ⟨by unfold regularizedKernel; positivity, ?_, ?_⟩
  · unfold regularizedKernel kernel
    exact (inv_le_inv₀ (by positivity) (by positivity)).2
      (mul_le_mul_of_nonneg_left hs (by positivity))
  · rw [regularizedKernel_fderiv_norm δ x ha]
    have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ‖x‖ ^ 2)
      (show ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + δ ^ 2 by linarith [sq_nonneg δ])
      (by norm_num : (-3 / 2 : ℝ) ≤ 0)
    calc
      _ ≤ (4 * Real.pi)⁻¹ * (‖x‖ ^ 2) ^ (-3 / 2 : ℝ) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hn.le
      _ = _ := by
        rw [norm_sq_neg_three_halves]
        field_simp [Real.pi_ne_zero, hn.ne']

/-- Away from the singular point, the regularized kernel is continuous in its parameter. -/
theorem regularizedKernel_parameter_continuousAt (z : E3) (hz : z ≠ 0) :
    ContinuousAt (fun d : ℝ => regularizedKernel d z) 0 := by
  have hb : Continuous (fun d : ℝ => ‖z‖ ^ 2 + d ^ 2) := by fun_prop
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h : ContinuousAt (fun d : ℝ => 4 * Real.pi *
      Real.sqrt (‖z‖ ^ 2 + d ^ 2)) 0 :=
    (continuous_const.mul (Real.continuous_sqrt.comp hb)).continuousAt
  have hn : (4 * Real.pi * Real.sqrt (‖z‖ ^ 2 + (0 : ℝ) ^ 2)) ≠ 0 := by
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq hp.le]
    positivity
  exact h.inv₀ hn

/-- The first kernel derivative depends continuously on the parameter away from zero. -/
theorem regularizedKernel_gradient_parameter_continuousAt (z : E3) (hz : z ≠ 0) :
    ContinuousAt (fun d : ℝ => fderiv ℝ (regularizedKernel d) z) 0 := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hb : Continuous (fun d : ℝ => ‖z‖ ^ 2 + d ^ 2) := by fun_prop
  have hpow : ContinuousAt (fun d : ℝ => (‖z‖ ^ 2 + d ^ 2) ^ (-3 / 2 : ℝ)) 0 :=
    hb.continuousAt.rpow_const (Or.inl (by positivity))
  have he (d : ℝ) : fderiv ℝ (regularizedKernel d) z =
      (-((4 * Real.pi)⁻¹ * (‖z‖ ^ 2 + d ^ 2) ^ (-3 / 2 : ℝ))) • innerSL ℝ z :=
    regularizedKernel_fderiv d z (by positivity)
  simp_rw [he]
  exact ((continuousAt_const.mul hpow).neg.smul continuousAt_const)

/-- The regularized scalar kernel is measurable at every parameter. -/
theorem regularizedKernel_measurable (d : ℝ) : Measurable (regularizedKernel d) := by
  unfold regularizedKernel
  have hb : Continuous (fun z : E3 => ‖z‖ ^ 2 + d ^ 2) := by fun_prop
  exact (continuous_const.mul (Real.continuous_sqrt.comp hb)).measurable.inv

/-- The regularized kernels and their first derivatives converge locally in integral norm. -/
theorem regularized_kernel_local_limit (R : ℝ) (_hR : 0 < R) :
    ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d →
      (∫ z in Metric.ball (0 : E3) R, |regularizedKernel δ z - kernel z|) < ε ∧
        (∫ z in Metric.ball (0 : E3) R,
          ‖fderiv ℝ (regularizedKernel δ) z - fderiv ℝ kernel z‖) < ε := by
  let μ : Measure E3 := volume.restrict (Metric.ball (0 : E3) R)
  let l := nhdsWithin (0 : ℝ) (Ioi 0)
  have hz : ∀ᵐ z ∂μ, z ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  obtain ⟨hk, hD⟩ := kernel_local_integrability R
  have hK : Integrable (fun z : E3 => 2 * ‖kernel z‖) μ := hk.norm.const_mul 2
  have hG : Integrable (fun z : E3 => 2 * ‖fderiv ℝ kernel z‖) μ :=
    hD.norm.const_mul 2
  have hdpos : ∀ᶠ d in l, 0 < d := self_mem_nhdsWithin
  have h₁ : Filter.Tendsto (fun d : ℝ =>
      ∫ z, |regularizedKernel d z - kernel z| ∂μ) l (nhds 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := l) (F := fun d z => |regularizedKernel d z - kernel z|)
      (f := fun _ : E3 => (0 : ℝ)) (fun z => 2 * ‖kernel z‖)
      (Filter.Eventually.of_forall fun d =>
        ((regularizedKernel_measurable d).sub
          (by
            unfold kernel
            exact (continuous_const.mul continuous_norm).measurable.inv)).abs.aestronglyMeasurable)
      (hdpos.mono fun d hd => hz.mono fun z hne => by
        obtain ⟨h₀, hb, _⟩ := regularized_kernel_bounds d hd z hne
        rw [Real.norm_eq_abs, abs_abs]
        rw [Real.norm_of_nonneg (kernel_nonneg z), abs_of_nonpos (sub_nonpos.mpr hb)]
        linarith [kernel_nonneg z])
      hK (hz.mono fun z hne => by
        have ht := ((regularizedKernel_parameter_continuousAt z hne).sub
          (continuousAt_const : ContinuousAt (fun _ : ℝ => kernel z) 0)).abs
        change Filter.Tendsto (fun d : ℝ => |regularizedKernel d z - kernel z|)
          (nhds 0) (nhds |regularizedKernel 0 z - kernel z|) at ht
        rw [regularizedKernel_zero_eq, sub_self, abs_zero] at ht
        exact ht.mono_left nhdsWithin_le_nhds)
    simpa only [integral_zero] using h
  have h₂ : Filter.Tendsto (fun d : ℝ =>
      ∫ z, ‖fderiv ℝ (regularizedKernel d) z - fderiv ℝ kernel z‖ ∂μ) l (nhds 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := l)
      (F := fun d z => ‖fderiv ℝ (regularizedKernel d) z - fderiv ℝ kernel z‖)
      (f := fun _ : E3 => (0 : ℝ)) (fun z => 2 * ‖fderiv ℝ kernel z‖)
      (Filter.Eventually.of_forall fun d =>
        ((measurable_fderiv ℝ (regularizedKernel d)).sub
          (measurable_fderiv ℝ kernel)).norm.aestronglyMeasurable)
      (hdpos.mono fun d hd => hz.mono fun z hne => by
        have hb := (regularized_kernel_bounds d hd z hne).2.2
        rw [← kernel_derivative_norm z hne] at hb
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith))
      hG (hz.mono fun z hne => by
        have ht := ((regularizedKernel_gradient_parameter_continuousAt z hne).sub
          (continuousAt_const : ContinuousAt
            (fun _ : ℝ => fderiv ℝ kernel z) 0)).norm
        change Filter.Tendsto (fun d : ℝ =>
          ‖fderiv ℝ (regularizedKernel d) z - fderiv ℝ kernel z‖)
          (nhds 0) (nhds ‖fderiv ℝ (regularizedKernel 0) z - fderiv ℝ kernel z‖) at ht
        rw [regularizedKernel_zero_eq, sub_self, norm_zero] at ht
        exact ht.mono_left nhdsWithin_le_nhds)
    simpa only [integral_zero] using h
  intro ε hε
  obtain ⟨d₁, hd₁, h₁'⟩ := Metric.tendsto_nhdsWithin_nhds.mp h₁ ε hε
  obtain ⟨d₂, hd₂, h₂'⟩ := Metric.tendsto_nhdsWithin_nhds.mp h₂ ε hε
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro δ hδ hsmall
  have hdist : dist δ 0 = δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
  have h₁δ := h₁' (x := δ) (mem_Ioi.mpr hδ)
    (by rw [hdist]; exact hsmall.trans_le (min_le_left _ _))
  have h₂δ := h₂' (x := δ) (mem_Ioi.mpr hδ)
    (by rw [hdist]; exact hsmall.trans_le (min_le_right _ _))
  rw [Real.dist_eq, sub_zero] at h₁δ h₂δ
  exact ⟨(le_abs_self _).trans_lt h₁δ, (le_abs_self _).trans_lt h₂δ⟩


/-- Positive regularization makes the kernel smooth at every point. -/
theorem regularizedKernel_contDiff (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ⊤ (regularizedKernel δ) := by
  rw [regularizedKernel_rpow_eq]
  have h : ContDiff ℝ ⊤ (fun z : E3 => ‖z‖ ^ 2 + δ ^ 2) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact contDiff_const.mul (h.rpow_const_of_ne fun z => by positivity)

/-- A positive regularization has bounded value and bounded first derivative. -/
theorem regularizedKernel_global_bounds (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : E3,
      ‖regularizedKernel δ z‖ ≤ C ∧ ‖fderiv ℝ (regularizedKernel δ) z‖ ≤ C := by
  let c : ℝ := (4 * Real.pi)⁻¹
  let D : ℝ := c * (δ ^ 2) ^ (-3 / 2 : ℝ)
  let A : ℝ := (4 * Real.pi * δ)⁻¹
  let C : ℝ := A + D + c
  have hc : 0 < c := by dsimp [c]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun z => ⟨?_, ?_⟩⟩
  · have hs : δ ≤ Real.sqrt (‖z‖ ^ 2 + δ ^ 2) := calc
      δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z‖])
    have hk : 0 ≤ regularizedKernel δ z := by unfold regularizedKernel; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hk, regularizedKernel]
    calc
      _ ≤ A := (inv_le_inv₀ (by positivity) (by positivity)).2
        (mul_le_mul_of_nonneg_left hs (by positivity))
      _ ≤ C := by dsimp [C]; linarith
  · by_cases hz : ‖z‖ ≤ 1
    · rw [regularizedKernel_fderiv_norm δ z (by positivity)]
      have hp : (‖z‖ ^ 2 + δ ^ 2) ^ (-3 / 2 : ℝ) ≤
          (δ ^ 2) ^ (-3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by linarith [sq_nonneg ‖z‖]) (by norm_num)
      change c * (‖z‖ ^ 2 + δ ^ 2) ^ (-3 / 2 : ℝ) * ‖z‖ ≤ C
      calc
        _ ≤ D * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hp hc.le) hz
          (norm_nonneg _) hD.le
        _ ≤ C := by dsimp [C]; linarith
    · have hz' : 1 < ‖z‖ := lt_of_not_ge hz
      have hne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz')
      have hsq : 1 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
      calc
        _ ≤ (4 * Real.pi * ‖z‖ ^ 2)⁻¹ :=
          (regularized_kernel_bounds δ hδ z hne).2.2
        _ ≤ c := by
          unfold c
          apply (inv_le_inv₀ (by positivity) (by positivity)).2
          nlinarith only [mul_le_mul_of_nonneg_left hsq
            (by positivity : 0 ≤ 4 * Real.pi)]
        _ ≤ C := by dsimp [C]; linarith

/-- A bounded continuous kernel times an integrable density is integrable. -/
theorem integrable_smul_of_bounded_kernel {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : E3 → V} {f : E3 → ℝ} (hk : Continuous k)
    (hf : Integrable f) (C : ℝ) (hC : ∀ z, ‖k z‖ ≤ C) (x : E3) :
    Integrable (fun y => f y • k (x - y)) := by
  refine (hf.norm.mul_const C).mono'
    (hf.aestronglyMeasurable.smul
      (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
  filter_upwards [] with y
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC (x - y)) (norm_nonneg _)

/-- The derivative of a regularized potential is the integral of the regularized derivative. -/
theorem regularizedNewton_hasFDerivAt {f : E3 → ℝ} (hf : Integrable f)
    (δ : ℝ) (hδ : 0 < δ) (x : E3) :
    HasFDerivAt (regularizedNewton δ f)
      (∫ y : E3, f y • fderiv ℝ (regularizedKernel δ) (x - y)) x := by
  obtain ⟨C, hC, hb⟩ := regularizedKernel_global_bounds δ hδ
  have hk := regularizedKernel_contDiff δ hδ
  have hkc := hk.continuous
  have hdc : Continuous (fderiv ℝ (regularizedKernel δ)) :=
    hk.continuous_fderiv (by simp)
  let F : E3 → E3 → ℝ := fun z y => regularizedKernel δ (z - y) * f y
  let G : E3 → E3 → (E3 →L[ℝ] ℝ) :=
    fun z y => f y • fderiv ℝ (regularizedKernel δ) (z - y)
  have hFm : ∀ᶠ z in nhds x, AEStronglyMeasurable (F z) (volume : Measure E3) :=
    Filter.Eventually.of_forall fun z =>
      ((hkc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
  have hFi : Integrable (F x) := by
    simpa only [F, smul_eq_mul, mul_comm] using
      integrable_smul_of_bounded_kernel hkc hf C (fun z => (hb z).1) x
  have hGm : AEStronglyMeasurable (G x) (volume : Measure E3) :=
    hf.aestronglyMeasurable.smul
      (hdc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hGb : ∀ᵐ y ∂(volume : Measure E3), ∀ z ∈ (univ : Set E3),
      ‖G z y‖ ≤ ‖f y‖ * C := by
    refine Filter.Eventually.of_forall fun y z _ => ?_
    dsimp only [G]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb (z - y)).2 (norm_nonneg _)
  have hGd : ∀ᵐ y ∂(volume : Measure E3), ∀ z ∈ (univ : Set E3),
      HasFDerivAt (fun w => F w y) (G z y) z := by
    refine Filter.Eventually.of_forall fun y z _ => ?_
    have ht : HasFDerivAt (fun w : E3 => w - y) (ContinuousLinearMap.id ℝ E3) z :=
      (hasFDerivAt_id z).sub_const y
    have hd : HasFDerivAt (fun w : E3 => regularizedKernel δ (w - y))
        (fderiv ℝ (regularizedKernel δ) (z - y)) z := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using!
        (hk.differentiable (by simp) (z - y)).hasFDerivAt.comp z ht
    change HasFDerivAt (fun w : E3 => regularizedKernel δ (w - y) * f y)
      (f y • fderiv ℝ (regularizedKernel δ) (z - y)) z
    exact hd.mul_const (f y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := G) (bound := fun y => ‖f y‖ * C)
    Filter.univ_mem hFm hFi hGm hGb (hf.norm.mul_const C) hGd

/-- The two regularized integrands are absolutely integrable for every integrable density. -/
theorem regularizedNewton_integrable {f : E3 → ℝ} (hf : Integrable f)
    (δ : ℝ) (hδ : 0 < δ) (x : E3) :
    Integrable (fun y => regularizedKernel δ (x - y) * f y) ∧
      Integrable (fun y => f y • fderiv ℝ (regularizedKernel δ) (x - y)) := by
  obtain ⟨C, hC, hb⟩ := regularizedKernel_global_bounds δ hδ
  have hk := regularizedKernel_contDiff δ hδ
  refine ⟨?_, integrable_smul_of_bounded_kernel
    (hk.continuous_fderiv (by simp)) hf C (fun z => (hb z).2) x⟩
  simpa only [smul_eq_mul, mul_comm] using
    integrable_smul_of_bounded_kernel hk.continuous hf C (fun z => (hb z).1) x

open scoped ENNReal ContDiff in
/-- The real power series at one lifts to the Banach algebra of bounded functions. -/
theorem core_one_add_rpow_analytic (a : ℝ) :
    ∃ (G : Core → Core) (r : ℝ≥0∞), 0 < r ∧ AnalyticAt ℝ G 0 ∧
      ∀ u ∈ Metric.eball (0 : Core) r, ∀ y : E3, G u y = (1 + u y) ^ a := by
  have hb : ContDiffAt ℝ ω (fun t : ℝ => 1 + t) 0 :=
    contDiffAt_const.add contDiffAt_id
  have hc : ContDiffAt ℝ ω (fun t : ℝ => (1 + t) ^ a) 0 :=
    hb.rpow_const_of_ne (by norm_num)
  obtain ⟨p, r, hp⟩ := hc.analyticAt
  let c : ℕ → ℝ := fun n => p n (fun _ => (1 : ℝ))
  let q : FormalMultilinearSeries ℝ Core Core := FormalMultilinearSeries.ofScalars Core c
  have hc' (n : ℕ) : ‖c n‖ ≤ ‖p n‖ := by
    have hh := (p n).le_opNorm (fun _ => (1 : ℝ))
    simpa only [c, norm_one, Finset.prod_const_one, mul_one] using hh
  have hq' (n : ℕ) : ‖q n‖ ≤ ‖p n‖ := by
    change ‖FormalMultilinearSeries.ofScalars Core c n‖ ≤ _
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact hc' n
  have hr : r ≤ q.radius := hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le hq')
  have hq := q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hr)
  refine ⟨q.sum, r, hp.r_pos, hq.analyticAt, ?_⟩
  intro u hu y
  have huy : u y ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right] at hu ⊢
    exact (enorm_le_iff_norm_le.mpr (u.norm_coe_le_norm y)).trans_lt hu
  have hscalar (n : ℕ) (t : ℝ) : p n (fun _ => t) = c n * t ^ n := by
    have hh := (p n).toMultilinearMap.map_smul_univ
      (fun _ : Fin n => t) (fun _ : Fin n => (1 : ℝ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hh
    change p n (fun _ => t) = t ^ n * c n at hh
    exact hh.trans (mul_comm _ _)
  have hs : HasSum (fun n : ℕ => (q n (fun _ => u)) y) (q.sum u y) := by
    have hh := (hq.hasSum (Metric.eball_subset_eball hr hu)).mapL
      (BoundedContinuousFunction.evalCLM ℝ y)
    simp only [zero_add] at hh
    change HasSum (fun n : ℕ => (q n (fun _ => u)) y) (q.sum u y) at hh
    exact hh
  have hqeval (n : ℕ) : (q n (fun _ => u)) y = c n * (u y) ^ n := by
    dsimp only [q]
    rw [FormalMultilinearSeries.ofScalars_apply_eq,
      BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.pow_apply, smul_eq_mul]
  have hs' : HasSum (fun n : ℕ => c n * (u y) ^ n) (q.sum u y) := by
    simpa only [hqeval] using hs
  have ht' : HasSum (fun n : ℕ => c n * (u y) ^ n) ((1 + u y) ^ a) := by
    simpa only [zero_add, hscalar] using hp.hasSum huy
  exact hs'.unique ht'

/-- Integrating a bounded continuous factor against an integrable source is a linear functional. -/
theorem exists_core_integral (f : E3 → ℝ) (hf : Integrable f) :
    ∃ L : Core →L[ℝ] ℝ, ∀ g : Core, L g = ∫ y : E3, f y * g y := by
  have hi (g : Core) : Integrable (fun y : E3 => f y * g y) := by
    apply (hf.norm.mul_const ‖g‖).mono'
      (hf.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
    filter_upwards [] with y
    change ‖f y * g y‖ ≤ ‖f y‖ * ‖g‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm y) (norm_nonneg _)
  let A : Core →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ y : E3, f y * g y
      map_add' := fun g h => by
        change (∫ y : E3, f y * (g y + h y)) =
          (∫ y : E3, f y * g y) + (∫ y : E3, f y * h y)
        rw [← integral_add (hi g) (hi h)]
        apply integral_congr_ae
        filter_upwards [] with y
        ring
      map_smul' := fun c g => by
        change (∫ y : E3, f y * (c * g y)) = c * ∫ y : E3, f y * g y
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with y
        ring }
  have hb (g : Core) : ‖A g‖ ≤ (∫ y : E3, ‖f y‖) * ‖g‖ := by
    change ‖∫ y : E3, f y * g y‖ ≤ _
    calc
      _ ≤ ∫ y : E3, ‖f y‖ * ‖g‖ := by
        apply norm_integral_le_of_norm_le (hf.norm.mul_const ‖g‖)
        filter_upwards [] with y
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm y) (norm_nonneg _)
      _ = _ := integral_mul_const _ _
  exact ⟨A.mkContinuous (∫ y : E3, ‖f y‖) hb, fun _ => rfl⟩

/-- A positive lower bound for the squared radius provides a local analytic kernel in Core. -/
theorem exists_regularizedKernel_core (δ d : ℝ) (hd : 0 < d) (x : E3) :
    ∃ K : E3 → Core, ContDiffAt ℝ ⊤ K x ∧
      ∀ᶠ z in nhds x, ∀ y : E3, d ^ 2 ≤ ‖x - y‖ ^ 2 + δ ^ 2 →
        K z y = regularizedKernel δ (z - y) := by
  let A : E3 → ℝ := fun y => max (d ^ 2) (‖x - y‖ ^ 2 + δ ^ 2)
  have hAc : Continuous A := by
    unfold A
    fun_prop
  have hd2 : 0 < d ^ 2 := pow_pos hd 2
  have hA (y : E3) : 0 < A y := hd2.trans_le (le_max_left _ _)
  have hAd (y : E3) : d ^ 2 ≤ A y := le_max_left _ _
  have hAr (y : E3) : ‖x - y‖ ^ 2 ≤ A y :=
    (le_add_of_nonneg_right (sq_nonneg δ)).trans (le_max_right _ _)
  have hAi (y : E3) : (A y)⁻¹ ≤ (d ^ 2)⁻¹ :=
    (inv_le_inv₀ (hA y) hd2).2 (hAd y)
  let M : ℝ := 1 + (d ^ 2)⁻¹
  have hM : 0 < M := by dsimp [M]; positivity
  have hR (y : E3) : ‖x - y‖ / A y ≤ M := by
    have hh : ‖x - y‖ ≤ 1 + A y := by
      nlinarith only [hAr y, sq_nonneg (‖x - y‖ - 1)]
    calc
      _ ≤ (1 + A y) / A y := div_le_div_of_nonneg_right hh (hA y).le
      _ = 1 + (A y)⁻¹ := by field_simp [(hA y).ne']; ring
      _ ≤ M := add_le_add (le_refl (1 : ℝ)) (hAi y)
  let L : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  let b (h y : E3) : ℝ := 2 * L (x - y) h / A y
  have hbc (h : E3) : Continuous (b h) := by
    have hinner : Continuous (fun y : E3 => L (x - y) h) :=
      (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp
        (L.continuous.comp (continuous_const.sub continuous_id))
    exact (continuous_const.mul hinner).div hAc (fun y => (hA y).ne')
  have hbb (h y : E3) : ‖b h y‖ ≤ (2 * M) * ‖h‖ := by
    have hi : ‖L (x - y) h‖ ≤ ‖x - y‖ * ‖h‖ := by
      have hh := (L (x - y)).le_opNorm h
      change ‖innerSL ℝ (x - y) h‖ ≤ ‖innerSL ℝ (x - y)‖ * ‖h‖ at hh
      rw [innerSL_apply_norm] at hh
      exact hh
    dsimp only [b]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (hA y), ← Real.norm_eq_abs]
    calc
      _ ≤ 2 * (‖x - y‖ * ‖h‖) / A y :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) (hA y).le
      _ = 2 * (‖x - y‖ / A y) * ‖h‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hR y) (by norm_num)) (norm_nonneg _)
  let B₀ (h : E3) : Core :=
    BoundedContinuousFunction.ofNormedAddCommGroup (b h) (hbc h) ((2 * M) * ‖h‖) (hbb h)
  let B₁ : E3 →ₗ[ℝ] Core :=
    { toFun := B₀
      map_add' := fun h k => by
        apply BoundedContinuousFunction.ext
        intro y
        change b (h + k) y = b h y + b k y
        dsimp only [b]
        rw [map_add]
        ring
      map_smul' := fun c h => by
        apply BoundedContinuousFunction.ext
        intro y
        change b (c • h) y = c * b h y
        dsimp only [b]
        rw [map_smul, smul_eq_mul]
        ring }
  have hB₁ (h : E3) : ‖B₁ h‖ ≤ (2 * M) * ‖h‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).2 (hbb h)
  let B := B₁.mkContinuous (2 * M) hB₁
  let D : Core := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => (A y)⁻¹) (hAc.inv₀ (fun y => (hA y).ne')) (d ^ 2)⁻¹
    (fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hA y))]
      exact hAi y)
  let c : ℝ := (4 * Real.pi)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let C : Core := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => c * A y ^ (-1 / 2 : ℝ))
    (continuous_const.mul (hAc.rpow_const (fun y => Or.inl (hA y).ne')))
    (c * (d ^ 2) ^ (-1 / 2 : ℝ))
    (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hd2 (hAd y) (by norm_num)) hc.le)
  obtain ⟨G, ρ, hρ, hG, hGe⟩ := core_one_add_rpow_analytic (-1 / 2)
  let T : E3 → Core := fun z => B (z - x) + ‖z - x‖ ^ 2 • D
  have hT : ContDiff ℝ ⊤ T := by
    have hs : ContDiff ℝ ⊤ (fun z : E3 => z - x) :=
      contDiff_id.sub contDiff_const
    exact (B.contDiff.comp hs).add
      (((contDiff_norm_sq ℝ).comp hs).smul contDiff_const)
  have hTx : T x = 0 := by simp [T]
  let K : E3 → Core := fun z => C * G (T z)
  have hGc : ContDiffAt ℝ ⊤ G (T x) := by
    rw [hTx]
    exact hG.contDiffAt
  have hK : ContDiffAt ℝ ⊤ K x := contDiffAt_const.mul (hGc.comp x hT.contDiffAt)
  refine ⟨K, hK, ?_⟩
  have hnear : ∀ᶠ z in nhds x, T z ∈ Metric.eball (0 : Core) ρ := by
    apply hT.continuous.continuousAt
    rw [hTx]
    exact Metric.eball_mem_nhds 0 hρ
  filter_upwards [hnear] with z hz
  intro y hy
  have hAy : A y = ‖x - y‖ ^ 2 + δ ^ 2 := max_eq_right hy
  have hTy : T z y = 2 * inner ℝ (x - y) (z - x) / A y + ‖z - x‖ ^ 2 * (A y)⁻¹ := rfl
  have he : 1 + T z y = (‖z - y‖ ^ 2 + δ ^ 2) / A y := by
    rw [hTy]
    have hsum : z - y = (x - y) + (z - x) := by abel
    have hsq : ‖z - y‖ ^ 2 =
        ‖x - y‖ ^ 2 + 2 * inner ℝ (x - y) (z - x) + ‖z - x‖ ^ 2 := by
      rw [hsum, norm_add_sq_real]
    rw [hsq]
    field_simp [(hA y).ne']
    rw [hAy]
    ring
  change c * A y ^ (-1 / 2 : ℝ) * G (T z) y = regularizedKernel δ (z - y)
  rw [hGe (T z) hz y, he, regularizedKernel_rpow_eq,
    Real.div_rpow (by positivity : 0 ≤ ‖z - y‖ ^ 2 + δ ^ 2) (hA y).le]
  change c * A y ^ (-1 / 2 : ℝ) *
    ((‖z - y‖ ^ 2 + δ ^ 2) ^ (-1 / 2 : ℝ) / A y ^ (-1 / 2 : ℝ)) =
      c * (‖z - y‖ ^ 2 + δ ^ 2) ^ (-1 / 2 : ℝ)
  have hAn : A y ^ (-1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (hA y) (-1 / 2)).ne'
  rw [mul_assoc, mul_comm (A y ^ (-1 / 2 : ℝ)), div_mul_cancel₀ _ hAn]

/-- The potential agrees locally with a continuous linear functional of the analytic kernel. -/
theorem regularizedNewton_eventually_core {f : E3 → ℝ} (hf : Integrable f)
    (δ d : ℝ) (hd : 0 < d) (x : E3)
    (hsep : ∀ y : E3, f y ≠ 0 → d ^ 2 ≤ ‖x - y‖ ^ 2 + δ ^ 2) :
    ∃ (K : E3 → Core) (L : Core →L[ℝ] ℝ), ContDiffAt ℝ ⊤ K x ∧
      (∀ g : Core, L g = ∫ y : E3, f y * g y) ∧
      (∀ᶠ z in nhds x, ∀ y : E3, d ^ 2 ≤ ‖x - y‖ ^ 2 + δ ^ 2 →
        K z y = regularizedKernel δ (z - y)) ∧
      regularizedNewton δ f =ᶠ[nhds x] L ∘ K := by
  obtain ⟨K, hK, he⟩ := exists_regularizedKernel_core δ d hd x
  obtain ⟨L, hL⟩ := exists_core_integral f hf
  refine ⟨K, L, hK, hL, he, ?_⟩
  filter_upwards [he] with z hz
  change (∫ y : E3, regularizedKernel δ (z - y) * f y) = L (K z)
  rw [hL]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : f y = 0
  · simp [hy]
  · rw [hz y (hsep y hy), mul_comm]

/-- Potentials of regularized kernels are smooth for integrable sources. -/
theorem regularized_newton_smooth {f : E3 → ℝ} (hf : Integrable f)
    (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ⊤ (regularizedNewton δ f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨K, L, hK, _, _, he⟩ :=
    regularizedNewton_eventually_core hf δ δ hδ x
      (fun y _ => by linarith only [sq_nonneg ‖x - y‖])
  exact (L.contDiff.contDiffAt.comp x hK).congr_of_eventuallyEq he


/-- A local integral error and a remote supremum error bound the convolution error. -/
theorem convolution_kernel_error_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (k : E3 → V) {f : E3 → ℝ} (hf : Integrable f)
    (R C b : ℝ) (_hC : 0 ≤ C) (hb : 0 ≤ b)
    (hk : IntegrableOn k (Metric.ball (0 : E3) R))
    (hfar : ∀ z, R ≤ ‖z‖ → ‖k z‖ ≤ b) (x : E3)
    (hnear : ∀ z ∈ Metric.ball (0 : E3) R, ‖f (x - z)‖ ≤ C) :
    ‖∫ y : E3, f y • k (x - y)‖ ≤
      C * (∫ z in Metric.ball (0 : E3) R, ‖k z‖) + b * ∫ y : E3, ‖f y‖ := by
  let S := Metric.ball (0 : E3) R
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  let A : E3 → ℝ := S.indicator (fun z => ‖k z‖)
  have hA : Integrable A := (integrable_indicator_iff hS).mpr hk.norm
  have hg : Integrable (fun z : E3 => ‖f (x - z)‖) := (hf.comp_sub_left x).norm
  let B : E3 → ℝ := fun z => C * A z + b * ‖f (x - z)‖
  have hB : Integrable B := (hA.const_mul C).add (hg.const_mul b)
  let F : E3 → V := fun z => f (x - z) • k z
  have he : (∫ y : E3, f y • k (x - y)) = ∫ z, F z := by
    simpa only [F, sub_sub_cancel] using integral_sub_left_eq_self F
      (volume : Measure E3) x
  have hmajor (z : E3) : ‖F z‖ ≤ B z := by
    dsimp only [F, B, A]
    rw [norm_smul]
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact (mul_le_mul_of_nonneg_right (hnear z hz) (norm_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg hb (norm_nonneg _)))
    · rw [Set.indicator_of_notMem hz, mul_zero, zero_add]
      have hz' : R ≤ ‖z‖ := by
        simpa only [S, Metric.mem_ball, dist_zero_right, not_lt] using hz
      exact (mul_le_mul_of_nonneg_left (hfar z hz') (norm_nonneg _)).trans_eq
        (mul_comm _ _)
  rw [he]
  calc
    _ ≤ ∫ z, B z := norm_integral_le_of_norm_le hB (Filter.Eventually.of_forall hmajor)
    _ = _ := by
      dsimp only [B, A]
      rw [integral_add (hA.const_mul C) (hg.const_mul b), integral_const_mul,
        integral_const_mul, integral_indicator hS,
        integral_sub_left_eq_self (fun z : E3 => ‖f z‖) (volume : Measure E3) x]

/-- The integral-norm errors of regularized kernels are locally integrable. -/
theorem regularizedKernel_error_integrableOn (δ : ℝ) (hδ : 0 < δ) (R : ℝ) :
    IntegrableOn (fun z => regularizedKernel δ z - kernel z) (Metric.ball 0 R) ∧
      IntegrableOn (fun z => fderiv ℝ (regularizedKernel δ) z - fderiv ℝ kernel z)
        (Metric.ball 0 R) := by
  let μ : Measure E3 := volume.restrict (Metric.ball 0 R)
  obtain ⟨hk, hg⟩ := kernel_local_integrability R
  have hz : ∀ᵐ z ∂μ, z ≠ (0 : E3) := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  have hm : Measurable kernel := by
    unfold kernel
    exact (continuous_const.mul continuous_norm).measurable.inv
  constructor
  · refine (hk.norm.const_mul 2).mono'
      (((regularizedKernel_measurable δ).sub hm).aestronglyMeasurable) ?_
    filter_upwards [hz] with z hne
    obtain ⟨h₀, h₁, _⟩ := regularized_kernel_bounds δ hδ z hne
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₁),
      Real.norm_of_nonneg (kernel_nonneg z)]
    linarith [kernel_nonneg z]
  · refine (hg.norm.const_mul 2).mono'
      (((measurable_fderiv ℝ (regularizedKernel δ)).sub
        (measurable_fderiv ℝ kernel)).aestronglyMeasurable) ?_
    filter_upwards [hz] with z hne
    have hb := (regularized_kernel_bounds δ hδ z hne).2.2
    rw [← kernel_derivative_norm z hne] at hb
    exact (norm_sub_le _ _).trans (by linarith)

/-- The two kernel errors are uniformly small outside a sufficiently large ball. -/
theorem regularizedKernel_error_far (b : ℝ) (hb : 0 < b) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → ∀ z : E3, R ≤ ‖z‖ →
      ‖regularizedKernel δ z - kernel z‖ ≤ b ∧
        ‖fderiv ℝ (regularizedKernel δ) z - fderiv ℝ kernel z‖ ≤ b := by
  let R : ℝ := 1 + 2 / (4 * Real.pi * b)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by
    dsimp [R]
    exact le_add_of_nonneg_right (by positivity)
  have hπ : 0 < 4 * Real.pi := by positivity
  have hbound (t : ℝ) (ht : R ≤ t) : 2 * (4 * Real.pi * t)⁻¹ ≤ b := by
    have ht0 := hR.trans_le ht
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (mul_pos hπ ht0)).mpr
    have hR' : 2 / (4 * Real.pi * b) ≤ R := by dsimp [R]; linarith
    have hh := (div_le_iff₀ (mul_pos hπ hb)).mp (hR'.trans ht)
    nlinarith only [hh]
  refine ⟨R, hR, fun δ hδ z hz => ?_⟩
  have hnorm : 0 < ‖z‖ := hR.trans_le hz
  have hne : z ≠ 0 := norm_pos_iff.mp hnorm
  obtain ⟨h₀, h₁, h₂⟩ := regularized_kernel_bounds δ hδ z hne
  have hz1 : 1 ≤ ‖z‖ := hR1.trans hz
  have hsq : ‖z‖ ≤ ‖z‖ ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz1) (norm_nonneg z)]
  constructor
  · rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₁)]
    calc
      _ ≤ 2 * kernel z := by linarith [kernel_nonneg z]
      _ ≤ b := hbound ‖z‖ hz
  · have he := kernel_derivative_norm z hne
    calc
      _ ≤ ‖fderiv ℝ (regularizedKernel δ) z‖ + ‖fderiv ℝ kernel z‖ := norm_sub_le _ _
      _ ≤ 2 * (4 * Real.pi * ‖z‖ ^ 2)⁻¹ := by rw [he]; linarith
      _ ≤ b := hbound (‖z‖ ^ 2) (hz.trans hsq)

/-- Continuous integrable densities have uniform regularization limits on compact sets. -/
theorem regularizedNewton_uniform_on_compact {f : E3 → ℝ}
    (hf : Continuous f) (hi : Integrable f) (K : Set E3) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → ∀ x ∈ K,
      |regularizedNewton δ f x - newton f x| < ε ∧
        ‖fderiv ℝ (regularizedNewton δ f) x -
          (∫ y : E3, f y • fderiv ℝ kernel (x - y))‖ < ε := by
  let J : ℝ := ∫ y : E3, ‖f y‖
  have hJ : 0 ≤ J := integral_nonneg fun y => norm_nonneg _
  let b : ℝ := ε / (4 * (J + 1))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbJ : b * J ≤ ε / 4 := by
    have hd : 0 < 4 * (J + 1) := by positivity
    dsimp only [b]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hε]
  obtain ⟨R, hR, hfar⟩ := regularizedKernel_error_far b hb
  obtain ⟨L, hL⟩ := hK.bddAbove_image continuous_norm.continuousOn
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E3) (max L 0 + R)).bddAbove_image
    hf.norm.continuousOn
  let C : ℝ := max 1 C₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hnear (x : E3) (hx : x ∈ K) (z : E3) (hz : z ∈ Metric.ball (0 : E3) R) :
      ‖f (x - z)‖ ≤ C := by
    have hx' : ‖x‖ ≤ L := hL ⟨x, hx, rfl⟩
    have hz' : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hmem : x - z ∈ Metric.closedBall (0 : E3) (max L 0 + R) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_sub_le x z).trans (add_le_add (hx'.trans (le_max_left _ _)) hz'.le)
    exact (hC₀ ⟨x - z, hmem, rfl⟩).trans (le_max_right _ _)
  obtain ⟨d, hd, hlocal⟩ := regularized_kernel_local_limit R hR (ε / (2 * C))
    (by positivity)
  refine ⟨d, hd, fun δ hδ hδd x hx => ?_⟩
  obtain ⟨hk, hg⟩ := regularizedKernel_error_integrableOn δ hδ R
  obtain ⟨hl₁, hl₂⟩ := hlocal δ hδ hδd
  obtain ⟨hi₁, hi₂⟩ := newton_integrable hf hi x
  obtain ⟨hr₁, hr₂⟩ := regularizedNewton_integrable hi δ hδ x
  have h₁ := convolution_kernel_error_le
    (fun z => regularizedKernel δ z - kernel z) hi R C b hC.le hb.le hk
    (fun z hz => (hfar δ hδ z hz).1) x (hnear x hx)
  have h₂ := convolution_kernel_error_le
    (fun z => fderiv ℝ (regularizedKernel δ) z - fderiv ℝ kernel z)
    hi R C b hC.le hb.le hg (fun z hz => (hfar δ hδ z hz).2) x (hnear x hx)
  have he₁ : (∫ y : E3, f y • (regularizedKernel δ (x - y) - kernel (x - y))) =
      regularizedNewton δ f x - newton f x := by
    unfold regularizedNewton newton
    rw [← integral_sub hr₁ hi₁]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [smul_eq_mul]
    ring
  have he₂ : (∫ y : E3, f y • (fderiv ℝ (regularizedKernel δ) (x - y) -
        fderiv ℝ kernel (x - y))) =
      fderiv ℝ (regularizedNewton δ f) x -
        (∫ y : E3, f y • fderiv ℝ kernel (x - y)) := by
    rw [(regularizedNewton_hasFDerivAt hi δ hδ x).fderiv, ← integral_sub hr₂ hi₂]
    simp only [smul_sub]
  rw [he₁] at h₁
  rw [he₂] at h₂
  have hε' : C * (ε / (2 * C)) = ε / 2 := by
    field_simp [hC.ne']
  simp only [Real.norm_eq_abs] at h₁
  constructor
  · have hh := mul_lt_mul_of_pos_left hl₁ hC
    rw [hε'] at hh
    change |regularizedNewton δ f x - newton f x| ≤
      C * (∫ z in Metric.ball (0 : E3) R, |regularizedKernel δ z - kernel z|) + b * J at h₁
    linarith only [h₁, hh, hbJ, hε]
  · have hh := mul_lt_mul_of_pos_left hl₂ hC
    rw [hε'] at hh
    change ‖fderiv ℝ (regularizedNewton δ f) x -
      (∫ y : E3, f y • fderiv ℝ kernel (x - y))‖ ≤
        C * (∫ z in Metric.ball (0 : E3) R,
          ‖fderiv ℝ (regularizedKernel δ) z - fderiv ℝ kernel z‖) + b * J at h₂
    linarith only [h₂, hh, hbJ, hε]

/-- Compact continuous sources give locally uniform limits of potentials and derivatives. -/
theorem regularized_newton_local_limit {g : E3 → ℝ}
    (hg : Continuous g) (hs : HasCompactSupport g) :
    ∀ K : Set E3, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → ∀ x ∈ K,
        |regularizedNewton δ g x - newton g x| < ε ∧
          ‖fderiv ℝ (regularizedNewton δ g) x -
            (∫ y : E3, g y • fderiv ℝ kernel (x - y))‖ < ε := by
  intro K hK ε hε
  exact regularizedNewton_uniform_on_compact hg
    (hg.integrable_of_hasCompactSupport hs) K hK ε hε


/-- The limiting first-derivative integral is continuous. -/
theorem kernel_gradient_integral_continuous {f : E3 → ℝ}
    (hf : Continuous f) (hi : Integrable f) :
    Continuous (fun x : E3 => ∫ y : E3, f y • fderiv ℝ kernel (x - y)) := by
  let G : E3 → (E3 →L[ℝ] ℝ) := fun x => ∫ y : E3, f y • fderiv ℝ kernel (x - y)
  apply continuous_iff_continuousAt.mpr
  intro x
  change ContinuousAt G x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨d, hd, hnear⟩ := regularizedNewton_uniform_on_compact hf hi
    (Metric.closedBall x 1) (isCompact_closedBall x 1) (ε / 3) (by positivity)
  let δ := d / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδd : δ < d := by dsimp [δ]; linarith
  let A : E3 → (E3 →L[ℝ] ℝ) := fderiv ℝ (regularizedNewton δ f)
  have hA : Continuous A :=
    (regularized_newton_smooth hi δ hδ).continuous_fderiv (by simp)
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hA.continuousAt
    (ε / 3) (by positivity)
  refine ⟨min r 1, lt_min hr zero_lt_one, ?_⟩
  intro z hz
  have hzx : z ∈ Metric.closedBall x 1 :=
    Metric.mem_closedBall.mpr (hz.le.trans (min_le_right _ _))
  have hxx : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
  have h₁ := (hnear δ hδ hδd z hzx).2
  have h₂ := hclose (hz.trans_le (min_le_left _ _))
  have h₃ := (hnear δ hδ hδd x hxx).2
  change ‖A z - G z‖ < ε / 3 at h₁
  change ‖A x - G x‖ < ε / 3 at h₃
  rw [dist_eq_norm] at h₂ ⊢
  calc
    ‖G z - G x‖ = ‖(G z - A z) + (A z - A x) + (A x - G x)‖ := by
      congr 1
      abel
    _ ≤ ‖G z - A z‖ + ‖A z - A x‖ + ‖A x - G x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by rw [norm_sub_rev (G z) (A z)]; linarith only [h₁, h₂, h₃]

/-- Uniform convergence of the regularized derivatives identifies the limiting derivative. -/
theorem kernel_integral_hasFDerivAt {f : E3 → ℝ}
    (hf : Continuous f) (hi : Integrable f) (x : E3) :
    HasFDerivAt (newton f) (∫ y : E3, f y • fderiv ℝ kernel (x - y)) x := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let U := Metric.ball x 1
  let F : ℕ → E3 → ℝ := fun n => regularizedNewton (d n) f
  let G : E3 → (E3 →L[ℝ] ℝ) := fun z => ∫ y : E3, f y • fderiv ℝ kernel (z - y)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hsmall (a : ℝ) (ha : 0 < a) : ∀ᶠ n in Filter.atTop, d n < a := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / a)
    apply Filter.eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [d]
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    have hh := (div_lt_iff₀ ha).mp (hN.trans_le hn')
    nlinarith only [hh, ha]
  have hlim : TendstoUniformlyOn F (newton f) Filter.atTop U := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨a, ha, hnear⟩ := regularizedNewton_uniform_on_compact hf hi
      (Metric.closedBall x 1) (isCompact_closedBall x 1) ε hε
    filter_upwards [hsmall a ha] with n hn z hz
    rw [dist_comm, Real.dist_eq]
    exact (hnear (d n) (hd n) hn z (Metric.ball_subset_closedBall hz)).1
  have hlim' : TendstoUniformlyOn (fun n => fderiv ℝ (F n)) G Filter.atTop U := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨a, ha, hnear⟩ := regularizedNewton_uniform_on_compact hf hi
      (Metric.closedBall x 1) (isCompact_closedBall x 1) ε hε
    filter_upwards [hsmall a ha] with n hn z hz
    rw [dist_comm, dist_eq_norm]
    exact (hnear (d n) (hd n) hn z (Metric.ball_subset_closedBall hz)).2
  exact hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hlim'
    (fun n z _ => ((regularized_newton_smooth hi (d n) (hd n)).differentiable
      (by simp) z).hasFDerivAt)
    (fun z hz => hlim.tendsto_at hz) (Metric.mem_ball_self zero_lt_one)

/-- A continuous integrable source has a continuously differentiable potential. -/
theorem newton_contDiff_one {f : E3 → ℝ} (hf : Continuous f) (hi : Integrable f) :
    ContDiff ℝ 1 (newton f) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨_, kernel_gradient_integral_continuous hf hi, kernel_integral_hasFDerivAt hf hi⟩

/-- The first derivative of a potential is the absolutely convergent first kernel integral. -/
theorem newton_hasFDerivAt {f : E3 → ℝ} (hf : Continuous f) (hi : Integrable f)
    (x : E3) :
    HasFDerivAt (newton f) (∫ y : E3, f y • fderiv ℝ kernel (x - y)) x := by
  exact kernel_integral_hasFDerivAt hf hi x

/-- Coordinate differentiation of a potential can be passed to the first kernel derivative. -/
theorem newton_coordinate_derivative {f : E3 → ℝ}
    (hf : Continuous f) (hi : Integrable f) (i : Fin 3) (x : E3) :
    coordinateDerivative (newton f) i x =
      ∫ y : E3, coordinateDerivative kernel i (x - y) * f y := by
  unfold coordinateDerivative
  rw [(newton_hasFDerivAt hf hi x).fderiv,
    ContinuousLinearMap.integral_apply (newton_integrable hf hi x).2]
  apply integral_congr_ae
  filter_upwards [] with y
  simp [mul_comm]

/-- Radial integration over a ball, including the three-dimensional volume factor. -/
theorem radial_ball_integral (a : ℝ → ℝ) (R : ℝ) :
    (∫ z in Metric.ball (0 : E3) R, a ‖z‖) =
      (4 * Real.pi) * ∫ t in Ioo (0 : ℝ) R, t ^ 2 * a t := by
  let b : ℝ → ℝ := (Iio R).indicator a
  have hS : MeasurableSet (Metric.ball (0 : E3) R) := Metric.isOpen_ball.measurableSet
  have he : (Metric.ball (0 : E3) R).indicator (fun z => a ‖z‖) =
      fun z : E3 => b ‖z‖ := by
    funext z
    have hmem : z ∈ Metric.ball (0 : E3) R ↔ ‖z‖ ∈ Iio R := by
      simp only [Metric.mem_ball, dist_zero_right, mem_Iio]
    by_cases hz : ‖z‖ ∈ Iio R
    · rw [Set.indicator_of_mem (hmem.mpr hz)]
      dsimp only [b]
      rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem (fun h => hz (hmem.mp h))]
      dsimp only [b]
      rw [Set.indicator_of_notMem hz]
  have he' : (fun t : ℝ => t ^ 2 * b t) =
      (Iio R).indicator (fun t : ℝ => t ^ 2 * a t) := by
    funext t
    by_cases ht : t ∈ Iio R
    · simp only [b, Set.indicator_of_mem ht]
    · simp only [b, Set.indicator_of_notMem ht, mul_zero]
  have hvol : (volume : Measure E3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have hI : Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R := rfl
  rw [← integral_indicator hS, he,
    MeasureTheory.integral_fun_norm_addHaar (volume : Measure E3) b]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
  rw [hvol, he', setIntegral_indicator measurableSet_Iio, hI]
  ring

/-- The integral of the absolute Newton kernel over a centered ball. -/
theorem kernel_ball_integral (R : ℝ) (hR : 0 < R) :
    (∫ z in Metric.ball (0 : E3) R, ‖kernel z‖) = R ^ 2 / 2 := by
  have hfun : (fun z : E3 => ‖kernel z‖) = fun z : E3 => (4 * Real.pi * ‖z‖)⁻¹ := by
    funext z
    rw [Real.norm_of_nonneg (kernel_nonneg z), kernel]
  have he : EqOn (fun t : ℝ => t ^ 2 * (4 * Real.pi * t)⁻¹)
      (fun t : ℝ => (4 * Real.pi)⁻¹ * t) (Ioo 0 R) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    field_simp [Real.pi_ne_zero, ht0.ne']
  have hI : (∫ t in Ioo (0 : ℝ) R, t) = R ^ 2 / 2 := by
    have h := radial_integral_Ioo_rpow 0 R 1 hR.le (by norm_num)
    norm_num [Real.rpow_one, Real.rpow_two] at h
    exact h
  rw [hfun, radial_ball_integral (fun t => (4 * Real.pi * t)⁻¹) R,
    setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul, hI]
  field_simp [Real.pi_ne_zero]

/-- The first kernel derivative has integral norm equal to the radius of a centered ball. -/
theorem kernel_gradient_ball_integral (R : ℝ) (hR : 0 < R) :
    (∫ z in Metric.ball (0 : E3) R, ‖fderiv ℝ kernel z‖) = R := by
  have hz : ∀ᵐ z : E3 ∂(volume : Measure E3), z ≠ 0 := by
    rw [ae_iff]
    simp
  have he : EqOn (fun t : ℝ => t ^ 2 * (4 * Real.pi * t ^ 2)⁻¹)
      (fun _ : ℝ => (4 * Real.pi)⁻¹) (Ioo 0 R) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    field_simp [Real.pi_ne_zero, ht0.ne']
  have hI : (∫ _t in Ioo (0 : ℝ) R, (4 * Real.pi)⁻¹) =
      R * (4 * Real.pi)⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
  calc
    _ = ∫ z in Metric.ball (0 : E3) R, (4 * Real.pi * ‖z‖ ^ 2)⁻¹ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hz] with z hzne
      exact kernel_derivative_norm z hzne
    _ = R := by
      rw [radial_ball_integral (fun t => (4 * Real.pi * t ^ 2)⁻¹) R,
        setIntegral_congr_fun measurableSet_Ioo he, hI]
      field_simp [Real.pi_ne_zero]

/-- The radial decay envelope has finite total mass when its exponent exceeds dimension. -/
theorem decaySource_integrable (q : ℝ) (hq : 3 < q) :
    Integrable (decaySource q) := by
  change Integrable (fun y : E3 => (1 + ‖y‖) ^ (-q))
  apply (MeasureTheory.integrable_fun_norm_addHaar (volume : Measure E3)
    (f := fun t : ℝ => (1 + t) ^ (-q))).2
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
  simpa only [Real.rpow_two] using
    radial_decay_moment_integrable q 2 (by norm_num) (by linarith)

/-- Decay of a translated source inside a ball of half the weighted radius. -/
theorem decaySource_near_bound (q : ℝ) (hq : 3 < q) (x z : E3)
    (hz : z ∈ Metric.ball (0 : E3) ((1 + ‖x‖) / 2)) :
    (1 + ‖x - z‖) ^ (-q) ≤ (((1 + ‖x‖) / 2) ^ 3)⁻¹ := by
  let R : ℝ := (1 + ‖x‖) / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hzR : ‖z‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right, R] using hz
  have htriangle : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
    calc
      ‖x‖ = ‖x - z + z‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hbase : R ≤ 1 + ‖x - z‖ := by
    dsimp only [R] at hzR ⊢
    linarith [norm_nonneg (x - z)]
  have hbase1 : 1 ≤ 1 + ‖x - z‖ := by linarith [norm_nonneg (x - z)]
  change (1 + ‖x - z‖) ^ (-q) ≤ (R ^ 3)⁻¹
  calc
    _ ≤ (1 + ‖x - z‖) ^ (-(3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
    _ = ((1 + ‖x - z‖) ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x - z‖)]
      norm_num
    _ ≤ _ := (inv_le_inv₀ (by positivity) (by positivity)).2
      (pow_le_pow_left₀ hR.le hbase 3)

/-- Weighted source decay controls both the potential and its first derivative. -/
theorem weighted_newton_bounds (q : ℝ) (hq : 3 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ f : E3 → ℝ,
      Continuous f → (∀ y, |f y| ≤ M * (1 + ‖y‖) ^ (-q)) →
        ∀ x, |newton f x| ≤ C * M / (1 + ‖x‖) ∧
          ‖fderiv ℝ (newton f) x‖ ≤ C * M / (1 + ‖x‖) ^ 2 := by
  let c : ℝ := (4 * Real.pi)⁻¹
  let D : ℝ := ∫ y : E3, decaySource q y
  let C : ℝ := 4 * (1 + c * D)
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : Integrable (decaySource q) := decaySource_integrable q hq
  have hD : 0 ≤ D := integral_nonneg (fun y => Real.rpow_nonneg (by positivity) _)
  have hC : 0 < C := by
    dsimp only [C]
    linarith [mul_nonneg hc.le hD]
  refine ⟨C, hC, ?_⟩
  intro M hM f hf hbound x
  have hi : Integrable f := by
    apply (hd.const_mul M).mono' hf.aestronglyMeasurable
    filter_upwards [] with y
    rw [Real.norm_eq_abs]
    exact hbound y
  have hmass : (∫ y : E3, ‖f y‖) ≤ M * D := by
    change (∫ y : E3, ‖f y‖) ≤ M * ∫ y : E3, decaySource q y
    rw [← integral_const_mul]
    apply integral_mono hi.norm (hd.const_mul M)
    intro y
    change ‖f y‖ ≤ M * (1 + ‖y‖) ^ (-q)
    rw [Real.norm_eq_abs]
    exact hbound y
  let R : ℝ := (1 + ‖x‖) / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hR2 : 2 * R = 1 + ‖x‖ := by dsimp [R]; ring
  have hnear (z : E3) (hz : z ∈ Metric.ball (0 : E3) R) :
      ‖f (x - z)‖ ≤ M / R ^ 3 := by
    rw [Real.norm_eq_abs, div_eq_mul_inv]
    exact (hbound (x - z)).trans
      (mul_le_mul_of_nonneg_left (decaySource_near_bound q hq x z hz) hM)
  have hfar (z : E3) (hz : R ≤ ‖z‖) : ‖kernel z‖ ≤ c / R := by
    have hz0 : 0 < ‖z‖ := hR.trans_le hz
    rw [Real.norm_of_nonneg (kernel_nonneg z), kernel]
    calc
      _ ≤ (4 * Real.pi * R)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).2
        (mul_le_mul_of_nonneg_left hz (by positivity))
      _ = c / R := by dsimp [c]; field_simp [Real.pi_ne_zero, hR.ne']
  have hfarD (z : E3) (hz : R ≤ ‖z‖) :
      ‖fderiv ℝ kernel z‖ ≤ c / R ^ 2 := by
    have hz0 : 0 < ‖z‖ := hR.trans_le hz
    rw [kernel_derivative_norm z (norm_pos_iff.mp hz0)]
    calc
      _ ≤ (4 * Real.pi * R ^ 2)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).2
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hz 2) (by positivity))
      _ = c / R ^ 2 := by dsimp [c]; field_simp [Real.pi_ne_zero, hR.ne']
  have hP := convolution_kernel_error_le kernel hi R (M / R ^ 3) (c / R)
    (div_nonneg hM (by positivity)) (div_nonneg hc.le hR.le)
    (kernel_local_integrability R).1 hfar x hnear
  have he : (∫ y : E3, f y • kernel (x - y)) = newton f x := by
    simp only [newton, smul_eq_mul, mul_comm]
  rw [he, kernel_ball_integral R hR] at hP
  have hG := convolution_kernel_error_le (fderiv ℝ kernel) hi R (M / R ^ 3) (c / R ^ 2)
    (div_nonneg hM (by positivity)) (div_nonneg hc.le (sq_nonneg R))
    (kernel_local_integrability R).2 hfarD x hnear
  rw [kernel_gradient_ball_integral R hR] at hG
  constructor
  · rw [← Real.norm_eq_abs]
    calc
      ‖newton f x‖ ≤ M / R ^ 3 * (R ^ 2 / 2) + c / R * ∫ y : E3, ‖f y‖ := hP
      _ ≤ M / R ^ 3 * (R ^ 2 / 2) + c / R * (M * D) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hmass (div_nonneg hc.le hR.le))
      _ = (1 / 2 + c * D) * M / R := by field_simp [hR.ne']
      _ ≤ (2 * (1 + c * D)) * M / R := by
        apply div_le_div_of_nonneg_right _ hR.le
        exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hc.le hD]) hM
      _ = C * M / (1 + ‖x‖) := by
        rw [← hR2]
        dsimp only [C]
        field_simp [hR.ne']; ring
  · rw [(newton_hasFDerivAt hf hi x).fderiv]
    calc
      _ ≤ M / R ^ 3 * R + c / R ^ 2 * ∫ y : E3, ‖f y‖ := hG
      _ ≤ M / R ^ 3 * R + c / R ^ 2 * (M * D) :=
        add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left hmass (div_nonneg hc.le (sq_nonneg R)))
      _ = (1 + c * D) * M / R ^ 2 := by field_simp [hR.ne']
      _ = C * M / (1 + ‖x‖) ^ 2 := by
        rw [← hR2]
        dsimp only [C]
        field_simp [hR.ne']; ring

/-- Translation preserves the kernel Laplacian at every nonsingular evaluation point. -/
theorem kernel_translate_laplacian (x y : E3) (hxy : x ≠ y) :
    Laplacian.laplacian (fun z : E3 => kernel (z - y)) x = 0 := by
  have hc (z : E3) (hz : z ≠ y) : ContDiffAt ℝ ⊤ kernel (z - y) := by
    have hm : z - y ∈ ({0}ᶜ : Set E3) := by
      simpa only [mem_compl_iff, mem_singleton_iff] using sub_ne_zero.mpr hz
    exact kernel_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hm)
  have h1 : fderiv ℝ (fun z : E3 => kernel (z - y)) =ᶠ[nhds x]
      (fun z => fderiv ℝ kernel (z - y)) := by
    have hx : x ∈ ({y}ᶜ : Set E3) := by simpa using hxy
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
    have hzy : z ≠ y := by simpa using hz
    have ht : HasFDerivAt (fun w : E3 => w - y) (ContinuousLinearMap.id ℝ E3) z :=
      (hasFDerivAt_id z).sub_const y
    have hd := ((hc z hzy).differentiableAt (by simp)).hasFDerivAt.comp z ht
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hd.fderiv
  have hdc : ContDiffAt ℝ 1 (fderiv ℝ kernel) (x - y) :=
    (hc x hxy).fderiv_right le_top
  have ht : HasFDerivAt (fun w : E3 => w - y) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).sub_const y
  have hd := (hdc.differentiableAt one_ne_zero).hasFDerivAt.comp x ht
  have h2 : fderiv ℝ (fderiv ℝ (fun z : E3 => kernel (z - y))) x =
      fderiv ℝ (fderiv ℝ kernel) (x - y) := by
    rw [h1.fderiv_eq]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hd.fderiv
  have hh := kernel_harmonic (x - y) (sub_ne_zero.mpr hxy)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)] at hh ⊢
  simp only [iteratedFDeriv_two_apply, h2] at hh ⊢
  exact hh

/-- A source supported away from an open set has a smooth harmonic potential there. -/
theorem remote_newton_regular {f : E3 → ℝ} (hf : Integrable f)
    (U : Set E3) (_hU : IsOpen U)
    (hsep : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball x r, f y = 0) :
    ContDiffOn ℝ ⊤ (newton f) U ∧
      ∀ x ∈ U, Laplacian.laplacian (newton f) x = 0 := by
  have hlocal (x : E3) (hx : x ∈ U) :
      ContDiffAt ℝ ⊤ (newton f) x ∧ Laplacian.laplacian (newton f) x = 0 := by
    obtain ⟨d, hd, hvan⟩ := hsep x hx
    have hdist (y : E3) (hy : f y ≠ 0) : d ≤ ‖x - y‖ := by
      by_contra! hbad
      apply hy
      apply hvan
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact hbad
    have hsep' (y : E3) (hy : f y ≠ 0) : d ^ 2 ≤ ‖x - y‖ ^ 2 + (0 : ℝ) ^ 2 := by
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      exact pow_le_pow_left₀ hd.le (hdist y hy) 2
    obtain ⟨K, L, hK, hL, hpoint, he⟩ :=
      regularizedNewton_eventually_core hf 0 d hd x hsep'
    have hzero : regularizedNewton 0 f = newton f := by
      funext z
      unfold regularizedNewton newton
      rw [regularizedKernel_zero_eq]
    have heq : newton f =ᶠ[nhds x] L ∘ K := by
      rw [hzero] at he
      exact he
    have hK₂ : ContDiffAt ℝ 2 K x := hK.of_le le_top
    refine ⟨(L.contDiff.contDiffAt.comp x hK).congr_of_eventuallyEq heq, ?_⟩
    have hΔ := (InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds
    rw [hΔ, hK₂.laplacian_CLM_comp_left (l := L)]
    change L (Laplacian.laplacian K x) = 0
    rw [hL]
    have hz (y : E3) (hy : f y ≠ 0) : Laplacian.laplacian K x y = 0 := by
      let E : Core →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ y
      have he' : (E ∘ K) =ᶠ[nhds x] (fun z : E3 => kernel (z - y)) := by
        filter_upwards [hpoint] with z hz
        change K z y = kernel (z - y)
        rw [hz y (hsep' y hy), regularizedKernel_zero_eq]
      have hn : 0 < ‖x - y‖ := hd.trans_le (hdist y hy)
      have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hn)
      have hh := (InnerProductSpace.laplacian_congr_nhds he').eq_of_nhds
      rw [hK₂.laplacian_CLM_comp_left (l := E), kernel_translate_laplacian x y hxy] at hh
      exact hh
    have hzero : (fun y : E3 => f y * Laplacian.laplacian K x y) =ᵐ[volume]
        (fun _ : E3 => (0 : ℝ)) := by
      filter_upwards [] with y
      by_cases hy : f y = 0
      · simp [hy]
      · rw [hz y hy, mul_zero]
    rw [integral_congr_ae hzero, integral_zero]
  exact ⟨fun x hx => (hlocal x hx).1.contDiffWithinAt, fun x hx => (hlocal x hx).2⟩

open scoped Convolution

/-- Ball integrability yields local integrability at every point of Euclidean space. -/
theorem kernel_locallyIntegrable : LocallyIntegrable kernel := by
  intro x
  refine ⟨Metric.ball (0 : E3) (‖x‖ + 1), Metric.isOpen_ball.mem_nhds ?_,
    (kernel_local_integrability (‖x‖ + 1)).1⟩
  simp only [Metric.mem_ball, dist_zero_right]
  linarith

/-- Newton's integral is convolution with real multiplication as its bilinear map. -/
theorem newton_eq_convolution (g : E3 → ℝ) :
    newton g = kernel ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g := by
  funext x
  rw [MeasureTheory.convolution_eq_swap]; rfl

/-- Differentiation cannot enlarge the topological support. -/
theorem e109_hasCompactSupport_fderiv {g : E3 → ℝ} (hs : HasCompactSupport g) :
    HasCompactSupport (fderiv ℝ g) := by
  refine hs.mono' ?_
  intro x hx
  by_contra h
  have he : g =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have hf : fderiv ℝ g x = 0 := by
    rw [he.fderiv_eq]
    simp
  exact hx hf

/-- Coordinate differentiation preserves compact support. -/
theorem coordinateDerivative_hasCompactSupport {g : E3 → ℝ}
    (hs : HasCompactSupport g) (j : Fin 3) :
    HasCompactSupport (coordinateDerivative g j) := by
  refine hs.mono' ?_
  intro x hx
  by_contra h
  have he : g =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have hf : fderiv ℝ g x = 0 := by
    rw [he.fderiv_eq]
    simp
  exact hx (by simp [coordinateDerivative, hf])

/-- A continuously differentiable function has continuous coordinate derivatives. -/
theorem coordinateDerivative_continuous {g : E3 → ℝ} (hg : ContDiff ℝ 1 g)
    (j : Fin 3) : Continuous (coordinateDerivative g j) := by
  unfold coordinateDerivative
  exact (hg.continuous_fderiv_apply one_ne_zero).comp
    (continuous_id.prodMk continuous_const)

/-- Compact continuously differentiable sources admit integration by parts. -/
theorem newton_integration_by_parts {g : E3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (j : Fin 3) (x : E3) :
    coordinateDerivative (newton g) j x =
      newton (coordinateDerivative g j) x := by
  have hd := hs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    kernel_locallyIntegrable hg x
  change fderiv ℝ (newton g) x (coordinateVector j) =
    newton (coordinateDerivative g j) x
  rw [newton_eq_convolution g, hd.fderiv,
    MeasureTheory.convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ)
      kernel_locallyIntegrable (e109_hasCompactSupport_fderiv hs)
      (hg.continuous_fderiv one_ne_zero),
    newton_eq_convolution (coordinateDerivative g j)]
  rfl

/-- Reconstruct a linear map from its values on the standard Euclidean basis. -/
theorem e109_clm_basis_sum (L : E3 →L[ℝ] ℝ) :
    L = ∑ i : Fin 3, L (coordinateVector i) • innerSL ℝ (coordinateVector i) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb (i : Fin 3) : b i = coordinateVector i := by
    simp [b, coordinateVector]
  ext v
  have hv := b.sum_repr v
  calc
    L v = L (∑ i : Fin 3, b.repr v i • b i) := congrArg L hv.symm
    _ = (∑ i : Fin 3, L (coordinateVector i) • innerSL ℝ (coordinateVector i)) v := by
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hb i]
      rw [innerSL_apply_apply, b.repr_apply_apply, real_inner_comm]
      ring

/-- Compact continuously differentiable sources have twice differentiable potentials. -/
theorem compact_newton_contDiff_two {g : E3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    ContDiff ℝ 2 (newton g) := by
  have hc := newton_contDiff_one hg.continuous
    (hg.continuous.integrable_of_hasCompactSupport hs)
  have hcoord (j : Fin 3) : ContDiff ℝ 1 (coordinateDerivative (newton g) j) := by
    rw [funext (newton_integration_by_parts hg hs j)]
    have hh := coordinateDerivative_continuous hg j
    exact newton_contDiff_one hh
      (hh.integrable_of_hasCompactSupport (coordinateDerivative_hasCompactSupport hs j))
  have hrep : fderiv ℝ (newton g) = fun x =>
      ∑ i : Fin 3, coordinateDerivative (newton g) i x •
        innerSL ℝ (coordinateVector i) := by
    funext x
    exact e109_clm_basis_sum (fderiv ℝ (newton g) x)
  change ContDiff ℝ (1 + 1) (newton g)
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨hc.differentiable one_ne_zero, by simp, ?_⟩
  rw [hrep]
  exact ContDiff.sum fun i _ => (hcoord i).smul_const _

/-- The second derivative of a compact source potential uses only first kernel derivatives. -/
theorem compact_newton_second_derivative {g : E3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (i j : Fin 3) (x : E3) :
    coordinateDerivative (coordinateDerivative (newton g) j) i x =
      ∫ y : E3, coordinateDerivative kernel i (x - y) *
        coordinateDerivative g j y := by
  rw [funext (newton_integration_by_parts hg hs j)]
  have hc := coordinateDerivative_continuous hg j
  exact newton_coordinate_derivative hc
    (hc.integrable_of_hasCompactSupport (coordinateDerivative_hasCompactSupport hs j)) i x

/-- The negative Laplacian of the smooth kernel is the Poisson approximate identity. -/
theorem regularized_kernel_laplacian (δ : ℝ) (hδ : 0 < δ) (x : E3) :
    -(Laplacian.laplacian (regularizedKernel δ) x) = poissonApprox δ x := by
  have hx : 0 < ‖x‖ ^ 2 + δ ^ 2 := by positivity
  rw [regularized_kernel_laplacian_formula δ x hx, neg_neg]
  unfold poissonApprox
  have he : (-5 / 2 : ℝ) = -(5 / 2) := by ring
  rw [he, Real.rpow_neg hx.le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- An antiderivative of the normalized radial Poisson density. -/
def poissonRadialPrimitive (δ t : ℝ) : ℝ :=
  t ^ 3 * (t ^ 2 + δ ^ 2) ^ (-3 / 2 : ℝ)

/-- The normalized radial Poisson density, including the spherical Jacobian. -/
def poissonRadialDensity (δ t : ℝ) : ℝ :=
  3 * δ ^ 2 * t ^ 2 * (t ^ 2 + δ ^ 2) ^ (-5 / 2 : ℝ)

/-- The one-dimensional profile of the Poisson approximate identity. -/
def poissonRadialProfile (δ t : ℝ) : ℝ :=
  3 * δ ^ 2 / (4 * Real.pi * (t ^ 2 + δ ^ 2) ^ (5 / 2 : ℝ))

/-- The derivative of the radial primitive is the radial density. -/
theorem poissonRadialPrimitive_hasDerivAt (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (poissonRadialPrimitive δ) (poissonRadialDensity δ t) t := by
  have ha : 0 < t ^ 2 + δ ^ 2 := by positivity
  have hc : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
    exact (hasDerivAt_pow 3 t).congr_deriv (by norm_num)
  have hs : HasDerivAt (fun s : ℝ => s ^ 2 + δ ^ 2) (2 * t) t := by
    exact ((hasDerivAt_pow 2 t).add_const (δ ^ 2)).congr_deriv (by norm_num)
  have hd := hc.mul (hs.rpow_const (p := (-3 / 2 : ℝ)) (Or.inl ha.ne'))
  have he : (-3 / 2 : ℝ) - 1 = -5 / 2 := by norm_num
  rw [he] at hd
  have hp : (t ^ 2 + δ ^ 2) ^ (-3 / 2 : ℝ) =
      (t ^ 2 + δ ^ 2) ^ (-5 / 2 : ℝ) * (t ^ 2 + δ ^ 2) := by
    calc
      _ = (t ^ 2 + δ ^ 2) ^ ((-5 / 2 : ℝ) + 1) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_add ha, Real.rpow_one]
  unfold poissonRadialPrimitive poissonRadialDensity
  refine hd.congr_deriv ?_
  rw [hp]
  ring

open Filter in
/-- The radial primitive tends to one at positive infinity. -/
theorem poissonRadialPrimitive_tendsto (δ : ℝ) :
    Tendsto (poissonRadialPrimitive δ) atTop (nhds 1) := by
  have hi : Tendsto (fun t : ℝ => t ^ (-1 : ℝ)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)
  have hi' : Tendsto (fun t : ℝ => t⁻¹) atTop (nhds 0) := by
    simpa only [Real.rpow_neg_one] using hi
  have hr : Tendsto (fun t : ℝ => 1 + δ ^ 2 * (t⁻¹) ^ 2) atTop (nhds 1) := by
    simpa using ((hi'.pow 2).const_mul (δ ^ 2)).const_add 1
  have hp : Tendsto (fun t : ℝ => (1 + δ ^ 2 * (t⁻¹) ^ 2) ^ (-3 / 2 : ℝ))
      atTop (nhds 1) := by
    have h := (Real.continuousAt_rpow_const 1 (-3 / 2)
      (Or.inl one_ne_zero)).tendsto.comp hr
    simpa only [Function.comp_def, Real.one_rpow] using h
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have he : 1 + δ ^ 2 * (t⁻¹) ^ 2 = (t ^ 2 + δ ^ 2) / t ^ 2 := by
    field_simp [ht.ne']
  have hpow : (t ^ 2) ^ (-3 / 2 : ℝ) = (t ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast_mul ht.le 2 (-3 / 2)]
    norm_num [Real.rpow_neg ht.le]
  rw [he, Real.div_rpow (by positivity) (sq_nonneg t), hpow]
  unfold poissonRadialPrimitive
  rw [div_inv_eq_mul, mul_comm]

/-- The radial Poisson density is nonnegative. -/
theorem poissonRadialDensity_nonneg (δ t : ℝ) : 0 ≤ poissonRadialDensity δ t := by
  unfold poissonRadialDensity
  positivity

/-- The radial Poisson density is integrable on each upper half-line. -/
theorem poissonRadialDensity_integrableOn (δ : ℝ) (hδ : 0 < δ) (r : ℝ) :
    IntegrableOn (poissonRadialDensity δ) (Ioi r) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ => poissonRadialPrimitive_hasDerivAt δ hδ t)
    (fun t _ => poissonRadialDensity_nonneg δ t)
    (poissonRadialPrimitive_tendsto δ)

/-- Integrating the radial density gives the difference of primitive values. -/
theorem poissonRadialDensity_integral_Ioi (δ : ℝ) (hδ : 0 < δ) (r : ℝ) :
    (∫ t in Ioi r, poissonRadialDensity δ t) = 1 - poissonRadialPrimitive δ r :=
  integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => poissonRadialPrimitive_hasDerivAt δ hδ t)
    (poissonRadialDensity_integrableOn δ hδ r)
    (poissonRadialPrimitive_tendsto δ)

/-- The radial volume weight converts the profile to the normalized density. -/
theorem poissonRadialProfile_mul_sq (δ t : ℝ) :
    t ^ 2 * poissonRadialProfile δ t =
      (4 * Real.pi)⁻¹ * poissonRadialDensity δ t := by
  unfold poissonRadialProfile poissonRadialDensity
  have he : (-5 / 2 : ℝ) = -(5 / 2) := by ring
  rw [he, Real.rpow_neg (by positivity : 0 ≤ t ^ 2 + δ ^ 2)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The real volume of the three-dimensional Euclidean unit ball. -/
theorem e109_volume_unit_ball_real :
    (volume : Measure E3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]

/-- The Poisson approximate identity is nonnegative and integrable. -/
theorem poisson_approx_integrable (δ : ℝ) (hδ : 0 < δ) :
    Integrable (poissonApprox δ) ∧ ∀ x, 0 ≤ poissonApprox δ x := by
  constructor
  · change Integrable (fun z : E3 => poissonRadialProfile δ ‖z‖)
    apply (MeasureTheory.integrable_fun_norm_addHaar (volume : Measure E3)
      (f := poissonRadialProfile δ)).2
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
    simp_rw [poissonRadialProfile_mul_sq]
    exact (poissonRadialDensity_integrableOn δ hδ 0).const_mul _
  · intro x
    unfold poissonApprox
    positivity

/-- The Poisson approximate identity has total mass one. -/
theorem poisson_approx_mass (δ : ℝ) (hδ : 0 < δ) :
    (∫ z : E3, poissonApprox δ z) = 1 := by
  change (∫ z : E3, poissonRadialProfile δ ‖z‖) = 1
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure E3)
    (poissonRadialProfile δ)]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
  simp_rw [poissonRadialProfile_mul_sq]
  rw [e109_volume_unit_ball_real, integral_const_mul, poissonRadialDensity_integral_Ioi δ hδ 0]
  have hz : poissonRadialPrimitive δ 0 = 0 := by simp [poissonRadialPrimitive]
  rw [hz, sub_zero]
  field_simp [Real.pi_ne_zero]; ring

/-- The mass of the Poisson approximate identity outside a ball is explicit. -/
theorem poisson_approx_tail (δ r : ℝ) (hδ : 0 < δ) (hr : 0 < r) :
    (∫ z in {z : E3 | r < ‖z‖}, poissonApprox δ z) =
      1 - r ^ 3 / (r ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) := by
  let S : Set E3 := {z | r < ‖z‖}
  let a : ℝ → ℝ := (Ioi r).indicator (poissonRadialProfile δ)
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hfun : S.indicator (poissonApprox δ) = fun z : E3 => a ‖z‖ := by
    funext z
    by_cases hz : r < ‖z‖
    · have hzS : z ∈ S := hz
      have hzI : ‖z‖ ∈ Ioi r := hz
      rw [Set.indicator_of_mem hzS]
      dsimp only [a]
      rw [Set.indicator_of_mem hzI]
      rfl
    · have hzS : z ∉ S := hz
      have hzI : ‖z‖ ∉ Ioi r := hz
      rw [Set.indicator_of_notMem hzS]
      dsimp only [a]
      rw [Set.indicator_of_notMem hzI]
  have he : EqOn (fun t => t ^ 2 * a t)
      ((Ioi r).indicator (fun t => (4 * Real.pi)⁻¹ * poissonRadialDensity δ t))
      (Ioi 0) := by
    intro t _
    by_cases ht : t ∈ Ioi r
    · simp only [a, Set.indicator_of_mem ht]
      exact poissonRadialProfile_mul_sq δ t
    · simp [a, Set.indicator_of_notMem ht]
  change (∫ z in S, poissonApprox δ z) = _
  rw [← integral_indicator hS, hfun,
    MeasureTheory.integral_fun_norm_addHaar (volume : Measure E3) a]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
  rw [e109_volume_unit_ball_real, setIntegral_congr_fun measurableSet_Ioi he,
    setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hr.le),
    integral_const_mul, poissonRadialDensity_integral_Ioi δ hδ r]
  calc
    _ = 1 - poissonRadialPrimitive δ r := by
      field_simp [Real.pi_ne_zero]; ring
    _ = _ := by
      unfold poissonRadialPrimitive
      have hneg : (-3 / 2 : ℝ) = -(3 / 2) := by ring
      rw [hneg, Real.rpow_neg (by positivity : 0 ≤ r ^ 2 + δ ^ 2)]
      simp only [div_eq_mul_inv]

/-- A continuous function of compact support admits a positive global absolute bound. -/
theorem compact_support_abs_bound {g : E3 → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) : ∃ C : ℝ, 0 < C ∧ ∀ z, |g z| ≤ C := by
  have hcompact : IsCompact (tsupport g) := hs
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hg.abs.continuousOn
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro z
  by_cases hz : z ∈ tsupport g
  · exact (hM ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  · have he : g z = 0 := by
      by_contra hn
      exact hz (subset_closure (Function.mem_support.mpr hn))
    rw [he, abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- The explicit Poisson mass outside any fixed positive radius tends to zero. -/
theorem poisson_tail_tendsto_zero (r : ℝ) (hr : 0 < r) :
    Filter.Tendsto (fun d : ℝ => 1 - r ^ 3 / (r ^ 2 + d ^ 2) ^ (3 / 2 : ℝ))
      (nhds 0) (nhds 0) := by
  have hb : Continuous (fun d : ℝ => r ^ 2 + d ^ 2) := by fun_prop
  have hpow : ContinuousAt (fun d : ℝ => (r ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) 0 :=
    hb.continuousAt.rpow_const (Or.inr (by norm_num))
  have hn : (r ^ 2 + (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have hdiv : ContinuousAt (fun d : ℝ => r ^ 3 / (r ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) 0 :=
    continuousAt_const.div hpow hn
  have ht := (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).sub hdiv
  have he : (r ^ 2 + (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ) = r ^ 3 := by
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    rw [← Real.rpow_natCast_mul hr.le 2 (3 / 2)]
    norm_num
  change Filter.Tendsto (fun d : ℝ => 1 - r ^ 3 / (r ^ 2 + d ^ 2) ^ (3 / 2 : ℝ))
    (nhds 0) (nhds (1 - r ^ 3 / (r ^ 2 + (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ))) at ht
  rw [he, div_self (pow_ne_zero 3 hr.ne'), sub_self] at ht
  exact ht

/-- Compact continuous functions are uniformly approximated by Poisson convolution. -/
theorem poisson_convolution_uniform_limit {g : E3 → ℝ}
    (hg : Continuous g) (hs : HasCompactSupport g) :
    ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d →
      ∀ x : E3, |poissonConvolution δ g x - g x| < ε := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := compact_support_abs_bound hg hs
  obtain ⟨r₀, hr₀, hunif⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hg) (ε / 2) (by positivity)
  let r := r₀ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have htail := poisson_tail_tendsto_zero r hr
  have hεC : 0 < ε / (4 * C) := by positivity
  have hev : ∀ᶠ d : ℝ in nhds 0,
      1 - r ^ 3 / (r ^ 2 + d ^ 2) ^ (3 / 2 : ℝ) < ε / (4 * C) :=
    htail.eventually (Iio_mem_nhds hεC)
  obtain ⟨d, hd, hsmall⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨d, hd, ?_⟩
  intro δ hδ hδd x
  let P := poissonApprox δ
  let S : Set E3 := {z | r < ‖z‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  obtain ⟨hP, hn⟩ := poisson_approx_integrable δ hδ
  have hmass : (∫ z, P z) = 1 := poisson_approx_mass δ hδ
  have ht : (∫ z in S, P z) < ε / (4 * C) := by
    rw [poisson_approx_tail δ r hδ hr]
    apply hsmall
    rwa [Real.dist_eq, sub_zero, abs_of_pos hδ]
  have hgi : Integrable (fun z => P z * g (x - z)) := by
    apply (hP.mul_const C).mono'
      (hP.aestronglyMeasurable.mul
        (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    filter_upwards [] with z
    change ‖P z * g (x - z)‖ ≤ P z * C
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn z)]
    exact mul_le_mul_of_nonneg_left (hbound (x - z)) (hn z)
  have hgc : Integrable (fun z => P z * g x) := hP.mul_const _
  have hrepr : poissonConvolution δ g x - g x =
      ∫ z, P z * (g (x - z) - g x) := by
    have he : poissonConvolution δ g x = ∫ z, P z * g (x - z) := by
      unfold poissonConvolution
      have h := integral_sub_left_eq_self (fun z : E3 => P z * g (x - z))
        (volume : Measure E3) x
      simpa only [sub_sub_cancel, P] using h
    have he' : (∫ z, P z * g x) = g x := by
      rw [integral_mul_const, hmass, one_mul]
    calc
      _ = (∫ z, P z * g (x - z)) - (∫ z, P z * g x) :=
        congrArg₂ (· - ·) he he'.symm
      _ = _ := by
        rw [← integral_sub hgi hgc]
        apply integral_congr_ae
        filter_upwards [] with z
        ring
  let B : E3 → ℝ := fun z =>
    (ε / 2) * P z + (2 * C) * S.indicator P z
  have hB : Integrable B :=
    (hP.const_mul (ε / 2)).add ((hP.indicator hS).const_mul (2 * C))
  have hmajor (z : E3) : ‖P z * (g (x - z) - g x)‖ ≤ B z := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn z)]
    by_cases hz : z ∈ S
    · have hdiff : |g (x - z) - g x| ≤ 2 * C :=
        (abs_sub _ _).trans (by linarith [hbound (x - z), hbound x])
      dsimp [B]
      rw [Set.indicator_of_mem hz]
      calc
        _ ≤ P z * (2 * C) := mul_le_mul_of_nonneg_left hdiff (hn z)
        _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0 ≤ ε / 2) (hn z)]
    · have hz' : ‖z‖ ≤ r := le_of_not_gt hz
      have hdist : dist (x - z) x = ‖z‖ := by
        rw [dist_eq_norm]
        have he : x - z - x = -z := by abel
        rw [he, norm_neg]
      have hclose : dist (x - z) x < r₀ := by
        rw [hdist]
        exact hz'.trans_lt (half_lt_self hr₀)
      have hh := hunif hclose
      rw [Real.dist_eq] at hh
      dsimp [B]
      rw [Set.indicator_of_notMem hz, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left hh.le (hn z)).trans_eq (mul_comm _ _)
  rw [hrepr, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, B z := norm_integral_le_of_norm_le hB (Filter.Eventually.of_forall hmajor)
    _ = ε / 2 + (2 * C) * (∫ z in S, P z) := by
      dsimp [B]
      rw [integral_add (hP.const_mul _) ((hP.indicator hS).const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator hS, hmass, mul_one]
    _ < ε := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 4 * C)).mp ht
      nlinarith only [hh]

/-- Differentiating a smooth translated kernel against a compact continuous density. -/
theorem compact_smul_kernel_hasFDerivAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V]
    {k : E3 → V} (hk : ContDiff ℝ 1 k) {g : E3 → ℝ}
    (hg : Continuous g) (hs : HasCompactSupport g) (x : E3) :
    Integrable (fun y => g y • fderiv ℝ k (x - y)) ∧
      HasFDerivAt (fun z => ∫ y : E3, g y • k (z - y))
        (∫ y : E3, g y • fderiv ℝ k (x - y)) x := by
  let F : E3 → E3 → V := fun z y => g y • k (z - y)
  let G : E3 → E3 → (E3 →L[ℝ] V) := fun z y => g y • fderiv ℝ k (z - y)
  have hkc := hk.continuous
  have hdc := hk.continuous_fderiv one_ne_zero
  have hFi (z : E3) : Continuous (F z) :=
    hg.smul (hkc.comp (continuous_const.sub continuous_id))
  have hGi (z : E3) : Continuous (G z) :=
    hg.smul (hdc.comp (continuous_const.sub continuous_id))
  have hFs (z : E3) : HasCompactSupport (F z) := by
    change HasCompactSupport (g • fun y : E3 => k (z - y))
    exact hs.smul_right
  have hGs (z : E3) : HasCompactSupport (G z) := by
    change HasCompactSupport (g • fun y : E3 => fderiv ℝ k (z - y))
    exact hs.smul_right
  have hcomp : IsCompact (tsupport g) := hs
  obtain ⟨R, _, hR⟩ := hcomp.isBounded.subset_closedBall_lt 0 (0 : E3)
  let B := Metric.closedBall (0 : E3) (‖x‖ + R + 1)
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E3) (‖x‖ + R + 1)).bddAbove_image
    hdc.norm.continuousOn
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  have hb (y z : E3) (hz : z ∈ Metric.ball x 1) : ‖G z y‖ ≤ ‖g y‖ * C := by
    by_cases hy : y ∈ tsupport g
    · have hyR : ‖y‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hR hy
      have hz' : ‖z - x‖ < 1 := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hz
      have hzB : ‖z‖ ≤ ‖x‖ + 1 := by
        have h : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
          calc
            ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
            _ ≤ _ := norm_add_le _ _
        linarith
      have hmem : z - y ∈ B := by
        change dist (z - y) 0 ≤ ‖x‖ + R + 1
        rw [dist_zero_right]
        linarith [norm_sub_le z y]
      have hle : ‖fderiv ℝ k (z - y)‖ ≤ C :=
        (hD ⟨z - y, hmem, rfl⟩).trans (le_max_left _ _)
      dsimp only [G]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    · have he : g y = 0 := by
        by_contra hn
        exact hy (subset_closure (Function.mem_support.mpr hn))
      simp [G, he]
  have hdiff (y z : E3) : HasFDerivAt (fun w => F w y) (G z y) z := by
    have ht : HasFDerivAt (fun w : E3 => w - y) (ContinuousLinearMap.id ℝ E3) z :=
      (hasFDerivAt_id z).sub_const y
    have hd : HasFDerivAt (fun w : E3 => k (w - y)) (fderiv ℝ k (z - y)) z := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        (hk.differentiable one_ne_zero (z - y)).hasFDerivAt.comp z ht
    change HasFDerivAt ((fun _ : E3 => g y) • (fun w : E3 => k (w - y)))
      (g y • fderiv ℝ k (z - y)) z
    simpa using! (hasFDerivAt_const (g y) z).smul hd
  refine ⟨(hGi x).integrable_of_hasCompactSupport (hGs x), ?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := G) (bound := fun y => ‖g y‖ * C)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun z => (hFi z).aestronglyMeasurable)
    ((hFi x).integrable_of_hasCompactSupport (hFs x))
    (hGi x).aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
    ((hg.integrable_of_hasCompactSupport hs).norm.mul_const C)
    (Filter.Eventually.of_forall fun y z _ => hdiff y z)

/-- The Laplacian is the sum of second derivatives in the three coordinate directions. -/
theorem laplacian_eq_sum_coordinate_derivatives {v : E3 → ℝ}
    (hv : ContDiff ℝ 2 v) (x : E3) :
    Laplacian.laplacian v x =
      ∑ i : Fin 3, fderiv ℝ (coordinateDerivative v i) x (coordinateVector i) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb (i : Fin 3) : b i = coordinateVector i := by simp [b, coordinateVector]
  have hv₂ : ContDiff ℝ (1 + 1) v := hv
  have hd : Differentiable ℝ (fderiv ℝ v) :=
    ((contDiff_succ_iff_fderiv.mp hv₂).2.2).differentiable one_ne_zero
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply, hb i]
  let L := ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)
  have he := (L.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
  change fderiv ℝ (coordinateDerivative v i) x =
    L.comp (fderiv ℝ (fderiv ℝ v) x) at he
  rw [he]
  rfl

/-- Coordinate differentiation of the regularized convolution can be put on the source. -/
theorem regularizedNewton_coordinate_derivative {g : E3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g)
    (δ : ℝ) (hδ : 0 < δ) (j : Fin 3) (x : E3) :
    coordinateDerivative (regularizedNewton δ g) j x =
      regularizedNewton δ (coordinateDerivative g j) x := by
  let k := regularizedKernel δ
  have hk : LocallyIntegrable k :=
    (regularizedKernel_contDiff δ hδ).continuous.locallyIntegrable
  have he (f : E3 → ℝ) :
      regularizedNewton δ f = k ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f := by
    funext z
    rw [MeasureTheory.convolution_eq_swap]
    rfl
  have hd := hs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hk hg x
  change fderiv ℝ (regularizedNewton δ g) x (coordinateVector j) =
    regularizedNewton δ (coordinateDerivative g j) x
  rw [he g, hd.fderiv,
    MeasureTheory.convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ)
      hk (e109_hasCompactSupport_fderiv hs) (hg.continuous_fderiv one_ne_zero),
    he (coordinateDerivative g j)]
  rfl

/-- The Laplacian of the regularized potential is the integral of the kernel Laplacian. -/
theorem regularizedNewton_laplacian_integral {g : E3 → ℝ}
    (hg : Continuous g) (hs : HasCompactSupport g)
    (δ : ℝ) (hδ : 0 < δ) (x : E3) :
    Laplacian.laplacian (regularizedNewton δ g) x =
      ∫ y : E3, g y * Laplacian.laplacian (regularizedKernel δ) (x - y) := by
  let k := regularizedKernel δ
  have hk₂ : ContDiff ℝ (1 + 1) k :=
    (regularizedKernel_contDiff δ hδ).of_le le_top
  have hkc : ContDiff ℝ 1 (fderiv ℝ k) := (contDiff_succ_iff_fderiv.mp hk₂).2.2
  have hgi : Integrable g (volume : Measure E3) :=
    hg.integrable_of_hasCompactSupport hs
  have he : fderiv ℝ (regularizedNewton δ g) =
      fun z => ∫ y : E3, g y • fderiv ℝ k (z - y) :=
    funext fun z => (regularizedNewton_hasFDerivAt hgi δ hδ z).fderiv
  let H : E3 → (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
    fun y => g y • fderiv ℝ (fderiv ℝ k) (x - y)
  obtain ⟨hHi, hd⟩ := compact_smul_kernel_hasFDerivAt hkc hg hs x
  have hess : fderiv ℝ (fderiv ℝ (regularizedNewton δ g)) x = ∫ y, H y := by
    rw [he]
    exact hd.fderiv
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hI (i : Fin 3) : Integrable (fun y => H y (b i)) :=
    (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) (b i)).integrable_comp hHi
  have hII (i : Fin 3) : Integrable (fun y => H y (b i) (b i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp (hI i)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, hess]
  calc
    _ = ∑ i : Fin 3, ∫ y, H y (b i) (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      change ((∫ y : E3, H y) (b i)) (b i) = ∫ y : E3, H y (b i) (b i)
      calc
        _ = (∫ y : E3, H y (b i)) (b i) :=
          congrArg (fun L : E3 →L[ℝ] ℝ => L (b i))
            (ContinuousLinearMap.integral_apply (φ := H) hHi (b i))
        _ = _ := ContinuousLinearMap.integral_apply (hI i) (b i)
    _ = ∫ y : E3, ∑ i : Fin 3, H y (b i) (b i) :=
      (integral_finsetSum Finset.univ (fun i _ => hII i)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
      simp only [iteratedFDeriv_two_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change H y (b i) (b i) =
        g y * fderiv ℝ (fderiv ℝ k) (x - y) (b i) (b i)
      simp only [H, smul_apply, smul_eq_mul]

/-- The smooth negative Laplacian is convolution against the Poisson approximate identity. -/
theorem regularizedNewton_neg_laplacian {g : E3 → ℝ}
    (hg : Continuous g) (hs : HasCompactSupport g)
    (δ : ℝ) (hδ : 0 < δ) (x : E3) :
    -(Laplacian.laplacian (regularizedNewton δ g) x) = poissonConvolution δ g x := by
  rw [regularizedNewton_laplacian_integral hg hs δ hδ x, ← integral_neg]
  unfold poissonConvolution
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← regularized_kernel_laplacian δ hδ (x - y)]
  ring

/-- Compact continuously differentiable sources satisfy the classical Poisson identity. -/
theorem compact_newton_poisson {g : E3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (x : E3) :
    -(Laplacian.laplacian (newton g) x) = g x := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hsmall (a : ℝ) (ha : 0 < a) : ∀ᶠ n in Filter.atTop, d n < a := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / a)
    apply Filter.eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [d]
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    have hh := (div_lt_iff₀ ha).mp (hN.trans_le hn')
    nlinarith only [hh, ha]
  let g' : Fin 3 → E3 → ℝ := fun i => coordinateDerivative g i
  have hgc (i : Fin 3) : Continuous (g' i) := coordinateDerivative_continuous hg i
  have hgi (i : Fin 3) : Integrable (g' i) :=
    (hgc i).integrable_of_hasCompactSupport (coordinateDerivative_hasCompactSupport hs i)
  have hlim (i : Fin 3) :
      Filter.Tendsto (fun n => fderiv ℝ (regularizedNewton (d n) (g' i)) x)
        Filter.atTop (nhds (fderiv ℝ (newton (g' i)) x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨a, ha, hnear⟩ := regularizedNewton_uniform_on_compact (hgc i) (hgi i)
      {x} isCompact_singleton ε hε
    filter_upwards [hsmall a ha] with n hn
    rw [dist_eq_norm, (newton_hasFDerivAt (hgc i) (hgi i) x).fderiv]
    exact (hnear (d n) (hd n) hn x (mem_singleton x)).2
  have hlim_eval (i : Fin 3) :
      Filter.Tendsto
        (fun n => fderiv ℝ (regularizedNewton (d n) (g' i)) x (coordinateVector i))
        Filter.atTop (nhds (fderiv ℝ (newton (g' i)) x (coordinateVector i))) := by
    exact ((ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).continuous.tendsto
      (fderiv ℝ (newton (g' i)) x)).comp (hlim i)
  have hsum := (tendsto_finsetSum Finset.univ (fun i _ => hlim_eval i)).neg
  have htrace :
      -(Laplacian.laplacian (newton g) x) =
        -(∑ i : Fin 3, fderiv ℝ (newton (g' i)) x (coordinateVector i)) := by
    rw [laplacian_eq_sum_coordinate_derivatives (compact_newton_contDiff_two hg hs)]
    have he (i : Fin 3) : coordinateDerivative (newton g) i = newton (g' i) :=
      funext (newton_integration_by_parts hg hs i)
    simp_rw [he]
  have htraceδ (n : ℕ) :
      poissonConvolution (d n) g x =
        -(∑ i : Fin 3,
          fderiv ℝ (regularizedNewton (d n) (g' i)) x (coordinateVector i)) := by
    rw [← regularizedNewton_neg_laplacian hg.continuous hs (d n) (hd n)]
    have hc : ContDiff ℝ 2 (regularizedNewton (d n) g) :=
      (regularized_newton_smooth (hg.continuous.integrable_of_hasCompactSupport hs)
        (d n) (hd n)).of_le le_top
    rw [laplacian_eq_sum_coordinate_derivatives hc]
    have he (i : Fin 3) :
        coordinateDerivative (regularizedNewton (d n) g) i =
          regularizedNewton (d n) (g' i) :=
      funext (regularizedNewton_coordinate_derivative hg hs (d n) (hd n) i)
    simp_rw [he]
  have hlim₁ : Filter.Tendsto (fun n => poissonConvolution (d n) g x)
      Filter.atTop (nhds (-(Laplacian.laplacian (newton g) x))) := by
    simp_rw [htraceδ, htrace]
    exact hsum
  have hlim₂ : Filter.Tendsto (fun n => poissonConvolution (d n) g x)
      Filter.atTop (nhds (g x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨a, ha, hnear⟩ := poisson_convolution_uniform_limit hg.continuous hs ε hε
    filter_upwards [hsmall a ha] with n hn
    rw [Real.dist_eq]
    exact hnear (d n) (hd n) hn x
  exact tendsto_nhds_unique hlim₁ hlim₂

/-- Locally continuously differentiable integrable sources satisfy the Poisson identity. -/
theorem newton_poisson {f : E3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hi : Integrable f) :
    ContDiff ℝ 2 (newton f) ∧ ∀ x, -(Laplacian.laplacian (newton f) x) = f x := by
  have hlocal (x : E3) :
      ContDiffAt ℝ 2 (newton f) x ∧ -(Laplacian.laplacian (newton f) x) = f x := by
    let b : ContDiffBump x := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let g : E3 → ℝ := fun y => b y * f y
    let k : E3 → ℝ := fun y => f y - g y
    have hg : ContDiff ℝ 1 g := b.contDiff.mul hf
    have hs : HasCompactSupport g := b.hasCompactSupport.mul_right
    have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hs
    have hk : Continuous k := hf.continuous.sub hg.continuous
    have hki : Integrable k := hi.sub hgi
    have hvan (y : E3) (hy : y ∈ Metric.ball x 1) : k y = 0 := by
      have hb : b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [k, g, hb]
    let U := Metric.ball x (1 / 2)
    have hU : IsOpen U := Metric.isOpen_ball
    have hxU : x ∈ U := Metric.mem_ball_self (by norm_num)
    have hsep (y : E3) (hy : y ∈ U) : ∃ r : ℝ, 0 < r ∧
        ∀ z ∈ Metric.ball y r, k z = 0 := by
      refine ⟨1 / 2, by norm_num, ?_⟩
      intro z hz
      apply hvan
      have h₁ : dist z y < 1 / 2 := Metric.mem_ball.mp hz
      have h₂ : dist y x < 1 / 2 := Metric.mem_ball.mp hy
      exact Metric.mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith))
    obtain ⟨hkreg, hkharm⟩ := remote_newton_regular hki U hU hsep
    have hkc : ContDiffAt ℝ 2 (newton k) x :=
      (hkreg.contDiffAt (hU.mem_nhds hxU)).of_le le_top
    have hgc : ContDiffAt ℝ 2 (newton g) x := (compact_newton_contDiff_two hg hs).contDiffAt
    have hsplit : newton f = newton g + newton k := by
      funext z
      have h₁ := (newton_integrable hg.continuous hgi z).1
      have h₂ := (newton_integrable hk hki z).1
      change (∫ y, kernel (z - y) * f y) =
        (∫ y, kernel (z - y) * g y) + (∫ y, kernel (z - y) * k y)
      rw [← integral_add h₁ h₂]
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp [k]
      ring
    have hgx : g x = f x := by
      have hb : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
      simp [g, hb]
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      exact hgc.add hkc
    · rw [hsplit, hgc.laplacian_add hkc, hkharm x hxU, add_zero,
        compact_newton_poisson hg hs x, hgx]
  exact ⟨contDiff_iff_contDiffAt.mpr (fun x => (hlocal x).1), fun x => (hlocal x).2⟩

/-- First derivatives commute with translation, at points of differentiability. -/
theorem e109_fderiv_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E3 → F) (a x : E3) (hv : DifferentiableAt ℝ v (x + a)) :
    fderiv ℝ (fun y : E3 => v (y + a)) x = fderiv ℝ v (x + a) := by
  have ht : HasFDerivAt (fun y : E3 => y + a) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).add_const a
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
    (hv.hasFDerivAt.comp x ht).fderiv

/-- The Laplacian commutes with Euclidean translation of a twice smooth function. -/
theorem e109_laplacian_translate (v : E3 → ℝ) (a x : E3) (hv : ContDiff ℝ 2 v) :
    Laplacian.laplacian (fun y : E3 => v (y + a)) x =
      Laplacian.laplacian v (x + a) := by
  have h1 : fderiv ℝ (fun y : E3 => v (y + a)) =
      fun y : E3 => fderiv ℝ v (y + a) :=
    funext fun y => e109_fderiv_translate v a y (hv.differentiable (by norm_num) _)
  have hv' : ContDiff ℝ 1 (fderiv ℝ v) := by
    have hv₂ : ContDiff ℝ (1 + 1) v := hv
    exact (contDiff_succ_iff_fderiv.mp hv₂).2.2
  have h2 := e109_fderiv_translate (fderiv ℝ v) a x (hv'.differentiable one_ne_zero _)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 3) ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, h1, h2]

/-- Positive continuous solutions of the integral equation are classical solutions. -/
theorem potential_solution_regular {p : ℝ} {u : E3 → ℝ}
    (_hp : 1 < p) (hu : Continuous u) (hpos : ∀ x, 0 < u x)
    (hint : Integrable (fun x => u x ^ p))
    (heq : ∀ x, u x = shiftedNewton (fun y => u y ^ p) x) :
    ContDiff ℝ 2 u ∧
      ∀ x, -(Laplacian.laplacian u x) = u (x + shift) ^ p := by
  let f : E3 → ℝ := fun x => u x ^ p
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (Real.contDiffAt_rpow_const_of_ne (p := p) (n := 1)
      (hpos x).ne').continuousAt.comp hu.continuousAt
  have he : u = fun x => newton f (x + shift) := funext heq
  have htr : ContDiff ℝ 1 (fun x : E3 => x + shift) := by fun_prop
  have hu1 : ContDiff ℝ 1 u := by
    rw [he]
    exact (newton_contDiff_one hf hint).comp htr
  have hf1 : ContDiff ℝ 1 f := hu1.rpow_const_of_ne fun x => (hpos x).ne'
  obtain ⟨hv, hpoisson⟩ := newton_poisson hf1 hint
  have htr2 : ContDiff ℝ 2 (fun x : E3 => x + shift) := by fun_prop
  refine ⟨?_, ?_⟩
  · rw [he]
    exact hv.comp htr2
  · intro x
    have hlap := e109_laplacian_translate (newton f) shift x hv
    calc
      -(Laplacian.laplacian u x) =
          -(Laplacian.laplacian (fun y : E3 => newton f (y + shift)) x) := by
        rw [← he]
      _ = -(Laplacian.laplacian (newton f) (x + shift)) := by rw [hlap]
      _ = u (x + shift) ^ p := hpoisson (x + shift)

end QED.E109
end

end

section
-- source module QED.E109.FowlerSpace

/-!
# Exponentially weighted Fowler spaces

The target is represented by bounded continuous weighted functions. The source is the closed
derivative graph in an L¹ product, with exactly the sum of three weighted supremum norms.
-/

set_option autoImplicit false

noncomputable section

open scoped BoundedContinuousFunction

open Filter
open scoped Topology

namespace QED.E109

/-- The interval of exponents used in the radial implicit function theorem. -/
def fowlerWindow : Set ℝ := Set.Ioo (9 / 2) (11 / 2)

/-- The exponential weight for the Fowler variable. -/
def fowlerWeight (t : ℝ) : ℝ := Real.exp (|t| / 3)

/-- The target Banach space in weighted coordinates. -/
abbrev FowlerY := ℝ →ᵇ ℝ

/-- Three weighted derivative levels with the sum norm. -/
abbrev FowlerJet := PiLp 1 (fun _ : Fin 3 => FowlerY)

/-- The physical function represented by a weighted bounded continuous function. -/
def fowlerDecode (f : FowlerY) (t : ℝ) : ℝ :=
  Real.exp (-|t| / 3) * f t

/-- Compatibility identifying a function and its first two derivatives. -/
def IsFowlerJet (j : FowlerJet) : Prop :=
  (∀ t, HasDerivAt (fowlerDecode (j 0)) (fowlerDecode (j 1) t) t) ∧
    ∀ t, HasDerivAt (fowlerDecode (j 1)) (fowlerDecode (j 2) t) t

/-- The exponential weight and decoding factor are reciprocal. -/
theorem fowler_weight_decode_factor (t : ℝ) :
    fowlerWeight t * Real.exp (-|t| / 3) = 1 := by
  unfold fowlerWeight
  rw [← Real.exp_add]
  have h : |t| / 3 + -|t| / 3 = 0 := by ring
  rw [h, Real.exp_zero]

/-- The decoding factor is at most one. -/
theorem fowler_decode_factor_le_one (t : ℝ) : Real.exp (-|t| / 3) ≤ 1 := by
  rw [← Real.exp_zero, Real.exp_le_exp]
  linarith [abs_nonneg t]

/-- Decoding the zero target element gives the zero function. -/
theorem fowler_decode_zero : fowlerDecode (0 : FowlerY) = 0 := by
  funext t
  simp [fowlerDecode]

/-- Decoding commutes with addition. -/
theorem fowler_decode_add (f g : FowlerY) :
    fowlerDecode (f + g) = fowlerDecode f + fowlerDecode g := by
  funext t
  simp [fowlerDecode, mul_add]

/-- Decoding commutes with real scalar multiplication. -/
theorem fowler_decode_smul (c : ℝ) (f : FowlerY) :
    fowlerDecode (c • f) = c • fowlerDecode f := by
  funext t
  simp [fowlerDecode, smul_eq_mul]; ring

/-- The weighted absolute value of a decoded target is its coordinate absolute value. -/
theorem fowler_weighted_decode_abs (f : FowlerY) (t : ℝ) :
    fowlerWeight t * |fowlerDecode f t| = |f t| := by
  unfold fowlerDecode
  rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, fowler_weight_decode_factor, one_mul]

/-- Decoding is injective since its exponential factor is strictly positive. -/
theorem fowler_decode_injective : Function.Injective fowlerDecode := by
  intro f g h
  apply BoundedContinuousFunction.ext
  intro t
  have he := congrFun h t
  change Real.exp (-|t| / 3) * f t = Real.exp (-|t| / 3) * g t at he
  exact (mul_left_cancel₀ (Real.exp_pos _).ne') he

/-- The zero jet satisfies the derivative relations. -/
theorem isFowlerJet_zero : IsFowlerJet (0 : FowlerJet) := by
  constructor <;> intro t <;> simp [PiLp.zero_apply, fowler_decode_zero]

/-- Compatible derivative jets are closed under addition. -/
theorem isFowlerJet_add {j k : FowlerJet} (hj : IsFowlerJet j)
    (hk : IsFowlerJet k) : IsFowlerJet (j + k) := by
  constructor
  · intro t
    simp only [PiLp.add_apply, fowler_decode_add, Pi.add_apply]
    exact (hj.1 t).add (hk.1 t)
  · intro t
    simp only [PiLp.add_apply, fowler_decode_add, Pi.add_apply]
    exact (hj.2 t).add (hk.2 t)

/-- Decoding a scalar multiple of a jet coordinate is pointwise multiplication. -/
theorem fowlerSpace_decode_jet_smul (c : ℝ) (j : FowlerJet) (k : Fin 3) :
    fowlerDecode ((c • j) k) = fun t => c * fowlerDecode (j k) t := by
  change fowlerDecode (c • j k) = c • fowlerDecode (j k)
  exact fowler_decode_smul c (j k)

/-- Scalar multiplication preserves a single decoded derivative relation. -/
theorem fowlerSpace_jet_smul_deriv (c : ℝ) (j : FowlerJet) (k l : Fin 3) (t : ℝ)
    (h : HasDerivAt (fowlerDecode (j k)) (fowlerDecode (j l) t) t) :
    HasDerivAt (fowlerDecode ((c • j) k)) (fowlerDecode ((c • j) l) t) t := by
  rw [fowlerSpace_decode_jet_smul c j k, fowlerSpace_decode_jet_smul c j l]
  exact h.const_mul c

/-- Compatible derivative jets are closed under scalar multiplication. -/
theorem isFowlerJet_smul (c : ℝ) {j : FowlerJet} (hj : IsFowlerJet j) :
    IsFowlerJet (c • j) := by
  exact ⟨fun t => fowlerSpace_jet_smul_deriv c j 0 1 t (hj.1 t),
    fun t => fowlerSpace_jet_smul_deriv c j 1 2 t (hj.2 t)⟩

/-- The linear subspace of compatible weighted derivative jets. -/
def fowlerSubmodule : Submodule ℝ FowlerJet where
  carrier := {j | IsFowlerJet j}
  zero_mem' := isFowlerJet_zero
  add_mem' := isFowlerJet_add
  smul_mem' := isFowlerJet_smul

/-- The Banach space of functions with two exponentially weighted derivatives. -/
abbrev FowlerX := ↥fowlerSubmodule

/-- The source space carries the normed additive group inherited from its derivative graph. -/
instance fowlerXNormedAddCommGroup : NormedAddCommGroup FowlerX := inferInstance

/-- The source space carries the real normed structure inherited from its derivative graph. -/
instance fowlerXNormedSpace : NormedSpace ℝ FowlerX := inferInstance

/-- Decoded jets converge uniformly in each of their three coordinates. -/
theorem fowler_jet_uniform_limit (u : ℕ → FowlerJet) (j : FowlerJet)
    (hlim : Tendsto u atTop (𝓝 j)) (k : Fin 3) :
    TendstoUniformly (fun n => fowlerDecode (u n k)) (fowlerDecode (j k)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with n hn t
  have h1 : |j k t - u n k t| ≤ ‖j k - u n k‖ := by
    have h := BoundedContinuousFunction.norm_coe_le_norm (j k - u n k) t
    change ‖j k t - u n k t‖ ≤ ‖j k - u n k‖ at h
    rw [Real.norm_eq_abs] at h
    exact h
  have h2 : ‖j k - u n k‖ ≤ ‖j - u n‖ := by
    exact PiLp.norm_apply_le (j - u n) k
  have h3 : ‖j - u n‖ < ε := by
    rw [← dist_eq_norm, dist_comm]
    exact hn
  rw [Real.dist_eq]
  unfold fowlerDecode
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-|t| / 3) * |j k t - u n k t| ≤ 1 * |j k t - u n k t| :=
      mul_le_mul_of_nonneg_right (fowler_decode_factor_le_one t) (abs_nonneg _)
    _ = |j k t - u n k t| := one_mul _
    _ ≤ ‖j k - u n k‖ := h1
    _ ≤ ‖j - u n‖ := h2
    _ < ε := h3

/-- The derivative graph is closed in the weighted sum norm. -/
theorem fowlerSubmodule_isClosed :
    IsClosed (fowlerSubmodule : Set FowlerJet) := by
  apply IsSeqClosed.isClosed
  intro u j hu hlim
  change IsFowlerJet j
  have h (n : ℕ) : IsFowlerJet (u n) := hu n
  have h0 := fowler_jet_uniform_limit u j hlim 0
  have h1 := fowler_jet_uniform_limit u j hlim 1
  have h2 := fowler_jet_uniform_limit u j hlim 2
  constructor
  · intro t
    exact hasDerivAt_of_tendstoUniformly h1
      (Eventually.of_forall fun n x => (h n).1 x) h0.tendsto_at t
  · intro t
    exact hasDerivAt_of_tendstoUniformly h2
      (Eventually.of_forall fun n x => (h n).2 x) h1.tendsto_at t

/-- The closed derivative graph is complete. -/
instance fowlerXCompleteSpace : CompleteSpace FowlerX :=
  fowlerSubmodule_isClosed.completeSpace_coe

/-- A weighted derivative coordinate of a Fowler function. -/
def fowlerComponent (w : FowlerX) (j : Fin 3) : FowlerY := w.1 j

/-- An unweighted derivative coordinate of a Fowler function. -/
def fowlerValue (w : FowlerX) (j : Fin 3) (t : ℝ) : ℝ :=
  fowlerDecode (fowlerComponent w j) t

/-- The function represented by a Fowler jet. -/
def pulseValue (w : FowlerX) : ℝ → ℝ := fowlerValue w 0

/-- The target norm is the weighted supremum norm. -/
theorem fowlerY_norm (f : FowlerY) :
    ‖f‖ = sSup (Set.range (fun t => fowlerWeight t * |fowlerDecode f t|)) := by
  have h : (fun t => fowlerWeight t * |fowlerDecode f t|) = fun t => ‖f t‖ := by
    funext t
    rw [fowler_weighted_decode_abs, Real.norm_eq_abs]
  rw [h]
  exact BoundedContinuousFunction.norm_eq_iSup_norm f

/-- The source norm is exactly the sum of three target norms. -/
theorem fowlerX_norm (w : FowlerX) :
    ‖w‖ = ‖fowlerComponent w 0‖ + ‖fowlerComponent w 1‖ +
      ‖fowlerComponent w 2‖ := by
  change ‖w.1‖ = ‖w.1 0‖ + ‖w.1 1‖ + ‖w.1 2‖
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]

/-- Decoding a target element gives a continuous function. -/
theorem fowlerDecode_continuous (f : FowlerY) : Continuous (fowlerDecode f) := by
  unfold fowlerDecode
  exact (Real.continuous_exp.comp (continuous_abs.neg.div_const 3)).mul f.continuous

/-- Compatibility of a source jet supplies the derivative of its pulse. -/
theorem fowler_pulse_hasDerivAt (w : FowlerX) (t : ℝ) :
    HasDerivAt (pulseValue w) (fowlerValue w 1 t) t := by
  have hw : IsFowlerJet w.1 := w.2
  exact hw.1 t

/-- Compatibility also supplies the derivative of the first coordinate. -/
theorem fowler_first_hasDerivAt (w : FowlerX) (t : ℝ) :
    HasDerivAt (fowlerValue w 1) (fowlerValue w 2 t) t := by
  have hw : IsFowlerJet w.1 := w.2
  exact hw.2 t

/-- Source elements decode to twice continuously differentiable functions. -/
theorem pulseValue_contDiff (w : FowlerX) : ContDiff ℝ 2 (pulseValue w) := by
  have h1 : deriv (pulseValue w) = fowlerValue w 1 :=
    funext fun t => (fowler_pulse_hasDerivAt w t).deriv
  have h2 : deriv (fowlerValue w 1) = fowlerValue w 2 :=
    funext fun t => (fowler_first_hasDerivAt w t).deriv
  have hc : ContDiff ℝ 1 (fowlerValue w 1) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (fowler_first_hasDerivAt w t).differentiableAt, ?_⟩
    rw [h2]
    exact fowlerDecode_continuous (fowlerComponent w 2)
  change ContDiff ℝ (1 + 1) (pulseValue w)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun t => (fowler_pulse_hasDerivAt w t).differentiableAt, by simp, ?_⟩
  rw [h1]
  exact hc

/-- The first derivative equals the first jet coordinate. -/
theorem pulseValue_deriv (w : FowlerX) (t : ℝ) :
    deriv (pulseValue w) t = fowlerValue w 1 t := by
  exact (fowler_pulse_hasDerivAt w t).deriv

/-- The second derivative equals the second jet coordinate. -/
theorem pulseValue_second_deriv (w : FowlerX) (t : ℝ) :
    deriv (deriv (pulseValue w)) t = fowlerValue w 2 t := by
  rw [funext (pulseValue_deriv w)]
  exact (fowler_first_hasDerivAt w t).deriv

/-- The first three derivative levels of an ordinary real function. -/
def fowlerRawDerivative (j : Fin 3) (f : ℝ → ℝ) : ℝ → ℝ :=
  if j = 0 then f else if j = 1 then deriv f else deriv (deriv f)

/-- The first three derivative levels of a C² function are continuous. -/
theorem fowlerRawDerivative_continuous (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (j : Fin 3) : Continuous (fowlerRawDerivative j f) := by
  fin_cases j
  · simpa [fowlerRawDerivative] using hf.continuous
  · simpa [fowlerRawDerivative] using hf.continuous_deriv (by norm_num)
  · have hd : ContDiff ℝ 1 (deriv f) :=
      (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ (1 + 1) f)).2.2
    simpa [fowlerRawDerivative] using hd.continuous_deriv_one

/-- Multiplication by the exponential weight preserves continuity. -/
theorem fowlerWeighted_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun t => fowlerWeight t * f t) := by
  exact (Real.continuous_exp.comp (continuous_abs.div_const 3)).mul hf

/-- A weighted absolute-value bound gives the corresponding norm bound. -/
theorem fowlerWeighted_bound (f : ℝ → ℝ) (C : ℝ)
    (hf : ∀ t, fowlerWeight t * |f t| ≤ C) :
    ∀ t, ‖fowlerWeight t * f t‖ ≤ C := by
  intro t
  have hw : 0 < fowlerWeight t := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
  exact hf t

/-- A concrete embedding of a continuous function with an explicit weighted bound. -/
def fowlerLiftY (f : ℝ → ℝ) (C : ℝ) (hc : Continuous f)
    (hb : ∀ t, fowlerWeight t * |f t| ≤ C) : FowlerY :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => fowlerWeight t * f t) (fowlerWeighted_continuous f hc) C
    (fowlerWeighted_bound f C hb)

/-- A concrete weighted jet of a C² function with explicit derivative bounds. -/
def fowlerJetOf (f : ℝ → ℝ) (C : ℝ) (hc : ContDiff ℝ 2 f)
    (hb : ∀ j t, fowlerWeight t * |fowlerRawDerivative j f t| ≤ C) :
    FowlerJet :=
  WithLp.toLp 1 (fun j =>
    fowlerLiftY (fowlerRawDerivative j f) C
      (fowlerRawDerivative_continuous f hc j) (hb j))

/-- Lifting a weighted target and decoding it cancels the exponential factors. -/
theorem fowler_liftY_decode (f : ℝ → ℝ) (C : ℝ) (hc : Continuous f)
    (hb : ∀ t, fowlerWeight t * |f t| ≤ C) :
    fowlerDecode (fowlerLiftY f C hc hb) = f := by
  funext t
  change Real.exp (-|t| / 3) * (fowlerWeight t * f t) = f t
  rw [← mul_assoc, mul_comm (Real.exp (-|t| / 3)) (fowlerWeight t),
    fowler_weight_decode_factor, one_mul]

/-- Each lifted jet coordinate decodes to the corresponding ordinary derivative. -/
theorem fowler_jetOf_decode (f : ℝ → ℝ) (C : ℝ) (hc : ContDiff ℝ 2 f)
    (hb : ∀ j t, fowlerWeight t * |fowlerRawDerivative j f t| ≤ C) (j : Fin 3) :
    fowlerDecode (fowlerJetOf f C hc hb j) = fowlerRawDerivative j f := by
  change fowlerDecode (fowlerLiftY (fowlerRawDerivative j f) C
    (fowlerRawDerivative_continuous f hc j) (hb j)) = fowlerRawDerivative j f
  exact fowler_liftY_decode (fowlerRawDerivative j f) C
    (fowlerRawDerivative_continuous f hc j) (hb j)

/-- Weighted jets constructed from ordinary derivatives satisfy compatibility. -/
theorem fowlerJetOf_mem (f : ℝ → ℝ) (C : ℝ) (hc : ContDiff ℝ 2 f)
    (hb : ∀ j t, fowlerWeight t * |fowlerRawDerivative j f t| ≤ C) :
    IsFowlerJet (fowlerJetOf f C hc hb) := by
  constructor
  · intro t
    simp only [fowler_jetOf_decode]
    have hd : Differentiable ℝ f := hc.differentiable (by norm_num)
    simpa [fowlerRawDerivative] using (hd t).hasDerivAt
  · intro t
    simp only [fowler_jetOf_decode]
    simpa [fowlerRawDerivative] using (hc.differentiable_deriv_two t).hasDerivAt

/-- A concrete source-space embedding of a C² function with weighted bounds. -/
def fowlerLiftX (f : ℝ → ℝ) (C : ℝ) (hc : ContDiff ℝ 2 f)
    (hb : ∀ j t, fowlerWeight t * |fowlerRawDerivative j f t| ≤ C) :
    FowlerX :=
  ⟨fowlerJetOf f C hc hb, fowlerJetOf_mem f C hc hb⟩

/-- Lifting and decoding recover the original function. -/
theorem fowlerLiftX_value (f : ℝ → ℝ) (C : ℝ) (hc : ContDiff ℝ 2 f)
    (hb : ∀ j t, fowlerWeight t * |fowlerRawDerivative j f t| ≤ C) :
    pulseValue (fowlerLiftX f C hc hb) = f := by
  change fowlerDecode (fowlerJetOf f C hc hb 0) = f
  rw [fowler_jetOf_decode]
  simp [fowlerRawDerivative]

/-- Bounds for the two characteristic Fowler exponents. -/
theorem fowler_characteristic_bounds (p : ℝ) (hp : p ∈ fowlerWindow) :
    3 / 7 < alpha p ∧ alpha p < 4 / 7 ∧
      3 / 7 < beta p ∧ beta p < 4 / 7 := by
  change 9 / 2 < p ∧ p < 11 / 2 at hp
  have hden : 0 < p - 1 := by linarith [hp.1]
  have ha : 3 / 7 < alpha p := by
    unfold alpha
    apply (lt_div_iff₀ hden).mpr
    linarith [hp.2]
  have hb : alpha p < 4 / 7 := by
    unfold alpha
    apply (div_lt_iff₀ hden).mpr
    linarith [hp.1]
  exact ⟨ha, hb, by unfold beta; linarith, by unfold beta; linarith⟩

/-- Both characteristic rates exceed the exponential weight. -/
theorem fowler_weight_gap (p : ℝ) (hp : p ∈ fowlerWindow) :
    1 / 3 < min (alpha p) (beta p) := by
  obtain ⟨ha, _, hb, _⟩ := fowler_characteristic_bounds p hp
  exact lt_min (by linarith) (by linarith)

/-- The nonlinear source has decay rate greater than three halves. -/
theorem fowler_source_rate (p : ℝ) (hp : p ∈ fowlerWindow) :
    3 / 2 < p / 3 := by
  change 9 / 2 < p ∧ p < 11 / 2 at hp
  linarith [hp.1]

/-- Source moments have a uniform integrability margin. -/
theorem fowler_moment_gap (p : ℝ) (hp : p ∈ fowlerWindow) :
    13 / 14 < p / 3 - max (alpha p) (beta p) := by
  obtain ⟨_, ha, _, hb⟩ := fowler_characteristic_bounds p hp
  have hp' := fowler_source_rate p hp
  have hm : max (alpha p) (beta p) < 4 / 7 := max_lt ha hb
  linarith

/-- The amplitude of the critical Fowler pulse. -/
def criticalPulseAmplitude : ℝ := (3 / 4 : ℝ) ^ (1 / 4 : ℝ)

/-- The critical Fowler pulse as an ordinary real function. -/
def criticalPulseFun (t : ℝ) : ℝ :=
  criticalPulseAmplitude * Real.cosh t ^ (-(1 / 2 : ℝ))

/-- The critical pulse is twice continuously differentiable. -/
theorem criticalPulseFun_contDiff : ContDiff ℝ 2 criticalPulseFun := by
  unfold criticalPulseFun
  exact contDiff_const.mul
    (Real.contDiff_cosh.rpow_const_of_ne fun t => (Real.cosh_pos t).ne')

/-- The critical pulse is positive everywhere. -/
theorem fowler_critical_pos (t : ℝ) : 0 < criticalPulseFun t := by
  unfold criticalPulseFun criticalPulseAmplitude
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (Real.cosh_pos t) _)

/-- Differentiating the critical pulse before constructing the weighted jet. -/
theorem fowler_critical_hasDerivAt (t : ℝ) :
    HasDerivAt criticalPulseFun (-(1 / 2 : ℝ) * Real.tanh t * criticalPulseFun t) t := by
  have hc := Real.cosh_pos t
  have hd := ((Real.hasDerivAt_cosh t).rpow_const
    (p := -(1 / 2 : ℝ)) (Or.inl hc.ne')).const_mul criticalPulseAmplitude
  refine hd.congr_deriv ?_
  unfold criticalPulseFun
  rw [Real.tanh_eq_sinh_div_cosh, Real.rpow_sub_one hc.ne']
  ring

/-- The derivative of hyperbolic tangent is the inverse square of hyperbolic cosine. -/
theorem fowler_tanh_hasDerivAt (t : ℝ) :
    HasDerivAt Real.tanh (Real.cosh t ^ (-2 : ℝ)) t := by
  have hc := Real.cosh_pos t
  have hd := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc.ne'
  have he : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [he]
  refine hd.congr_deriv ?_
  rw [Real.rpow_neg hc.le]
  have hh : Real.cosh t ^ (2 : ℝ) = Real.cosh t ^ (2 : ℕ) := by norm_num
  rw [hh]
  have he' : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  rw [he', one_div]

/-- The square of hyperbolic tangent and the inverse cosine square sum to one. -/
theorem fowler_tanh_sq (t : ℝ) :
    Real.tanh t ^ 2 = 1 - Real.cosh t ^ (-2 : ℝ) := by
  have hc := Real.cosh_pos t
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.rpow_neg hc.le]
  have hh : Real.cosh t ^ (2 : ℝ) = Real.cosh t ^ (2 : ℕ) := by norm_num
  rw [hh]
  field_simp [hc.ne']
  nlinarith [Real.cosh_sq_sub_sinh_sq t]

/-- The critical pulse has the explicit second derivative used in its jet. -/
theorem fowler_critical_second_hasDerivAt (t : ℝ) :
    HasDerivAt (deriv criticalPulseFun)
      ((1 / 4 - 3 / 4 * Real.cosh t ^ (-2 : ℝ)) * criticalPulseFun t) t := by
  have he : deriv criticalPulseFun =
      fun x => -(1 / 2 : ℝ) * Real.tanh x * criticalPulseFun x :=
    funext fun x => (fowler_critical_hasDerivAt x).deriv
  rw [he]
  have hd := ((fowler_tanh_hasDerivAt t).const_mul (-(1 / 2 : ℝ))).mul
    (fowler_critical_hasDerivAt t)
  refine hd.congr_deriv ?_
  symm
  have ht := fowler_tanh_sq t
  calc
    (1 / 4 - 3 / 4 * Real.cosh t ^ (-2 : ℝ)) * criticalPulseFun t =
        (-(1 / 2 : ℝ) * Real.cosh t ^ (-2 : ℝ) + 1 / 4 * Real.tanh t ^ 2) *
          criticalPulseFun t := by rw [ht]; ring
    _ = _ := by ring

/-- The weighted zeroth derivative of the critical pulse is bounded by two. -/
theorem fowler_critical_weighted_bound (t : ℝ) :
    fowlerWeight t * criticalPulseFun t ≤ 2 := by
  have hA : 0 ≤ criticalPulseAmplitude := by
    unfold criticalPulseAmplitude
    exact Real.rpow_nonneg (by norm_num) _
  have hA1 : criticalPulseAmplitude ≤ 1 := by
    unfold criticalPulseAmplitude
    calc
      (3 / 4 : ℝ) ^ (1 / 4 : ℝ) ≤ (1 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 1 := Real.one_rpow _
  have hc := Real.cosh_pos t
  have hcosh : Real.exp |t| ≤ 2 * Real.cosh t := by
    rw [← Real.cosh_abs t, Real.cosh_eq]
    linarith [Real.exp_pos (-|t|)]
  have hw : fowlerWeight t ^ 2 ≤ Real.exp |t| := by
    unfold fowlerWeight
    rw [pow_two, ← Real.exp_add, Real.exp_le_exp]
    linarith [abs_nonneg t]
  have hp : criticalPulseFun t ^ 2 ≤ (Real.cosh t)⁻¹ := by
    unfold criticalPulseFun
    rw [mul_pow, ← Real.rpow_natCast (Real.cosh t ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hc.le]
    have hex : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hex, Real.rpow_neg_one]
    have ha2 : criticalPulseAmplitude ^ 2 ≤ 1 := by nlinarith [mul_nonneg hA (sub_nonneg.mpr hA1)]
    exact (mul_le_mul_of_nonneg_right ha2 (inv_nonneg.mpr hc.le)).trans_eq (one_mul _)
  have hs : (fowlerWeight t * criticalPulseFun t) ^ 2 ≤ 2 := by
    rw [mul_pow]
    calc
      fowlerWeight t ^ 2 * criticalPulseFun t ^ 2 ≤
          Real.exp |t| * (Real.cosh t)⁻¹ :=
        mul_le_mul hw hp (sq_nonneg _) (Real.exp_pos _).le
      _ ≤ (2 * Real.cosh t) * (Real.cosh t)⁻¹ :=
        mul_le_mul_of_nonneg_right hcosh (inv_nonneg.mpr hc.le)
      _ = 2 := by field_simp [hc.ne']
  nlinarith [sq_nonneg (fowlerWeight t * criticalPulseFun t - 1)]

/-- A common exponential bound for the three critical derivative levels. -/
theorem criticalPulseFun_bound (j : Fin 3) (t : ℝ) :
    fowlerWeight t * |fowlerRawDerivative j criticalPulseFun t| ≤ 10 := by
  have h0 := fowler_critical_weighted_bound t
  have hp := fowler_critical_pos t
  have hw : 0 ≤ fowlerWeight t := (Real.exp_pos _).le
  have h1 : |-(1 / 2 : ℝ) * Real.tanh t| ≤ 1 := by
    rw [abs_mul]
    norm_num
    linarith [Real.abs_tanh_lt_one t]
  have hq0 : 0 ≤ Real.cosh t ^ (-2 : ℝ) := Real.rpow_nonneg (Real.cosh_pos t).le _
  have hq1 : Real.cosh t ^ (-2 : ℝ) ≤ 1 := by
    calc
      Real.cosh t ^ (-2 : ℝ) ≤ Real.cosh t ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh t) (by norm_num)
      _ = 1 := Real.rpow_zero _
  have h2 : |1 / 4 - 3 / 4 * Real.cosh t ^ (-2 : ℝ)| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hmul (a : ℝ) (ha : |a| ≤ 1) :
      fowlerWeight t * |a * criticalPulseFun t| ≤ 2 := by
    rw [abs_mul, abs_of_pos hp]
    calc
      fowlerWeight t * (|a| * criticalPulseFun t) ≤
          fowlerWeight t * (1 * criticalPulseFun t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hp.le) hw
      _ ≤ 2 := by rw [one_mul]; exact h0
  fin_cases j
  · change fowlerWeight t * |criticalPulseFun t| ≤ 10
    rw [abs_of_pos hp]
    exact h0.trans (by norm_num)
  · change fowlerWeight t * |deriv criticalPulseFun t| ≤ 10
    rw [(fowler_critical_hasDerivAt t).deriv]
    exact (hmul _ h1).trans (by norm_num)
  · change fowlerWeight t * |deriv (deriv criticalPulseFun) t| ≤ 10
    rw [(fowler_critical_second_hasDerivAt t).deriv]
    exact (hmul _ h2).trans (by norm_num)

/-- The critical pulse as an element of the source Banach space. -/
def criticalPulse : FowlerX :=
  fowlerLiftX criticalPulseFun 10 criticalPulseFun_contDiff criticalPulseFun_bound

/-- The first derivative of the critical Fowler pulse. -/
theorem criticalPulseFun_deriv (t : ℝ) :
    deriv criticalPulseFun t =
      -(1 / 2 : ℝ) * Real.tanh t * criticalPulseFun t := by
  exact (fowler_critical_hasDerivAt t).deriv

/-- The second derivative of the critical Fowler pulse. -/
theorem criticalPulseFun_second_deriv (t : ℝ) :
    deriv (deriv criticalPulseFun) t =
      (1 / 4 - 3 / 4 * Real.cosh t ^ (-2 : ℝ)) * criticalPulseFun t := by
  exact (fowler_critical_second_hasDerivAt t).deriv

/-- The critical pulse solves the critical autonomous Fowler equation. -/
theorem criticalPulse_equation (t : ℝ) :
    -deriv (deriv criticalPulseFun) t + 1 / 4 * criticalPulseFun t =
      criticalPulseFun t ^ (5 : ℕ) := by
  have hc := Real.cosh_pos t
  have ha : criticalPulseAmplitude ^ (4 : ℕ) = 3 / 4 := by
    unfold criticalPulseAmplitude
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  have hp4 : criticalPulseFun t ^ (4 : ℕ) = (3 / 4 : ℝ) * Real.cosh t ^ (-2 : ℝ) := by
    unfold criticalPulseFun
    rw [mul_pow, ha, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hc.le]
    norm_num
  rw [criticalPulseFun_second_deriv, pow_succ, hp4]
  ring

/-- The critical pulse satisfies the radial phase condition. -/
theorem criticalPulse_phase : fowlerValue criticalPulse 1 0 = 0 := by
  have he := fowlerLiftX_value criticalPulseFun 10 criticalPulseFun_contDiff
    criticalPulseFun_bound
  change pulseValue criticalPulse = criticalPulseFun at he
  rw [← pulseValue_deriv, he, criticalPulseFun_deriv]
  simp

/-- Translation of a decoded target function preserves continuity. -/
theorem fowlerTranslate_continuous (ell : ℝ) (f : FowlerY) :
    Continuous (fun t => fowlerDecode f (t + ell)) := by
  exact (fowlerDecode_continuous f).comp (continuous_id.add continuous_const)

/-- The exponential weight bounds translation on the target space. -/
theorem fowlerTranslate_bound (ell : ℝ) (f : FowlerY) (t : ℝ) :
    fowlerWeight t * |fowlerDecode f (t + ell)| ≤
      Real.exp (|ell| / 3) * ‖f‖ := by
  have h2 : |f (t + ell)| ≤ ‖f‖ :=
    BoundedContinuousFunction.norm_coe_le_norm f (t + ell)
  have ht : |t| ≤ |t + ell| + |ell| := by
    have h := abs_add_le (t + ell) (-ell)
    have he : t + ell + -ell = t := by ring
    rw [he, abs_neg] at h
    exact h
  have he : Real.exp (|t| / 3 + -|t + ell| / 3) ≤ Real.exp (|ell| / 3) :=
    Real.exp_le_exp.mpr (by linarith)
  unfold fowlerWeight fowlerDecode
  rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul he h2 (abs_nonneg _) (Real.exp_pos _).le

/-- Translation of a target function in weighted coordinates. -/
def fowlerTranslate (ell : ℝ) (f : FowlerY) : FowlerY :=
  fowlerLiftY (fun t => fowlerDecode f (t + ell))
    (Real.exp (|ell| / 3) * ‖f‖) (fowlerTranslate_continuous ell f)
    (fowlerTranslate_bound ell f)

/-- Joint translation from the source space into the weaker target space. -/
def fowlerTranslation (z : ℝ × FowlerX) : FowlerY :=
  fowlerTranslate z.1 (fowlerComponent z.2 0)

/-- The weighted target norm has the expected exponential translation bound. -/
theorem fowlerTranslate_norm (ell : ℝ) (f : FowlerY) :
    ‖fowlerTranslate ell f‖ ≤ Real.exp (|ell| / 3) * ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  change ‖fowlerWeight t * fowlerDecode f (t + ell)‖ ≤ _
  have hw : 0 < fowlerWeight t := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
  exact fowlerTranslate_bound ell f t

/-- The weighted estimate at a point of the segment of a translation. -/
theorem fowler_segment_bound (ell b : ℝ) (f : FowlerY) (t a : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    fowlerWeight t * |fowlerDecode f (t + ell + a * b)| ≤
      Real.exp ((|ell| + |b|) / 3) * ‖f‖ := by
  have h : |ell + a * b| ≤ |ell| + |b| := by
    calc
      |ell + a * b| ≤ |ell| + |a * b| := abs_add_le _ _
      _ = |ell| + a * |b| := by rw [abs_mul, abs_of_nonneg ha.1]
      _ ≤ |ell| + 1 * |b| :=
        add_le_add (le_refl |ell|) (mul_le_mul_of_nonneg_right ha.2 (abs_nonneg b))
      _ = _ := by rw [one_mul]
  rw [add_assoc]
  exact (fowlerTranslate_bound (ell + a * b) f t).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _))

/-- A bound on the second derivative over the unit segment gives the quadratic error. -/
theorem fowler_segment_second_order {g d e : ℝ → ℝ} (C : ℝ)
    (hg : ∀ a, HasDerivAt g (d a) a)
    (hd : ∀ a, HasDerivAt d (e a) a)
    (hb : ∀ a ∈ Set.Icc (0 : ℝ) 1, ‖e a‖ ≤ C) :
    ‖g 1 - g 0 - d 0‖ ≤ C / 2 := by
  let r : ℝ → ℝ := fun a => g a - g 0 - a * d 0
  let B : ℝ → ℝ := fun a => C / 2 * a ^ 2
  have hr (a : ℝ) : HasDerivAt r (d a - d 0) a := by
    have hid : HasDerivAt (fun x : ℝ => x) 1 a := hasDerivAt_id a
    have hlin : HasDerivAt (fun x : ℝ => x * d 0) (d 0) a :=
      (hid.mul_const (d 0)).congr_deriv (one_mul _)
    exact ((hg a).sub_const (g 0)).fun_sub hlin
  have hdiff (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      ‖d a - d 0‖ ≤ C * a := by
    have hb' (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) a) : ‖e x‖ ≤ C :=
      hb x ⟨hx.1, hx.2.le.trans ha.2⟩
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := a)
      (fun x _ => (hd x).hasDerivWithinAt) hb' a ⟨ha.1, le_rfl⟩
    simpa only [sub_zero] using h
  have hB (a : ℝ) : HasDerivAt B (C * a) a := by
    apply (((hasDerivAt_id a).pow 2).const_mul (C / 2)).congr_deriv
    simp [id]; ring
  have h0 : ‖r 0‖ ≤ B 0 := by simp [r, B]
  have hc : ContinuousOn r (Set.Icc (0 : ℝ) 1) :=
    fun a _ => (hr a).continuousAt.continuousWithinAt
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary hc
    (fun a _ => (hr a).hasDerivWithinAt) h0 hB
    (fun a ha => hdiff a ⟨ha.1, ha.2.le⟩) (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa [r, B] using h

/-- The second-order translation remainder uses the second derivative. -/
theorem fowlerTranslation_remainder (ell b : ℝ) (w : FowlerX) :
    ‖fowlerTranslation (ell + b, w) - fowlerTranslation (ell, w) -
      b • fowlerTranslate ell (fowlerComponent w 1)‖ ≤
      b ^ 2 / 2 * Real.exp ((|ell| + |b|) / 3) * ‖fowlerComponent w 2‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  let g : ℝ → ℝ := fun a => fowlerWeight t * pulseValue w (t + ell + a * b)
  let D : ℝ → ℝ := fun a => fowlerWeight t * (fowlerValue w 1 (t + ell + a * b) * b)
  let E : ℝ → ℝ := fun a =>
    fowlerWeight t * ((fowlerValue w 2 (t + ell + a * b) * b) * b)
  let C : ℝ := b ^ 2 * Real.exp ((|ell| + |b|) / 3) * ‖fowlerComponent w 2‖
  have hg (a : ℝ) : HasDerivAt g (D a) a := by
    have h := ((hasDerivAt_id a).mul_const b).const_add (t + ell)
    have h' := ((fowler_pulse_hasDerivAt w (t + ell + a * b)).comp a h).const_mul
      (fowlerWeight t)
    simpa [g, D] using h'
  have hd (a : ℝ) : HasDerivAt D (E a) a := by
    have h := ((hasDerivAt_id a).mul_const b).const_add (t + ell)
    have h' := (((fowler_first_hasDerivAt w (t + ell + a * b)).comp a h).mul_const b).const_mul
      (fowlerWeight t)
    simpa [D, E] using h'
  have hbound (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) : ‖E a‖ ≤ C := by
    have h := fowler_segment_bound ell b (fowlerComponent w 2) t a ha
    change fowlerWeight t * |fowlerValue w 2 (t + ell + a * b)| ≤ _ at h
    rw [Real.norm_eq_abs]
    dsimp only [E, C]
    have hw : 0 < fowlerWeight t := Real.exp_pos _
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hw]
    calc
      _ = b ^ 2 * (fowlerWeight t * |fowlerValue w 2 (t + ell + a * b)|) := by
        rw [← sq_abs b]
        ring
      _ ≤ b ^ 2 * (Real.exp ((|ell| + |b|) / 3) * ‖fowlerComponent w 2‖) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg b)
      _ = _ := by ring
  have h := fowler_segment_second_order C hg hd hbound
  change ‖fowlerWeight t * pulseValue w (t + (ell + b)) -
    fowlerWeight t * pulseValue w (t + ell) -
    b * (fowlerWeight t * fowlerValue w 1 (t + ell))‖ ≤ _
  have he : t + (ell + b) = t + ell + b := by ring
  rw [he]
  have heq : fowlerWeight t * pulseValue w (t + ell + b) -
      fowlerWeight t * pulseValue w (t + ell) -
      b * (fowlerWeight t * fowlerValue w 1 (t + ell)) = g 1 - g 0 - D 0 := by
    simp only [g, D, one_mul, zero_mul, add_zero]
    ring
  rw [heq]
  exact h.trans_eq (by dsimp [C]; ring)

/-- The first-order translation difference uses the first derivative. -/
theorem fowlerTranslation_difference (ell b : ℝ) (w : FowlerX) :
    ‖fowlerTranslation (ell + b, w) - fowlerTranslation (ell, w)‖ ≤
      |b| * Real.exp ((|ell| + |b|) / 3) * ‖fowlerComponent w 1‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  let g : ℝ → ℝ := fun a => fowlerWeight t * pulseValue w (t + ell + a * b)
  let D : ℝ → ℝ := fun a => fowlerWeight t * (fowlerValue w 1 (t + ell + a * b) * b)
  have hd (a : ℝ) : HasDerivAt g (D a) a := by
    have h := ((hasDerivAt_id a).mul_const b).const_add (t + ell)
    have h' := ((fowler_pulse_hasDerivAt w (t + ell + a * b)).comp a h).const_mul
      (fowlerWeight t)
    simpa [g, D] using h'
  have hbnd (a : ℝ) (ha : a ∈ Set.Ico (0 : ℝ) 1) :
      ‖D a‖ ≤ |b| * Real.exp ((|ell| + |b|) / 3) * ‖fowlerComponent w 1‖ := by
    have h := fowler_segment_bound ell b (fowlerComponent w 1) t a ⟨ha.1, ha.2.le⟩
    change fowlerWeight t * |fowlerValue w 1 (t + ell + a * b)| ≤ _ at h
    rw [Real.norm_eq_abs]
    dsimp only [D]
    have hw : 0 < fowlerWeight t := Real.exp_pos _
    rw [abs_mul, abs_mul, abs_of_pos hw]
    calc
      fowlerWeight t * (|fowlerValue w 1 (t + ell + a * b)| * |b|) =
          |b| * (fowlerWeight t * |fowlerValue w 1 (t + ell + a * b)|) := by ring
      _ ≤ |b| * (Real.exp ((|ell| + |b|) / 3) * ‖fowlerComponent w 1‖) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun a _ => (hd a).hasDerivWithinAt) hbnd
  change ‖fowlerWeight t * pulseValue w (t + (ell + b)) -
    fowlerWeight t * pulseValue w (t + ell)‖ ≤ _
  have he : t + (ell + b) = t + ell + b := by ring
  rw [he]
  simpa [g] using hm

/-- Translation is additive on the weighted target. -/
theorem fowlerTranslate_add (ell : ℝ) (f g : FowlerY) :
    fowlerTranslate ell (f + g) = fowlerTranslate ell f + fowlerTranslate ell g := by
  apply BoundedContinuousFunction.ext
  intro t
  change fowlerWeight t * fowlerDecode (f + g) (t + ell) =
    fowlerWeight t * fowlerDecode f (t + ell) +
      fowlerWeight t * fowlerDecode g (t + ell)
  rw [fowler_decode_add]
  change fowlerWeight t * (fowlerDecode f (t + ell) + fowlerDecode g (t + ell)) = _
  ring

/-- Translation commutes with real scalar multiplication. -/
theorem fowlerTranslate_smul (ell c : ℝ) (f : FowlerY) :
    fowlerTranslate ell (c • f) = c • fowlerTranslate ell f := by
  apply BoundedContinuousFunction.ext
  intro t
  change fowlerWeight t * fowlerDecode (c • f) (t + ell) =
    c * (fowlerWeight t * fowlerDecode f (t + ell))
  rw [fowler_decode_smul]
  change fowlerWeight t * (c * fowlerDecode f (t + ell)) = _
  ring

/-- Translation preserves subtraction in the weighted target. -/
theorem fowlerTranslate_sub (ell : ℝ) (f g : FowlerY) :
    fowlerTranslate ell (f - g) = fowlerTranslate ell f - fowlerTranslate ell g := by
  apply eq_sub_iff_add_eq.mpr
  rw [← fowlerTranslate_add, sub_add_cancel]

/-- A translated jet coordinate is a bounded linear map. -/
def fowlerTranslatedComponent (ell : ℝ) (j : Fin 3) : FowlerX →L[ℝ] FowlerY :=
  ({ toFun := fun w => fowlerTranslate ell (fowlerComponent w j)
     map_add' := fun w h => by
       change fowlerTranslate ell (fowlerComponent w j + fowlerComponent h j) = _
       exact fowlerTranslate_add ell _ _
     map_smul' := fun c w => by
       change fowlerTranslate ell (c • fowlerComponent w j) = _
       exact fowlerTranslate_smul ell c _ } : FowlerX →ₗ[ℝ] FowlerY).mkContinuous
    (Real.exp (|ell| / 3)) (fun w => by
      change ‖fowlerTranslate ell (fowlerComponent w j)‖ ≤ Real.exp (|ell| / 3) * ‖w‖
      exact (fowlerTranslate_norm ell (fowlerComponent w j)).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w.1 j) (Real.exp_pos _).le))

/-- The bounded linear map obtained by differentiating both translation arguments. -/
def fowlerTranslationDerivative (ell : ℝ) (w : FowlerX) :
    (ℝ × FowlerX) →L[ℝ] FowlerY :=
  (fowlerTranslatedComponent ell 0).comp (ContinuousLinearMap.snd ℝ ℝ FowlerX) +
    (ContinuousLinearMap.fst ℝ ℝ FowlerX).smulRight
      (fowlerTranslate ell (fowlerComponent w 1))

/-- The norm of each jet coordinate is at most the norm of the jet. -/
theorem fowler_jet_coordinate_norm_le (w : FowlerX) (j : Fin 3) :
    ‖fowlerComponent w j‖ ≤ ‖w‖ :=
  PiLp.norm_apply_le w.1 j

/-- A translated coordinate with one controlled derivative satisfies a mean-value bound. -/
theorem fowlerTranslate_difference_of_hasDerivAt (ell b : ℝ) (f g : FowlerY)
    (hd : ∀ t, HasDerivAt (fowlerDecode f) (fowlerDecode g t) t) :
    ‖fowlerTranslate (ell + b) f - fowlerTranslate ell f‖ ≤
      |b| * Real.exp ((|ell| + |b|) / 3) * ‖g‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  let F : ℝ → ℝ := fun a => fowlerWeight t * fowlerDecode f (t + ell + a * b)
  let D : ℝ → ℝ := fun a => fowlerWeight t * (fowlerDecode g (t + ell + a * b) * b)
  have hder (a : ℝ) : HasDerivAt F (D a) a := by
    have h := ((hasDerivAt_id a).mul_const b).const_add (t + ell)
    have h' := ((hd (t + ell + a * b)).comp a h).const_mul (fowlerWeight t)
    simpa [F, D] using h'
  have hbound (a : ℝ) (ha : a ∈ Set.Ico (0 : ℝ) 1) :
      ‖D a‖ ≤ |b| * Real.exp ((|ell| + |b|) / 3) * ‖g‖ := by
    have h := fowler_segment_bound ell b g t a ⟨ha.1, ha.2.le⟩
    rw [Real.norm_eq_abs]
    dsimp only [D]
    have hw : 0 < fowlerWeight t := Real.exp_pos _
    rw [abs_mul, abs_mul, abs_of_pos hw]
    calc
      _ = |b| * (fowlerWeight t * |fowlerDecode g (t + ell + a * b)|) := by ring
      _ ≤ |b| * (Real.exp ((|ell| + |b|) / 3) * ‖g‖) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg b)
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun a _ => (hder a).hasDerivWithinAt) hbound
  change ‖fowlerWeight t * fowlerDecode f (t + (ell + b)) -
    fowlerWeight t * fowlerDecode f (t + ell)‖ ≤ _
  have he : t + (ell + b) = t + ell + b := by ring
  rw [he]
  simpa [F] using h

/-- On a bounded shift interval either differentiable jet coordinate has
a uniform translation difference bound. -/
theorem fowlerTranslate_jet_shift_bound (R ell ell' : ℝ)
    (he : |ell| ≤ R) (he' : |ell'| ≤ R) (w : FowlerX) (j k : Fin 3)
    (hd : ∀ t, HasDerivAt (fowlerDecode (fowlerComponent w j))
      (fowlerDecode (fowlerComponent w k) t) t) :
    ‖fowlerTranslate ell (fowlerComponent w j) -
      fowlerTranslate ell' (fowlerComponent w j)‖ ≤
      Real.exp R * |ell - ell'| * ‖w‖ := by
  have h := fowlerTranslate_difference_of_hasDerivAt ell' (ell - ell')
    (fowlerComponent w j) (fowlerComponent w k) hd
  have hshift : ell' + (ell - ell') = ell := by ring
  rw [hshift] at h
  have habs : |ell - ell'| ≤ |ell| + |ell'| := abs_sub _ _
  have hE : Real.exp ((|ell'| + |ell - ell'|) / 3) ≤ Real.exp R :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ |ell - ell'| * Real.exp ((|ell'| + |ell - ell'|) / 3) *
        ‖fowlerComponent w k‖ := h
    _ ≤ |ell - ell'| * Real.exp R * ‖w‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE (abs_nonneg _))
        (fowler_jet_coordinate_norm_le w k) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The joint translation error separates into a shift error and a mixed error. -/
theorem fowlerTranslation_error_eq (ell b : ℝ) (w h : FowlerX) :
    fowlerTranslation ((ell, w) + (b, h)) - fowlerTranslation (ell, w) -
        fowlerTranslationDerivative ell w (b, h) =
      (fowlerTranslation (ell + b, w) - fowlerTranslation (ell, w) -
        b • fowlerTranslate ell (fowlerComponent w 1)) +
      (fowlerTranslation (ell + b, h) - fowlerTranslation (ell, h)) := by
  have ha : fowlerTranslation (ell + b, w + h) =
      fowlerTranslation (ell + b, w) + fowlerTranslation (ell + b, h) :=
    fowlerTranslate_add (ell + b) (fowlerComponent w 0) (fowlerComponent h 0)
  change fowlerTranslation (ell + b, w + h) - fowlerTranslation (ell, w) -
    (fowlerTranslation (ell, h) + b • fowlerTranslate ell (fowlerComponent w 1)) = _
  rw [ha]
  abel

/-- The scalar estimate combining the two quadratic translation errors. -/
theorem fowlerTranslation_scalar_bound (E N W : ℝ) (hE : 0 ≤ E) (hW : 0 ≤ W) :
    N ^ 2 / 2 * E * W + N * E * N ≤ (E * (W + 2) * N) * N := by
  nlinarith only [mul_nonneg (sq_nonneg N) (mul_nonneg hE hW),
    mul_nonneg (sq_nonneg N) hE]

/-- The joint translation remainder is quadratic for increments of norm at most one. -/
theorem fowlerTranslation_quadratic_bound (ell b : ℝ) (w h : FowlerX)
    (hv : ‖(b, h)‖ ≤ 1) :
    ‖fowlerTranslation ((ell, w) + (b, h)) - fowlerTranslation (ell, w) -
      fowlerTranslationDerivative ell w (b, h)‖ ≤
      (Real.exp ((|ell| + 1) / 3) * (‖w‖ + 2) * ‖(b, h)‖) * ‖(b, h)‖ := by
  let E := Real.exp ((|ell| + 1) / 3)
  let N := ‖(b, h)‖
  have hE : 0 < E := Real.exp_pos _
  have hN : 0 ≤ N := norm_nonneg _
  have hb : |b| ≤ N := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le (b, h)
  have hh : ‖h‖ ≤ N := norm_snd_le (b, h)
  have hb1 : |b| ≤ 1 := hb.trans hv
  have hExp : Real.exp ((|ell| + |b|) / 3) ≤ E := by
    change Real.exp ((|ell| + |b|) / 3) ≤ Real.exp ((|ell| + 1) / 3)
    exact Real.exp_le_exp.mpr (by linarith only [hb1])
  let A := fowlerTranslation (ell + b, w) - fowlerTranslation (ell, w) -
    b • fowlerTranslate ell (fowlerComponent w 1)
  let B := fowlerTranslation (ell + b, h) - fowlerTranslation (ell, h)
  have hA : ‖A‖ ≤ N ^ 2 / 2 * E * ‖w‖ := by
    have hb2 : b ^ 2 ≤ N ^ 2 := by
      rw [← sq_abs b]
      exact pow_le_pow_left₀ (abs_nonneg b) hb 2
    calc
      _ ≤ b ^ 2 / 2 * Real.exp ((|ell| + |b|) / 3) * ‖fowlerComponent w 2‖ :=
        fowlerTranslation_remainder ell b w
      _ ≤ _ := mul_le_mul
        (mul_le_mul (div_le_div_of_nonneg_right hb2 (by norm_num)) hExp
          (Real.exp_pos _).le (by positivity))
        (fowler_jet_coordinate_norm_le w 2) (norm_nonneg _) (by positivity)
  have hB : ‖B‖ ≤ N * E * N := by
    calc
      _ ≤ |b| * Real.exp ((|ell| + |b|) / 3) * ‖fowlerComponent h 1‖ :=
        fowlerTranslation_difference ell b h
      _ ≤ _ := mul_le_mul (mul_le_mul hb hExp (Real.exp_pos _).le hN)
        ((fowler_jet_coordinate_norm_le h 1).trans hh) (norm_nonneg _) (by positivity)
  rw [fowlerTranslation_error_eq]
  change ‖A + B‖ ≤ (E * (‖w‖ + 2) * N) * N
  calc
    ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le _ _
    _ ≤ N ^ 2 / 2 * E * ‖w‖ + N * E * N := add_le_add hA hB
    _ ≤ _ := fowlerTranslation_scalar_bound E N ‖w‖ hE.le (norm_nonneg w)

/-- Joint translation has the indicated Fréchet derivative, by its quadratic remainder. -/
theorem fowlerTranslation_hasFDerivAt (ell : ℝ) (w : FowlerX) :
    HasFDerivAt fowlerTranslation (fowlerTranslationDerivative ell w) (ell, w) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let K : ℝ := Real.exp ((|ell| + 1) / 3) * (‖w‖ + 2)
  have hK : 0 < K := mul_pos (Real.exp_pos _) (by positivity)
  have hδ : 0 < min 1 (c / K) := lt_min zero_lt_one (div_pos hc hK)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × FowlerX) hδ] with v hv
  have hv' : ‖v‖ < min 1 (c / K) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hv
  rcases v with ⟨b, h⟩
  have h₁ : ‖(b, h)‖ ≤ 1 := hv'.le.trans (min_le_left _ _)
  have h₂ : K * ‖(b, h)‖ ≤ c := by
    have h := (lt_div_iff₀ hK).mp (hv'.trans_le (min_le_right _ _))
    rw [mul_comm] at h
    exact h.le
  exact (fowlerTranslation_quadratic_bound ell b w h h₁).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

/-- The translation derivative map is Lipschitz on bounded shifts and jets. -/
theorem fowlerTranslationDerivative_lipschitz (R ell ell' : ℝ) (w w' : FowlerX)
    (hR : 0 < R) (he : |ell| ≤ R) (he' : |ell'| ≤ R)
    (hw : ‖w‖ ≤ R) :
    ‖fowlerTranslationDerivative ell w - fowlerTranslationDerivative ell' w'‖ ≤
      (Real.exp R * (1 + R)) * (|ell - ell'| + ‖w - w'‖) := by
  let E := Real.exp R
  let d := |ell - ell'|
  let n := ‖w - w'‖
  let C := E * (1 + R)
  have hE : 0 < E := Real.exp_pos _
  have hd : 0 ≤ d := abs_nonneg _
  have hn : 0 ≤ n := norm_nonneg _
  have hC : 0 ≤ C * (d + n) := by dsimp [C]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  rintro ⟨b, h⟩
  let N := ‖(b, h)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hb : |b| ≤ N := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le (b, h)
  have hh : ‖h‖ ≤ N := norm_snd_le (b, h)
  let A := fowlerTranslate ell (fowlerComponent h 0) -
    fowlerTranslate ell' (fowlerComponent h 0)
  let B := fowlerTranslate ell (fowlerComponent w 1) -
    fowlerTranslate ell' (fowlerComponent w' 1)
  have hA : ‖A‖ ≤ E * d * N := by
    have h := fowlerTranslate_jet_shift_bound R ell ell' he he' h 0 1
      (fowler_pulse_hasDerivAt h)
    exact h.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hE.le hd))
  have hB₁ : ‖fowlerTranslate ell (fowlerComponent w 1) -
      fowlerTranslate ell' (fowlerComponent w 1)‖ ≤ E * d * R :=
    (fowlerTranslate_jet_shift_bound R ell ell' he he' w 1 2
      (fowler_first_hasDerivAt w)).trans
      (mul_le_mul_of_nonneg_left hw (mul_nonneg hE.le hd))
  have hB₂ : ‖fowlerTranslate ell' (fowlerComponent w 1) -
      fowlerTranslate ell' (fowlerComponent w' 1)‖ ≤ E * n := by
    rw [← fowlerTranslate_sub]
    change ‖fowlerTranslate ell' (fowlerComponent (w - w') 1)‖ ≤ _
    have h := fowlerTranslate_norm ell' (fowlerComponent (w - w') 1)
    have hExp : Real.exp (|ell'| / 3) ≤ E := by
      change Real.exp (|ell'| / 3) ≤ Real.exp R
      exact Real.exp_le_exp.mpr (by linarith only [he', hR])
    exact h.trans (mul_le_mul hExp (fowler_jet_coordinate_norm_le (w - w') 1)
      (norm_nonneg _) hE.le)
  have hB : ‖B‖ ≤ E * d * R + E * n := by
    have heq : B =
        (fowlerTranslate ell (fowlerComponent w 1) -
          fowlerTranslate ell' (fowlerComponent w 1)) +
        (fowlerTranslate ell' (fowlerComponent w 1) -
          fowlerTranslate ell' (fowlerComponent w' 1)) := by
      dsimp only [B]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hB₁ hB₂)
  have heq : (fowlerTranslationDerivative ell w -
      fowlerTranslationDerivative ell' w') (b, h) = A + b • B := by
    change (fowlerTranslate ell (fowlerComponent h 0) +
        b • fowlerTranslate ell (fowlerComponent w 1)) -
      (fowlerTranslate ell' (fowlerComponent h 0) +
        b • fowlerTranslate ell' (fowlerComponent w' 1)) = _
    dsimp only [A, B]
    rw [smul_sub]
    abel
  rw [heq]
  calc
    _ ≤ ‖A‖ + ‖b • B‖ := norm_add_le _ _
    _ = ‖A‖ + |b| * ‖B‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ E * d * N + N * (E * d * R + E * n) :=
      add_le_add hA (mul_le_mul hb hB (norm_nonneg _) hN)
    _ ≤ C * (d + n) * N := by
      dsimp only [C]
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hE.le hR.le) hn) hN]

/-- The translation derivative varies continuously in the product norm. -/
theorem fowlerTranslationDerivative_continuous :
    Continuous (fun z : ℝ × FowlerX => fowlerTranslationDerivative z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let M : SeminormedAddCommGroup ((ℝ × FowlerX) →L[ℝ] FowlerY) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let : PseudoMetricSpace ((ℝ × FowlerX) →L[ℝ] FowlerY) := M.toPseudoMetricSpace
  refine (Metric.continuousAt_iff' (f := fun y : ℝ × FowlerX =>
    fowlerTranslationDerivative y.1 y.2) (b := z)).2 ?_
  intro ε hε
  let R := ‖z‖ + 1
  let C := Real.exp R * (1 + R)
  have hR : 0 < R := by
    change 0 < ‖z‖ + 1
    positivity
  have hC : 0 < C := mul_pos (Real.exp_pos R) (by linarith only [hR])
  have hδ : 0 < min 1 (ε / (2 * C)) :=
    lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hC))
  filter_upwards [Metric.ball_mem_nhds z hδ] with y hy
  have hy' : ‖y - z‖ < min 1 (ε / (2 * C)) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hyR : ‖y‖ ≤ R := by
    have h : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - z) z
    have hnear : ‖y - z‖ < 1 := hy'.trans_le (min_le_left _ _)
    change ‖y‖ ≤ ‖z‖ + 1
    linarith only [h, hnear]
  have hzR : ‖z‖ ≤ R := by
    change ‖z‖ ≤ ‖z‖ + 1
    linarith
  have hy₁ : |y.1| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le y).trans hyR
  have hz₁ : |z.1| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le z).trans hzR
  have h₁ : |y.1 - z.1| ≤ ‖y - z‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le (y - z)
  have h₂ : ‖y.2 - z.2‖ ≤ ‖y - z‖ := norm_snd_le (y - z)
  have hdist : dist (fowlerTranslationDerivative y.1 y.2)
      (fowlerTranslationDerivative z.1 z.2) =
      ‖fowlerTranslationDerivative y.1 y.2 - fowlerTranslationDerivative z.1 z.2‖ :=
    @dist_eq_norm _ M _ _
  rw [hdist]
  calc
    _ ≤ C * (|y.1 - z.1| + ‖y.2 - z.2‖) :=
      fowlerTranslationDerivative_lipschitz R y.1 z.1 y.2 z.2
        hR hy₁ hz₁ ((norm_snd_le y).trans hyR)
    _ ≤ C * (‖y - z‖ + ‖y - z‖) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC.le
    _ < ε := by
      have h := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp
        (hy'.trans_le (min_le_right _ _))
      calc
        C * (‖y - z‖ + ‖y - z‖) = ‖y - z‖ * (2 * C) := by ring
        _ < ε := h

/-- Joint translation into the weaker space is continuously differentiable. -/
theorem fowlerTranslation_contDiff : ContDiff ℝ 1 fowlerTranslation := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨fun z => fowlerTranslationDerivative z.1 z.2,
    fowlerTranslationDerivative_continuous,
    fun z => fowlerTranslation_hasFDerivAt z.1 z.2⟩

/-- The derivative of translation contains the function and shift variations. -/
theorem fowlerTranslation_fderiv (ell b : ℝ) (w h : FowlerX) :
    fderiv ℝ fowlerTranslation (ell, w) (b, h) =
      fowlerTranslate ell (fowlerComponent h 0) +
        b • fowlerTranslate ell (fowlerComponent w 1) := by
  rw [(fowlerTranslation_hasFDerivAt ell w).fderiv]
  rfl

/-- The derivative space of translation carries its standard operator norm. -/
instance fowlerTranslationOperatorNorm :
    Norm ((ℝ × FowlerX) →L[ℝ] FowlerY) :=
  ContinuousLinearMap.hasOpNorm

/-- The derivative of joint translation is Lipschitz on bounded sets. -/
theorem fowlerTranslation_derivative_lipschitz (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell ell' : ℝ, ∀ w w' : FowlerX,
      |ell| ≤ R → |ell'| ≤ R → ‖w‖ ≤ R → ‖w'‖ ≤ R →
      ‖fderiv ℝ fowlerTranslation (ell, w) -
        fderiv ℝ fowlerTranslation (ell', w')‖ ≤
        C * (|ell - ell'| + ‖w - w'‖) := by
  refine ⟨Real.exp R * (1 + R), by positivity, ?_⟩
  intro ell ell' w w' he he' hw _hw'
  rw [(fowlerTranslation_hasFDerivAt ell w).fderiv,
    (fowlerTranslation_hasFDerivAt ell' w').fderiv]
  exact fowlerTranslationDerivative_lipschitz R ell ell' w w' hR he he' hw

/-- The real positive-part power. -/
def positivePower (p z : ℝ) : ℝ := (max z 0) ^ p

/-- The logarithmic parameter derivative, extended continuously at nonpositive inputs. -/
def positivePowerLog (p z : ℝ) : ℝ :=
  if 0 < z then z ^ p * Real.log z else 0

/-- A positive-part power of a target function is continuous. -/
theorem fowlerPower_continuous (p : ℝ) (hp : 1 ≤ p) (f : FowlerY) :
    Continuous (fun t => positivePower p (fowlerDecode f t)) := by
  unfold positivePower
  exact ((fowlerDecode_continuous f).max continuous_const).rpow_const
    (fun _ => Or.inr (by linarith))

/-- Positive-part powers preserve the weighted target space. -/
theorem fowlerPower_bound (p : ℝ) (hp : 1 ≤ p) (f : FowlerY) (t : ℝ) :
    fowlerWeight t * |positivePower p (fowlerDecode f t)| ≤ ‖f‖ ^ p := by
  let a := Real.exp (-|t| / 3)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := fowler_decode_factor_le_one t
  have hn : 0 ≤ max (fowlerDecode f t) 0 := le_max_right _ _
  have hmax : max (fowlerDecode f t) 0 ≤ a * ‖f‖ := by
    apply max_le
    · calc
        fowlerDecode f t ≤ |fowlerDecode f t| := le_abs_self _
        _ = a * |f t| := by
          unfold fowlerDecode
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ a * ‖f‖ :=
          mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm f t) ha.le
    · positivity
  have hpow : a ^ p ≤ a := by
    calc
      a ^ p ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha ha1 hp
      _ = a := Real.rpow_one a
  unfold positivePower
  rw [abs_of_nonneg (Real.rpow_nonneg hn _)]
  have hw : 0 ≤ fowlerWeight t := (Real.exp_pos _).le
  calc
    fowlerWeight t * (max (fowlerDecode f t) 0) ^ p ≤ fowlerWeight t * (a * ‖f‖) ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn hmax (by linarith)) hw
    _ = fowlerWeight t * (a ^ p * ‖f‖ ^ p) := by rw [Real.mul_rpow ha.le (norm_nonneg _)]
    _ ≤ fowlerWeight t * (a * ‖f‖ ^ p) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (norm_nonneg _) _)) hw
    _ = ‖f‖ ^ p := by
      rw [← mul_assoc, fowler_weight_decode_factor t, one_mul]

/-- The weighted power map, extended by zero below the required exponent domain. -/
def fowlerPower (p : ℝ) (f : FowlerY) : FowlerY :=
  if hp : 1 ≤ p then
    fowlerLiftY (fun t => positivePower p (fowlerDecode f t)) (‖f‖ ^ p)
      (fowlerPower_continuous p hp f) (fowlerPower_bound p hp f)
  else 0

/-- Logarithmic moments of a positive power, extended by zero on the negative half-line. -/
def clippedLogPower (k : ℕ) (z : ℝ × ℝ) : ℝ :=
  if 0 < z.2 then z.2 ^ z.1 * Real.log z.2 ^ k else 0

/-- The zeroth logarithmic moment is the clipped power at a positive exponent. -/
theorem clippedLogPower_zero_eq (p x : ℝ) (hp : 0 < p) :
    clippedLogPower 0 (p, x) = positivePower p x := by
  by_cases hx : 0 < x
  · simp [clippedLogPower, positivePower, hx, max_eq_left hx.le]
  · simp [clippedLogPower, positivePower, hx, max_eq_right (le_of_not_gt hx),
      Real.zero_rpow hp.ne']

/-- The first logarithmic moment is the specified exponent derivative. -/
theorem clippedLogPower_one_eq (p x : ℝ) :
    clippedLogPower 1 (p, x) = positivePowerLog p x := by
  simp [clippedLogPower, positivePowerLog]

/-- Multiplying the moment at exponent one less by the base recovers the moment. -/
theorem clippedLogPower_mul_base (k : ℕ) (p x : ℝ) :
    clippedLogPower k (p, x) = x * clippedLogPower k (p - 1, x) := by
  by_cases hx : 0 < x
  · simp only [clippedLogPower, if_pos hx]
    rw [Real.rpow_sub_one hx.ne']
    field_simp [hx.ne']
  · simp [clippedLogPower, hx]

/-- A positive power absorbs every fixed natural logarithmic moment near zero. -/
theorem clippedLogPower_small_bound (k : ℕ) (p x d : ℝ)
    (hd : 0 < d) (hp : d * ((k : ℝ) + 1) ≤ p) (hx : x ≤ 1) :
    |clippedLogPower k (p, x)| ≤ (1 / d) ^ k * (max x 0) ^ d := by
  by_cases h : 0 < x
  · have hpow := Real.rpow_le_rpow_of_exponent_ge h hx hp
    have he : x ^ (d * ((k : ℝ) + 1)) = x ^ d * (x ^ d) ^ k := by
      rw [mul_add, mul_one, Real.rpow_add h, Real.rpow_mul_natCast h.le]
      ring
    have hlog := (Real.abs_log_mul_self_rpow_lt x d h hx hd).le
    rw [clippedLogPower, if_pos h, max_eq_left h.le, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg h.le _), abs_pow]
    calc
      _ ≤ x ^ (d * ((k : ℝ) + 1)) * |Real.log x| ^ k :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = x ^ d * |Real.log x * x ^ d| ^ k := by
        rw [he, abs_mul, abs_of_nonneg (Real.rpow_nonneg h.le _), mul_pow]
        ring
      _ ≤ x ^ d * (1 / d) ^ k :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hlog _) (Real.rpow_nonneg h.le _)
      _ = _ := mul_comm _ _
  · simp only [clippedLogPower, if_neg h, abs_zero]
    positivity

/-- Every logarithmic moment is continuous at every point with positive exponent. -/
theorem clippedLogPower_continuousAt (k : ℕ) (z : ℝ × ℝ) (hp : 0 < z.1) :
    ContinuousAt (clippedLogPower k) z := by
  rcases z with ⟨p, x⟩
  change 0 < p at hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hc : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) (p, x) := continuousAt_const
    apply hc.congr_of_eventuallyEq
    have hn : ∀ᶠ u : ℝ × ℝ in 𝓝 (p, x), u.2 < 0 :=
      continuousAt_snd.eventually (Iio_mem_nhds hx)
    filter_upwards [hn] with u hu
    simp [clippedLogPower, not_lt_of_ge hu.le]
  · let d : ℝ := p / (2 * ((k : ℝ) + 1))
    have hd : 0 < d := by dsimp [d]; positivity
    have he : d * ((k : ℝ) + 1) = p / 2 := by
      have hn : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp [d]
      field_simp [hn]
    let B : ℝ × ℝ → ℝ := fun u => (1 / d) ^ k * (max u.2 0) ^ d
    have hB : Continuous B := continuous_const.mul
      ((continuous_snd.max continuous_const).rpow_const (fun _ => Or.inr hd.le))
    have hzero : B (p, 0) = 0 := by
      simp [B, Real.zero_rpow hd.ne']
    have hmoment : clippedLogPower k (p, 0) = 0 := by simp [clippedLogPower]
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hBc : ContinuousAt B (p, (0 : ℝ)) := hB.continuousAt
    have hsmall := (Metric.continuousAt_iff'.mp hBc) ε hε
    have hnear : ∀ᶠ u : ℝ × ℝ in 𝓝 (p, 0), p / 2 < u.1 :=
      continuousAt_fst.eventually (Ioi_mem_nhds (by linarith))
    have hnear' : ∀ᶠ u : ℝ × ℝ in 𝓝 (p, 0), u.2 < 1 :=
      continuousAt_snd.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hsmall, hnear, hnear'] with u hu hu₁ hu₂
    rw [Real.dist_eq, hzero, sub_zero] at hu
    rw [Real.dist_eq, hmoment, sub_zero]
    have hb := clippedLogPower_small_bound k u.1 u.2 d hd (he.le.trans hu₁.le) hu₂.le
    exact hb.trans_lt ((le_abs_self (B u)).trans_lt hu)
  · have hr : ContinuousAt (fun u : ℝ × ℝ => u.2 ^ u.1) (p, x) :=
      continuousAt_snd.rpow continuousAt_fst (Or.inl hx.ne')
    have hl : ContinuousAt (fun u : ℝ × ℝ => Real.log u.2 ^ k) (p, x) :=
      (continuousAt_snd.log hx.ne').pow k
    apply (hr.mul hl).congr_of_eventuallyEq
    have hn : ∀ᶠ u : ℝ × ℝ in 𝓝 (p, x), 0 < u.2 :=
      continuousAt_snd.eventually (Ioi_mem_nhds hx)
    filter_upwards [hn] with u hu
    simp [clippedLogPower, hu]

/-- The two partial derivatives of a logarithmic moment. -/
def clippedLogPowerDerivative (k : ℕ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  clippedLogPower (k + 1) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (z.1 * clippedLogPower k (z.1 - 1, z.2) +
      (k : ℝ) * clippedLogPower (k - 1) (z.1 - 1, z.2)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The moment derivative vanishes on the nonpositive half-line. -/
theorem clippedLogPowerDerivative_eq_zero (k : ℕ) (p x : ℝ) (hx : x ≤ 0) :
    clippedLogPowerDerivative k (p, x) = 0 := by
  simp [clippedLogPowerDerivative, clippedLogPower, not_lt_of_ge hx]

/-- The moment derivative at a zero base follows from the factorization by the base. -/
theorem clippedLogPower_hasFDerivAt_zero (k : ℕ) (p : ℝ) (hp : 1 < p) :
    HasFDerivAt (clippedLogPower k) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (p, 0) := by
  have hs : Continuous (fun u : ℝ × ℝ => (u.1 - 1, u.2)) := by fun_prop
  have hc : ContinuousAt (fun u : ℝ × ℝ => clippedLogPower k (u.1 - 1, u.2))
      (p, 0) :=
    (clippedLogPower_continuousAt k (p - 1, 0) (by
      change 0 < p - 1
      linarith)).comp_of_eq
        (f := fun u : ℝ × ℝ => (u.1 - 1, u.2)) (x := (p, (0 : ℝ)))
        hs.continuousAt rfl
  have hzero : clippedLogPower k (p, 0) = 0 := by simp [clippedLogPower]
  have hzero' : clippedLogPower k (p - 1, 0) = 0 := by simp [clippedLogPower]
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc'
  filter_upwards [(Metric.continuousAt_iff'.mp hc) c hc'] with u hu
  change dist (clippedLogPower k (u.1 - 1, u.2)) (clippedLogPower k (p - 1, 0)) < c at hu
  rw [Real.dist_eq, hzero', sub_zero] at hu
  rw [hzero, sub_zero, zero_apply, sub_zero]
  have hu₂ : |u.2| ≤ ‖u - (p, (0 : ℝ))‖ := by
    rw [← Real.norm_eq_abs]
    have h := norm_snd_le (u - (p, (0 : ℝ)))
    change ‖u.2 - 0‖ ≤ _ at h
    simpa only [sub_zero] using h
  change ‖clippedLogPower k (u.1, u.2)‖ ≤ _
  rw [clippedLogPower_mul_base, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ ‖u - (p, (0 : ℝ))‖ * c :=
      mul_le_mul hu₂ hu.le (abs_nonneg _) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- The explicit moment derivative is valid at every exponent greater than one. -/
theorem clippedLogPower_hasFDerivAt (k : ℕ) (z : ℝ × ℝ) (hp : 1 < z.1) :
    HasFDerivAt (clippedLogPower k) (clippedLogPowerDerivative k z) z := by
  rcases z with ⟨p, x⟩
  change 1 < p at hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [clippedLogPowerDerivative_eq_zero k p x hx.le]
    apply (hasFDerivAt_const (0 : ℝ) (p, x)).congr_of_eventuallyEq
    have hn : ∀ᶠ u : ℝ × ℝ in 𝓝 (p, x), u.2 < 0 :=
      continuousAt_snd.eventually (Iio_mem_nhds hx)
    filter_upwards [hn] with u hu
    simp [clippedLogPower, not_lt_of_ge hu.le]
  · rw [clippedLogPowerDerivative_eq_zero k p 0 le_rfl]
    exact clippedLogPower_hasFDerivAt_zero k p hp
  · have hf : HasFDerivAt (fun u : ℝ × ℝ => u.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (p, x) := hasFDerivAt_fst
    have hg : HasFDerivAt (fun u : ℝ × ℝ => u.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (p, x) := hasFDerivAt_snd
    have h := (hg.rpow hf hx).mul ((hg.log hx.ne').pow k)
    have hd : HasFDerivAt (fun u : ℝ × ℝ => u.2 ^ u.1 * Real.log u.2 ^ k)
        (clippedLogPowerDerivative k (p, x)) (p, x) := by
      apply h.congr_fderiv
      apply ContinuousLinearMap.ext
      intro v
      simp [clippedLogPowerDerivative, clippedLogPower, hx, smul_eq_mul, nsmul_eq_mul,
        pow_succ, Real.rpow_sub_one hx.ne', div_eq_mul_inv]; ring
    apply hd.congr_of_eventuallyEq
    have hn : ∀ᶠ u : ℝ × ℝ in 𝓝 (p, x), 0 < u.2 :=
      continuousAt_snd.eventually (Ioi_mem_nhds hx)
    filter_upwards [hn] with u hu
    simp [clippedLogPower, hu]

/-- Smoothness of the moments gives smoothness of their explicit derivative on a smaller set. -/
theorem clippedLogPowerDerivative_contDiffOn (n : ℕ) (a : ℝ) (k : ℕ)
    (h : ∀ j : ℕ, ContDiffOn ℝ n (clippedLogPower j)
      (Set.Ioi a ×ˢ (Set.univ : Set ℝ))) :
    ContDiffOn ℝ n (clippedLogPowerDerivative k)
      (Set.Ioi (a + 1) ×ˢ (Set.univ : Set ℝ)) := by
  let S : Set (ℝ × ℝ) := Set.Ioi (a + 1) ×ˢ Set.univ
  have hm (j : ℕ) : ContDiffOn ℝ n (clippedLogPower j) S := by
    apply (h j).mono
    intro z hz
    have hz' : a + 1 < z.1 := hz.1
    exact ⟨by change a < z.1; linarith only [hz'], Set.mem_univ _⟩
  have hshift : ContDiff ℝ n (fun z : ℝ × ℝ => (z.1 - 1, z.2)) := by fun_prop
  have hs (j : ℕ) :
      ContDiffOn ℝ n (fun z : ℝ × ℝ => clippedLogPower j (z.1 - 1, z.2)) S := by
    apply (h j).comp hshift.contDiffOn
    intro z hz
    have hz' : a + 1 < z.1 := hz.1
    exact ⟨by change a < z.1 - 1; linarith, Set.mem_univ _⟩
  have hp : ContDiffOn ℝ n (fun z : ℝ × ℝ => z.1) S := contDiff_fst.contDiffOn
  have hc : ContDiffOn ℝ n (fun z : ℝ × ℝ =>
      z.1 * clippedLogPower k (z.1 - 1, z.2) +
        (k : ℝ) * clippedLogPower (k - 1) (z.1 - 1, z.2)) S :=
    (hp.mul (hs k)).add (contDiffOn_const.mul (hs (k - 1)))
  exact ((hm (k + 1)).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (hc.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The logarithmic moments are continuously differentiable for exponents above one. -/
theorem clippedLogPower_contDiffOn_one (k : ℕ) :
    ContDiffOn ℝ 1 (clippedLogPower k) (Set.Ioi 1 ×ˢ (Set.univ : Set ℝ)) := by
  have h0 (j : ℕ) : ContDiffOn ℝ 0 (clippedLogPower j)
      (Set.Ioi 0 ×ˢ (Set.univ : Set ℝ)) :=
    contDiffOn_zero.mpr (fun z hz => (clippedLogPower_continuousAt j z hz.1).continuousWithinAt)
  have hd := clippedLogPowerDerivative_contDiffOn 0 0 k h0
  have ho : IsOpen (Set.Ioi (1 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    isOpen_Ioi.prod isOpen_univ
  change ContDiffOn ℝ (0 + 1) (clippedLogPower k) _
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ho.uniqueDiffOn).mpr
    ⟨by simp, clippedLogPowerDerivative k, ?_, ?_⟩
  · simpa only [Nat.cast_zero, zero_add] using hd
  · intro z hz
    exact (clippedLogPower_hasFDerivAt k z hz.1).hasFDerivWithinAt

/-- The logarithmic moments are twice continuously differentiable above exponent two. -/
theorem clippedLogPower_contDiffOn_two (k : ℕ) :
    ContDiffOn ℝ 2 (clippedLogPower k) (Set.Ioi 2 ×ˢ (Set.univ : Set ℝ)) := by
  have hd := clippedLogPowerDerivative_contDiffOn 1 1 k clippedLogPower_contDiffOn_one
  have ho : IsOpen (Set.Ioi (2 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    isOpen_Ioi.prod isOpen_univ
  change ContDiffOn ℝ (1 + 1) (clippedLogPower k) _
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ho.uniqueDiffOn).mpr
    ⟨by simp, clippedLogPowerDerivative k, ?_, ?_⟩
  · simpa only [Nat.cast_one, one_add_one_eq_two] using hd
  · intro z hz
    have hz' : (2 : ℝ) < z.1 := hz.1
    exact (clippedLogPower_hasFDerivAt k z (by linarith)).hasFDerivWithinAt

/-- The scalar positive-part power is C² for exponents greater than two. -/
theorem positivePower_contDiffOn :
    ContDiffOn ℝ 2 (fun z : ℝ × ℝ => positivePower z.1 z.2)
      (Set.Ioi 2 ×ˢ Set.univ) := by
  apply (clippedLogPower_contDiffOn_two 0).congr
  intro z hz
  have hp : 0 < z.1 := lt_trans (by norm_num) hz.1
  exact (clippedLogPower_zero_eq z.1 z.2 hp).symm

/-- The scalar weight, exponent, and bounded coordinate form a finite-dimensional parameter. -/
abbrev FowlerPowerPoint := ℝ × (ℝ × ℝ)

/-- A compactified expression for the weighted power, including the zero weight limit. -/
def fowlerScaledPower (z : FowlerPowerPoint) : ℝ :=
  positivePower (z.2.1 - 1) z.1 * positivePower z.2.1 z.2.2

/-- The open domain where the compactified expression is twice differentiable. -/
def fowlerPowerDomain : Set FowlerPowerPoint := {z | 3 < z.2.1}

/-- The compactified power domain is open. -/
theorem fowlerPowerDomain_isOpen : IsOpen fowlerPowerDomain :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_snd)

/-- The compactified scalar expression is C², even at weight zero. -/
theorem fowlerScaledPower_contDiffOn :
    ContDiffOn ℝ 2 fowlerScaledPower fowlerPowerDomain := by
  have h₁ : ContDiff ℝ 2 (fun z : FowlerPowerPoint => (z.2.1 - 1, z.1)) := by
    fun_prop
  have h₂ : ContDiff ℝ 2 (fun z : FowlerPowerPoint => (z.2.1, z.2.2)) := by
    fun_prop
  have hA : ContDiffOn ℝ 2 (fun z : FowlerPowerPoint => positivePower (z.2.1 - 1) z.1)
      fowlerPowerDomain := by
    apply positivePower_contDiffOn.comp h₁.contDiffOn
    intro z hz
    have h : 3 < z.2.1 := hz
    exact ⟨by change 2 < z.2.1 - 1; linarith, Set.mem_univ _⟩
  have hB : ContDiffOn ℝ 2 (fun z : FowlerPowerPoint => positivePower z.2.1 z.2.2)
      fowlerPowerDomain := by
    apply positivePower_contDiffOn.comp h₂.contDiffOn
    intro z hz
    have h : 3 < z.2.1 := hz
    exact ⟨by change 2 < z.2.1; linarith, Set.mem_univ _⟩
  exact hA.mul hB

/-- The derivative of the compactified expression is C¹. -/
theorem fowlerScaledPower_derivative_contDiffOn :
    ContDiffOn ℝ 1 (fderiv ℝ fowlerScaledPower) fowlerPowerDomain :=
  fowlerScaledPower_contDiffOn.fderiv_of_isOpen fowlerPowerDomain_isOpen (by norm_num)

/-- The compactified scalar expression has its Fréchet derivative at each domain point. -/
theorem fowlerScaledPower_hasFDerivAt (z : FowlerPowerPoint) (hz : z ∈ fowlerPowerDomain) :
    HasFDerivAt fowlerScaledPower (fderiv ℝ fowlerScaledPower z) z :=
  ((fowlerScaledPower_contDiffOn.contDiffAt
    (fowlerPowerDomain_isOpen.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt

/-- The compact parameter box for bounded coordinates and exponents. -/
def fowlerPowerBox (a b R : ℝ) : Set FowlerPowerPoint :=
  Set.Icc 0 1 ×ˢ (Set.Icc a b ×ˢ Set.Icc (-R) R)

/-- The parameter box is compact. -/
theorem fowlerPowerBox_isCompact (a b R : ℝ) : IsCompact (fowlerPowerBox a b R) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- The parameter box is convex. -/
theorem fowlerPowerBox_convex (a b R : ℝ) : Convex ℝ (fowlerPowerBox a b R) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

/-- A box above exponent three lies in the differentiability domain. -/
theorem fowlerPowerBox_subset (a b R : ℝ) (ha : 3 < a) :
    fowlerPowerBox a b R ⊆ fowlerPowerDomain := by
  intro z hz
  exact ha.trans_le hz.2.1.1

/-- The scalar derivative is uniformly bounded on a compact parameter box. -/
theorem fowlerScaledPower_derivative_bound (a b R : ℝ) (ha : 3 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ fowlerPowerBox a b R, ‖fderiv ℝ fowlerScaledPower z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (fowlerPowerBox_isCompact a b R).exists_bound_of_continuousOn
    (fowlerScaledPower_derivative_contDiffOn.continuousOn.mono
      (fowlerPowerBox_subset a b R ha))
  exact ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _),
    fun z hz => (hC z hz).trans (le_max_left _ _)⟩

/-- The scalar derivative is Lipschitz on each compact parameter box. -/
theorem fowlerScaledPower_derivative_lipschitz (a b R : ℝ) (ha : 3 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ fowlerPowerBox a b R, ∀ y ∈ fowlerPowerBox a b R,
      ‖fderiv ℝ fowlerScaledPower x - fderiv ℝ fowlerScaledPower y‖ ≤ C * ‖x - y‖ := by
  have h₂ : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ fowlerScaledPower)) fowlerPowerDomain :=
    fowlerScaledPower_derivative_contDiffOn.fderiv_of_isOpen
      fowlerPowerDomain_isOpen (by norm_num)
  have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ fowlerScaledPower))
      (fowlerPowerBox a b R) :=
    h₂.continuousOn.mono (fowlerPowerBox_subset a b R ha)
  obtain ⟨C, hC⟩ := (fowlerPowerBox_isCompact a b R).exists_bound_of_continuousOn
    (E := FowlerPowerPoint →L[ℝ] (FowlerPowerPoint →L[ℝ] ℝ))
    (f := fderiv ℝ (fderiv ℝ fowlerScaledPower)) hcont
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro x hx y hy
  apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fderiv ℝ fowlerScaledPower)
    (f' := fderiv ℝ (fderiv ℝ fowlerScaledPower)) _ _
    (fowlerPowerBox_convex a b R) hy hx
  · intro z hz
    have h := fowlerScaledPower_derivative_contDiffOn.contDiffAt
      (fowlerPowerDomain_isOpen.mem_nhds (fowlerPowerBox_subset a b R ha hz))
    exact (h.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  · intro z hz
    exact (hC z hz).trans (le_max_left _ _)

/-- A Lipschitz scalar derivative gives a quadratic Taylor bound on the same box. -/
theorem fowlerScaledPower_taylor (a b R C : ℝ) (ha : 3 < a) (hC : 0 ≤ C)
    (hLip : ∀ x ∈ fowlerPowerBox a b R, ∀ y ∈ fowlerPowerBox a b R,
      ‖fderiv ℝ fowlerScaledPower x - fderiv ℝ fowlerScaledPower y‖ ≤ C * ‖x - y‖)
    (x y : FowlerPowerPoint) (hx : x ∈ fowlerPowerBox a b R) (hy : y ∈ fowlerPowerBox a b R) :
    ‖fowlerScaledPower y - fowlerScaledPower x - fderiv ℝ fowlerScaledPower x (y - x)‖ ≤
      C * ‖y - x‖ ^ 2 := by
  let S := fowlerPowerBox a b R ∩ Metric.closedBall x ‖y - x‖
  let L := fderiv ℝ fowlerScaledPower x
  let F : FowlerPowerPoint → ℝ := fun z => fowlerScaledPower z - L z
  have hS : Convex ℝ S := (fowlerPowerBox_convex a b R).inter (convex_closedBall _ _)
  have hD (z : FowlerPowerPoint) (hz : z ∈ S) :
      HasFDerivWithinAt F (fderiv ℝ fowlerScaledPower z - L) S z :=
    ((fowlerScaledPower_hasFDerivAt z (fowlerPowerBox_subset a b R ha hz.1)).sub
      L.hasFDerivAt).hasFDerivWithinAt
  have hb (z : FowlerPowerPoint) (hz : z ∈ S) :
      ‖fderiv ℝ fowlerScaledPower z - L‖ ≤ C * ‖y - x‖ := by
    have h : dist z x ≤ ‖y - x‖ := hz.2
    rw [dist_eq_norm] at h
    exact (hLip z hz.1 x hx).trans (mul_le_mul_of_nonneg_left h hC)
  have hxS : x ∈ S := ⟨hx, by simp⟩
  have hyS : y ∈ S := ⟨hy, by simp only [Metric.mem_closedBall, dist_eq_norm, le_refl]⟩
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hD hb hS hxS hyS
  have he : F y - F x =
      fowlerScaledPower y - fowlerScaledPower x - L (y - x) := by
    dsimp only [F]
    rw [map_sub]
    ring
  rw [he] at h
  exact h.trans_eq (by ring)

/-- The scalar parameters at a point of a bounded continuous input function. -/
def fowlerPowerPoint (p : ℝ) (f : FowlerY) (t : ℝ) : FowlerPowerPoint :=
  (Real.exp (-|t| / 3), (p, f t))

/-- Directions in the bounded function space induce finite-dimensional directions. -/
def fowlerPowerDirection (t : ℝ) : (ℝ × FowlerY) →L[ℝ] FowlerPowerPoint :=
  (0 : (ℝ × FowlerY) →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ FowlerY).prod
    ((BoundedContinuousFunction.evalCLM ℝ t).comp (ContinuousLinearMap.snd ℝ ℝ FowlerY)))

/-- Evaluating a direction at a coordinate does not increase its norm. -/
theorem fowlerPowerDirection_norm_le (t : ℝ) (v : ℝ × FowlerY) :
    ‖fowlerPowerDirection t v‖ ≤ ‖v‖ := by
  change ‖((0 : ℝ), (v.1, v.2 t))‖ ≤ ‖v‖
  apply norm_prod_le_iff.mpr
  refine ⟨by simpa only [norm_zero] using norm_nonneg v, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact norm_fst_le v
  · exact (BoundedContinuousFunction.norm_coe_le_norm v.2 t).trans (norm_snd_le v)

/-- The difference of two scalar parameter points is the evaluated direction. -/
theorem fowlerPowerPoint_sub (p q : ℝ) (f g : FowlerY) (t : ℝ) :
    fowlerPowerPoint p f t - fowlerPowerPoint q g t =
      fowlerPowerDirection t ((p, f) - (q, g)) := by
  change (Real.exp (-|t| / 3) - Real.exp (-|t| / 3), (p - q, f t - g t)) =
    (0, (p - q, f t - g t))
  rw [sub_self]

/-- The evaluated parameters of bounded functions belong to the compact parameter box. -/
theorem fowlerPowerPoint_mem (a b R p : ℝ) (f : FowlerY) (t : ℝ)
    (hp : p ∈ Set.Icc a b) (hf : ‖f‖ ≤ R) :
    fowlerPowerPoint p f t ∈ fowlerPowerBox a b R := by
  have h : |f t| ≤ R := (BoundedContinuousFunction.norm_coe_le_norm f t).trans hf
  exact ⟨⟨(Real.exp_pos _).le, fowler_decode_factor_le_one t⟩, hp, abs_le.mp h⟩

/-- The compactified expression agrees exactly with the original weighted power. -/
theorem fowlerPower_eq_scaled (p : ℝ) (f : FowlerY) (hp : 3 < p) (t : ℝ) :
    fowlerPower p f t = fowlerScaledPower (fowlerPowerPoint p f t) := by
  let s := Real.exp (-|t| / 3)
  have hs : 0 < s := Real.exp_pos _
  have hw : fowlerWeight t * s = 1 := fowler_weight_decode_factor t
  have hm : max (s * f t) 0 = s * max (f t) 0 := by
    by_cases hf : 0 ≤ f t
    · rw [max_eq_left (mul_nonneg hs.le hf), max_eq_left hf]
    · have h := le_of_not_ge hf
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs.le h), max_eq_right h, mul_zero]
  have he : s ^ p = s ^ (p - 1) * s := by
    rw [Real.rpow_sub_one hs.ne', div_mul_cancel₀ _ hs.ne']
  unfold fowlerPower
  rw [dif_pos (by linarith : 1 ≤ p)]
  change fowlerWeight t * positivePower p (s * f t) =
    positivePower (p - 1) s * positivePower p (f t)
  unfold positivePower
  rw [hm, max_eq_left hs.le, Real.mul_rpow hs.le (le_max_right _ _), he]
  calc
    _ = (fowlerWeight t * s) * (s ^ (p - 1) * (max (f t) 0) ^ p) := by ring
    _ = _ := by rw [hw, one_mul]

/-- The scalar parameters vary continuously in the physical coordinate. -/
theorem fowlerPowerPoint_continuous (p : ℝ) (f : FowlerY) :
    Continuous (fowlerPowerPoint p f) :=
  (Real.continuous_exp.comp (continuous_abs.neg.div_const 3)).prodMk
    (continuous_const.prodMk f.continuous)

/-- Applying the scalar derivative to a bounded function direction gives a continuous function. -/
theorem fowlerPowerAction_continuous (p : ℝ) (f : FowlerY) (hp : 3 < p)
    (v : ℝ × FowlerY) :
    Continuous (fun t => fderiv ℝ fowlerScaledPower (fowlerPowerPoint p f t)
      (fowlerPowerDirection t v)) := by
  have hD : Continuous (fun t => fderiv ℝ fowlerScaledPower (fowlerPowerPoint p f t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have ht : fowlerPowerPoint p f t ∈ fowlerPowerDomain := hp
    exact ((fowlerScaledPower_derivative_contDiffOn.contDiffAt
      (fowlerPowerDomain_isOpen.mem_nhds ht)).continuousAt).comp
      (fowlerPowerPoint_continuous p f).continuousAt
  have hv : Continuous (fun t => fowlerPowerDirection t v) := by
    change Continuous (fun t => ((0 : ℝ), (v.1, v.2 t)))
    exact continuous_const.prodMk (continuous_const.prodMk v.2.continuous)
  exact hD.clm_apply hv

/-- Each scalar derivative field is uniformly bounded by the norm of the direction. -/
theorem fowlerPowerAction_bound (p : ℝ) (f : FowlerY) (hp : 3 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ × FowlerY) (t : ℝ),
      ‖fderiv ℝ fowlerScaledPower (fowlerPowerPoint p f t) (fowlerPowerDirection t v)‖ ≤
        C * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := fowlerScaledPower_derivative_bound p p ‖f‖ hp
  refine ⟨C, hC, fun v t => ?_⟩
  let D := fderiv ℝ fowlerScaledPower (fowlerPowerPoint p f t)
  have hD : ‖D‖ ≤ C :=
    h _ (fowlerPowerPoint_mem p p ‖f‖ p f t ⟨le_rfl, le_rfl⟩ le_rfl)
  exact (D.le_opNorm _).trans (mul_le_mul hD (fowlerPowerDirection_norm_le t v)
    (norm_nonneg _) hC.le)

/-- The scalar derivative field lifted to a bounded continuous function. -/
def fowlerPowerAction (p : ℝ) (f : FowlerY) (hp : 3 < p) (v : ℝ × FowlerY) : FowlerY :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => fderiv ℝ fowlerScaledPower (fowlerPowerPoint p f t) (fowlerPowerDirection t v))
    (fowlerPowerAction_continuous p f hp v)
    (Classical.choose (fowlerPowerAction_bound p f hp) * ‖v‖)
    ((Classical.choose_spec (fowlerPowerAction_bound p f hp)).2 v)

/-- Evaluation of the lifted derivative action is its scalar expression. -/
theorem fowlerPowerAction_apply (p : ℝ) (f : FowlerY) (hp : 3 < p)
    (v : ℝ × FowlerY) (t : ℝ) :
    fowlerPowerAction p f hp v t =
      fderiv ℝ fowlerScaledPower (fowlerPowerPoint p f t) (fowlerPowerDirection t v) := rfl

/-- The derivative field is a bounded linear map of the exponent and function directions. -/
def fowlerPowerDerivativeOf (p : ℝ) (f : FowlerY) (hp : 3 < p) :
    (ℝ × FowlerY) →L[ℝ] FowlerY :=
  ({ toFun := fowlerPowerAction p f hp
     map_add' := fun v w => by
       apply BoundedContinuousFunction.ext
       intro t
       change fowlerPowerAction p f hp (v + w) t =
         fowlerPowerAction p f hp v t + fowlerPowerAction p f hp w t
       simp only [fowlerPowerAction_apply, map_add]
     map_smul' := fun c v => by
       apply BoundedContinuousFunction.ext
       intro t
       change fowlerPowerAction p f hp (c • v) t = c • fowlerPowerAction p f hp v t
       simp only [fowlerPowerAction_apply, map_smul] } :
      (ℝ × FowlerY) →ₗ[ℝ] FowlerY).mkContinuous
    (Classical.choose (fowlerPowerAction_bound p f hp)) (fun v => by
      change ‖fowlerPowerAction p f hp v‖ ≤ _
      apply (BoundedContinuousFunction.norm_le (mul_nonneg
        (Classical.choose_spec (fowlerPowerAction_bound p f hp)).1.le (norm_nonneg v))).mpr
      intro t
      rw [fowlerPowerAction_apply]
      exact (Classical.choose_spec (fowlerPowerAction_bound p f hp)).2 v t)

/-- The power derivative field, defined on the full product for use in differentiability lemmas. -/
def fowlerPowerDerivative (p : ℝ) (f : FowlerY) : (ℝ × FowlerY) →L[ℝ] FowlerY :=
  if hp : 3 < p then fowlerPowerDerivativeOf p f hp else 0

/-- Pointwise evaluation of the power derivative on its domain. -/
theorem fowlerPowerDerivative_apply (p : ℝ) (f : FowlerY) (hp : 3 < p)
    (v : ℝ × FowlerY) (t : ℝ) :
    fowlerPowerDerivative p f v t =
      fderiv ℝ fowlerScaledPower (fowlerPowerPoint p f t) (fowlerPowerDirection t v) := by
  simp only [fowlerPowerDerivative, dif_pos hp, fowlerPowerDerivativeOf,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, fowlerPowerAction_apply]

/-- The lifted derivative is Lipschitz on each bounded box in the product norm. -/
theorem fowlerPowerDerivative_lipschitz_box (a b R : ℝ) (ha : 3 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, ∀ f g : FowlerY,
      p ∈ Set.Icc a b → q ∈ Set.Icc a b → ‖f‖ ≤ R → ‖g‖ ≤ R →
      ‖fowlerPowerDerivative p f - fowlerPowerDerivative q g‖ ≤
        C * ‖(p, f) - (q, g)‖ := by
  obtain ⟨C, hC, hLip⟩ := fowlerScaledPower_derivative_lipschitz a b R ha
  refine ⟨C, hC, ?_⟩
  intro p q f g hp hq hf hg
  have hp' : 3 < p := ha.trans_le hp.1
  have hq' : 3 < q := ha.trans_le hq.1
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  change ‖fowlerPowerDerivative p f v t - fowlerPowerDerivative q g v t‖ ≤ _
  rw [fowlerPowerDerivative_apply p f hp', fowlerPowerDerivative_apply q g hq',
    ← sub_apply]
  let D := fderiv ℝ fowlerScaledPower (fowlerPowerPoint p f t) -
    fderiv ℝ fowlerScaledPower (fowlerPowerPoint q g t)
  have hD : ‖D‖ ≤ C * ‖(p, f) - (q, g)‖ := by
    have h := hLip _ (fowlerPowerPoint_mem a b R p f t hp hf)
      _ (fowlerPowerPoint_mem a b R q g t hq hg)
    rw [fowlerPowerPoint_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left (fowlerPowerDirection_norm_le t _) hC.le)
  exact (D.le_opNorm _).trans (mul_le_mul hD (fowlerPowerDirection_norm_le t v)
    (norm_nonneg _) (by positivity))

/-- The scalar quadratic Taylor estimate transfers uniformly to the function norm. -/
theorem fowlerPower_taylor_box (a b R : ℝ) (ha : 3 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, ∀ f g : FowlerY,
      p ∈ Set.Icc a b → q ∈ Set.Icc a b → ‖f‖ ≤ R → ‖g‖ ≤ R →
      ‖fowlerPower q g - fowlerPower p f -
        fowlerPowerDerivative p f ((q, g) - (p, f))‖ ≤
          C * ‖(q, g) - (p, f)‖ ^ 2 := by
  obtain ⟨C, hC, hLip⟩ := fowlerScaledPower_derivative_lipschitz a b R ha
  refine ⟨C, hC, ?_⟩
  intro p q f g hp hq hf hg
  have hp' : 3 < p := ha.trans_le hp.1
  have hq' : 3 < q := ha.trans_le hq.1
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  change ‖fowlerPower q g t - fowlerPower p f t -
    fowlerPowerDerivative p f ((q, g) - (p, f)) t‖ ≤ _
  rw [fowlerPower_eq_scaled p f hp', fowlerPower_eq_scaled q g hq',
    fowlerPowerDerivative_apply p f hp']
  rw [← fowlerPowerPoint_sub q p g f t]
  have h := fowlerScaledPower_taylor a b R C ha hC.le hLip
    (fowlerPowerPoint p f t) (fowlerPowerPoint q g t)
    (fowlerPowerPoint_mem a b R p f t hp hf) (fowlerPowerPoint_mem a b R q g t hq hg)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [fowlerPowerPoint_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (fowlerPowerDirection_norm_le t _) 2

/-- Every point above exponent three has a norm neighborhood contained in a bounded box. -/
theorem fowlerPower_local_box (z : ℝ × FowlerY) (hp : 3 < z.1) :
    ∃ a b R δ : ℝ, 3 < a ∧ 0 < δ ∧
      ∀ y : ℝ × FowlerY, ‖y - z‖ ≤ δ → y.1 ∈ Set.Icc a b ∧ ‖y.2‖ ≤ R := by
  let δ := min 1 ((z.1 - 3) / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ' : δ ≤ (z.1 - 3) / 2 := min_le_right _ _
  refine ⟨z.1 - δ, z.1 + δ, ‖z.2‖ + δ, δ, by linarith, hδ, ?_⟩
  intro y hy
  have h₁ : |y.1 - z.1| ≤ δ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (y - z)).trans hy
  have h₂ : ‖y.2 - z.2‖ ≤ δ := (norm_snd_le (y - z)).trans hy
  have h₃ := norm_add_le (y.2 - z.2) z.2
  rw [sub_add_cancel] at h₃
  obtain ⟨hl, hu⟩ := abs_le.mp h₁
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- The power map is Fréchet differentiable above exponent three. -/
theorem fowlerPower_hasFDerivAt (z : ℝ × FowlerY) (hp : 3 < z.1) :
    HasFDerivAt (fun y : ℝ × FowlerY => fowlerPower y.1 y.2)
      (fowlerPowerDerivative z.1 z.2) z := by
  obtain ⟨a, b, R, δ, ha, hδ, hbox⟩ := fowlerPower_local_box z hp
  obtain ⟨C, hC, hTaylor⟩ := fowlerPower_taylor_box a b R ha
  have hz := hbox z (by simp [hδ.le])
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds z (lt_min hδ (div_pos hc hC))] with y hy
  have hy' : ‖y - z‖ < min δ (c / C) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hybox := hbox y (hy'.le.trans (min_le_left _ _))
  have h := hTaylor z.1 y.1 z.2 y.2 hz.1 hybox.1 hz.2 hybox.2
  have hsmall : C * ‖y - z‖ ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (hy'.le.trans (min_le_right _ _))
  calc
    _ ≤ C * ‖y - z‖ ^ 2 := h
    _ = (C * ‖y - z‖) * ‖y - z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

/-- The derivative of the power map is continuous above exponent three. -/
theorem fowlerPowerDerivative_continuousAt (z : ℝ × FowlerY) (hp : 3 < z.1) :
    ContinuousAt (fun y : ℝ × FowlerY => fowlerPowerDerivative y.1 y.2) z := by
  let M : SeminormedAddCommGroup ((ℝ × FowlerY) →L[ℝ] FowlerY) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let : PseudoMetricSpace ((ℝ × FowlerY) →L[ℝ] FowlerY) := M.toPseudoMetricSpace
  refine (Metric.continuousAt_iff' (f := fun y : ℝ × FowlerY =>
    fowlerPowerDerivative y.1 y.2) (b := z)).mpr ?_
  intro ε hε
  obtain ⟨a, b, R, δ, ha, hδ, hbox⟩ := fowlerPower_local_box z hp
  obtain ⟨C, hC, hLip⟩ := fowlerPowerDerivative_lipschitz_box a b R ha
  have hz := hbox z (by simp [hδ.le])
  filter_upwards [Metric.ball_mem_nhds z (lt_min hδ (div_pos hε hC))] with y hy
  have hy' : ‖y - z‖ < min δ (ε / C) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hybox := hbox y (hy'.le.trans (min_le_left _ _))
  have he : dist (fowlerPowerDerivative y.1 y.2) (fowlerPowerDerivative z.1 z.2) =
      ‖fowlerPowerDerivative y.1 y.2 - fowlerPowerDerivative z.1 z.2‖ :=
    @dist_eq_norm _ M _ _
  rw [he]
  calc
    _ ≤ C * ‖y - z‖ := hLip y.1 z.1 y.2 z.2 hybox.1 hz.1 hybox.2 hz.2
    _ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ hC).mp (hy'.trans_le (min_le_right _ _))

/-- The joint exponent and function power map is C¹ on the exponent window. -/
theorem fowlerPower_contDiffOn :
    ContDiffOn ℝ 1 (fun z : ℝ × FowlerY => fowlerPower z.1 z.2)
      (fowlerWindow ×ˢ Set.univ) := by
  have ho : IsOpen (fowlerWindow ×ˢ (Set.univ : Set FowlerY)) :=
    isOpen_Ioo.prod isOpen_univ
  change ContDiffOn ℝ (0 + 1) _ _
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ho.uniqueDiffOn).mpr
    ⟨by simp, fun z => fowlerPowerDerivative z.1 z.2, ?_, ?_⟩
  · rw [contDiffOn_zero]
    intro z hz
    have hp : (9 / 2 : ℝ) < z.1 := hz.1.1
    exact (fowlerPowerDerivative_continuousAt z (by linarith)).continuousWithinAt
  · intro z hz
    have hp : (9 / 2 : ℝ) < z.1 := hz.1.1
    exact (fowlerPower_hasFDerivAt z (by linarith)).hasFDerivWithinAt

/-- Pointwise evaluation and decoding together form a bounded linear map of the input. -/
def fowlerPowerDecodeCLM (t : ℝ) : (ℝ × FowlerY) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ FowlerY).prod
    (Real.exp (-|t| / 3) •
      ((BoundedContinuousFunction.evalCLM ℝ t).comp (ContinuousLinearMap.snd ℝ ℝ FowlerY)))

/-- The evaluated power map has the scalar clipped-power derivative. -/
theorem fowlerPower_eval_hasFDerivAt (p : ℝ) (f : FowlerY) (hp : 3 < p) (t : ℝ) :
    HasFDerivAt (fun z : ℝ × FowlerY => fowlerPower z.1 z.2 t)
      (fowlerWeight t •
        (clippedLogPowerDerivative 0 (p, fowlerDecode f t)).comp (fowlerPowerDecodeCLM t))
      (p, f) := by
  let L := fowlerPowerDecodeCLM t
  have hL : HasFDerivAt (fun z : ℝ × FowlerY => (z.1, fowlerDecode z.2 t)) L (p, f) :=
    L.hasFDerivAt
  have h := ((clippedLogPower_hasFDerivAt 0 (p, fowlerDecode f t)
    (by change 1 < p; linarith)).comp (p, f) hL).const_mul (fowlerWeight t)
  apply h.congr_of_eventuallyEq
  have hn : ∀ᶠ z : ℝ × FowlerY in 𝓝 (p, f), 1 < z.1 :=
    continuousAt_fst.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hn] with z hz
  unfold fowlerPower
  rw [dif_pos hz.le]
  change fowlerWeight t * positivePower z.1 (fowlerDecode z.2 t) =
    fowlerWeight t * clippedLogPower 0 (z.1, fowlerDecode z.2 t)
  rw [clippedLogPower_zero_eq z.1 _ (by linarith)]

/-- The derivative of the power map includes exponent and function variations. -/
theorem fowlerPower_fderiv (p b : ℝ) (hp : p ∈ fowlerWindow)
    (f h : FowlerY) (t : ℝ) :
    fderiv ℝ (fun z : ℝ × FowlerY => fowlerPower z.1 z.2) (p, f) (b, h) t =
      fowlerWeight t *
        (b * positivePowerLog p (fowlerDecode f t) +
          p * positivePower (p - 1) (fowlerDecode f t) * fowlerDecode h t) := by
  have hp' : (9 / 2 : ℝ) < p := hp.1
  have hp3 : 3 < p := by linarith
  have hD := fowlerPower_hasFDerivAt (p, f) hp3
  let E : FowlerY →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ t
  have hE := E.hasFDerivAt.comp (p, f) hD
  have he := hE.unique (fowlerPower_eval_hasFDerivAt p f hp3 t)
  rw [hD.fderiv]
  have hv := congrArg (fun A : (ℝ × FowlerY) →L[ℝ] ℝ => A (b, h)) he
  change fowlerPowerDerivative p f (b, h) t =
    fowlerWeight t * (clippedLogPowerDerivative 0 (p, fowlerDecode f t) (b, fowlerDecode h t))
      at hv
  rw [hv]
  apply congrArg (fun r : ℝ => fowlerWeight t * r)
  change clippedLogPower 1 (p, fowlerDecode f t) * b +
    (p * clippedLogPower 0 (p - 1, fowlerDecode f t) +
      ((0 : ℕ) : ℝ) * clippedLogPower 0 (p - 1, fowlerDecode f t)) * fowlerDecode h t = _
  rw [clippedLogPower_one_eq,
    clippedLogPower_zero_eq (p - 1) _ (by linarith : 0 < p - 1)]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  ring

/-- The power derivative is Lipschitz on bounded functions and compact exponent intervals. -/
theorem fowlerPower_derivative_lipschitz (a b R : ℝ)
    (ha : 9 / 2 < a) (_hab : a ≤ b) (_hb : b < 11 / 2) (_hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b,
      ∀ f g : FowlerY, ‖f‖ ≤ R → ‖g‖ ≤ R →
      ‖fderiv ℝ (fun z : ℝ × FowlerY => fowlerPower z.1 z.2) (p, f) -
        fderiv ℝ (fun z : ℝ × FowlerY => fowlerPower z.1 z.2) (q, g)‖ ≤
        C * (|p - q| + ‖f - g‖) := by
  have ha' : 3 < a := by linarith
  obtain ⟨C, hC, hLip⟩ := fowlerPowerDerivative_lipschitz_box a b R ha'
  refine ⟨C, hC, ?_⟩
  intro p hp q hq f g hf hg
  rw [(fowlerPower_hasFDerivAt (p, f) (ha'.trans_le hp.1)).fderiv,
    (fowlerPower_hasFDerivAt (q, g) (ha'.trans_le hq.1)).fderiv]
  refine (hLip p q f g hp hq hf hg).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  change ‖(p - q, f - g)‖ ≤ _
  apply norm_prod_le_iff.mpr
  exact ⟨by rw [Real.norm_eq_abs]; exact le_add_of_nonneg_right (norm_nonneg _),
    le_add_of_nonneg_left (abs_nonneg _)⟩

/-- The Fowler equation residual in weighted coordinates. -/
def fowlerResidual (p : ℝ) (w : FowlerX) (ell : ℝ) : FowlerY :=
  -fowlerComponent w 2 + (alpha p - beta p) • fowlerComponent w 1 +
    (alpha p * beta p) • fowlerComponent w 0 -
    fowlerPower p (fowlerTranslation (ell, w))

/-- The residual with the phase that fixes radial dilation. -/
def fowlerSystem (p : ℝ) (z : FowlerX × ℝ) : FowlerY × ℝ :=
  (fowlerResidual p z.1 z.2, fowlerValue z.1 1 0)

/-- Each coordinate norm is bounded by the source norm. -/
theorem fowlerComponent_norm_le (w : FowlerX) (j : Fin 3) :
    ‖fowlerComponent w j‖ ≤ ‖w‖ := by
  change ‖w.1 j‖ ≤ ‖w.1‖
  exact PiLp.norm_apply_le w.1 j

/-- At the origin the exponential decoding factor is one. -/
theorem fowlerValue_zero_eq (w : FowlerX) (j : Fin 3) :
    fowlerValue w j 0 = fowlerComponent w j 0 := by
  change Real.exp (-|(0 : ℝ)| / 3) * fowlerComponent w j 0 = fowlerComponent w j 0
  rw [abs_zero, neg_zero, zero_div, Real.exp_zero, one_mul]

/-- First derivative evaluation at the phase point is bounded. -/
theorem fowler_phase_bound (w : FowlerX) : |fowlerValue w 1 0| ≤ ‖w‖ := by
  have h := BoundedContinuousFunction.norm_coe_le_norm (fowlerComponent w 1) (0 : ℝ)
  rw [Real.norm_eq_abs] at h
  rw [fowlerValue_zero_eq w 1]
  exact h.trans (fowlerComponent_norm_le w 1)

/-- The jet coordinate projections are bounded linear maps. -/
def fowlerComponentCLM (j : Fin 3) : FowlerX →L[ℝ] FowlerY :=
  ({ toFun := fun w => fowlerComponent w j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : FowlerX →ₗ[ℝ] FowlerY).mkContinuous 1
    (fun w => by
      change ‖fowlerComponent w j‖ ≤ 1 * ‖w‖
      rw [one_mul]
      exact fowlerComponent_norm_le w j)

/-- The phase evaluation is a bounded linear functional. -/
def fowlerPhaseCLM : FowlerX →L[ℝ] ℝ :=
  ({ toFun := fun w => fowlerComponent w 1 0
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : FowlerX →ₗ[ℝ] ℝ).mkContinuous 1
    (fun w => by
      change ‖fowlerComponent w 1 0‖ ≤ 1 * ‖w‖
      rw [Real.norm_eq_abs, ← fowlerValue_zero_eq, one_mul]
      exact fowler_phase_bound w)

/-- The bordered system is C¹ on the exponent window. -/
theorem fowlerSystem_contDiffOn :
    ContDiffOn ℝ 1 (fun z : ℝ × (FowlerX × ℝ) => fowlerSystem z.1 z.2)
      (fowlerWindow ×ˢ Set.univ) := by
  let S : Set (ℝ × (FowlerX × ℝ)) := fowlerWindow ×ˢ Set.univ
  have hp : ContDiffOn ℝ 1 (fun z : ℝ × (FowlerX × ℝ) => z.1) S :=
    contDiff_fst.contDiffOn
  have hw : ContDiff ℝ 1 (fun z : ℝ × (FowlerX × ℝ) => z.2.1) := by fun_prop
  have ha : ContDiffOn ℝ 1 (fun z : ℝ × (FowlerX × ℝ) => alpha z.1) S := by
    unfold alpha
    apply contDiffOn_const.div (hp.sub contDiffOn_const)
    intro z hz
    have hz' : (9 / 2 : ℝ) < z.1 := hz.1.1
    linarith
  have hb : ContDiffOn ℝ 1 (fun z : ℝ × (FowlerX × ℝ) => beta z.1) S :=
    contDiffOn_const.sub ha
  have hj (j : Fin 3) :
      ContDiffOn ℝ 1 (fun z : ℝ × (FowlerX × ℝ) => fowlerComponent z.2.1 j) S :=
    ((fowlerComponentCLM j).contDiff.comp hw).contDiffOn
  have hs : ContDiff ℝ 1 (fun z : ℝ × (FowlerX × ℝ) => (z.2.2, z.2.1)) := by
    fun_prop
  have ht : ContDiffOn ℝ 1
      (fun z : ℝ × (FowlerX × ℝ) => fowlerTranslation (z.2.2, z.2.1)) S :=
    (fowlerTranslation_contDiff.comp hs).contDiffOn
  have hpow : ContDiffOn ℝ 1
      (fun z : ℝ × (FowlerX × ℝ) =>
        fowlerPower z.1 (fowlerTranslation (z.2.2, z.2.1))) S :=
    fowlerPower_contDiffOn.comp (hp.prodMk ht) (fun z hz => ⟨hz.1, Set.mem_univ _⟩)
  have hphase : ContDiffOn ℝ 1
      (fun z : ℝ × (FowlerX × ℝ) => fowlerValue z.2.1 1 0) S := by
    simp_rw [fowlerValue_zero_eq]
    exact (fowlerPhaseCLM.contDiff.comp hw).contDiffOn
  exact ((((hj 2).neg.add ((ha.sub hb).smul (hj 1))).add
    ((ha.mul hb).smul (hj 0))).sub hpow).prodMk hphase

/-- The critical pulse is a zero of the bordered system. -/
theorem fowlerSystem_critical : fowlerSystem 5 (criticalPulse, 0) = 0 := by
  have hval : pulseValue criticalPulse = criticalPulseFun :=
    fowlerLiftX_value criticalPulseFun 10 criticalPulseFun_contDiff criticalPulseFun_bound
  have hsecond (t : ℝ) : fowlerValue criticalPulse 2 t =
      deriv (deriv criticalPulseFun) t := by
    rw [← pulseValue_second_deriv, hval]
  have ha : alpha 5 = 1 / 2 := by norm_num [alpha]
  have hb : beta 5 = 1 / 2 := by norm_num [beta, ha]
  have ht : fowlerDecode (fowlerTranslation (0, criticalPulse)) = criticalPulseFun := by
    change fowlerDecode (fowlerTranslate 0 (fowlerComponent criticalPulse 0)) = _
    unfold fowlerTranslate
    rw [fowler_liftY_decode]
    funext t
    rw [add_zero]
    exact congrFun hval t
  have hp : fowlerDecode (fowlerPower 5 (fowlerTranslation (0, criticalPulse))) =
      fun t => criticalPulseFun t ^ (5 : ℕ) := by
    unfold fowlerPower
    rw [dif_pos (by norm_num : (1 : ℝ) ≤ 5), fowler_liftY_decode]
    funext t
    rw [ht, positivePower, max_eq_left (fowler_critical_pos t).le]
    exact Real.rpow_ofNat _ 5
  change (fowlerResidual 5 criticalPulse 0, fowlerValue criticalPulse 1 0) = (0, 0)
  refine Prod.ext ?_ criticalPulse_phase
  apply fowler_decode_injective
  funext t
  have he := criticalPulse_equation t
  rw [← hsecond t, ← congrFun hp t, ← congrFun hval t] at he
  change -(Real.exp (-|t| / 3) * fowlerComponent criticalPulse 2 t) +
    1 / 4 * (Real.exp (-|t| / 3) * fowlerComponent criticalPulse 0 t) =
      Real.exp (-|t| / 3) * fowlerPower 5 (fowlerTranslation (0, criticalPulse)) t at he
  rw [fowler_decode_zero]
  unfold fowlerResidual
  rw [ha, hb, sub_self, zero_smul, add_zero]
  change Real.exp (-|t| / 3) * (-fowlerComponent criticalPulse 2 t +
    (1 / 2 * (1 / 2 : ℝ)) * fowlerComponent criticalPulse 0 t -
    fowlerPower 5 (fowlerTranslation (0, criticalPulse)) t) = 0
  linear_combination he

/-- The bordered system has a strict derivative at the critical pulse. -/
theorem fowlerSystem_hasStrictFDerivAt :
    HasStrictFDerivAt
      (fun z : ℝ × (FowlerX × ℝ) => fowlerSystem z.1 z.2)
      (fderiv ℝ (fun z : ℝ × (FowlerX × ℝ) => fowlerSystem z.1 z.2)
        (5, (criticalPulse, 0)))
      (5, (criticalPulse, 0)) := by
  have ho : IsOpen (fowlerWindow ×ˢ (Set.univ : Set (FowlerX × ℝ))) :=
    isOpen_Ioo.prod isOpen_univ
  have hmem : (5, (criticalPulse, (0 : ℝ))) ∈
      fowlerWindow ×ˢ (Set.univ : Set (FowlerX × ℝ)) := by
    norm_num [fowlerWindow]
  exact (fowlerSystem_contDiffOn.contDiffAt (ho.mem_nhds hmem)).hasStrictFDerivAt (by norm_num)

end QED.E109
end

end

section
-- source module QED.E109.FowlerInverse

/-!
# An explicit inverse of the bordered Fowler operator

A fundamental pair gives the range, kernel, and a bounded inverse with fixed phase. Bordering
by the dilation parameter removes the one-dimensional obstruction and produces the radial branch.
-/

set_option autoImplicit false

noncomputable section

open scoped BoundedContinuousFunction

open Filter MeasureTheory
open scoped Topology

namespace QED.E109

/-- The bounded potential in the critical linearized Fowler operator. -/
def criticalFowlerPotentialFun (t : ℝ) : ℝ :=
  15 / 4 * Real.cosh t ^ (-2 : ℝ)

/-- The hyperbolic cosine is bounded below by one. -/
theorem e109_cosh_ge_one (t : ℝ) : 1 ≤ Real.cosh t := by
  have h := Real.cosh_sq_sub_sinh_sq t
  have hp := Real.cosh_pos t
  by_contra! hn
  nlinarith [sq_nonneg (Real.sinh t), mul_pos (sub_pos.mpr hn) (by positivity :
    0 < 1 + Real.cosh t)]

/-- Powers of the hyperbolic cosine can be shifted by natural exponents. -/
theorem e109_cosh_shift (t a b : ℝ) (n : ℕ) (h : b = a + (n : ℝ)) :
    Real.cosh t ^ b = Real.cosh t ^ a * Real.cosh t ^ n := by
  rw [h, Real.rpow_add_natCast (Real.cosh_pos t).ne']

/-- Real powers of the strictly positive hyperbolic cosine are smooth. -/
theorem e109_cosh_power_contDiff (a : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ => Real.cosh t ^ a) :=
  Real.contDiff_cosh.rpow_const_of_ne fun t => (Real.cosh_pos t).ne'

/-- Derivative of a real power of the hyperbolic cosine. -/
theorem e109_cosh_power_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cosh x ^ a)
      (Real.sinh t * a * Real.cosh t ^ (a - 1)) t :=
  (Real.hasDerivAt_cosh t).rpow_const (Or.inl (Real.cosh_pos t).ne')

/-- The absolute value of the hyperbolic sine is bounded by the cosine. -/
theorem e109_abs_sinh_le_cosh (t : ℝ) : |Real.sinh t| ≤ Real.cosh t := by
  rw [abs_le]
  constructor
  · have h := Real.cosh_add_sinh t
    linarith [Real.exp_pos t]
  · have h := Real.cosh_sub_sinh t
    linarith [Real.exp_pos (-t)]

/-- Two elementary exponential comparisons for the hyperbolic cosine. -/
theorem e109_cosh_exp_bounds (t : ℝ) :
    Real.exp |t| / 2 ≤ Real.cosh t ∧ Real.cosh t ≤ Real.exp |t| := by
  rw [← Real.cosh_abs t, Real.cosh_eq]
  have he : Real.exp (-|t|) ≤ Real.exp |t| :=
    Real.exp_le_exp.mpr (by linarith [abs_nonneg t])
  constructor <;> linarith [Real.exp_pos (-|t|)]

/-- The inverse square-root power of the cosine has the required exponential decay. -/
theorem e109_cosh_half_decay (t : ℝ) :
    Real.cosh t ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * Real.exp (-|t| / 2) := by
  have h := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < Real.exp |t| / 2) (e109_cosh_exp_bounds t).1
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  refine h.trans_eq ?_
  rw [Real.div_rpow (by positivity) (by norm_num) _,
    ← Real.exp_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
  have he : |t| * (-(1 / 2 : ℝ)) = -|t| / 2 := by ring
  rw [div_inv_eq_mul, he, mul_comm]

/-- The square-root power of the cosine has the required exponential growth bound. -/
theorem e109_cosh_half_growth (t : ℝ) :
    Real.cosh t ^ (1 / 2 : ℝ) ≤ Real.exp (|t| / 2) := by
  have h := Real.rpow_le_rpow (Real.cosh_pos t).le (e109_cosh_exp_bounds t).2
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine h.trans_eq ?_
  rw [← Real.exp_mul]
  congr 1
  ring

/-- The inverse square of the cosine lies in the unit interval. -/
theorem e109_cosh_inverse_sq_bounds (t : ℝ) :
    0 ≤ Real.cosh t ^ (-2 : ℝ) ∧ Real.cosh t ^ (-2 : ℝ) ≤ 1 :=
  ⟨Real.rpow_nonneg (Real.cosh_pos t).le _,
    Real.rpow_le_one_of_one_le_of_nonpos (e109_cosh_ge_one t) (by norm_num)⟩

/-- The critical linearized potential is continuous. -/
theorem criticalFowlerPotential_continuous : Continuous criticalFowlerPotentialFun := by
  exact continuous_const.mul
    (Real.continuous_cosh.rpow_const fun t => Or.inl (Real.cosh_pos t).ne')

/-- The critical linearized potential has supremum bound fifteen quarters. -/
theorem criticalFowlerPotential_bound (t : ℝ) :
    ‖criticalFowlerPotentialFun t‖ ≤ 15 / 4 := by
  rw [criticalFowlerPotentialFun, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := (e109_cosh_inverse_sq_bounds t).2
  linarith

/-- The critical potential as a bounded continuous multiplier. -/
def criticalFowlerPotential : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup criticalFowlerPotentialFun
    criticalFowlerPotential_continuous (15 / 4) criticalFowlerPotential_bound

/-- The critical Fowler linearization between the weighted Banach spaces. -/
def criticalFowlerLinear (w : FowlerX) : FowlerY :=
  -fowlerComponent w 2 + (1 / 4 : ℝ) • fowlerComponent w 0 -
    criticalFowlerPotential * fowlerComponent w 0

/-- The critical differential expression on ordinary real functions. -/
def criticalFowlerODE (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv (deriv f) t + (1 / 4 - criticalFowlerPotentialFun t) * f t

/-- The decaying homogeneous solution of the critical Fowler equation. -/
def zetaFun (t : ℝ) : ℝ :=
  Real.sinh t * Real.cosh t ^ (-(3 / 2 : ℝ))

/-- The growing homogeneous solution of the critical Fowler equation. -/
def growingFun (t : ℝ) : ℝ :=
  (1 - Real.sinh t ^ 2) * Real.cosh t ^ (-(3 / 2 : ℝ))

/-- The decaying homogeneous solution is C². -/
theorem zetaFun_contDiff : ContDiff ℝ 2 zetaFun := by
  exact Real.contDiff_sinh.mul (e109_cosh_power_contDiff (-(3 / 2 : ℝ)))

/-- The growing fundamental solution is smooth. -/
theorem e109_growingFun_contDiff : ContDiff ℝ 2 growingFun := by
  unfold growingFun
  exact (contDiff_const.sub (Real.contDiff_sinh.pow 2)).mul
    (e109_cosh_power_contDiff (-(3 / 2 : ℝ)))

/-- First derivative of the decaying solution, written as a difference of two powers. -/
theorem e109_zeta_hasDerivAt (t : ℝ) :
    HasDerivAt zetaFun
      (-(1 / 2 : ℝ) * Real.cosh t ^ (-(1 / 2 : ℝ)) +
        3 / 2 * Real.cosh t ^ (-(5 / 2 : ℝ))) t := by
  have h := (Real.hasDerivAt_sinh t).mul (e109_cosh_power_hasDerivAt (-(3 / 2)) t)
  have he : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
  rw [he] at h
  apply h.congr_deriv
  rw [e109_cosh_shift t (-(5 / 2)) (-(3 / 2)) 1 (by norm_num),
    e109_cosh_shift t (-(5 / 2)) (-(1 / 2)) 2 (by norm_num)]
  simp only [pow_one]
  ring_nf
  rw [Real.sinh_sq t]
  ring

/-- The pointwise first derivative formula for the decaying solution. -/
theorem e109_zeta_deriv (t : ℝ) :
    deriv zetaFun t =
      -(1 / 2 : ℝ) * Real.cosh t ^ (-(1 / 2 : ℝ)) +
        3 / 2 * Real.cosh t ^ (-(5 / 2 : ℝ)) :=
  (e109_zeta_hasDerivAt t).deriv

/-- A useful equivalent expression for the growing solution. -/
theorem e109_growing_eq : growingFun =
    fun t : ℝ => 2 * Real.cosh t ^ (-(3 / 2 : ℝ)) - Real.cosh t ^ (1 / 2 : ℝ) := by
  funext t
  rw [growingFun, Real.sinh_sq t,
    e109_cosh_shift t (-(3 / 2)) (1 / 2) 2 (by norm_num)]
  ring

/-- First derivative of the growing solution. -/
theorem e109_growing_hasDerivAt (t : ℝ) :
    HasDerivAt growingFun
      (-3 * Real.sinh t * Real.cosh t ^ (-(5 / 2 : ℝ)) -
        1 / 2 * Real.sinh t * Real.cosh t ^ (-(1 / 2 : ℝ))) t := by
  rw [e109_growing_eq]
  have h := ((e109_cosh_power_hasDerivAt (-(3 / 2)) t).const_mul 2).sub
    (e109_cosh_power_hasDerivAt (1 / 2) t)
  have h₁ : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
  have h₂ : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  exact h.congr_deriv (by
    rw [h₁, h₂]
    ring)

/-- The pointwise first derivative formula for the growing solution. -/
theorem e109_growing_deriv (t : ℝ) :
    deriv growingFun t =
      -3 * Real.sinh t * Real.cosh t ^ (-(5 / 2 : ℝ)) -
        1 / 2 * Real.sinh t * Real.cosh t ^ (-(1 / 2 : ℝ)) :=
  (e109_growing_hasDerivAt t).deriv

/-- Second derivative of the decaying solution. -/
theorem e109_zeta_second (t : ℝ) :
    deriv (deriv zetaFun) t =
      1 / 4 * Real.sinh t * Real.cosh t ^ (-(3 / 2 : ℝ)) -
        15 / 4 * Real.sinh t * Real.cosh t ^ (-(7 / 2 : ℝ)) := by
  rw [funext e109_zeta_deriv]
  have h := ((e109_cosh_power_hasDerivAt (-(1 / 2)) t).const_mul (-(1 / 2))).add
    ((e109_cosh_power_hasDerivAt (-(5 / 2)) t).const_mul (3 / 2))
  have h₁ : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  have h₂ : -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) := by norm_num
  have hd := h.deriv
  change deriv (fun x : ℝ =>
    -(1 / 2 : ℝ) * Real.cosh x ^ (-(1 / 2 : ℝ)) +
      3 / 2 * Real.cosh x ^ (-(5 / 2 : ℝ))) t = _ at hd
  rw [hd, h₁, h₂]
  ring

/-- Second derivative of the growing solution in a common set of powers. -/
theorem e109_growing_second (t : ℝ) :
    deriv (deriv growingFun) t =
      -3 * (Real.cosh t * Real.cosh t ^ (-(5 / 2 : ℝ)) +
        Real.sinh t * (Real.sinh t * (-(5 / 2 : ℝ)) * Real.cosh t ^ (-(7 / 2 : ℝ)))) -
      1 / 2 * (Real.cosh t * Real.cosh t ^ (-(1 / 2 : ℝ)) +
        Real.sinh t * (Real.sinh t * (-(1 / 2 : ℝ)) * Real.cosh t ^ (-(3 / 2 : ℝ)))) := by
  rw [funext e109_growing_deriv]
  have h₁ := (Real.hasDerivAt_sinh t).mul (e109_cosh_power_hasDerivAt (-(5 / 2)) t)
  have h₂ := (Real.hasDerivAt_sinh t).mul (e109_cosh_power_hasDerivAt (-(1 / 2)) t)
  have h := (h₁.const_mul (-3)).sub (h₂.const_mul (1 / 2))
  have he : (fun x : ℝ =>
      -3 * Real.sinh x * Real.cosh x ^ (-(5 / 2 : ℝ)) -
        1 / 2 * Real.sinh x * Real.cosh x ^ (-(1 / 2 : ℝ))) =
      (fun x : ℝ => -3 * (Real.sinh x * Real.cosh x ^ (-(5 / 2 : ℝ))) -
        1 / 2 * (Real.sinh x * Real.cosh x ^ (-(1 / 2 : ℝ)))) := by
    funext x
    ring
  have h₃ : -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) := by norm_num
  have h₄ : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  have hd := h.deriv
  change deriv (fun x : ℝ =>
    -3 * (Real.sinh x * Real.cosh x ^ (-(5 / 2 : ℝ))) -
      1 / 2 * (Real.sinh x * Real.cosh x ^ (-(1 / 2 : ℝ)))) t = _ at hd
  rw [he, hd, h₃, h₄]

/-- The decaying solution satisfies the homogeneous critical equation. -/
theorem e109_zeta_ode (t : ℝ) : criticalFowlerODE zetaFun t = 0 := by
  unfold criticalFowlerODE
  rw [e109_zeta_second]
  unfold criticalFowlerPotentialFun zetaFun
  have h : Real.cosh t ^ (-2 : ℝ) * Real.cosh t ^ (-(3 / 2 : ℝ)) =
      Real.cosh t ^ (-(7 / 2 : ℝ)) := by
    rw [← Real.rpow_add (Real.cosh_pos t)]
    congr 1
    ring
  calc
    _ = 15 / 4 * Real.sinh t *
        (Real.cosh t ^ (-(7 / 2 : ℝ)) -
          Real.cosh t ^ (-2 : ℝ) * Real.cosh t ^ (-(3 / 2 : ℝ))) := by ring
    _ = 0 := by rw [h]; ring

/-- The growing solution satisfies the homogeneous critical equation. -/
theorem e109_growing_ode (t : ℝ) : criticalFowlerODE growingFun t = 0 := by
  unfold criticalFowlerODE
  rw [e109_growing_second]
  unfold criticalFowlerPotentialFun growingFun
  have h : Real.cosh t ^ (-2 : ℝ) * Real.cosh t ^ (-(3 / 2 : ℝ)) =
      Real.cosh t ^ (-(7 / 2 : ℝ)) := by
    rw [← Real.rpow_add (Real.cosh_pos t)]
    congr 1
    ring
  calc
    _ = -(-3 * (Real.cosh t * Real.cosh t ^ (-(5 / 2 : ℝ)) +
          Real.sinh t * (Real.sinh t * (-(5 / 2 : ℝ)) * Real.cosh t ^ (-(7 / 2 : ℝ)))) -
        1 / 2 * (Real.cosh t * Real.cosh t ^ (-(1 / 2 : ℝ)) +
          Real.sinh t * (Real.sinh t * (-(1 / 2 : ℝ)) * Real.cosh t ^ (-(3 / 2 : ℝ))))) +
        1 / 4 * (1 - Real.sinh t ^ 2) * Real.cosh t ^ (-(3 / 2 : ℝ)) -
        15 / 4 * (1 - Real.sinh t ^ 2) *
          (Real.cosh t ^ (-2 : ℝ) * Real.cosh t ^ (-(3 / 2 : ℝ))) := by ring
    _ = 0 := by
      rw [h, e109_cosh_shift t (-(7 / 2)) (-(5 / 2)) 1 (by norm_num),
        e109_cosh_shift t (-(7 / 2)) (-(3 / 2)) 2 (by norm_num),
        e109_cosh_shift t (-(7 / 2)) (-(1 / 2)) 3 (by norm_num)]
      simp only [pow_one]
      ring_nf
      rw [Real.sinh_sq t]
      ring

/-- The first two decaying levels are bounded by the inverse square-root cosine. -/
theorem e109_zeta_half_bounds (t : ℝ) :
    |zetaFun t| ≤ Real.cosh t ^ (-(1 / 2 : ℝ)) ∧
      |deriv zetaFun t| ≤ Real.cosh t ^ (-(1 / 2 : ℝ)) := by
  constructor
  · have hc : 0 ≤ Real.cosh t ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_nonneg (Real.cosh_pos t).le _
    rw [zetaFun, abs_mul, abs_of_nonneg hc,
      e109_cosh_shift t (-(3 / 2)) (-(1 / 2)) 1 (by norm_num), pow_one]
    rw [mul_comm (Real.cosh t ^ (-(3 / 2 : ℝ))) (Real.cosh t)]
    exact mul_le_mul_of_nonneg_right (e109_abs_sinh_le_cosh t) hc
  · have he : Real.cosh t ^ (-(5 / 2 : ℝ)) =
        Real.cosh t ^ (-(1 / 2 : ℝ)) * Real.cosh t ^ (-2 : ℝ) := by
      rw [← Real.rpow_add (Real.cosh_pos t)]
      congr 1
      ring
    have he' : deriv zetaFun t = Real.cosh t ^ (-(1 / 2 : ℝ)) *
        (-(1 / 2 : ℝ) + 3 / 2 * Real.cosh t ^ (-2 : ℝ)) := by
      rw [e109_zeta_deriv, he]
      ring
    rw [he', abs_mul, abs_of_nonneg (by positivity)]
    have hb : |-(1 / 2 : ℝ) + 3 / 2 * Real.cosh t ^ (-2 : ℝ)| ≤ 1 := by
      obtain ⟨h₀, h₁⟩ := e109_cosh_inverse_sq_bounds t
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_of_le_one_right (by positivity) hb

/-- The zero-order coefficient of the critical operator has absolute value at most seven halves. -/
theorem e109_critical_coefficient_bound (t : ℝ) :
    |1 / 4 - criticalFowlerPotentialFun t| ≤ 7 / 2 := by
  obtain ⟨h₀, h₁⟩ := e109_cosh_inverse_sq_bounds t
  unfold criticalFowlerPotentialFun
  rw [abs_le]
  constructor <;> linarith

/-- The weight times the half-rate exponential is bounded by one. -/
theorem e109_weight_half_bound (t : ℝ) :
    fowlerWeight t * Real.exp (-|t| / 2) ≤ 1 := by
  unfold fowlerWeight
  rw [← Real.exp_add, Real.exp_le_one_iff]
  linarith [abs_nonneg t]

/-- The three unweighted derivative levels of the decaying pulse obey a common decay bound. -/
theorem e109_zeta_weight_bounds (t : ℝ) :
    fowlerWeight t * |zetaFun t| ≤ 2 ∧ fowlerWeight t * |deriv zetaFun t| ≤ 2 := by
  have h : fowlerWeight t * (Real.sqrt 2 * Real.exp (-|t| / 2)) ≤ 2 := by
    have hs : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    calc
      _ = Real.sqrt 2 * (fowlerWeight t * Real.exp (-|t| / 2)) := by ring
      _ ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left
        (e109_weight_half_bound t) (Real.sqrt_nonneg 2)
      _ ≤ 2 := by linarith
  have hw : 0 ≤ fowlerWeight t := by unfold fowlerWeight; positivity
  exact ⟨(mul_le_mul_of_nonneg_left ((e109_zeta_half_bounds t).1.trans
      (e109_cosh_half_decay t)) hw).trans h,
    (mul_le_mul_of_nonneg_left ((e109_zeta_half_bounds t).2.trans
      (e109_cosh_half_decay t)) hw).trans h⟩

/-- A common exponential bound for the first three decaying homogeneous derivative levels. -/
theorem zetaFun_bound (j : Fin 3) (t : ℝ) :
    fowlerWeight t * |fowlerRawDerivative j zetaFun t| ≤ 10 := by
  obtain ⟨h₀, h₁⟩ := e109_zeta_weight_bounds t
  have hode := e109_zeta_ode t
  unfold criticalFowlerODE at hode
  have h₂ : deriv (deriv zetaFun) t =
      (1 / 4 - criticalFowlerPotentialFun t) * zetaFun t := by linarith
  fin_cases j
  · change fowlerWeight t * |zetaFun t| ≤ 10
    linarith
  · change fowlerWeight t * |deriv zetaFun t| ≤ 10
    linarith
  · change fowlerWeight t * |deriv (deriv zetaFun) t| ≤ 10
    rw [h₂, abs_mul]
    calc
      _ = |1 / 4 - criticalFowlerPotentialFun t| * (fowlerWeight t * |zetaFun t|) := by ring
      _ ≤ (7 / 2 : ℝ) * 2 := mul_le_mul (e109_critical_coefficient_bound t) h₀
        (mul_nonneg (Real.exp_pos (|t| / 3)).le (abs_nonneg _)) (by norm_num)
      _ ≤ 10 := by norm_num

/-- The decaying homogeneous solution as a weighted source element. -/
def criticalZeta : FowlerX := fowlerLiftX zetaFun 10 zetaFun_contDiff zetaFun_bound

/-- Both explicit fundamental solutions solve the homogeneous critical equation. -/
theorem critical_fundamental_equations (t : ℝ) :
    criticalFowlerODE zetaFun t = 0 ∧ criticalFowlerODE growingFun t = 0 := by
  exact ⟨e109_zeta_ode t, e109_growing_ode t⟩

/-- The fundamental pair has unit Wronskian. -/
theorem critical_fundamental_wronskian (t : ℝ) :
    growingFun t * deriv zetaFun t - deriv growingFun t * zetaFun t = 1 := by
  rw [e109_zeta_deriv, e109_growing_deriv]
  unfold growingFun zetaFun
  rw [e109_cosh_shift t (-(5 / 2)) (-(3 / 2)) 1 (by norm_num),
    e109_cosh_shift t (-(5 / 2)) (-(1 / 2)) 2 (by norm_num)]
  simp only [pow_one]
  calc
    _ = Real.cosh t ^ 5 * (Real.cosh t ^ (-(5 / 2 : ℝ))) ^ 2 := by
      ring_nf
      rw [Real.sinh_sq t]
      ring
    _ = 1 := by
      have he : -(5 / 2 : ℝ) * (2 : ℝ) = -(5 : ℝ) := by norm_num
      have hs : (Real.cosh t ^ (-(5 / 2 : ℝ))) ^ (2 : ℕ) =
          Real.cosh t ^ (-(5 : ℝ)) := by
        simpa only [Nat.cast_ofNat, he] using
          (Real.rpow_mul_natCast (Real.cosh_pos t).le (-(5 / 2)) 2).symm
      have h5 : Real.cosh t ^ (5 : ℝ) = Real.cosh t ^ (5 : ℕ) :=
        Real.rpow_ofNat _ 5
      rw [hs, Real.rpow_neg (Real.cosh_pos t).le, h5]
      exact mul_inv_cancel₀ (pow_ne_zero _ (Real.cosh_pos t).ne')

/-- Initial values of the normalized fundamental pair. -/
theorem critical_fundamental_initial :
    zetaFun 0 = 0 ∧ deriv zetaFun 0 = 1 ∧
      growingFun 0 = 1 ∧ deriv growingFun 0 = 0 := by
  norm_num [zetaFun, growingFun, e109_zeta_deriv, e109_growing_deriv]

/-- Exponential bounds for the fundamental pair and its first derivatives. -/
theorem critical_fundamental_bounds (t : ℝ) :
    |zetaFun t| ≤ Real.sqrt 2 * Real.exp (-|t| / 2) ∧
      |deriv zetaFun t| ≤ Real.sqrt 2 * Real.exp (-|t| / 2) ∧
      |growingFun t| ≤ Real.exp (|t| / 2) ∧
      |deriv growingFun t| ≤ 7 / 2 * Real.exp (|t| / 2) := by
  have hc := e109_cosh_ge_one t
  have hζ := e109_zeta_half_bounds t
  have hdec := e109_cosh_half_decay t
  have hgrow := e109_cosh_half_growth t
  refine ⟨hζ.1.trans hdec, hζ.2.trans hdec, ?_, ?_⟩
  · have he : growingFun t = Real.cosh t ^ (1 / 2 : ℝ) *
        (2 * Real.cosh t ^ (-2 : ℝ) - 1) := by
      rw [e109_growing_eq]
      have hh : Real.cosh t ^ (1 / 2 : ℝ) * Real.cosh t ^ (-2 : ℝ) =
          Real.cosh t ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add (Real.cosh_pos t)]
        congr 1
        ring
      calc
        _ = 2 * (Real.cosh t ^ (1 / 2 : ℝ) * Real.cosh t ^ (-2 : ℝ)) -
              Real.cosh t ^ (1 / 2 : ℝ) := by rw [hh]
        _ = _ := by ring
    rw [he, abs_mul, abs_of_nonneg (by positivity)]
    have hh : |2 * Real.cosh t ^ (-2 : ℝ) - 1| ≤ 1 := by
      obtain ⟨h₀, h₁⟩ := e109_cosh_inverse_sq_bounds t
      rw [abs_le]
      constructor <;> linarith
    exact (mul_le_of_le_one_right (by positivity) hh).trans hgrow
  · have h₁ : Real.cosh t ^ (-(3 / 2 : ℝ)) ≤ Real.cosh t ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
    rw [e109_growing_deriv]
    calc
      _ ≤ |-3 * Real.sinh t * Real.cosh t ^ (-(5 / 2 : ℝ))| +
          |1 / 2 * Real.sinh t * Real.cosh t ^ (-(1 / 2 : ℝ))| := abs_sub _ _
      _ = 3 * |Real.sinh t| * Real.cosh t ^ (-(5 / 2 : ℝ)) +
          1 / 2 * |Real.sinh t| * Real.cosh t ^ (-(1 / 2 : ℝ)) := by
        simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos t).le _)]
        norm_num
      _ ≤ 3 * Real.cosh t * Real.cosh t ^ (-(5 / 2 : ℝ)) +
          1 / 2 * Real.cosh t * Real.cosh t ^ (-(1 / 2 : ℝ)) := by
        gcongr <;> exact e109_abs_sinh_le_cosh t
      _ = 3 * Real.cosh t ^ (-(3 / 2 : ℝ)) + 1 / 2 * Real.cosh t ^ (1 / 2 : ℝ) := by
        rw [e109_cosh_shift t (-(5 / 2)) (-(3 / 2)) 1 (by norm_num),
          e109_cosh_shift t (-(1 / 2)) (1 / 2) 1 (by norm_num)]
        simp only [pow_one]
        ring
      _ ≤ 7 / 2 * Real.cosh t ^ (1 / 2 : ℝ) := by linarith
      _ ≤ 7 / 2 * Real.exp (|t| / 2) := by gcongr

/-- The scalar compatibility functional for the critical range. -/
def fowlerCompatibility (f : FowlerY) : ℝ :=
  ∫ t, fowlerDecode f t * zetaFun t

/-- An exponentially decaying even majorant is absolutely integrable. -/
theorem e109_exp_abs_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    change t ≤ (0 : ℝ) at ht
    change Real.exp (a * t) = Real.exp (-a * |t|)
    rw [abs_of_nonpos ht, neg_mul_neg]
  · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    change (0 : ℝ) < t at ht
    change Real.exp (-a * t) = Real.exp (-a * |t|)
    rw [abs_of_pos ht]

/-- Evaluation of the even exponential majorant. -/
theorem e109_exp_abs_integral (a : ℝ) (ha : 0 < a) :
    (∫ t : ℝ, Real.exp (-a * |t|)) = 2 / a := by
  have hi := e109_exp_abs_integrable a ha
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hi.integrableOn hi.integrableOn]
  rw [setIntegral_congr_fun measurableSet_Iic
    (g := fun t : ℝ => Real.exp (a * t)) (by
      intro t ht
      change t ≤ (0 : ℝ) at ht
      change Real.exp (-a * |t|) = Real.exp (a * t)
      rw [abs_of_nonpos ht, neg_mul_neg])]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun t : ℝ => Real.exp (-a * t)) (by
      intro t ht
      change (0 : ℝ) < t at ht
      change Real.exp (-a * |t|) = Real.exp (-a * t)
      rw [abs_of_pos ht])]
  rw [integral_exp_mul_Iic ha 0, integral_exp_mul_Ioi (neg_neg_of_pos ha) 0]
  simp
  ring

/-- The physical target function is bounded by the weighted norm times the inverse weight. -/
theorem e109_decode_bound (f : FowlerY) (t : ℝ) :
    |fowlerDecode f t| ≤ Real.exp (-|t| / 3) * ‖f‖ := by
  rw [fowlerDecode, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm f t)
    (Real.exp_pos _).le

/-- A target function paired with a half-rate function is dominated by a five-sixths rate. -/
theorem e109_pair_majorant (f : FowlerY) (g : ℝ → ℝ)
    (hb : ∀ t, |g t| ≤ Real.sqrt 2 * Real.exp (-|t| / 2)) (t : ℝ) :
    |fowlerDecode f t * g t| ≤
      (Real.sqrt 2 * ‖f‖) * Real.exp (-(5 / 6 : ℝ) * |t|) := by
  rw [abs_mul]
  calc
    _ ≤ (Real.exp (-|t| / 3) * ‖f‖) * (Real.sqrt 2 * Real.exp (-|t| / 2)) :=
      mul_le_mul (e109_decode_bound f t) (hb t) (abs_nonneg _) (by positivity)
    _ = (Real.sqrt 2 * ‖f‖) * (Real.exp (-|t| / 3) * Real.exp (-|t| / 2)) := by ring
    _ = _ := by
      have he : -|t| / 3 + -|t| / 2 = -(5 / 6 : ℝ) * |t| := by ring
      rw [← Real.exp_add, he]

/-- Absolute integrability of the pairings used in the Wronskian argument. -/
theorem e109_pair_integrable (f : FowlerY) (g : ℝ → ℝ) (hg : Continuous g)
    (hb : ∀ t, |g t| ≤ Real.sqrt 2 * Real.exp (-|t| / 2)) :
    Integrable (fun t => fowlerDecode f t * g t) := by
  refine ((e109_exp_abs_integrable (5 / 6) (by norm_num)).const_mul
    (Real.sqrt 2 * ‖f‖)).mono' ((fowlerDecode_continuous f).mul hg).aestronglyMeasurable ?_
  filter_upwards [] with t
  exact e109_pair_majorant f g hb t

/-- Lifting into the target space and decoding cancel exactly. -/
theorem e109_decode_liftY (g : ℝ → ℝ) (C : ℝ) (hc : Continuous g)
    (hb : ∀ t, fowlerWeight t * |g t| ≤ C) :
    fowlerDecode (fowlerLiftY g C hc hb) = g := by
  funext t
  change Real.exp (-|t| / 3) * (Real.exp (|t| / 3) * g t) = g t
  have he : -|t| / 3 + |t| / 3 = 0 := by ring
  rw [← mul_assoc, ← Real.exp_add, he, Real.exp_zero, one_mul]

/-- Each derivative level of a lifted jet decodes to the corresponding raw derivative. -/
theorem e109_liftX_component (g : ℝ → ℝ) (C : ℝ) (hc : ContDiff ℝ 2 g)
    (hb : ∀ j t, fowlerWeight t * |fowlerRawDerivative j g t| ≤ C) (j : Fin 3) :
    fowlerValue (fowlerLiftX g C hc hb) j = fowlerRawDerivative j g := by
  change fowlerDecode (fowlerLiftY (fowlerRawDerivative j g) C
    (fowlerRawDerivative_continuous g hc j) (hb j)) = fowlerRawDerivative j g
  exact e109_decode_liftY (fowlerRawDerivative j g) C
    (fowlerRawDerivative_continuous g hc j) (hb j)

/-- The physical target representation is injective. -/
theorem e109_decode_injective : Function.Injective fowlerDecode := by
  intro f g h
  apply BoundedContinuousFunction.ext
  intro t
  have ht := congrFun h t
  change Real.exp (-|t| / 3) * f t = Real.exp (-|t| / 3) * g t at ht
  exact mul_left_cancel₀ (Real.exp_pos _).ne' ht

/-- Decoding commutes with addition and scalar multiplication. -/
theorem e109_decode_add_smul (f g : FowlerY) (c t : ℝ) :
    fowlerDecode (f + c • g) t = fowlerDecode f t + c * fowlerDecode g t := by
  change Real.exp (-|t| / 3) * (f t + c * g t) =
    Real.exp (-|t| / 3) * f t + c * (Real.exp (-|t| / 3) * g t)
  ring

/-- The physical interpretation of the bounded critical operator. -/
theorem e109_criticalLinear_decode (w : FowlerX) (t : ℝ) :
    fowlerDecode (criticalFowlerLinear w) t = criticalFowlerODE (pulseValue w) t := by
  rw [criticalFowlerODE, pulseValue_second_deriv]
  change Real.exp (-|t| / 3) * (-(fowlerComponent w 2) t +
    1 / 4 * (fowlerComponent w 0) t -
      criticalFowlerPotentialFun t * (fowlerComponent w 0) t) =
    -(Real.exp (-|t| / 3) * (fowlerComponent w 2) t) +
      (1 / 4 - criticalFowlerPotentialFun t) *
        (Real.exp (-|t| / 3) * (fowlerComponent w 0) t)
  ring

/-- The physical source representation is injective by the derivative graph relations. -/
theorem e109_pulseValue_injective : Function.Injective pulseValue := by
  intro w v h
  apply Subtype.ext
  apply PiLp.ext
  intro j
  apply e109_decode_injective
  fin_cases j
  · exact h
  · funext t
    change fowlerValue w 1 t = fowlerValue v 1 t
    rw [← pulseValue_deriv, ← pulseValue_deriv, h]
  · funext t
    change fowlerValue w 2 t = fowlerValue v 2 t
    rw [← pulseValue_second_deriv, ← pulseValue_second_deriv, h]

/-- The physical source representation commutes with scaling. -/
theorem e109_pulseValue_smul (c : ℝ) (w : FowlerX) :
    pulseValue (c • w) = fun t => c * pulseValue w t := by
  funext t
  change Real.exp (-|t| / 3) * (c * (fowlerComponent w 0) t) =
    c * (Real.exp (-|t| / 3) * (fowlerComponent w 0) t)
  ring

/-- The compatibility pairing is absolutely integrable. -/
theorem fowlerCompatibility_integrable (f : FowlerY) :
    Integrable (fun t => fowlerDecode f t * zetaFun t) := by
  exact e109_pair_integrable f zetaFun zetaFun_contDiff.continuous
    (fun t => (critical_fundamental_bounds t).1)

/-- The compatibility functional has the explicit exponential integral bound. -/
theorem fowlerCompatibility_bound (f : FowlerY) :
    |fowlerCompatibility f| ≤ 12 * Real.sqrt 2 / 5 * ‖f‖ := by
  unfold fowlerCompatibility
  have hi := fowlerCompatibility_integrable f
  have hm := (e109_exp_abs_integrable (5 / 6) (by norm_num)).const_mul (Real.sqrt 2 * ‖f‖)
  calc
    _ ≤ ∫ t : ℝ, ‖fowlerDecode f t * zetaFun t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (Real.sqrt 2 * ‖f‖) * Real.exp (-(5 / 6 : ℝ) * |t|) := by
      apply integral_mono hi.norm hm
      intro t
      exact e109_pair_majorant f zetaFun (fun r => (critical_fundamental_bounds r).1) t
    _ = _ := by
      rw [integral_const_mul, e109_exp_abs_integral (5 / 6) (by norm_num)]
      ring

/-- The variation-of-constants inverse with derivative zero at the origin. -/
def fowlerRangeInverseFun (f : FowlerY) (t : ℝ) : ℝ :=
  -growingFun t * (∫ r in Set.Ioi t, zetaFun r * fowlerDecode f r) -
    zetaFun t * (∫ r in (0 : ℝ)..t, growingFun r * fowlerDecode f r)

/-- The first variation-of-constants coefficient. -/
def e109_rangeA (f : FowlerY) (t : ℝ) : ℝ :=
  -(∫ r in Set.Ioi t, zetaFun r * fowlerDecode f r)

/-- The second variation-of-constants coefficient. -/
def e109_rangeC (f : FowlerY) (t : ℝ) : ℝ :=
  -(∫ r in (0 : ℝ)..t, growingFun r * fowlerDecode f r)

/-- The explicit inverse expressed in terms of its two scalar coefficients. -/
theorem e109_range_fun_eq (f : FowlerY) :
    fowlerRangeInverseFun f = fun t => growingFun t * e109_rangeA f t +
      zetaFun t * e109_rangeC f t := by
  funext t
  unfold fowlerRangeInverseFun e109_rangeA e109_rangeC
  ring

/-- Differentiating the tail integral uses absolute integrability at both endpoints. -/
theorem e109_rangeA_hasDerivAt (f : FowlerY) (t : ℝ) :
    HasDerivAt (e109_rangeA f) (zetaFun t * fowlerDecode f t) t := by
  let g : ℝ → ℝ := fun r => zetaFun r * fowlerDecode f r
  have hi : Integrable g := by
    simpa only [g, mul_comm] using fowlerCompatibility_integrable f
  have hc : Continuous g := zetaFun_contDiff.continuous.mul (fowlerDecode_continuous f)
  have he : e109_rangeA f = fun u =>
      (∫ r in (0 : ℝ)..u, g r) - ∫ r in Set.Ioi 0, g r := by
    funext u
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := (0 : ℝ)) (b := u)
      hi.integrableOn hi.integrableOn
    change -(∫ r in Set.Ioi u, g r) =
      (∫ r in (0 : ℝ)..u, g r) - ∫ r in Set.Ioi 0, g r
    linarith
  rw [he]
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.sub_const _

/-- Differentiating the finite interval integral uses continuity of its source. -/
theorem e109_rangeC_hasDerivAt (f : FowlerY) (t : ℝ) :
    HasDerivAt (e109_rangeC f) (-(growingFun t * fowlerDecode f t)) t := by
  have hc : Continuous (fun r => growingFun r * fowlerDecode f r) :=
    e109_growingFun_contDiff.continuous.mul (fowlerDecode_continuous f)
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.neg

/-- First derivative of the inverse: the two terms containing the forcing cancel. -/
theorem e109_range_hasDerivAt (f : FowlerY) (t : ℝ) :
    HasDerivAt (fowlerRangeInverseFun f)
      (deriv growingFun t * e109_rangeA f t + deriv zetaFun t * e109_rangeC f t) t := by
  rw [e109_range_fun_eq]
  have hy := (e109_growingFun_contDiff.differentiable (by norm_num) t).hasDerivAt
  have hz := (zetaFun_contDiff.differentiable (by norm_num) t).hasDerivAt
  exact ((hy.mul (e109_rangeA_hasDerivAt f t)).add
    (hz.mul (e109_rangeC_hasDerivAt f t))).congr_deriv (by ring)

/-- The second derivative of the inverse is given by the inhomogeneous equation. -/
theorem e109_range_second_hasDerivAt (f : FowlerY) (t : ℝ) :
    HasDerivAt (deriv (fowlerRangeInverseFun f))
      ((1 / 4 - criticalFowlerPotentialFun t) * fowlerRangeInverseFun f t -
        fowlerDecode f t) t := by
  rw [deriv_eq (e109_range_hasDerivAt f)]
  have hy := (e109_growingFun_contDiff.differentiable_deriv_two t).hasDerivAt
  have hz := (zetaFun_contDiff.differentiable_deriv_two t).hasDerivAt
  have hy' := (critical_fundamental_equations t).2
  have hz' := (critical_fundamental_equations t).1
  unfold criticalFowlerODE at hy' hz'
  have hey : deriv (deriv growingFun) t =
      (1 / 4 - criticalFowlerPotentialFun t) * growingFun t := by linarith
  have hez : deriv (deriv zetaFun) t =
      (1 / 4 - criticalFowlerPotentialFun t) * zetaFun t := by linarith
  rw [hey] at hy
  rw [hez] at hz
  apply ((hy.mul (e109_rangeA_hasDerivAt f t)).add
    (hz.mul (e109_rangeC_hasDerivAt f t))).congr_deriv
  rw [e109_range_fun_eq]
  have hw := critical_fundamental_wronskian t
  linear_combination -(fowlerDecode f t) * hw

/-- The compatible variation-of-constants inverse is C². -/
theorem fowlerRangeInverse_contDiff (f : FowlerY) (_hf : fowlerCompatibility f = 0) :
    ContDiff ℝ 2 (fowlerRangeInverseFun f) := by
  change ContDiff ℝ (1 + 1) (fowlerRangeInverseFun f)
  apply contDiff_succ_iff_deriv.mpr
  have hd : Differentiable ℝ (fowlerRangeInverseFun f) :=
    fun t => (e109_range_hasDerivAt f t).differentiableAt
  refine ⟨hd, by simp, contDiff_one_iff_deriv.mpr ⟨?_, ?_⟩⟩
  · exact fun t => (e109_range_second_hasDerivAt f t).differentiableAt
  · rw [deriv_eq (e109_range_second_hasDerivAt f)]
    exact ((continuous_const.sub criticalFowlerPotential_continuous).mul
      hd.continuous).sub (fowlerDecode_continuous f)


/-- Compatibility allows the tail coefficient to be estimated on either half-line. -/
theorem e109_rangeA_bound (f : FowlerY) (hf : fowlerCompatibility f = 0) (t : ℝ) :
    |e109_rangeA f t| ≤
      (6 * Real.sqrt 2 / 5 * ‖f‖) * Real.exp (-(5 / 6 : ℝ) * |t|) := by
  let g : ℝ → ℝ := fun r => zetaFun r * fowlerDecode f r
  let K : ℝ := Real.sqrt 2 * ‖f‖
  have hi : Integrable g := by
    simpa only [g, mul_comm] using fowlerCompatibility_integrable f
  have hmaj (r : ℝ) : ‖g r‖ ≤ K * Real.exp (-(5 / 6 : ℝ) * |r|) := by
    rw [Real.norm_eq_abs]
    change |zetaFun r * fowlerDecode f r| ≤ _
    rw [mul_comm (zetaFun r) (fowlerDecode f r)]
    exact e109_pair_majorant f zetaFun (fun u => (critical_fundamental_bounds u).1) r
  by_cases ht : 0 ≤ t
  · have hpos : IntegrableOn (fun r : ℝ => K * Real.exp (-(5 / 6 : ℝ) * r))
        (Set.Ioi t) :=
      Integrable.const_mul (integrableOn_exp_mul_Ioi (by norm_num) t) K
    have hn : ‖∫ r in Set.Ioi t, g r‖ ≤
        ∫ r in Set.Ioi t, K * Real.exp (-(5 / 6 : ℝ) * r) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hpos
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioi : MeasurableSet (Set.Ioi t))] with r hr
      have hr0 : 0 ≤ r := ht.trans (le_of_lt hr)
      simpa only [abs_of_nonneg hr0] using hmaj r
    change |-(∫ r in Set.Ioi t, g r)| ≤ _
    rw [abs_neg, ← Real.norm_eq_abs, abs_of_nonneg ht]
    refine hn.trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(5 / 6 : ℝ) < 0) t]
    dsimp [K]
    ring
  · have ht' : t < 0 := lt_of_not_ge ht
    have htot : (∫ r, g r) = 0 := by
      simpa only [g, mul_comm, fowlerCompatibility] using hf
    have hsum := intervalIntegral.integral_Iic_add_Ioi (b := t)
      (f := g) hi.integrableOn hi.integrableOn
    have hA : e109_rangeA f t = ∫ r in Set.Iic t, g r := by
      change -(∫ r in Set.Ioi t, g r) = _
      linarith
    have hneg : IntegrableOn (fun r : ℝ => K * Real.exp ((5 / 6 : ℝ) * r))
        (Set.Iic t) :=
      Integrable.const_mul (integrableOn_exp_mul_Iic (by norm_num) t) K
    have hn : ‖∫ r in Set.Iic t, g r‖ ≤
        ∫ r in Set.Iic t, K * Real.exp ((5 / 6 : ℝ) * r) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hneg
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Iic : MeasurableSet (Set.Iic t))] with r hr
      have hr' : r ≤ t := hr
      have hr0 : r ≤ 0 := hr'.trans ht'.le
      simpa only [abs_of_nonpos hr0, neg_mul_neg] using hmaj r
    rw [hA, ← Real.norm_eq_abs, abs_of_neg ht', neg_mul_neg]
    refine hn.trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 5 / 6) t]
    dsimp [K]
    ring

/-- Integrating an exponential with a nonzero linear rate over a finite interval. -/
theorem e109_interval_exp_mul (a b k : ℝ) (hk : k ≠ 0) :
    (∫ r in a..b, Real.exp (k * r)) =
      (Real.exp (k * b) - Real.exp (k * a)) / k := by
  have hc : Continuous (fun r : ℝ => Real.exp (k * r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hd (r : ℝ) :
      HasDerivAt (fun u : ℝ => Real.exp (k * u) / k) (Real.exp (k * r)) r := by
    have h := ((Real.hasDerivAt_exp (k * r)).comp r
      ((hasDerivAt_id r).const_mul k)).div_const k
    apply h.congr_deriv
    field_simp [hk]
  rw [sub_div]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hc.intervalIntegrable a b)

/-- The finite-interval coefficient grows at most at one sixth of the exponential rate. -/
theorem e109_rangeC_bound (f : FowlerY) (t : ℝ) :
    |e109_rangeC f t| ≤ (6 * ‖f‖) * Real.exp (|t| / 6) := by
  let g : ℝ → ℝ := fun r => growingFun r * fowlerDecode f r
  have hg : Continuous g :=
    e109_growingFun_contDiff.continuous.mul (fowlerDecode_continuous f)
  have hmaj (r : ℝ) : |g r| ≤ ‖f‖ * Real.exp (|r| / 6) := by
    change |growingFun r * fowlerDecode f r| ≤ _
    rw [abs_mul]
    calc
      _ ≤ Real.exp (|r| / 2) * (Real.exp (-|r| / 3) * ‖f‖) :=
        mul_le_mul (critical_fundamental_bounds r).2.2.1 (e109_decode_bound f r)
          (abs_nonneg _) (Real.exp_pos _).le
      _ = ‖f‖ * (Real.exp (|r| / 2) * Real.exp (-|r| / 3)) := by ring
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring_nf
  have he (a : ℝ) : Continuous (fun r : ℝ => ‖f‖ * Real.exp (a * r)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  change |-(∫ r in (0 : ℝ)..t, g r)| ≤ _
  rw [abs_neg]
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    have hm : (∫ r in (0 : ℝ)..t, |g r|) ≤
        ∫ r in (0 : ℝ)..t, ‖f‖ * Real.exp ((1 / 6 : ℝ) * r) := by
      apply intervalIntegral.integral_mono_on ht (hg.abs.intervalIntegrable 0 t)
        ((he (1 / 6)).intervalIntegrable 0 t)
      intro r hr
      have h := hmaj r
      rw [abs_of_nonneg hr.1] at h
      have hr' : r / 6 = (1 / 6 : ℝ) * r := by ring
      rwa [hr'] at h
    calc
      _ ≤ ∫ r in (0 : ℝ)..t, |g r| := intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ r in (0 : ℝ)..t, ‖f‖ * Real.exp ((1 / 6 : ℝ) * r) := hm
      _ = 6 * ‖f‖ * (Real.exp (t / 6) - 1) := by
        rw [intervalIntegral.integral_const_mul, e109_interval_exp_mul _ _ _ (by norm_num)]
        have h : (1 / 6 : ℝ) * t = t / 6 := by ring
        rw [h]
        norm_num; ring
      _ ≤ _ := by nlinarith [norm_nonneg f]
  · have ht' : t < 0 := lt_of_not_ge ht
    rw [intervalIntegral.integral_symm t 0, abs_neg, abs_of_neg ht']
    have hm : (∫ r in t..(0 : ℝ), |g r|) ≤
        ∫ r in t..(0 : ℝ), ‖f‖ * Real.exp (-(1 / 6 : ℝ) * r) := by
      apply intervalIntegral.integral_mono_on ht'.le (hg.abs.intervalIntegrable t 0)
        ((he (-(1 / 6))).intervalIntegrable t 0)
      intro r hr
      have h := hmaj r
      rw [abs_of_nonpos hr.2] at h
      have hr' : -r / 6 = -(1 / 6 : ℝ) * r := by ring
      rwa [hr'] at h
    calc
      _ ≤ ∫ r in t..(0 : ℝ), |g r| :=
        intervalIntegral.abs_integral_le_integral_abs ht'.le
      _ ≤ ∫ r in t..(0 : ℝ), ‖f‖ * Real.exp (-(1 / 6 : ℝ) * r) := hm
      _ = 6 * ‖f‖ * (Real.exp (-t / 6) - 1) := by
        rw [intervalIntegral.integral_const_mul, e109_interval_exp_mul _ _ _ (by norm_num)]
        have h : -(1 / 6 : ℝ) * t = -t / 6 := by ring
        rw [h]
        norm_num; ring
      _ ≤ _ := by nlinarith [norm_nonneg f]

/-- The exponential weight cancels a product whose rates sum to minus one third. -/
theorem e109_weight_exp_mul (t a b : ℝ) (h : |t| / 3 + a + b = 0) :
    fowlerWeight t * Real.exp a * Real.exp b = 1 := by
  unfold fowlerWeight
  rw [← Real.exp_add, ← Real.exp_add, h, Real.exp_zero]

/-- The separate pointwise bounds for the three levels of the compatible inverse. -/
theorem e109_range_weighted_bounds (f : FowlerY) (hf : fowlerCompatibility f = 0) (t : ℝ) :
    fowlerWeight t * |fowlerRangeInverseFun f t| ≤ 36 * Real.sqrt 2 / 5 * ‖f‖ ∧
      fowlerWeight t * |deriv (fowlerRangeInverseFun f) t| ≤
        51 * Real.sqrt 2 / 5 * ‖f‖ ∧
      fowlerWeight t * |deriv (deriv (fowlerRangeInverseFun f)) t| ≤
        (126 * Real.sqrt 2 / 5 + 1) * ‖f‖ := by
  have hw : 0 ≤ fowlerWeight t := (Real.exp_pos _).le
  have hA := e109_rangeA_bound f hf t
  have hC := e109_rangeC_bound f t
  obtain ⟨hz, hz', hy, hy'⟩ := critical_fundamental_bounds t
  have hAterm (g k : ℝ) (hk : 0 ≤ k) (hg : |g| ≤ k * Real.exp (|t| / 2)) :
      fowlerWeight t * |g * e109_rangeA f t| ≤ k * (6 * Real.sqrt 2 / 5 * ‖f‖) := by
    rw [abs_mul]
    calc
      _ ≤ fowlerWeight t * ((k * Real.exp (|t| / 2)) *
          ((6 * Real.sqrt 2 / 5 * ‖f‖) * Real.exp (-(5 / 6 : ℝ) * |t|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hg hA (abs_nonneg _) (by positivity)) hw
      _ = k * (6 * Real.sqrt 2 / 5 * ‖f‖) *
          (fowlerWeight t * Real.exp (|t| / 2) * Real.exp (-(5 / 6 : ℝ) * |t|)) := by ring
      _ = _ := by rw [e109_weight_exp_mul t _ _ (by ring), mul_one]
  have hCterm (g : ℝ) (hg : |g| ≤ Real.sqrt 2 * Real.exp (-|t| / 2)) :
      fowlerWeight t * |g * e109_rangeC f t| ≤ Real.sqrt 2 * (6 * ‖f‖) := by
    rw [abs_mul]
    calc
      _ ≤ fowlerWeight t * ((Real.sqrt 2 * Real.exp (-|t| / 2)) *
          ((6 * ‖f‖) * Real.exp (|t| / 6))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hg hC (abs_nonneg _) (by positivity)) hw
      _ = Real.sqrt 2 * (6 * ‖f‖) *
          (fowlerWeight t * Real.exp (-|t| / 2) * Real.exp (|t| / 6)) := by ring
      _ = _ := by rw [e109_weight_exp_mul t _ _ (by ring), mul_one]
  have h₀ : fowlerWeight t * |fowlerRangeInverseFun f t| ≤ 36 * Real.sqrt 2 / 5 * ‖f‖ := by
    rw [e109_range_fun_eq]
    calc
      _ ≤ fowlerWeight t * (|growingFun t * e109_rangeA f t| +
          |zetaFun t * e109_rangeC f t|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
      _ = fowlerWeight t * |growingFun t * e109_rangeA f t| +
          fowlerWeight t * |zetaFun t * e109_rangeC f t| := mul_add _ _ _
      _ ≤ 1 * (6 * Real.sqrt 2 / 5 * ‖f‖) + Real.sqrt 2 * (6 * ‖f‖) :=
        add_le_add (hAterm _ 1 (by norm_num) (by simpa only [one_mul] using hy))
          (hCterm _ hz)
      _ = _ := by ring
  have h₁ : fowlerWeight t * |deriv (fowlerRangeInverseFun f) t| ≤
      51 * Real.sqrt 2 / 5 * ‖f‖ := by
    rw [(e109_range_hasDerivAt f t).deriv]
    calc
      _ ≤ fowlerWeight t * (|deriv growingFun t * e109_rangeA f t| +
          |deriv zetaFun t * e109_rangeC f t|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
      _ = fowlerWeight t * |deriv growingFun t * e109_rangeA f t| +
          fowlerWeight t * |deriv zetaFun t * e109_rangeC f t| := mul_add _ _ _
      _ ≤ 7 / 2 * (6 * Real.sqrt 2 / 5 * ‖f‖) + Real.sqrt 2 * (6 * ‖f‖) :=
        add_le_add (hAterm _ (7 / 2) (by norm_num) hy') (hCterm _ hz')
      _ = _ := by ring
  refine ⟨h₀, h₁, ?_⟩
  rw [(e109_range_second_hasDerivAt f t).deriv]
  calc
    _ ≤ fowlerWeight t * (|(1 / 4 - criticalFowlerPotentialFun t) *
        fowlerRangeInverseFun f t| + |fowlerDecode f t|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hw
    _ = |1 / 4 - criticalFowlerPotentialFun t| *
        (fowlerWeight t * |fowlerRangeInverseFun f t|) +
        fowlerWeight t * |fowlerDecode f t| := by rw [abs_mul]; ring
    _ ≤ 7 / 2 * (36 * Real.sqrt 2 / 5 * ‖f‖) + ‖f‖ := by
      apply add_le_add
      · exact mul_le_mul (e109_critical_coefficient_bound t) h₀
          (mul_nonneg hw (abs_nonneg _)) (by norm_num)
      · rw [fowler_weighted_decode_abs, ← Real.norm_eq_abs]
        exact BoundedContinuousFunction.norm_coe_le_norm f t
    _ = _ := by ring

/-- Every derivative level of the inverse has an explicit weighted bound. -/
theorem fowlerRangeInverse_bound (f : FowlerY) (hf : fowlerCompatibility f = 0)
    (j : Fin 3) (t : ℝ) :
    fowlerWeight t * |fowlerRawDerivative j (fowlerRangeInverseFun f) t| ≤
      65 * ‖f‖ := by
  obtain ⟨h₀, h₁, h₂⟩ := e109_range_weighted_bounds f hf t
  have hs : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  fin_cases j
  · change fowlerWeight t * |fowlerRangeInverseFun f t| ≤ 65 * ‖f‖
    exact h₀.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))
  · change fowlerWeight t * |deriv (fowlerRangeInverseFun f) t| ≤ 65 * ‖f‖
    exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))
  · change fowlerWeight t * |deriv (deriv (fowlerRangeInverseFun f)) t| ≤ 65 * ‖f‖
    exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))

/-- The phase-fixed inverse as an element of the weighted source space. -/
def fowlerRangeInverse (f : FowlerY) (hf : fowlerCompatibility f = 0) : FowlerX :=
  fowlerLiftX (fowlerRangeInverseFun f) (65 * ‖f‖)
    (fowlerRangeInverse_contDiff f hf) (fowlerRangeInverse_bound f hf)

/-- The explicit inverse solves the inhomogeneous equation. -/
theorem fowlerRangeInverse_equation (f : FowlerY) (hf : fowlerCompatibility f = 0) :
    criticalFowlerLinear (fowlerRangeInverse f hf) = f := by
  apply e109_decode_injective
  funext t
  rw [e109_criticalLinear_decode, fowlerRangeInverse, fowlerLiftX_value]
  unfold criticalFowlerODE
  rw [(e109_range_second_hasDerivAt f t).deriv]
  ring

/-- The explicit inverse satisfies the fixed phase. -/
theorem fowlerRangeInverse_phase (f : FowlerY) (hf : fowlerCompatibility f = 0) :
    fowlerValue (fowlerRangeInverse f hf) 1 0 = 0 := by
  rw [← pulseValue_deriv, fowlerRangeInverse, fowlerLiftX_value,
    (e109_range_hasDerivAt f 0).deriv]
  simp [e109_rangeC, critical_fundamental_initial.2.1,
    critical_fundamental_initial.2.2.2]


/-- A bound on a raw inverse derivative level bounds its lifted coordinate norm. -/
theorem e109_range_component_norm (f : FowlerY) (hf : fowlerCompatibility f = 0)
    (j : Fin 3) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ t, fowlerWeight t * |fowlerRawDerivative j (fowlerRangeInverseFun f) t| ≤ C) :
    ‖fowlerComponent (fowlerRangeInverse f hf) j‖ ≤ C := by
  apply (BoundedContinuousFunction.norm_le hC).mpr
  intro t
  rw [Real.norm_eq_abs, ← fowler_weighted_decode_abs]
  change fowlerWeight t * |fowlerValue (fowlerRangeInverse f hf) j t| ≤ C
  unfold fowlerRangeInverse
  rw [e109_liftX_component]
  exact h t

/-- The separate supremum bounds for the three components of the compatible inverse. -/
theorem e109_range_component_norm_bounds (f : FowlerY) (hf : fowlerCompatibility f = 0) :
    ‖fowlerComponent (fowlerRangeInverse f hf) 0‖ ≤ 36 * Real.sqrt 2 / 5 * ‖f‖ ∧
      ‖fowlerComponent (fowlerRangeInverse f hf) 1‖ ≤ 51 * Real.sqrt 2 / 5 * ‖f‖ ∧
      ‖fowlerComponent (fowlerRangeInverse f hf) 2‖ ≤
        (126 * Real.sqrt 2 / 5 + 1) * ‖f‖ := by
  refine ⟨e109_range_component_norm f hf 0 _ (by positivity) ?_,
    e109_range_component_norm f hf 1 _ (by positivity) ?_,
    e109_range_component_norm f hf 2 _ (by positivity) ?_⟩
  · intro t
    change fowlerWeight t * |fowlerRangeInverseFun f t| ≤ _
    exact (e109_range_weighted_bounds f hf t).1
  · intro t
    change fowlerWeight t * |deriv (fowlerRangeInverseFun f) t| ≤ _
    exact (e109_range_weighted_bounds f hf t).2.1
  · intro t
    change fowlerWeight t * |deriv (deriv (fowlerRangeInverseFun f)) t| ≤ _
    exact (e109_range_weighted_bounds f hf t).2.2

/-- The inverse has norm at most sixty-five in the exact sum norm. -/
theorem fowlerRangeInverse_norm (f : FowlerY) (hf : fowlerCompatibility f = 0) :
    ‖fowlerRangeInverse f hf‖ ≤ 65 * ‖f‖ := by
  obtain ⟨h₀, h₁, h₂⟩ := e109_range_component_norm_bounds f hf
  have hs : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [fowlerX_norm]
  calc
    _ ≤ 36 * Real.sqrt 2 / 5 * ‖f‖ + 51 * Real.sqrt 2 / 5 * ‖f‖ +
        (126 * Real.sqrt 2 / 5 + 1) * ‖f‖ := add_le_add (add_le_add h₀ h₁) h₂
    _ = (213 * Real.sqrt 2 / 5 + 1) * ‖f‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)

/-- Derivatives of the physical source and first level exist everywhere. -/
theorem e109_pulse_hasDerivAt (w : FowlerX) (t : ℝ) :
    HasDerivAt (pulseValue w) (fowlerValue w 1 t) t := by
  rw [← pulseValue_deriv]
  exact (pulseValue_contDiff w).differentiable (by norm_num) t |>.hasDerivAt

/-- The first physical derivative differentiates to the second jet level. -/
theorem e109_pulse_deriv_hasDerivAt (w : FowlerX) (t : ℝ) :
    HasDerivAt (fowlerValue w 1) (fowlerValue w 2 t) t := by
  rw [← funext (pulseValue_deriv w), ← pulseValue_second_deriv]
  exact (pulseValue_contDiff w).differentiable_deriv_two t |>.hasDerivAt

/-- The decaying Wronskian with a source-space function. -/
def e109_wronskian (w : FowlerX) (t : ℝ) : ℝ :=
  fowlerValue w 1 t * zetaFun t - pulseValue w t * deriv zetaFun t

/-- The decaying Wronskian is absolutely integrable. -/
theorem e109_wronskian_integrable (w : FowlerX) : Integrable (e109_wronskian w) := by
  have h₁ := e109_pair_integrable (fowlerComponent w 1) zetaFun zetaFun_contDiff.continuous
    (fun t => (critical_fundamental_bounds t).1)
  have h₂ := e109_pair_integrable (fowlerComponent w 0) (deriv zetaFun)
    (zetaFun_contDiff.continuous_deriv (by norm_num))
    (fun t => (critical_fundamental_bounds t).2.1)
  exact h₁.sub h₂

/-- The derivative of the Wronskian is minus the compatibility integrand. -/
theorem e109_wronskian_hasDerivAt (w : FowlerX) (t : ℝ) :
    HasDerivAt (e109_wronskian w)
      (-(fowlerDecode (criticalFowlerLinear w) t * zetaFun t)) t := by
  have hz := (zetaFun_contDiff.differentiable (by norm_num) t).hasDerivAt
  have hz' := (zetaFun_contDiff.differentiable_deriv_two t).hasDerivAt
  have he := (critical_fundamental_equations t).1
  unfold criticalFowlerODE at he
  have he' : deriv (deriv zetaFun) t =
      (1 / 4 - criticalFowlerPotentialFun t) * zetaFun t := by linarith
  rw [he'] at hz'
  apply (((e109_pulse_deriv_hasDerivAt w t).mul hz).sub
    ((e109_pulse_hasDerivAt w t).mul hz')).congr_deriv
  rw [e109_criticalLinear_decode, criticalFowlerODE, pulseValue_second_deriv]
  ring

/-- Every output of the critical linearization satisfies the compatibility condition. -/
theorem fowlerCompatibility_linear (w : FowlerX) :
    fowlerCompatibility (criticalFowlerLinear w) = 0 := by
  have hi := (fowlerCompatibility_integrable (criticalFowlerLinear w)).neg
  have hw := e109_wronskian_integrable w
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := (0 : ℝ))
    (fun t _ => e109_wronskian_hasDerivAt w t) hi.integrableOn hw.integrableOn
  have hb := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := (0 : ℝ))
    (fun t _ => e109_wronskian_hasDerivAt w t) hi.integrableOn hw.integrableOn
  have he := integral_of_hasDerivAt_of_tendsto (e109_wronskian_hasDerivAt w) hi hb ht
  rw [integral_neg, sub_self, neg_eq_zero] at he
  exact he

/-- The critical kernel consists exactly of scalar multiples of the translation pulse. -/
theorem criticalFowlerLinear_kernel (w : FowlerX) :
    criticalFowlerLinear w = 0 ↔ ∃ c : ℝ, w = c • criticalZeta := by
  constructor
  · intro hw
    have hd (t : ℝ) : HasDerivAt (e109_wronskian w) 0 t := by
      simpa [hw, fowler_decode_zero] using e109_wronskian_hasDerivAt w t
    have hc (t : ℝ) : e109_wronskian w t = e109_wronskian w 0 :=
      is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) t 0
    have hi : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by simp
    have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := (0 : ℝ))
      (fun t _ => hd t) hi (e109_wronskian_integrable w).integrableOn
    rw [funext hc] at ht
    have hbase : e109_wronskian w 0 = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    have hzero (t : ℝ) : e109_wronskian w t = 0 := (hc t).trans hbase
    have hsecond (t : ℝ) : fowlerValue w 2 t =
        (1 / 4 - criticalFowlerPotentialFun t) * pulseValue w t := by
      have h := e109_criticalLinear_decode w t
      rw [hw, fowler_decode_zero] at h
      change 0 = criticalFowlerODE (pulseValue w) t at h
      rw [criticalFowlerODE, pulseValue_second_deriv] at h
      linarith
    let d : ℝ → ℝ := fun t =>
      growingFun t * fowlerValue w 1 t - deriv growingFun t * pulseValue w t
    have hD (t : ℝ) : HasDerivAt d 0 t := by
      have hy := (e109_growingFun_contDiff.differentiable (by norm_num) t).hasDerivAt
      have hy' := (e109_growingFun_contDiff.differentiable_deriv_two t).hasDerivAt
      have he := e109_growing_ode t
      unfold criticalFowlerODE at he
      have he' : deriv (deriv growingFun) t =
          (1 / 4 - criticalFowlerPotentialFun t) * growingFun t := by linarith
      rw [he'] at hy'
      have hw' := e109_pulse_deriv_hasDerivAt w t
      rw [hsecond t] at hw'
      exact ((hy.mul hw').sub (hy'.mul (e109_pulse_hasDerivAt w t))).congr_deriv (by ring)
    have hconst (t : ℝ) : d t = d 0 :=
      is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt)
        (fun t => (hD t).deriv) t 0
    refine ⟨d 0, e109_pulseValue_injective ?_⟩
    rw [e109_pulseValue_smul, criticalZeta, fowlerLiftX_value]
    funext t
    rw [← hconst t]
    have hW := critical_fundamental_wronskian t
    have hZ := hzero t
    unfold e109_wronskian at hZ
    dsimp [d]
    linear_combination -(pulseValue w t) * hW - growingFun t * hZ
  · rintro ⟨c, rfl⟩
    apply e109_decode_injective
    funext t
    rw [e109_criticalLinear_decode, fowler_decode_zero, e109_pulseValue_smul,
      criticalZeta, fowlerLiftX_value]
    change criticalFowlerODE (fun x : ℝ => c * zetaFun x) t = 0
    have h₁ : deriv (fun x : ℝ => c * zetaFun x) =
        fun x => c * deriv zetaFun x := by
      funext x
      exact (((zetaFun_contDiff.differentiable (by norm_num) x).hasDerivAt).const_mul c).deriv
    have h₂ := ((zetaFun_contDiff.differentiable_deriv_two t).hasDerivAt.const_mul c).deriv
    unfold criticalFowlerODE
    rw [h₁, h₂]
    have hz := e109_zeta_ode t
    unfold criticalFowlerODE at hz
    linear_combination c * hz

/-- The critical range is exactly the kernel of the compatibility functional. -/
theorem criticalFowlerLinear_range :
    Set.range criticalFowlerLinear = {f | fowlerCompatibility f = 0} := by
  ext f
  constructor
  · rintro ⟨w, rfl⟩
    exact fowlerCompatibility_linear w
  · intro hf
    exact ⟨fowlerRangeInverse f hf, fowlerRangeInverse_equation f hf⟩

/-- Sharper derivative bounds whose sum gives the inverse norm sixty-five. -/
theorem fowlerRangeInverse_component_bounds (f : FowlerY)
    (hf : fowlerCompatibility f = 0) :
    ‖fowlerComponent (fowlerRangeInverse f hf) 0‖ ≤
        36 * Real.sqrt 2 / 5 * ‖f‖ ∧
      ‖fowlerComponent (fowlerRangeInverse f hf) 1‖ ≤
        51 * Real.sqrt 2 / 5 * ‖f‖ ∧
      ‖fowlerComponent (fowlerRangeInverse f hf) 2‖ ≤
        (126 * Real.sqrt 2 / 5 + 1) * ‖f‖ := by
  exact e109_range_component_norm_bounds f hf

/-- The derivative of the critical pulse in ordinary coordinates. -/
def criticalPulseDerivative (t : ℝ) : ℝ := deriv criticalPulseFun t

/-- The amplitude is positive and at most one. -/
theorem e109_criticalAmplitude_bounds :
    0 < criticalPulseAmplitude ∧ criticalPulseAmplitude ≤ 1 := by
  unfold criticalPulseAmplitude
  exact ⟨by positivity, Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)⟩

/-- The critical pulse is positive and at most one. -/
theorem e109_criticalPulse_bounds (t : ℝ) :
    0 < criticalPulseFun t ∧ criticalPulseFun t ≤ 1 := by
  have h := e109_criticalAmplitude_bounds
  have hc := Real.rpow_le_one_of_one_le_of_nonpos (e109_cosh_ge_one t)
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  unfold criticalPulseFun
  exact ⟨mul_pos h.1 (Real.rpow_pos_of_pos (Real.cosh_pos t) _),
    (mul_le_of_le_one_right h.1.le hc).trans h.2⟩

/-- The normalization of the translation solution by the critical amplitude. -/
theorem e109_criticalPulseDerivative_zeta (t : ℝ) :
    criticalPulseDerivative t = -criticalPulseAmplitude / 2 * zetaFun t := by
  unfold criticalPulseDerivative
  rw [criticalPulseFun_deriv, Real.tanh_eq_sinh_div_cosh]
  unfold criticalPulseFun zetaFun
  rw [e109_cosh_shift t (-(3 / 2)) (-(1 / 2)) 1 (by norm_num), pow_one]
  field_simp [(Real.cosh_pos t).ne']

/-- The physical critical pulse has a derivative with weighted norm at most one. -/
theorem e109_criticalPulseDerivative_bound (t : ℝ) :
    fowlerWeight t * |criticalPulseDerivative t| ≤ 1 := by
  rw [e109_criticalPulseDerivative_zeta, abs_mul, abs_div, abs_neg,
    abs_of_pos e109_criticalAmplitude_bounds.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = criticalPulseAmplitude / 2 * (fowlerWeight t * |zetaFun t|) := by ring
    _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul (by linarith [e109_criticalAmplitude_bounds.2])
      (e109_zeta_weight_bounds t).1
      (mul_nonneg (Real.exp_pos (|t| / 3)).le (abs_nonneg _)) (by norm_num)
    _ = 1 := by norm_num

/-- An explicit exponentially decaying upper bound for the derivative. -/
theorem e109_criticalPulseDerivative_decay (t : ℝ) :
    |criticalPulseDerivative t| ≤ Real.exp (-|t| / 3) := by
  have h := e109_criticalPulseDerivative_bound t
  unfold fowlerWeight at h
  have hp := Real.exp_pos (|t| / 3)
  -- Use the positive weight directly, rather than dividing at an uncontrolled point.
  have he : Real.exp (-|t| / 3) * Real.exp (|t| / 3) = 1 := by
    have hz : -|t| / 3 + |t| / 3 = 0 := by ring
    rw [← Real.exp_add, hz, Real.exp_zero]
  calc
    |criticalPulseDerivative t| =
        Real.exp (-|t| / 3) * (Real.exp (|t| / 3) * |criticalPulseDerivative t|) := by
      rw [← mul_assoc, he, one_mul]
    _ ≤ Real.exp (-|t| / 3) * 1 :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := mul_one _

/-- The source generated by varying logarithmic dilation. -/
def criticalBorderSourceFun (t : ℝ) : ℝ :=
  5 * criticalPulseFun t ^ 4 * criticalPulseDerivative t

/-- The dilation source is continuous. -/
theorem criticalBorderSource_continuous : Continuous criticalBorderSourceFun := by
  exact ((continuous_const.mul (criticalPulseFun_contDiff.continuous.pow 4)).mul
    (criticalPulseFun_contDiff.continuous_deriv (by norm_num)))

/-- The dilation source has a concrete exponential bound. -/
theorem criticalBorderSource_bound (t : ℝ) :
    fowlerWeight t * |criticalBorderSourceFun t| ≤ 10 := by
  have hp := e109_criticalPulse_bounds t
  have h4 : criticalPulseFun t ^ 4 ≤ 1 := pow_le_one₀ hp.1.le hp.2
  unfold criticalBorderSourceFun
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
    abs_of_nonneg (by positivity : 0 ≤ criticalPulseFun t ^ 4)]
  calc
    _ = 5 * criticalPulseFun t ^ 4 * (fowlerWeight t * |criticalPulseDerivative t|) := by ring
    _ ≤ 5 * 1 * 1 := mul_le_mul (by linarith only [h4])
      (e109_criticalPulseDerivative_bound t)
      (mul_nonneg (Real.exp_pos (|t| / 3)).le (abs_nonneg _)) (by norm_num)
    _ ≤ 10 := by norm_num

/-- The dilation source in the weighted target space. -/
def criticalBorderSource : FowlerY :=
  fowlerLiftY criticalBorderSourceFun 10
    criticalBorderSource_continuous criticalBorderSource_bound

/-- The positive pairing controlling the dilation parameter. -/
def criticalBorderDenominator : ℝ :=
  ∫ t, 5 * criticalPulseFun t ^ 4 * criticalPulseDerivative t ^ 2

/-- Absolute integrability of the squared-derivative dilation pairing. -/
theorem e109_border_integrable :
    Integrable (fun t : ℝ => 5 * criticalPulseFun t ^ 4 * criticalPulseDerivative t ^ 2) := by
  have hc : Continuous (fun t : ℝ =>
      5 * criticalPulseFun t ^ 4 * criticalPulseDerivative t ^ 2) :=
    (continuous_const.mul (criticalPulseFun_contDiff.continuous.pow 4)).mul
      ((criticalPulseFun_contDiff.continuous_deriv (by norm_num)).pow 2)
  refine ((e109_exp_abs_integrable (2 / 3) (by norm_num)).const_mul 5).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [] with t
  have hp := e109_criticalPulse_bounds t
  have h4 : criticalPulseFun t ^ 4 ≤ 1 := pow_le_one₀ hp.1.le hp.2
  have hd := e109_criticalPulseDerivative_decay t
  have hsq : criticalPulseDerivative t ^ 2 ≤ Real.exp (-(2 / 3 : ℝ) * |t|) := by
    calc
      _ = |criticalPulseDerivative t| ^ 2 := by rw [sq_abs]
      _ ≤ Real.exp (-|t| / 3) ^ 2 := by gcongr
      _ = _ := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 5 * 1 * Real.exp (-(2 / 3 : ℝ) * |t|) :=
      mul_le_mul (by linarith) hsq (by positivity) (by norm_num)
    _ = _ := by ring

/-- The dilation pairing is finite and strictly positive. -/
theorem criticalBorderDenominator_pos : 0 < criticalBorderDenominator := by
  unfold criticalBorderDenominator
  have hc : Continuous (fun t : ℝ =>
      5 * criticalPulseFun t ^ 4 * criticalPulseDerivative t ^ 2) :=
    (continuous_const.mul (criticalPulseFun_contDiff.continuous.pow 4)).mul
      ((criticalPulseFun_contDiff.continuous_deriv (by norm_num)).pow 2)
  apply integral_pos_of_integrable_nonneg_nonzero (x := (1 : ℝ))
    hc e109_border_integrable (fun t => by positivity)
  have hs : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have he := Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)
    linarith
  have hd : criticalPulseDerivative 1 ≠ 0 := by
    rw [e109_criticalPulseDerivative_zeta, zetaFun]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr e109_criticalAmplitude_bounds.1.ne')
      (by norm_num)) (mul_ne_zero hs.ne' (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne')
  exact ne_of_gt (mul_pos (by
    have hp := (e109_criticalPulse_bounds 1).1
    positivity) (sq_pos_of_ne_zero hd))

/-- The logarithmic source produced by varying the exponent at criticality. -/
def criticalLogSourceFun (t : ℝ) : ℝ :=
  criticalPulseFun t ^ 5 * Real.log (criticalPulseFun t)

/-- The critical logarithmic source is continuous. -/
theorem criticalLogSource_continuous : Continuous criticalLogSourceFun := by
  exact (criticalPulseFun_contDiff.continuous.pow 5).mul
    (criticalPulseFun_contDiff.continuous.log fun t => (e109_criticalPulse_bounds t).1.ne')

/-- The critical logarithmic source has a concrete exponential bound. -/
theorem criticalLogSource_bound (t : ℝ) :
    fowlerWeight t * |criticalLogSourceFun t| ≤ 10 := by
  have h₀ := (e109_criticalPulse_bounds t).1
  have h₁ := (e109_criticalPulse_bounds t).2
  have hp := criticalPulseFun_bound 0 t
  change fowlerWeight t * |criticalPulseFun t| ≤ 10 at hp
  have hlog := Real.abs_log_mul_self_rpow_lt (criticalPulseFun t) 4 h₀ h₁
    (by norm_num)
  rw [Real.rpow_ofNat (criticalPulseFun t) 4] at hlog
  have he : criticalLogSourceFun t = criticalPulseFun t *
      (Real.log (criticalPulseFun t) * criticalPulseFun t ^ 4) := by
    unfold criticalLogSourceFun
    ring
  rw [he, abs_mul, ← mul_assoc]
  exact (mul_le_mul hp (le_of_lt hlog) (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- The critical logarithmic source in the weighted target space. -/
def criticalLogSource : FowlerY :=
  fowlerLiftY criticalLogSourceFun 10
    criticalLogSource_continuous criticalLogSource_bound

/-- Translation by zero acts identically on the weighted target. -/
theorem fowlerTranslate_zero (f : FowlerY) : fowlerTranslate 0 f = f := by
  apply e109_decode_injective
  unfold fowlerTranslate
  rw [e109_decode_liftY]
  funext t
  rw [add_zero]

/-- The critical potential is five times the fourth power of the critical pulse. -/
theorem criticalFowlerPotentialFun_eq (t : ℝ) :
    criticalFowlerPotentialFun t = 5 * criticalPulseFun t ^ (4 : ℕ) := by
  have ha : criticalPulseAmplitude ^ (4 : ℕ) = 3 / 4 := by
    unfold criticalPulseAmplitude
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3 / 4) (1 / 4) 4]
    norm_num
  rw [criticalFowlerPotentialFun, criticalPulseFun, mul_pow, ha,
    ← Real.rpow_mul_natCast (Real.cosh_pos t).le (-(1 / 2)) 4]
  norm_num; ring

/-- The first critical jet component decodes to the derivative of the explicit pulse. -/
theorem criticalPulse_first_decode :
    fowlerDecode (fowlerComponent criticalPulse 1) = criticalPulseDerivative := by
  have hv : pulseValue criticalPulse = criticalPulseFun :=
    fowlerLiftX_value criticalPulseFun 10 criticalPulseFun_contDiff criticalPulseFun_bound
  funext t
  change fowlerValue criticalPulse 1 t = deriv criticalPulseFun t
  rw [← pulseValue_deriv, hv]

/-- The nonlinear power derivative at the critical translated pulse. -/
theorem criticalFowler_power_direction (b lambda : ℝ) (h : FowlerX) :
    fderiv ℝ (fun z : ℝ × FowlerY => fowlerPower z.1 z.2)
      (5, fowlerComponent criticalPulse 0)
      (b, fowlerComponent h 0 + lambda • fowlerComponent criticalPulse 1) =
        criticalFowlerPotential * fowlerComponent h 0 +
          lambda • criticalBorderSource + b • criticalLogSource := by
  have hv : fowlerDecode (fowlerComponent criticalPulse 0) = criticalPulseFun :=
    fowlerLiftX_value criticalPulseFun 10 criticalPulseFun_contDiff criticalPulseFun_bound
  apply BoundedContinuousFunction.ext
  intro t
  rw [fowlerPower_fderiv 5 b (by norm_num [fowlerWindow])]
  rw [hv, e109_decode_add_smul, criticalPulse_first_decode]
  have ht := fowler_critical_pos t
  have hsub : (5 : ℝ) - 1 = 4 := by norm_num
  rw [positivePowerLog, if_pos ht, positivePower, max_eq_left ht.le, hsub,
    Real.rpow_ofNat _ 5, Real.rpow_ofNat _ 4]
  change fowlerWeight t *
      (b * (criticalPulseFun t ^ 5 * Real.log (criticalPulseFun t)) +
        5 * criticalPulseFun t ^ 4 *
          (fowlerDecode (fowlerComponent h 0) t + lambda * criticalPulseDerivative t)) =
    criticalFowlerPotentialFun t * fowlerComponent h 0 t +
      lambda * (fowlerWeight t * criticalBorderSourceFun t) +
        b * (fowlerWeight t * criticalLogSourceFun t)
  have hwt : fowlerWeight t * fowlerDecode (fowlerComponent h 0) t =
      fowlerComponent h 0 t := by
    unfold fowlerDecode
    rw [← mul_assoc, fowler_weight_decode_factor, one_mul]
  rw [criticalFowlerPotentialFun_eq, criticalBorderSourceFun, criticalLogSourceFun, ← hwt]
  ring

/-- Along an affine exponent line, the two linear Fowler coefficients have explicit jets. -/
theorem criticalFowler_coefficient_derivatives (b : ℝ) :
    HasDerivAt (fun s : ℝ => alpha (5 + s * b) - beta (5 + s * b)) (-b / 4) 0 ∧
    HasDerivAt (fun s : ℝ => alpha (5 + s * b) * beta (5 + s * b)) 0 0 := by
  have hp : HasDerivAt (fun s : ℝ => 5 + s * b) b 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add 5
  have hn : (5 + (0 : ℝ) * b - 1) ≠ 0 := by norm_num
  have ha : HasDerivAt (fun s : ℝ => alpha (5 + s * b)) (-b / 8) 0 := by
    unfold alpha
    apply ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).div (hp.sub_const 1) hn).congr_deriv
    norm_num; ring
  have hb : HasDerivAt (fun s : ℝ => beta (5 + s * b)) (b / 8) 0 := by
    unfold beta
    apply ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ha).congr_deriv
    ring
  constructor
  · apply (ha.sub hb).congr_deriv
    ring
  · apply (ha.mul hb).congr_deriv
    norm_num [alpha, beta]; ring

/-- Differentiating the complete Fowler system along an arbitrary critical direction. -/
theorem criticalFowler_system_direction (b lambda : ℝ) (h : FowlerX) :
    fderiv ℝ (fun z : ℝ × (FowlerX × ℝ) => fowlerSystem z.1 z.2)
      (5, (criticalPulse, 0)) (b, (h, lambda)) =
        (criticalFowlerLinear h - lambda • criticalBorderSource -
          (b / 4) • fowlerComponent criticalPulse 1 - b • criticalLogSource,
          fowlerValue h 1 0) := by
  let P : ℝ → ℝ := fun s => 5 + s * b
  let W : ℝ → FowlerX := fun s => criticalPulse + s • h
  let L : ℝ → ℝ := fun s => s * lambda
  have hp0 : P 0 = 5 := by simp [P]
  have hw0 : W 0 = criticalPulse := by simp [W]
  have hl0 : L 0 = 0 := by simp [L]
  have hp : HasDerivAt P b 0 := by
    simpa only [P, one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add 5
  have hw : HasDerivAt W h 0 := by
    simpa only [W, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add
      criticalPulse
  have hl : HasDerivAt L lambda 0 := by
    simpa only [L, one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const lambda
  have hbase : (P 0, (W 0, L 0)) = (5, (criticalPulse, 0)) := by
    rw [hp0, hw0, hl0]
  have hsystem := fowlerSystem_hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hp.prodMk (hw.prodMk hl)) hbase.symm
  have hc (j : Fin 3) :
      HasDerivAt (fun s => fowlerComponent (W s) j) (fowlerComponent h j) 0 := by
    exact (fowlerComponentCLM j).hasFDerivAt.comp_hasDerivAt 0 hw
  have hphase : HasDerivAt (fun s => fowlerValue (W s) 1 0) (fowlerValue h 1 0) 0 := by
    simp_rw [fowlerValue_zero_eq]
    exact fowlerPhaseCLM.hasFDerivAt.comp_hasDerivAt 0 hw
  obtain ⟨ha, hab⟩ := criticalFowler_coefficient_derivatives b
  have ha5 : alpha 5 = 1 / 2 := by norm_num [alpha]
  have hb5 : beta 5 = 1 / 2 := by norm_num [beta, ha5]
  have hfirst : HasDerivAt
      (fun s => (alpha (P s) - beta (P s)) • fowlerComponent (W s) 1)
      ((-b / 4) • fowlerComponent criticalPulse 1) 0 := by
    have ha' : HasDerivAt (fun s => alpha (P s) - beta (P s)) (-b / 4) 0 := ha
    apply (ha'.smul (hc 1)).congr_deriv
    simp only [hp0, hw0, ha5, hb5, sub_self, zero_smul, zero_add]
  have hsecond : HasDerivAt
      (fun s => (alpha (P s) * beta (P s)) • fowlerComponent (W s) 0)
      ((1 / 4 : ℝ) • fowlerComponent h 0) 0 := by
    have hab' : HasDerivAt (fun s => alpha (P s) * beta (P s)) 0 0 := hab
    apply (hab'.smul (hc 0)).congr_deriv
    simp only [hp0, hw0, ha5, hb5, zero_smul, add_zero]
    norm_num
  let R : FowlerY := fowlerComponent h 0 + lambda • fowlerComponent criticalPulse 1
  have htbase : (L 0, W 0) = (0, criticalPulse) := by rw [hl0, hw0]
  have ht := (fowlerTranslation_contDiff.differentiable (by norm_num)
    (0, criticalPulse)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl.prodMk hw) htbase.symm
  simp only [fowlerTranslation_fderiv, fowlerTranslate_zero] at ht
  have ht' : HasDerivAt (fun s => fowlerTranslation (L s, W s)) R 0 := ht
  have hpbase : (P 0, fowlerTranslation (L 0, W 0)) =
      (5, fowlerComponent criticalPulse 0) := by
    rw [hp0, htbase]
    change (5, fowlerTranslate 0 (fowlerComponent criticalPulse 0)) = _
    rw [fowlerTranslate_zero]
  have hopen : IsOpen (fowlerWindow ×ˢ (Set.univ : Set FowlerY)) :=
    isOpen_Ioo.prod isOpen_univ
  have hmem : (5, fowlerComponent criticalPulse 0) ∈
      fowlerWindow ×ˢ (Set.univ : Set FowlerY) := by
    norm_num [fowlerWindow]
  have hpow := (fowlerPower_contDiffOn.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
    (by norm_num)
  have hd := hpow.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp.prodMk ht') hpbase.symm
  let Q : FowlerY := criticalFowlerPotential * fowlerComponent h 0 +
    lambda • criticalBorderSource + b • criticalLogSource
  have hQ : HasDerivAt (fun s => fowlerPower (P s) (fowlerTranslation (L s, W s))) Q 0 := by
    exact hd.congr_deriv (criticalFowler_power_direction b lambda h)
  have hres := ((((hc 2).neg.add hfirst).add hsecond).sub hQ).prodMk hphase
  have hres' : HasDerivAt (fun s => fowlerSystem (P s) (W s, L s))
      (-fowlerComponent h 2 + (-b / 4) • fowlerComponent criticalPulse 1 +
        (1 / 4 : ℝ) • fowlerComponent h 0 - Q, fowlerValue h 1 0) 0 := hres
  have hsys' : HasDerivAt (fun s => fowlerSystem (P s) (W s, L s))
      (fderiv ℝ (fun z : ℝ × (FowlerX × ℝ) => fowlerSystem z.1 z.2)
        (5, (criticalPulse, 0)) (b, (h, lambda))) 0 := hsystem
  rw [hsys'.deriv.symm.trans hres'.deriv]
  apply Prod.ext
  · change -fowlerComponent h 2 + (-b / 4) • fowlerComponent criticalPulse 1 +
      (1 / 4 : ℝ) • fowlerComponent h 0 - Q =
        criticalFowlerLinear h - lambda • criticalBorderSource -
          (b / 4) • fowlerComponent criticalPulse 1 - b • criticalLogSource
    dsimp only [Q, criticalFowlerLinear]
    apply BoundedContinuousFunction.ext
    intro t
    change -fowlerComponent h 2 t + (-b / 4) * fowlerComponent criticalPulse 1 t +
      (1 / 4 : ℝ) * fowlerComponent h 0 t -
        (criticalFowlerPotential t * fowlerComponent h 0 t +
          lambda * criticalBorderSource t + b * criticalLogSource t) =
      -fowlerComponent h 2 t + (1 / 4 : ℝ) * fowlerComponent h 0 t -
        criticalFowlerPotential t * fowlerComponent h 0 t -
        lambda * criticalBorderSource t - (b / 4) * fowlerComponent criticalPulse 1 t -
        b * criticalLogSource t
    ring
  · rfl

/-- The critical derivative of the bordered nonlinear system. -/
def criticalFowlerBordered : (FowlerX × ℝ) →L[ℝ] (FowlerY × ℝ) :=
  fderiv ℝ (fowlerSystem 5) (criticalPulse, 0)

/-- The explicit formula for the critical bordered derivative. -/
theorem criticalFowlerBordered_apply (h : FowlerX) (lambda : ℝ) :
    criticalFowlerBordered (h, lambda) =
      (criticalFowlerLinear h - lambda • criticalBorderSource, fowlerValue h 1 0) := by
  have hd := fowlerSystem_hasStrictFDerivAt.hasFDerivAt.comp (criticalPulse, (0 : ℝ))
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (5 : ℝ) (criticalPulse, (0 : ℝ)))
  have he := congrArg (fun D : (FowlerX × ℝ) →L[ℝ] (FowlerY × ℝ) => D (h, lambda))
    hd.fderiv
  change criticalFowlerBordered (h, lambda) =
    fderiv ℝ (fun z : ℝ × (FowlerX × ℝ) => fowlerSystem z.1 z.2)
      (5, (criticalPulse, 0)) (0, (h, lambda)) at he
  rw [he, criticalFowler_system_direction]
  simp

/-- The compatibility pairing determines the logarithmic dilation correction. -/
def borderedLambda (f : FowlerY) : ℝ :=
  -(∫ t, fowlerDecode f t * criticalPulseDerivative t) / criticalBorderDenominator

/-- The compatible source after the logarithmic dilation correction. -/
def borderedSource (f : FowlerY) : FowlerY :=
  f + borderedLambda f • criticalBorderSource

/-- Correcting the logarithmic dilation removes the range obstruction. -/
theorem borderedSource_compatible (f : FowlerY) :
    fowlerCompatibility (borderedSource f) = 0 := by
  let a : ℝ := -criticalPulseAmplitude / 2
  have ha : a ≠ 0 := by
    dsimp [a]
    have h := e109_criticalAmplitude_bounds.1
    exact div_ne_zero (neg_ne_zero.mpr h.ne') (by norm_num)
  have hder (t : ℝ) : criticalPulseDerivative t = a * zetaFun t :=
    e109_criticalPulseDerivative_zeta t
  have hb : fowlerDecode criticalBorderSource = criticalBorderSourceFun :=
    e109_decode_liftY _ _ _ _
  have hpair (t : ℝ) :
      fowlerDecode criticalBorderSource t * zetaFun t * a =
        5 * criticalPulseFun t ^ 4 * criticalPulseDerivative t ^ 2 := by
    rw [hb, criticalBorderSourceFun, hder t]
    ring
  have hD : criticalBorderDenominator = a * fowlerCompatibility criticalBorderSource := by
    unfold criticalBorderDenominator fowlerCompatibility
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [← hpair t]
    ring
  have hn : (∫ t, fowlerDecode f t * criticalPulseDerivative t) =
      a * fowlerCompatibility f := by
    unfold fowlerCompatibility
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hder t]
    ring
  have he : fowlerCompatibility (borderedSource f) =
      fowlerCompatibility f + borderedLambda f * fowlerCompatibility criticalBorderSource := by
    unfold fowlerCompatibility
    have hh : (fun t => fowlerDecode (borderedSource f) t * zetaFun t) =
        fun t => fowlerDecode f t * zetaFun t +
          borderedLambda f * (fowlerDecode criticalBorderSource t * zetaFun t) := by
      funext t
      rw [borderedSource, e109_decode_add_smul]
      ring
    rw [hh, integral_add (fowlerCompatibility_integrable f)
      ((fowlerCompatibility_integrable criticalBorderSource).const_mul _), integral_const_mul]
  rw [he, borderedLambda, hn, hD]
  have hDne := criticalBorderDenominator_pos.ne'
  have hbne : fowlerCompatibility criticalBorderSource ≠ 0 := by
    intro h
    exact hDne (by rw [hD, h, mul_zero])
  field_simp [ha, hbne]; ring

/-- The explicit inverse of the critical bordered operator. -/
def borderedInverse (z : FowlerY × ℝ) : FowlerX × ℝ :=
  (fowlerRangeInverse (borderedSource z.1) (borderedSource_compatible z.1) +
    z.2 • criticalZeta, borderedLambda z.1)


/-- The normalized translation mode has phase one. -/
theorem e109_criticalZeta_phase : fowlerValue criticalZeta 1 0 = 1 := by
  rw [criticalZeta, e109_liftX_component]
  change deriv zetaFun 0 = 1
  exact critical_fundamental_initial.2.1

/-- The explicit bordered inverse is a right inverse. -/
theorem borderedInverse_right (z : FowlerY × ℝ) :
    criticalFowlerBordered (borderedInverse z) = z := by
  rcases z with ⟨f, b⟩
  let r := fowlerRangeInverse (borderedSource f) (borderedSource_compatible f)
  have hz : criticalFowlerLinear criticalZeta = 0 :=
    (criticalFowlerLinear_kernel criticalZeta).2 ⟨1, by simp⟩
  have hr : criticalFowlerLinear r = borderedSource f :=
    fowlerRangeInverse_equation _ _
  have hp : fowlerValue r 1 0 = 0 := fowlerRangeInverse_phase _ _
  have he : borderedInverse (f, b) = (r, borderedLambda f) + b • (criticalZeta, (0 : ℝ)) := by
    change (r + b • criticalZeta, borderedLambda f) =
      (r + b • criticalZeta, borderedLambda f + b * 0)
    simp
  rw [he, map_add, map_smul, criticalFowlerBordered_apply r _,
    criticalFowlerBordered_apply criticalZeta 0, hr, hp, hz, e109_criticalZeta_phase]
  apply Prod.ext
  · change (borderedSource f - borderedLambda f • criticalBorderSource) +
        b • ((0 : FowlerY) - (0 : ℝ) • criticalBorderSource) = f
    simp [borderedSource]
  · change 0 + b * 1 = b
    ring


/-- The dilation source has nonzero compatibility pairing. -/
theorem e109_border_compatibility_ne_zero : fowlerCompatibility criticalBorderSource ≠ 0 := by
  let a : ℝ := -criticalPulseAmplitude / 2
  have hb : fowlerDecode criticalBorderSource = criticalBorderSourceFun :=
    e109_decode_liftY _ _ _ _
  have he : criticalBorderDenominator = a * fowlerCompatibility criticalBorderSource := by
    unfold criticalBorderDenominator fowlerCompatibility
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hb, criticalBorderSourceFun, e109_criticalPulseDerivative_zeta]
    dsimp [a]
    ring
  intro h
  exact criticalBorderDenominator_pos.ne' (by rw [he, h, mul_zero])

/-- The explicit bordered inverse is a left inverse. -/
theorem borderedInverse_left (z : FowlerX × ℝ) :
    borderedInverse (criticalFowlerBordered z) = z := by
  have hker (q : FowlerX × ℝ) (hq : criticalFowlerBordered q = 0) : q = 0 := by
    rcases q with ⟨w, l⟩
    rw [criticalFowlerBordered_apply] at hq
    have hL : criticalFowlerLinear w - l • criticalBorderSource = 0 :=
      congrArg Prod.fst hq
    have hp : fowlerValue w 1 0 = 0 := congrArg Prod.snd hq
    have hL' := sub_eq_zero.mp hL
    have hν (f : FowlerY) (c : ℝ) :
        fowlerCompatibility (c • f) = c * fowlerCompatibility f := by
      unfold fowlerCompatibility
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [fowler_decode_smul]
      change (c * fowlerDecode f t) * zetaFun t = c * (fowlerDecode f t * zetaFun t)
      ring
    have hD := fowlerCompatibility_linear w
    rw [hL', hν] at hD
    have hl : l = 0 := (mul_eq_zero.mp hD).resolve_right e109_border_compatibility_ne_zero
    rw [hl, zero_smul] at hL'
    obtain ⟨c, hc⟩ := (criticalFowlerLinear_kernel w).1 hL'
    rw [hc, fowlerValue_zero_eq] at hp
    change c * fowlerComponent criticalZeta 1 0 = 0 at hp
    rw [← fowlerValue_zero_eq, e109_criticalZeta_phase, mul_one] at hp
    simp [hc, hp, hl]
  have hinj : Function.Injective criticalFowlerBordered := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker (x - y)
    rw [map_sub, hxy, sub_self]
  exact hinj (borderedInverse_right (criticalFowlerBordered z))

/-- The dilation coefficient is bounded by a nonnegative multiple of the target norm. -/
theorem e109_borderedLambda_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : FowlerY, |borderedLambda f| ≤ K * ‖f‖ := by
  let a : ℝ := -criticalPulseAmplitude / 2
  let K : ℝ := |a| * (12 * Real.sqrt 2 / 5) / criticalBorderDenominator
  have hK : 0 ≤ K := div_nonneg (by positivity) criticalBorderDenominator_pos.le
  refine ⟨K, hK, ?_⟩
  intro f
  have he : (∫ t, fowlerDecode f t * criticalPulseDerivative t) =
      a * fowlerCompatibility f := by
    unfold fowlerCompatibility
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [e109_criticalPulseDerivative_zeta]
    dsimp [a]
    ring
  rw [borderedLambda, he, abs_div, abs_neg, abs_mul,
    abs_of_pos criticalBorderDenominator_pos]
  calc
    _ ≤ (|a| * (12 * Real.sqrt 2 / 5 * ‖f‖)) / criticalBorderDenominator :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (fowlerCompatibility_bound f) (abs_nonneg _))
        criticalBorderDenominator_pos.le
    _ = _ := by dsimp only [K]; ring

/-- The triangle inequality with a bound on the first summand and a scaled second summand. -/
theorem e109_norm_add_smul_le_of_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (v w : V) (b : ℝ) {C : ℝ} (hv : ‖v‖ ≤ C) :
    ‖v + b • w‖ ≤ C + ‖b‖ * ‖w‖ := by
  calc
    _ ≤ ‖v‖ + ‖b • w‖ := norm_add_le v (b • w)
    _ ≤ C + ‖b‖ * ‖w‖ := by
      rw [norm_smul]
      exact add_le_add hv le_rfl

/-- The compatible source is bounded using the estimate on the dilation coefficient. -/
theorem e109_borderedSource_norm_le (K : ℝ)
    (hLambda : ∀ f : FowlerY, |borderedLambda f| ≤ K * ‖f‖) (f : FowlerY) :
    ‖borderedSource f‖ ≤ (1 + K * ‖criticalBorderSource‖) * ‖f‖ := by
  change ‖f + borderedLambda f • criticalBorderSource‖ ≤ _
  calc
    _ ≤ ‖f‖ + ‖borderedLambda f‖ * ‖criticalBorderSource‖ :=
      e109_norm_add_smul_le_of_le (V := FowlerY) f criticalBorderSource
        (borderedLambda f) le_rfl
    _ ≤ ‖f‖ + (K * ‖f‖) * ‖criticalBorderSource‖ := by
      rw [Real.norm_eq_abs]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (hLambda f) (norm_nonneg criticalBorderSource))
    _ = _ := by ring

/-- The pulse component of the bordered inverse is controlled by the compatible
range inverse and the translation mode. -/
theorem e109_borderedInverse_fst_norm_le (z : FowlerY × ℝ) :
    ‖(borderedInverse z).1‖ ≤
      65 * ‖borderedSource z.1‖ + ‖z.2‖ * ‖criticalZeta‖ := by
  let f : FowlerY := borderedSource z.1
  have hf : fowlerCompatibility f = 0 := borderedSource_compatible z.1
  change ‖fowlerRangeInverse f hf + z.2 • criticalZeta‖ ≤
    65 * ‖f‖ + ‖z.2‖ * ‖criticalZeta‖
  exact e109_norm_add_smul_le_of_le (V := FowlerX)
    (fowlerRangeInverse f hf) criticalZeta z.2 (fowlerRangeInverse_norm f hf)

/-- The explicit bordered inverse is bounded uniformly in its target. -/
theorem borderedInverse_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : FowlerY × ℝ, ‖borderedInverse z‖ ≤ C * ‖z‖ := by
  obtain ⟨K, hK, hLambda⟩ := e109_borderedLambda_bound
  let L : ℝ := 1 + K * ‖criticalBorderSource‖
  have hL : 0 ≤ L := add_nonneg zero_le_one
    (mul_nonneg hK (norm_nonneg criticalBorderSource))
  let A : ℝ := 65 * L + ‖criticalZeta‖
  have hA : 0 ≤ A := add_nonneg
    (mul_nonneg (by norm_num) hL) (norm_nonneg criticalZeta)
  have hpos : 0 < A + K + 1 := by linarith only [hA, hK]
  have hAC : A ≤ A + K + 1 := by linarith only [hK]
  have hKC : K ≤ A + K + 1 := by linarith only [hA]
  refine ⟨A + K + 1, hpos, ?_⟩
  intro z
  have hsrc : ‖borderedSource z.1‖ ≤ L * ‖z‖ :=
    (e109_borderedSource_norm_le K hLambda z.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le z) hL)
  have hfst : ‖(borderedInverse z).1‖ ≤ A * ‖z‖ := by
    calc
      _ ≤ 65 * ‖borderedSource z.1‖ + ‖z.2‖ * ‖criticalZeta‖ :=
        e109_borderedInverse_fst_norm_le z
      _ ≤ 65 * (L * ‖z‖) + ‖z‖ * ‖criticalZeta‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hsrc (by norm_num))
          (mul_le_mul_of_nonneg_right (norm_snd_le z) (norm_nonneg criticalZeta))
      _ = A * ‖z‖ := by
        change 65 * (L * ‖z‖) + ‖z‖ * ‖criticalZeta‖ =
          (65 * L + ‖criticalZeta‖) * ‖z‖
        ring
  have hsnd : ‖(borderedInverse z).2‖ ≤ K * ‖z‖ := by
    change ‖borderedLambda z.1‖ ≤ K * ‖z‖
    rw [Real.norm_eq_abs]
    exact (hLambda z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) hK)
  exact norm_prod_le_iff.mpr
    ⟨hfst.trans (mul_le_mul_of_nonneg_right hAC (norm_nonneg z)),
      hsnd.trans (mul_le_mul_of_nonneg_right hKC (norm_nonneg z))⟩

/-- The critical bordered derivative is a Banach-space isomorphism. -/
theorem criticalFowlerBordered_isomorphism :
    ∃ B : (FowlerX × ℝ) ≃L[ℝ] (FowlerY × ℝ),
      ∀ z, B z = criticalFowlerBordered z := by
  have hi : Function.Injective criticalFowlerBordered :=
    Function.LeftInverse.injective borderedInverse_left
  have hs : Function.Surjective criticalFowlerBordered :=
    Function.RightInverse.surjective borderedInverse_right
  have hk : criticalFowlerBordered.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hr : criticalFowlerBordered.range = ⊤ := LinearMap.range_eq_top.mpr hs
  exact ⟨ContinuousLinearEquiv.ofBijective criticalFowlerBordered hk hr, fun _ => rfl⟩

/-- Data of an implicit Fowler branch near the critical exponent. -/
structure FowlerBranch where
  /-- The radius of the exponent interval. -/
  radius : ℝ
  /-- The family of Fowler pulses. -/
  pulse : ℝ → FowlerX
  /-- The logarithm of the radial dilation ratio. -/
  logRatio : ℝ → ℝ

/-- The open exponent interval of a Fowler branch. -/
def fowlerBranchInterval (B : FowlerBranch) : Set ℝ :=
  Set.Ioo (5 - B.radius) (5 + B.radius)

/-- The implicit equation, regularity, and phase conditions on a Fowler branch. -/
structure IsFowlerBranch (B : FowlerBranch) : Prop where
  /-- The branch is defined on a nontrivial exponent interval. -/
  radius_pos : 0 < B.radius
  /-- The branch interval lies inside the Fowler window. -/
  radius_lt_half : B.radius < 1 / 2
  /-- The pulse depends continuously differentiably on the exponent. -/
  pulse_contDiff : ContDiffOn ℝ 1 B.pulse (fowlerBranchInterval B)
  /-- The logarithmic dilation depends continuously differentiably on the exponent. -/
  logRatio_contDiff : ContDiffOn ℝ 1 B.logRatio (fowlerBranchInterval B)
  /-- The pulse at the critical exponent is the explicit critical pulse. -/
  pulse_critical : B.pulse 5 = criticalPulse
  /-- The critical dilation is one. -/
  logRatio_critical : B.logRatio 5 = 0
  /-- The branch solves both the Fowler equation and the phase condition. -/
  equation : ∀ p ∈ fowlerBranchInterval B, fowlerSystem p (B.pulse p, B.logRatio p) = 0
  /-- The pulse is nonzero with a uniformly positive value at the phase point. -/
  origin_lower : ∀ p ∈ fowlerBranchInterval B,
    criticalPulseAmplitude / 2 < pulseValue (B.pulse p) 0

/-- Adding the exponent as an output makes the full derivative an invertible triangular map. -/
theorem fowler_augmented_derivative_isomorphism :
    ∃ D : (ℝ × (FowlerX × ℝ)) ≃L[ℝ] (ℝ × (FowlerY × ℝ)),
      HasFDerivAt
        (fun z : ℝ × (FowlerX × ℝ) => (z.1, fowlerSystem z.1 z.2))
        D.toContinuousLinearMap (5, (criticalPulse, 0)) := by
  let A := fderiv ℝ (fun z : ℝ × (FowlerX × ℝ) => fowlerSystem z.1 z.2)
    (5, (criticalPulse, 0))
  let D : (ℝ × (FowlerX × ℝ)) →L[ℝ] (ℝ × (FowlerY × ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ (FowlerX × ℝ)).prod A
  have hzero (z : FowlerX × ℝ) : D (0, z) = (0, criticalFowlerBordered z) := by
    rcases z with ⟨h, l⟩
    change (0, A (0, (h, l))) = (0, criticalFowlerBordered (h, l))
    dsimp only [A]
    rw [criticalFowler_system_direction, criticalFowlerBordered_apply]
    simp
  have hiB : Function.Injective criticalFowlerBordered :=
    Function.LeftInverse.injective borderedInverse_left
  have hi : Function.Injective D := by
    rintro ⟨p, x⟩ ⟨q, y⟩ he
    have hpq : p = q := congrArg Prod.fst he
    subst q
    have hsub : D ((p, x) - (p, y)) = 0 := by rw [map_sub, he, sub_self]
    have hs : ((p, x) - (p, y)) = (0, x - y) := by
      apply Prod.ext
      · change p - p = 0
        exact sub_self p
      · rfl
    rw [hs, hzero] at hsub
    have hz : criticalFowlerBordered (x - y) = 0 := congrArg Prod.snd hsub
    have hxy : x - y = 0 := hiB (hz.trans (map_zero _).symm)
    exact congrArg (Prod.mk p) (sub_eq_zero.mp hxy)
  have hs : Function.Surjective D := by
    rintro ⟨p, y⟩
    let v := borderedInverse (y - (D (p, 0)).2)
    refine ⟨(p, 0) + (0, v), ?_⟩
    rw [map_add, hzero]
    apply Prod.ext
    · change p + 0 = p
      exact add_zero p
    · change (D (p, 0)).2 + criticalFowlerBordered v = y
      dsimp only [v]
      rw [borderedInverse_right]
      abel
  let E := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  refine ⟨E, ?_⟩
  change HasFDerivAt (fun z : ℝ × (FowlerX × ℝ) => (z.1, fowlerSystem z.1 z.2))
    D (5, (criticalPulse, 0))
  exact hasFDerivAt_fst.prodMk fowlerSystem_hasStrictFDerivAt.hasFDerivAt

/-- Evaluation of the zeroth physical jet at the phase point is a bounded functional. -/
def fowlerOriginCLM : FowlerX →L[ℝ] ℝ :=
  ({ toFun := fun w => fowlerComponent w 0 0
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : FowlerX →ₗ[ℝ] ℝ).mkContinuous 1
    (fun w => by
      change ‖fowlerComponent w 0 0‖ ≤ 1 * ‖w‖
      rw [one_mul]
      exact ((fowlerComponent w 0).norm_coe_le_norm 0).trans
        (fowlerComponent_norm_le w 0))

/-- At the critical pulse, the physical evaluation equals its positive amplitude. -/
theorem criticalPulse_origin :
    pulseValue criticalPulse 0 = criticalPulseAmplitude := by
  have hv : pulseValue criticalPulse = criticalPulseFun :=
    fowlerLiftX_value criticalPulseFun 10 criticalPulseFun_contDiff criticalPulseFun_bound
  rw [hv]
  simp [criticalPulseFun]

/-- A nontrivial C¹ Fowler branch exists by the bordered implicit function theorem. -/
theorem exists_fowler_branch : ∃ B : FowlerBranch, IsFowlerBranch B := by
  let H : (ℝ × (FowlerX × ℝ)) → (ℝ × (FowlerY × ℝ)) :=
    fun z => (z.1, fowlerSystem z.1 z.2)
  have ho : IsOpen (fowlerWindow ×ˢ (Set.univ : Set (FowlerX × ℝ))) :=
    isOpen_Ioo.prod isOpen_univ
  have hm : (5, (criticalPulse, (0 : ℝ))) ∈
      fowlerWindow ×ˢ (Set.univ : Set (FowlerX × ℝ)) := by norm_num [fowlerWindow]
  have hc : ContDiffAt ℝ 1 H (5, (criticalPulse, 0)) :=
    contDiffAt_fst.prodMk (fowlerSystem_contDiffOn.contDiffAt (ho.mem_nhds hm))
  obtain ⟨D, hd⟩ := fowler_augmented_derivative_isomorphism
  have hd' : HasFDerivAt H D.toContinuousLinearMap (5, (criticalPulse, 0)) := hd
  let g : (ℝ × (FowlerY × ℝ)) → (ℝ × (FowlerX × ℝ)) :=
    hc.localInverse hd' one_ne_zero
  have hH : H (5, (criticalPulse, 0)) = (5, 0) := by
    change (5, fowlerSystem 5 (criticalPulse, 0)) = (5, 0)
    rw [fowlerSystem_critical]
  have hg : ContDiffAt ℝ 1 g (5, 0) := by
    have hh := hc.to_localInverse hd' one_ne_zero
    rw [hH] at hh
    exact hh
  have hg0 : g (5, 0) = (5, (criticalPulse, 0)) := by
    have hh := hc.localInverse_apply_image hd' one_ne_zero
    rw [hH] at hh
    exact hh
  have hgH : ∀ᶠ z in 𝓝 ((5 : ℝ), (0 : FowlerY × ℝ)), H (g z) = z := by
    have hh := (hc.hasStrictFDerivAt' hd' one_ne_zero).eventually_right_inverse
    rw [hH] at hh
    exact hh
  let Z : ℝ → FowlerX × ℝ := fun p => (g (p, 0)).2
  have hcurve : ContDiffAt ℝ 1 (fun p : ℝ => (p, (0 : FowlerY × ℝ))) 5 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hZ : ContDiffAt ℝ 1 Z 5 := (hg.comp 5 hcurve).snd
  have hZ0 : Z 5 = (criticalPulse, 0) := congrArg Prod.snd hg0
  have hEq : ∀ᶠ p in 𝓝 (5 : ℝ), fowlerSystem p (Z p) = 0 := by
    filter_upwards [hcurve.continuousAt.tendsto.eventually hgH] with p hp
    have h₁ : (g (p, 0)).1 = p := congrArg Prod.fst hp
    have h₂ : fowlerSystem (g (p, 0)).1 (g (p, 0)).2 = 0 := congrArg Prod.snd hp
    change fowlerSystem p (g (p, 0)).2 = 0
    rwa [h₁] at h₂
  have hval : ContinuousAt (fun p => pulseValue (Z p).1 0) 5 := by
    simp_rw [pulseValue, fowlerValue_zero_eq]
    exact fowlerOriginCLM.continuous.continuousAt.comp hZ.fst.continuousAt
  have hv0 : pulseValue (Z 5).1 0 = criticalPulseAmplitude := by
    rw [hZ0]
    exact criticalPulse_origin
  have hp : ∀ᶠ p in 𝓝 (5 : ℝ), criticalPulseAmplitude / 2 < pulseValue (Z p).1 0 := by
    apply hval.tendsto
    rw [hv0]
    exact Ioi_mem_nhds (by linarith [e109_criticalAmplitude_bounds.1])
  have hn : ∀ᶠ p in 𝓝 (5 : ℝ),
      ContDiffAt ℝ 1 Z p ∧ fowlerSystem p (Z p) = 0 ∧
        criticalPulseAmplitude / 2 < pulseValue (Z p).1 0 :=
    (hZ.eventually (by norm_num)).and (hEq.and hp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  let sigma := min r (1 / 4 : ℝ)
  have hs : 0 < sigma := lt_min hr (by norm_num)
  have hsR : sigma ≤ r := min_le_left _ _
  have hsQ : sigma ≤ 1 / 4 := min_le_right _ _
  let B : FowlerBranch := ⟨sigma, (fun p => (Z p).1), (fun p => (Z p).2)⟩
  have hb (p : ℝ) (hp : p ∈ fowlerBranchInterval B) :
      ContDiffAt ℝ 1 Z p ∧ fowlerSystem p (Z p) = 0 ∧
        criticalPulseAmplitude / 2 < pulseValue (Z p).1 0 := by
    apply hball
    apply Metric.mem_ball.mpr
    rw [Real.dist_eq]
    change 5 - sigma < p ∧ p < 5 + sigma at hp
    exact (abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩).trans_le hsR
  have hzcd : ContDiffOn ℝ 1 Z (fowlerBranchInterval B) :=
    fun p hp => (hb p hp).1.contDiffWithinAt
  refine ⟨B, hs, by linarith, hzcd.fst, hzcd.snd, ?_, ?_, ?_, ?_⟩
  · exact congrArg Prod.fst hZ0
  · exact congrArg Prod.snd hZ0
  · intro p hp
    change fowlerSystem p ((Z p).1, (Z p).2) = 0
    exact (hb p hp).2.1
  · exact fun p hp => (hb p hp).2.2

/-- Integrals of positive powers of the hyperbolic secant. -/
def sechIntegral (m : ℝ) : ℝ := ∫ t, Real.cosh t ^ (-m)

/-- A positive hyperbolic secant power is integrable. -/
theorem sech_integrable (m : ℝ) (hm : 0 < m) :
    Integrable (fun t : ℝ => Real.cosh t ^ (-m)) := by
  have hc : Continuous (fun t : ℝ => Real.cosh t ^ (-m)) :=
    Real.continuous_cosh.rpow_const fun t => Or.inl (Real.cosh_pos t).ne'
  refine ((e109_exp_abs_integrable m hm).const_mul ((2 : ℝ) ^ m)).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [] with t
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos t).le _)]
  have h := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < Real.exp |t| / 2) (e109_cosh_exp_bounds t).1 (neg_nonpos.mpr hm.le)
  refine h.trans_eq ?_
  rw [Real.div_rpow (by positivity) (by norm_num) _, ← Real.exp_mul,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have he : |t| * -m = -m * |t| := mul_comm _ _
  rw [he, mul_comm]

/-- The recurrence for hyperbolic secant integrals. -/
theorem sechIntegral_recurrence (m : ℝ) (hm : 0 < m) :
    sechIntegral (m + 2) = m / (m + 1) * sechIntegral m := by
  let g : ℝ → ℝ := fun t => Real.sinh t * Real.cosh t ^ (-(m + 1))
  let d : ℝ → ℝ := fun t =>
    (m + 1) * Real.cosh t ^ (-(m + 2)) - m * Real.cosh t ^ (-m)
  have hd (t : ℝ) : HasDerivAt g (d t) t := by
    have h := (Real.hasDerivAt_sinh t).mul (e109_cosh_power_hasDerivAt (-(m + 1)) t)
    apply h.congr_deriv
    dsimp [d]
    have hshift : -(m + 1) - 1 = -(m + 2) := by ring
    rw [hshift,
      e109_cosh_shift t (-(m + 2)) (-(m + 1)) 1 (by push_cast; ring),
      e109_cosh_shift t (-(m + 2)) (-m) 2 (by push_cast; ring)]
    simp only [pow_one]
    ring_nf
    rw [Real.sinh_sq t]
    ring
  have hgi : Integrable g := by
    have hc : Continuous g := Real.continuous_sinh.mul
      (Real.continuous_cosh.rpow_const fun t => Or.inl (Real.cosh_pos t).ne')
    refine (sech_integrable m hm).mono' hc.aestronglyMeasurable ?_
    filter_upwards [] with t
    dsimp [g]
    have hc0 : 0 ≤ Real.cosh t ^ (-(m + 1)) :=
      Real.rpow_nonneg (Real.cosh_pos t).le _
    change |Real.sinh t * Real.cosh t ^ (-(m + 1))| ≤ Real.cosh t ^ (-m)
    rw [abs_mul, abs_of_nonneg hc0,
      e109_cosh_shift t (-(m + 1)) (-m) 1 (by push_cast; ring), pow_one]
    rw [mul_comm (Real.cosh t ^ (-(m + 1))) (Real.cosh t)]
    exact mul_le_mul_of_nonneg_right (e109_abs_sinh_le_cosh t) hc0
  have hd₁ := (sech_integrable (m + 2) (by linarith)).const_mul (m + 1)
  have hd₂ := (sech_integrable m hm).const_mul m
  have hdi : Integrable d := hd₁.sub hd₂
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := (0 : ℝ))
    (fun t _ => hd t) hdi.integrableOn hgi.integrableOn
  have hb := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := (0 : ℝ))
    (fun t _ => hd t) hdi.integrableOn hgi.integrableOn
  have he := integral_of_hasDerivAt_of_tendsto hd hdi hb ht
  dsimp [d] at he
  rw [integral_sub hd₁ hd₂, integral_const_mul, integral_const_mul, sub_self] at he
  unfold sechIntegral
  -- Solve the integrated linear identity without dividing by zero.
  have hm1 : m + 1 ≠ 0 := by linarith
  field_simp [hm1]
  linarith only [he]

/-- The squared derivative integral of the critical pulse. -/
def criticalDerivativeMass : ℝ := ∫ t, criticalPulseDerivative t ^ 2

/-- The weighted squared derivative integral of the critical pulse. -/
def criticalWeightedDerivativeMass : ℝ :=
  ∫ t, criticalPulseFun t ^ 4 * criticalPulseDerivative t ^ 2

/-- The fourth power of the critical amplitude is three quarters. -/
theorem e109_criticalAmplitude_pow_four : criticalPulseAmplitude ^ 4 = 3 / 4 := by
  unfold criticalPulseAmplitude
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3 / 4) (1 / 4) 4]
  norm_num

/-- The fourth power of the critical pulse as a single inverse cosine power. -/
theorem e109_criticalPulse_pow_four (t : ℝ) :
    criticalPulseFun t ^ 4 = (3 / 4 : ℝ) * Real.cosh t ^ (-2 : ℝ) := by
  rw [criticalPulseFun, mul_pow, e109_criticalAmplitude_pow_four,
    ← Real.rpow_mul_natCast (Real.cosh_pos t).le (-(1 / 2)) 4]
  congr 1
  norm_num

/-- Pointwise square of the normalized critical derivative. -/
theorem e109_criticalDerivative_sq (t : ℝ) :
    criticalPulseDerivative t ^ 2 = criticalPulseAmplitude ^ 2 / 4 *
      (Real.cosh t ^ (-1 : ℝ) - Real.cosh t ^ (-3 : ℝ)) := by
  have he : -(3 / 2 : ℝ) * (2 : ℝ) = -3 := by norm_num
  have hs : (Real.cosh t ^ (-(3 / 2 : ℝ))) ^ (2 : ℕ) =
      Real.cosh t ^ (-3 : ℝ) := by
    simpa only [Nat.cast_ofNat, he] using
      (Real.rpow_mul_natCast (Real.cosh_pos t).le (-(3 / 2)) 2).symm
  rw [e109_criticalPulseDerivative_zeta, zetaFun, mul_pow, mul_pow, hs]
  rw [e109_cosh_shift t (-3) (-1) 2 (by norm_num), Real.sinh_sq t]
  ring

/-- Pointwise weighted square of the critical derivative. -/
theorem e109_criticalWeightedDerivative_sq (t : ℝ) :
    criticalPulseFun t ^ 4 * criticalPulseDerivative t ^ 2 =
      3 * criticalPulseAmplitude ^ 2 / 16 *
        (Real.cosh t ^ (-3 : ℝ) - Real.cosh t ^ (-5 : ℝ)) := by
  rw [e109_criticalPulse_pow_four, e109_criticalDerivative_sq]
  have h₁ : Real.cosh t ^ (-2 : ℝ) * Real.cosh t ^ (-1 : ℝ) =
      Real.cosh t ^ (-3 : ℝ) := by
    rw [← Real.rpow_add (Real.cosh_pos t)]
    congr 1
    ring
  have h₂ : Real.cosh t ^ (-2 : ℝ) * Real.cosh t ^ (-3 : ℝ) =
      Real.cosh t ^ (-5 : ℝ) := by
    rw [← Real.rpow_add (Real.cosh_pos t)]
    congr 1
    ring
  calc
    _ = 3 * criticalPulseAmplitude ^ 2 / 16 *
        (Real.cosh t ^ (-2 : ℝ) * Real.cosh t ^ (-1 : ℝ) -
          Real.cosh t ^ (-2 : ℝ) * Real.cosh t ^ (-3 : ℝ)) := by ring
    _ = _ := by rw [h₁, h₂]

/-- Evaluation of the critical squared derivative integral. -/
theorem criticalDerivativeMass_eq :
    criticalDerivativeMass = criticalPulseAmplitude ^ 2 * sechIntegral 1 / 8 := by
  unfold criticalDerivativeMass
  simp_rw [e109_criticalDerivative_sq]
  rw [integral_const_mul, integral_sub (sech_integrable 1 (by norm_num))
    (sech_integrable 3 (by norm_num))]
  change criticalPulseAmplitude ^ 2 / 4 * (sechIntegral 1 - sechIntegral 3) = _
  have h := sechIntegral_recurrence 1 (by norm_num)
  norm_num at h
  rw [h]
  ring

/-- Evaluation of the weighted critical squared derivative integral. -/
theorem criticalWeightedDerivativeMass_eq :
    criticalWeightedDerivativeMass =
      3 * criticalPulseAmplitude ^ 2 * sechIntegral 1 / 128 := by
  unfold criticalWeightedDerivativeMass
  simp_rw [e109_criticalWeightedDerivative_sq]
  rw [integral_const_mul, integral_sub (sech_integrable 3 (by norm_num))
    (sech_integrable 5 (by norm_num))]
  change 3 * criticalPulseAmplitude ^ 2 / 16 * (sechIntegral 3 - sechIntegral 5) = _
  have h₁ := sechIntegral_recurrence 1 (by norm_num)
  have h₂ := sechIntegral_recurrence 3 (by norm_num)
  norm_num at h₁ h₂
  rw [h₂, h₁]
  ring

/-- The logarithmic parameter term is orthogonal to the translation pulse. -/
theorem critical_log_pairing :
    (∫ t, criticalPulseFun t ^ 5 * Real.log (criticalPulseFun t) *
      criticalPulseDerivative t) = 0 := by
  let g : ℝ → ℝ := fun t =>
    criticalPulseFun t ^ 5 * Real.log (criticalPulseFun t) * criticalPulseDerivative t
  have hg : Continuous g :=
    ((criticalPulseFun_contDiff.continuous.pow 5).mul
      (criticalPulseFun_contDiff.continuous.log
        fun t => (e109_criticalPulse_bounds t).1.ne')).mul
      (criticalPulseFun_contDiff.continuous_deriv (by norm_num))
  have hi : Integrable g := by
    refine ((e109_exp_abs_integrable (2 / 3) (by norm_num)).const_mul 2).mono'
      hg.aestronglyMeasurable ?_
    filter_upwards [] with t
    obtain ⟨hp, hp₁⟩ := e109_criticalPulse_bounds t
    have hlog := Real.abs_log_mul_self_rpow_lt (criticalPulseFun t) 4 hp hp₁ (by norm_num)
    rw [Real.rpow_ofNat (criticalPulseFun t) 4] at hlog
    have he : criticalPulseFun t ^ 5 * Real.log (criticalPulseFun t) =
        criticalPulseFun t * (Real.log (criticalPulseFun t) * criticalPulseFun t ^ 4) := by ring
    have hplog : |criticalPulseFun t ^ 5 * Real.log (criticalPulseFun t)| ≤
        criticalPulseFun t := by
      rw [he, abs_mul, abs_of_pos hp]
      exact mul_le_of_le_one_right hp.le (hlog.le.trans (by norm_num))
    have hpu : criticalPulseFun t ≤ Real.exp (-|t| / 3) * 2 := by
      calc
        _ = Real.exp (-|t| / 3) * (fowlerWeight t * criticalPulseFun t) := by
          rw [← mul_assoc, mul_comm (Real.exp (-|t| / 3)) (fowlerWeight t),
            fowler_weight_decode_factor, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (fowler_critical_weighted_bound t)
          (Real.exp_pos _).le
    rw [Real.norm_eq_abs]
    change |criticalPulseFun t ^ 5 * Real.log (criticalPulseFun t) *
      criticalPulseDerivative t| ≤ 2 * Real.exp (-(2 / 3 : ℝ) * |t|)
    rw [abs_mul]
    calc
      _ ≤ (Real.exp (-|t| / 3) * 2) * Real.exp (-|t| / 3) :=
        mul_le_mul (hplog.trans hpu) (e109_criticalPulseDerivative_decay t)
          (abs_nonneg _) (by positivity)
      _ = 2 * (Real.exp (-|t| / 3) * Real.exp (-|t| / 3)) := by ring
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring_nf
  have he (t : ℝ) : criticalPulseFun (-t) = criticalPulseFun t := by
    simp only [criticalPulseFun, Real.cosh_neg]
  have hd (t : ℝ) : criticalPulseDerivative (-t) = -criticalPulseDerivative t := by
    rw [e109_criticalPulseDerivative_zeta, e109_criticalPulseDerivative_zeta]
    simp only [zetaFun, Real.sinh_neg, Real.cosh_neg]
    ring
  have ho : (fun t => g (-t)) = fun t => -g t := by
    funext t
    dsimp [g]
    rw [he, hd]
    ring
  have hin : Integrable (fun t => g (-t)) := by
    rw [ho]
    exact hi.neg
  have hsum : (∫ t, g t + g (-t)) = 0 := by
    have hz : (fun t => g t + g (-t)) = 0 := by
      funext t
      rw [congrFun ho t]
      simp
    rw [hz]
    simp
  rw [integral_add hi hin, integral_neg_eq_self g volume] at hsum
  change (∫ t, g t) = 0
  linarith

/-- Pairing a decoded target with the critical translation derivative is integrable. -/
theorem fowler_pair_derivative_integrable (f : FowlerY) :
    Integrable (fun t => fowlerDecode f t * criticalPulseDerivative t) := by
  have he : (fun t => fowlerDecode f t * criticalPulseDerivative t) =
      fun t => (-criticalPulseAmplitude / 2) * (fowlerDecode f t * zetaFun t) := by
    funext t
    rw [e109_criticalPulseDerivative_zeta]
    ring
  rw [he]
  exact (fowlerCompatibility_integrable f).const_mul _

/-- The compatibility condition annihilates the critical linearized operator
when paired with the critical translation derivative. -/
theorem criticalFowler_pair_derivative (w : FowlerX) :
    (∫ t, fowlerDecode (criticalFowlerLinear w) t * criticalPulseDerivative t) = 0 := by
  have he : (fun t => fowlerDecode (criticalFowlerLinear w) t * criticalPulseDerivative t) =
      fun t => (-criticalPulseAmplitude / 2) *
        (fowlerDecode (criticalFowlerLinear w) t * zetaFun t) := by
    funext t
    rw [e109_criticalPulseDerivative_zeta]
    ring
  rw [he, integral_const_mul]
  change (-criticalPulseAmplitude / 2) * fowlerCompatibility (criticalFowlerLinear w) = 0
  rw [fowlerCompatibility_linear, mul_zero]

/-- A differentiable implicit branch has a vanishing derivative of its bordered equation. -/
theorem fowlerBranch_differentiated_equation (B : FowlerBranch) (hB : IsFowlerBranch B) :
    criticalFowlerLinear (deriv B.pulse 5) -
        deriv B.logRatio 5 • criticalBorderSource -
        (1 / 4 : ℝ) • fowlerComponent criticalPulse 1 - criticalLogSource = 0 := by
  have hm : (5 : ℝ) ∈ fowlerBranchInterval B := by
    change 5 - B.radius < 5 ∧ 5 < 5 + B.radius
    constructor <;> linarith [hB.radius_pos]
  have ho : IsOpen (fowlerBranchInterval B) := isOpen_Ioo
  have hw : HasDerivAt B.pulse (deriv B.pulse 5) 5 :=
    ((hB.pulse_contDiff.contDiffAt (ho.mem_nhds hm)).differentiableAt
      (by norm_num)).hasDerivAt
  have hl : HasDerivAt B.logRatio (deriv B.logRatio 5) 5 :=
    ((hB.logRatio_contDiff.contDiffAt (ho.mem_nhds hm)).differentiableAt
      (by norm_num)).hasDerivAt
  have hbase : ((5 : ℝ), (B.pulse 5, B.logRatio 5)) = (5, (criticalPulse, 0)) := by
    rw [hB.pulse_critical, hB.logRatio_critical]
  have h := fowlerSystem_hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq 5
    ((hasDerivAt_id' (5 : ℝ)).prodMk (hw.prodMk hl)) hbase.symm
  have hd : HasDerivAt (fun p => fowlerSystem p (B.pulse p, B.logRatio p))
      (criticalFowlerLinear (deriv B.pulse 5) -
        deriv B.logRatio 5 • criticalBorderSource -
        (1 / 4 : ℝ) • fowlerComponent criticalPulse 1 - criticalLogSource,
        fowlerValue (deriv B.pulse 5) 1 0) 5 := by
    apply h.congr_deriv
    rw [criticalFowler_system_direction]
    simp
  have he : (fun p => fowlerSystem p (B.pulse p, B.logRatio p)) =ᶠ[𝓝 (5 : ℝ)]
      (fun _ => (0 : FowlerY × ℝ)) := by
    filter_upwards [ho.mem_nhds hm] with p hp
    exact hB.equation p hp
  have hz := (hasDerivAt_const (5 : ℝ) (0 : FowlerY × ℝ)).congr_of_eventuallyEq he
  exact congrArg Prod.fst (hd.deriv.symm.trans hz.deriv)

/-- Pairing the differentiated implicit equation determines the branch slope. -/
theorem fowlerBranch_slope_formula (B : FowlerBranch) (hB : IsFowlerBranch B) :
    deriv B.logRatio 5 =
      -criticalDerivativeMass / (20 * criticalWeightedDerivativeMass) := by
  let w := deriv B.pulse 5
  let l := deriv B.logRatio 5
  have hL : criticalFowlerLinear w - l • criticalBorderSource -
      (1 / 4 : ℝ) • fowlerComponent criticalPulse 1 - criticalLogSource = 0 :=
    fowlerBranch_differentiated_equation B hB
  have he : criticalFowlerLinear w = l • criticalBorderSource +
      (1 / 4 : ℝ) • fowlerComponent criticalPulse 1 + criticalLogSource := by
    calc
      _ = (criticalFowlerLinear w - l • criticalBorderSource -
          (1 / 4 : ℝ) • fowlerComponent criticalPulse 1 - criticalLogSource) +
          (l • criticalBorderSource + (1 / 4 : ℝ) • fowlerComponent criticalPulse 1 +
            criticalLogSource) := by abel
      _ = _ := by rw [hL, zero_add]
  have hpair := criticalFowler_pair_derivative w
  rw [he] at hpair
  let F : ℝ → ℝ := fun t => fowlerDecode criticalBorderSource t * criticalPulseDerivative t
  let G : ℝ → ℝ := fun t =>
    fowlerDecode (fowlerComponent criticalPulse 1) t * criticalPulseDerivative t
  let J : ℝ → ℝ := fun t => fowlerDecode criticalLogSource t * criticalPulseDerivative t
  have hiF : Integrable F := fowler_pair_derivative_integrable _
  have hiG : Integrable G := fowler_pair_derivative_integrable _
  have hiJ : Integrable J := fowler_pair_derivative_integrable _
  have hsum : (fun t => fowlerDecode (l • criticalBorderSource +
      (1 / 4 : ℝ) • fowlerComponent criticalPulse 1 + criticalLogSource) t *
        criticalPulseDerivative t) = fun t => l * F t + (1 / 4 : ℝ) * G t + J t := by
    funext t
    simp only [fowler_decode_add, fowler_decode_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [F, G, J]
    ring
  have hFl : Integrable (fun t => l * F t) := hiF.const_mul l
  have hGq : Integrable (fun t => (1 / 4 : ℝ) * G t) := hiG.const_mul (1 / 4 : ℝ)
  have hFG : Integrable (fun t => l * F t + (1 / 4 : ℝ) * G t) := hFl.add hGq
  have hsplit : (∫ t, l * F t + (1 / 4 : ℝ) * G t + J t) =
      l * (∫ t, F t) + (1 / 4 : ℝ) * (∫ t, G t) + ∫ t, J t := by
    calc
      _ = (∫ t, l * F t + (1 / 4 : ℝ) * G t) + ∫ t, J t :=
        integral_add hFG hiJ
      _ = ((∫ t, l * F t) + ∫ t, (1 / 4 : ℝ) * G t) + ∫ t, J t :=
        congrArg (fun a : ℝ => a + ∫ t, J t) (integral_add hFl hGq)
      _ = _ := by rw [integral_const_mul l F, integral_const_mul (1 / 4 : ℝ) G]
  rw [hsum, hsplit] at hpair
  have hF : (∫ t, F t) = criticalBorderDenominator := by
    have hh : fowlerDecode criticalBorderSource = criticalBorderSourceFun :=
      e109_decode_liftY _ _ _ _
    unfold criticalBorderDenominator
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp only [F]
    rw [hh, criticalBorderSourceFun]
    ring
  have hG : (∫ t, G t) = criticalDerivativeMass := by
    unfold criticalDerivativeMass
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp only [G]
    rw [criticalPulse_first_decode, pow_two]
  have hJ : (∫ t, J t) = 0 := by
    have hh : fowlerDecode criticalLogSource = criticalLogSourceFun :=
      e109_decode_liftY _ _ _ _
    simp only [J, hh, criticalLogSourceFun]
    exact critical_log_pairing
  rw [hF, hG, hJ, add_zero] at hpair
  have hDen : criticalBorderDenominator = 5 * criticalWeightedDerivativeMass := by
    unfold criticalBorderDenominator criticalWeightedDerivativeMass
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  have hnon : criticalWeightedDerivativeMass ≠ 0 := by
    intro hz
    exact criticalBorderDenominator_pos.ne' (by rw [hDen, hz, mul_zero])
  change l = -criticalDerivativeMass / (20 * criticalWeightedDerivativeMass)
  apply (eq_div_iff (mul_ne_zero (by norm_num) hnon)).mpr
  rw [hDen] at hpair
  nlinarith only [hpair]

/-- The logarithmic dilation branch has derivative minus four fifteenths at criticality. -/
theorem fowlerBranch_logRatio_deriv (B : FowlerBranch) (hB : IsFowlerBranch B) :
    deriv B.logRatio 5 = -4 / 15 := by
  rw [fowlerBranch_slope_formula B hB, criticalDerivativeMass_eq,
    criticalWeightedDerivativeMass_eq]
  have hD : criticalBorderDenominator = 5 * criticalWeightedDerivativeMass := by
    unfold criticalBorderDenominator criticalWeightedDerivativeMass
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  have hJ : criticalWeightedDerivativeMass ≠ 0 := by
    intro h
    exact criticalBorderDenominator_pos.ne' (by rw [hD, h, mul_zero])
  have hK : sechIntegral 1 ≠ 0 := by
    intro h
    exact hJ (by rw [criticalWeightedDerivativeMass_eq, h, mul_zero, zero_div])
  field_simp [e109_criticalAmplitude_bounds.1.ne', hK]; ring

/-- The logarithmic dilation is positive immediately below the critical exponent. -/
theorem fowlerBranch_logRatio_pos_left (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ∃ sigma : ℝ, 0 < sigma ∧ sigma ≤ B.radius ∧
      ∀ p ∈ Set.Ioo (5 - sigma) 5, 0 < B.logRatio p := by
  have hm : (5 : ℝ) ∈ fowlerBranchInterval B := by
    change 5 - B.radius < 5 ∧ 5 < 5 + B.radius
    constructor <;> linarith [hB.radius_pos]
  have ho : IsOpen (fowlerBranchInterval B) := isOpen_Ioo
  have hd : HasDerivAt B.logRatio (-(4 / 15 : ℝ)) 5 := by
    have hc := hB.logRatio_contDiff.contDiffAt (ho.mem_nhds hm)
    have h := (hc.differentiableAt (by norm_num)).hasDerivAt
    rw [fowlerBranch_logRatio_deriv B hB] at h
    exact h.congr_deriv (by ring)
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  have hn : {p : ℝ | slope B.logRatio 5 p < 0} ∈ 𝓝[Set.Iio (5 : ℝ)] 5 :=
    ht.eventually (Iio_mem_nhds (by norm_num : -(4 / 15 : ℝ) < 0))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hn
  refine ⟨min ε B.radius, lt_min hε hB.radius_pos, min_le_right _ _, ?_⟩
  intro p hp
  have hdist : dist p 5 < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hp.2)]
    linarith [hp.1, min_le_left ε B.radius]
  have hs : slope B.logRatio 5 p < 0 := hball ⟨hdist, hp.2⟩
  rw [slope_def_field, hB.logRatio_critical, sub_zero] at hs
  rcases div_neg_iff.mp hs with h | h
  · exact h.1
  · exact False.elim ((not_lt_of_ge (sub_nonpos.mpr hp.2.le)) h.2)

/-- The critical pulse derivative is the normalized decaying homogeneous solution. -/
theorem criticalPulseDerivative_zeta (t : ℝ) :
    criticalPulseDerivative t = -criticalPulseAmplitude / 2 * zetaFun t := by
  exact e109_criticalPulseDerivative_zeta t

/-- Varying only the exponent gives the explicit critical parameter derivative. -/
theorem fowlerSystem_parameter_hasDerivAt :
    HasDerivAt (fun p : ℝ => fowlerSystem p (criticalPulse, 0))
      (-(1 / 4 : ℝ) • fowlerComponent criticalPulse 1 - criticalLogSource, 0) 5 := by
  have hd := fowlerSystem_hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt 5
    ((hasDerivAt_id' (5 : ℝ)).prodMk
      (hasDerivAt_const (5 : ℝ) (criticalPulse, (0 : ℝ))))
  apply hd.congr_deriv
  change fderiv ℝ (fun z : ℝ × (FowlerX × ℝ) => fowlerSystem z.1 z.2)
      (5, (criticalPulse, 0)) (1, (0, 0)) = _
  rw [criticalFowler_system_direction]
  have hzero : criticalFowlerLinear (0 : FowlerX) = 0 := by
    simp [criticalFowlerLinear, fowlerComponent]
  have hphase : fowlerValue (0 : FowlerX) 1 0 = 0 := by
    rw [fowlerValue_zero_eq]
    rfl
  rw [hzero, hphase]
  apply Prod.ext
  · simp only [zero_smul, sub_zero, one_smul, zero_sub]
    apply BoundedContinuousFunction.ext
    intro t
    change -((1 / 4 : ℝ) * fowlerComponent criticalPulse 1 t) - criticalLogSource t =
      -(1 / 4 : ℝ) * fowlerComponent criticalPulse 1 t - criticalLogSource t
    ring
  · rfl

/-- The complete critical derivative includes the exponent and bordered variable terms. -/
theorem fowlerSystem_fderiv_critical (b lambda : ℝ) (h : FowlerX) :
    fderiv ℝ (fun z : ℝ × (FowlerX × ℝ) => fowlerSystem z.1 z.2)
      (5, (criticalPulse, 0)) (b, (h, lambda)) =
        (criticalFowlerLinear h - lambda • criticalBorderSource -
          (b / 4) • fowlerComponent criticalPulse 1 - b • criticalLogSource,
          fowlerValue h 1 0) := by
  exact criticalFowler_system_direction b lambda h

/-- The logarithmic source pairing is absolutely integrable. -/
theorem critical_log_pairing_integrable :
    Integrable (fun t => criticalPulseFun t ^ 5 * Real.log (criticalPulseFun t) *
      criticalPulseDerivative t) := by
  have hi := e109_pair_integrable criticalLogSource zetaFun zetaFun_contDiff.continuous
    (fun t => (critical_fundamental_bounds t).1)
  have hlog : fowlerDecode criticalLogSource = criticalLogSourceFun :=
    e109_decode_liftY _ _ _ _
  rw [hlog] at hi
  have he : (fun t => criticalPulseFun t ^ 5 * Real.log (criticalPulseFun t) *
      criticalPulseDerivative t) = (fun t : ℝ =>
        (-criticalPulseAmplitude / 2) * (criticalLogSourceFun t * zetaFun t)) := by
    funext t
    rw [criticalLogSourceFun, e109_criticalPulseDerivative_zeta]
    ring
  rw [he]
  exact hi.const_mul _

end QED.E109
end

end

section
-- source module QED.E109.FastProfile

/-!
# Positive fast radial profiles

The positive Green formula reconstructs a regular radial function. Uniform source tails give
weighted convergence of the profile and its first two radial derivatives along the implicit branch.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace QED.E109

/-- A nonzero solution of the Fowler equation in the exponent window. -/
structure IsFowlerSolution (p : ℝ) (w : FowlerX) (ell : ℝ) : Prop where
  /-- The exponent lies in the fixed Fowler window. -/
  exponent : p ∈ fowlerWindow
  /-- The weighted Fowler residual vanishes. -/
  equation : fowlerResidual p w ell = 0
  /-- The function is nonzero with positive value at the phase point. -/
  origin_pos : 0 < pulseValue w 0

/-- Every point of an implicit Fowler branch is a nonzero Fowler solution. -/
theorem fowlerBranch_isSolution (B : FowlerBranch) (hB : IsFowlerBranch B)
    (p : ℝ) (hp : p ∈ fowlerBranchInterval B) :
    IsFowlerSolution p (B.pulse p) (B.logRatio p) := by
  refine ⟨?_, ?_, ?_⟩
  · have hr := hB.radius_lt_half
    change 5 - B.radius < p ∧ p < 5 + B.radius at hp
    change 9 / 2 < p ∧ p < 11 / 2
    constructor <;> linarith [hp.1, hp.2]
  · exact congrArg Prod.fst (hB.equation p hp)
  · have ha : 0 < criticalPulseAmplitude := by
      unfold criticalPulseAmplitude
      positivity
    linarith [hB.origin_lower p hp]

/-- The nonnegative translated power source in the Fowler equation. -/
def fowlerSource (p : ℝ) (w : FowlerX) (ell t : ℝ) : ℝ :=
  positivePower p (pulseValue w (t + ell))

/-- The moment determining the radial value at the origin. -/
def originMoment (p : ℝ) (w : FowlerX) (ell : ℝ) : ℝ :=
  ∫ t, Real.exp (-alpha p * t) * fowlerSource p w ell t

/-- The moment determining the coefficient of the inverse-radius tail. -/
def tailMoment (p : ℝ) (w : FowlerX) (ell : ℝ) : ℝ :=
  ∫ t, Real.exp (beta p * t) * fowlerSource p w ell t

/-- Positivity of every exponent in the Fowler window. -/
theorem fastProfile_exponent_pos (p : ℝ) (hp : p ∈ fowlerWindow) : 0 < p := by
  change 9 / 2 < p ∧ p < 11 / 2 at hp
  linarith [hp.1]

/-- The positive-part source is nonnegative. -/
theorem fastProfile_source_nonneg (p : ℝ) (w : FowlerX) (ell t : ℝ) :
    0 ≤ fowlerSource p w ell t :=
  Real.rpow_nonneg (le_max_right _ _) _

/-- Continuity of the translated positive-part source. -/
theorem fastProfile_source_continuous (p : ℝ) (w : FowlerX) (ell : ℝ)
    (hp : p ∈ fowlerWindow) : Continuous (fowlerSource p w ell) := by
  unfold fowlerSource positivePower
  exact (Real.continuous_rpow_const (fastProfile_exponent_pos p hp).le).comp
    (((pulseValue_contDiff w).continuous.comp (continuous_id.add continuous_const)).max
      continuous_const)

/-- Exponential translation bounds control each individual source. -/
theorem fastProfile_source_bound_of_norm (p : ℝ) (w : FowlerX) (ell M : ℝ)
    (hp : p ∈ fowlerWindow) (hM : 0 ≤ M)
    (hw : Real.exp (|ell| / 3) * ‖fowlerComponent w 0‖ ≤ M) (t : ℝ) :
    fowlerSource p w ell t ≤ M ^ p * Real.exp (-(3 / 2 : ℝ) * |t|) := by
  have ht := fowlerTranslate_bound ell (fowlerComponent w 0) t
  change Real.exp (|t| / 3) * |pulseValue w (t + ell)| ≤ _ at ht
  have hv : |pulseValue w (t + ell)| ≤ M * Real.exp (-|t| / 3) := calc
    _ = Real.exp (-|t| / 3) *
        (Real.exp (|t| / 3) * |pulseValue w (t + ell)|) := by
      rw [← mul_assoc, ← Real.exp_add]
      have hz : -|t| / 3 + |t| / 3 = 0 := by ring
      rw [hz, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-|t| / 3) * M :=
      mul_le_mul_of_nonneg_left (ht.trans hw) (Real.exp_pos _).le
    _ = _ := mul_comm _ _
  have hm : max (pulseValue w (t + ell)) 0 ≤ M * Real.exp (-|t| / 3) :=
    (max_le_iff.mpr ⟨le_abs_self _, abs_nonneg _⟩).trans hv
  unfold fowlerSource positivePower
  calc
    _ ≤ (M * Real.exp (-|t| / 3)) ^ p :=
      Real.rpow_le_rpow (le_max_right _ _) hm (fastProfile_exponent_pos p hp).le
    _ = M ^ p * Real.exp ((- |t| / 3) * p) := by
      rw [Real.mul_rpow hM (Real.exp_pos _).le, ← Real.exp_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hM _)
      apply Real.exp_le_exp.mpr
      have hrate := fowler_source_rate p hp
      nlinarith [mul_nonneg (sub_nonneg.mpr hrate.le) (abs_nonneg t)]

/-- A source bounded at rate three halves has both weighted moment bounds. -/
theorem fastProfile_moment_bound (p : ℝ) (w : FowlerX) (ell C a t : ℝ)
    (hC : 0 ≤ C) (ha : |a| ≤ 4 / 7)
    (hs : fowlerSource p w ell t ≤ C * Real.exp (-(3 / 2 : ℝ) * |t|)) :
    |Real.exp (a * t) * fowlerSource p w ell t| ≤
      C * Real.exp (-(13 / 14 : ℝ) * |t|) := by
  have ht : a * t ≤ (4 / 7 : ℝ) * |t| := calc
    _ ≤ |a * t| := le_abs_self _
    _ = |a| * |t| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (fastProfile_source_nonneg _ _ _ _))]
  calc
    _ ≤ Real.exp (a * t) * (C * Real.exp (-(3 / 2 : ℝ) * |t|)) :=
      mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ = C * Real.exp (a * t + (-(3 / 2 : ℝ) * |t|)) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hC

/-- The exponential majorant is integrable on the full real line. -/
theorem fastProfile_exp_abs_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|)) := by
  have hL : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun t ht => by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic
  have hR : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
  have hU := hL.union hR
  rw [Set.Iic_union_Ioi, integrableOn_univ] at hU
  exact hU

/-- Both characteristic source moments are absolutely integrable. -/
theorem fowler_moments_integrable (p : ℝ) (w : FowlerX) (ell : ℝ)
    (hp : p ∈ fowlerWindow) :
    Integrable (fun t => Real.exp (-alpha p * t) * fowlerSource p w ell t) ∧
      Integrable (fun t => Real.exp (beta p * t) * fowlerSource p w ell t) := by
  let M : ℝ := Real.exp (|ell| / 3) * ‖fowlerComponent w 0‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hs := fastProfile_source_bound_of_norm p w ell M hp hM le_rfl
  obtain ⟨ha, ha', hb, hb'⟩ := fowler_characteristic_bounds p hp
  have hα : |-alpha p| ≤ 4 / 7 := by
    rw [abs_neg, abs_of_pos (by linarith : 0 < alpha p)]
    exact ha'.le
  have hβ : |beta p| ≤ 4 / 7 := by
    rw [abs_of_pos (by linarith : 0 < beta p)]
    exact hb'.le
  have hi := (fastProfile_exp_abs_integrable (13 / 14) (by norm_num)).const_mul (M ^ p)
  have H (a : ℝ) (ha : |a| ≤ 4 / 7) :
      Integrable (fun t => Real.exp (a * t) * fowlerSource p w ell t) := by
    have hc : Continuous (fun t => Real.exp (a * t) * fowlerSource p w ell t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (fastProfile_source_continuous p w ell hp)
    refine hi.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro t
    rw [Real.norm_eq_abs]
    exact fastProfile_moment_bound p w ell (M ^ p) a t
      (Real.rpow_nonneg hM _) ha (hs t)
  exact ⟨H (-alpha p) hα, H (beta p) hβ⟩

/-- Unweighting a lifted target recovers its original value. -/
theorem fastProfile_decode_lift (f : ℝ → ℝ) (C : ℝ) (hc : Continuous f)
    (hb : ∀ t, fowlerWeight t * |f t| ≤ C) (t : ℝ) :
    fowlerDecode (fowlerLiftY f C hc hb) t = f t := by
  change Real.exp (-|t| / 3) * (Real.exp (|t| / 3) * f t) = f t
  rw [← mul_assoc, ← Real.exp_add]
  have he : -|t| / 3 + |t| / 3 = 0 := by ring
  rw [he, Real.exp_zero, one_mul]

/-- The weighted residual identity gives the physical ODE. -/
theorem fastProfile_ode (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (t : ℝ) :
    -deriv (deriv (pulseValue w)) t +
        (alpha p - beta p) * deriv (pulseValue w) t +
          (alpha p * beta p) * pulseValue w t = fowlerSource p w ell t := by
  have hp : 1 ≤ p := by
    have he := h.exponent
    change 9 / 2 < p ∧ p < 11 / 2 at he
    linarith [he.1]
  have hpow : fowlerDecode (fowlerPower p (fowlerTranslation (ell, w))) t =
      fowlerSource p w ell t := by
    unfold fowlerPower
    rw [dif_pos hp, fastProfile_decode_lift]
    unfold fowlerSource fowlerTranslation fowlerTranslate pulseValue fowlerValue
    rw [fastProfile_decode_lift]
  have hz := congrArg (fun f : FowlerY => f t) h.equation
  change -(fowlerComponent w 2 t) + (alpha p - beta p) * fowlerComponent w 1 t +
    (alpha p * beta p) * fowlerComponent w 0 t -
      fowlerPower p (fowlerTranslation (ell, w)) t = 0 at hz
  rw [pulseValue_second_deriv, pulseValue_deriv, ← hpow]
  change -(Real.exp (-|t| / 3) * fowlerComponent w 2 t) +
    (alpha p - beta p) * (Real.exp (-|t| / 3) * fowlerComponent w 1 t) +
    (alpha p * beta p) * (Real.exp (-|t| / 3) * fowlerComponent w 0 t) =
      Real.exp (-|t| / 3) * fowlerPower p (fowlerTranslation (ell, w)) t
  linear_combination Real.exp (-|t| / 3) * hz

/-- Every decoded jet level is bounded by its weighted supremum norm. -/
theorem fastProfile_jet_bound (w : FowlerX) (j : Fin 3) (t : ℝ) :
    ‖fowlerValue w j t‖ ≤ ‖fowlerComponent w j‖ := by
  have hE : Real.exp (-|t| / 3) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t])
  change ‖Real.exp (-|t| / 3) * fowlerComponent w j t‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ 1 * ‖fowlerComponent w j t‖ :=
      mul_le_mul_of_nonneg_right hE (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact (fowlerComponent w j).norm_coe_le_norm t

/-- A bounded factor times a vanishing exponential also vanishes. -/
theorem fastProfile_integrating_factor_limit (l : Filter ℝ) (a : ℝ) (f : ℝ → ℝ)
    (M : ℝ) (hf : ∀ t, ‖f t‖ ≤ M)
    (he : Tendsto (fun t : ℝ => Real.exp (a * t)) l (𝓝 0)) :
    Tendsto (fun t => Real.exp (a * t) * f t) l (𝓝 0) := by
  have hb (t : ℝ) : ‖Real.exp (a * t) * f t‖ ≤ Real.exp (a * t) * M := by
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hf t) (Real.exp_pos _).le
  have ht : Tendsto (fun t => Real.exp (a * t) * M) l (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using he.mul_const M
  rw [Metric.tendsto_nhds] at ht ⊢
  intro e he'
  filter_upwards [ht e he'] with t ht'
  rw [dist_zero_right] at ht' ⊢
  exact (hb t).trans_lt ((le_abs_self _).trans_lt (by
    simpa only [Real.norm_eq_abs] using ht'))

/-- The compatible jet supplies the derivative of the first derivative. -/
theorem fastProfile_hasDerivAt_deriv (w : FowlerX) (t : ℝ) :
    HasDerivAt (deriv (pulseValue w)) (deriv (deriv (pulseValue w)) t) t := by
  rw [pulseValue_second_deriv]
  have he : deriv (pulseValue w) = fowlerValue w 1 := funext (pulseValue_deriv w)
  rw [he]
  exact w.property.2 t

/-- The left integrating factor differentiates to the positive weighted source. -/
theorem fastProfile_left_factor_deriv (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (t : ℝ) :
    HasDerivAt (fun r => Real.exp (beta p * r) *
      (alpha p * pulseValue w r - deriv (pulseValue w) r))
      (Real.exp (beta p * t) * fowlerSource p w ell t) t := by
  have h1 : HasDerivAt (pulseValue w) (deriv (pulseValue w) t) t :=
    ((pulseValue_contDiff w).differentiable (by norm_num) t).hasDerivAt
  have he := (Real.hasDerivAt_exp (beta p * t)).comp t
    (hasDerivAt_const_mul (x := t) (beta p))
  have hcoef :
      (Real.exp (beta p * t) * beta p) *
          (alpha p * pulseValue w t - deriv (pulseValue w) t) +
        Real.exp (beta p * t) *
          (alpha p * deriv (pulseValue w) t - deriv (deriv (pulseValue w)) t) =
        Real.exp (beta p * t) * fowlerSource p w ell t := by
    rw [← fastProfile_ode p w ell h t]
    ring
  rw [← hcoef]
  exact he.mul ((h1.const_mul (alpha p)).sub (fastProfile_hasDerivAt_deriv w t))

/-- The right integrating factor differentiates to minus the weighted source. -/
theorem fastProfile_right_factor_deriv (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (t : ℝ) :
    HasDerivAt (fun r => Real.exp (-alpha p * r) *
      (beta p * pulseValue w r + deriv (pulseValue w) r))
      (-(Real.exp (-alpha p * t) * fowlerSource p w ell t)) t := by
  have h1 : HasDerivAt (pulseValue w) (deriv (pulseValue w) t) t :=
    ((pulseValue_contDiff w).differentiable (by norm_num) t).hasDerivAt
  have he := (Real.hasDerivAt_exp (-alpha p * t)).comp t
    (hasDerivAt_const_mul (x := t) (-alpha p))
  have hcoef :
      (Real.exp (-alpha p * t) * -alpha p) *
          (beta p * pulseValue w t + deriv (pulseValue w) t) +
        Real.exp (-alpha p * t) *
          (beta p * deriv (pulseValue w) t + deriv (deriv (pulseValue w)) t) =
        -(Real.exp (-alpha p * t) * fowlerSource p w ell t) := by
    rw [← fastProfile_ode p w ell h t]
    ring
  rw [← hcoef]
  exact he.mul ((h1.const_mul (beta p)).add (fastProfile_hasDerivAt_deriv w t))

/-- The integrating factors vanish at their respective infinite endpoints. -/
theorem fastProfile_factor_limits (p : ℝ) (w : FowlerX) (hp : p ∈ fowlerWindow) :
    Tendsto (fun r => Real.exp (beta p * r) *
      (alpha p * pulseValue w r - deriv (pulseValue w) r)) atBot (𝓝 0) ∧
    Tendsto (fun r => Real.exp (-alpha p * r) *
      (beta p * pulseValue w r + deriv (pulseValue w) r)) atTop (𝓝 0) := by
  obtain ⟨ha, ha', hb, hb'⟩ := fowler_characteristic_bounds p hp
  have hα : 0 < alpha p := by linarith
  have hβ : 0 < beta p := by linarith
  have h0 (r : ℝ) : ‖pulseValue w r‖ ≤ ‖fowlerComponent w 0‖ :=
    fastProfile_jet_bound w 0 r
  have h1 (r : ℝ) : ‖deriv (pulseValue w) r‖ ≤ ‖fowlerComponent w 1‖ := by
    rw [pulseValue_deriv]
    exact fastProfile_jet_bound w 1 r
  constructor
  · apply fastProfile_integrating_factor_limit atBot (beta p) _
      (‖alpha p‖ * ‖fowlerComponent w 0‖ + ‖fowlerComponent w 1‖)
    · intro r
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h0 r) (norm_nonneg _)) (h1 r)
    · exact Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_pos hβ).2 tendsto_id)
  · apply fastProfile_integrating_factor_limit atTop (-alpha p) _
      (‖beta p‖ * ‖fowlerComponent w 0‖ + ‖fowlerComponent w 1‖)
    · intro r
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h0 r) (norm_nonneg _)) (h1 r)
    · exact Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hα)).2 tendsto_id)

/-- The positive Green formula for a decaying Fowler solution. -/
theorem fowler_green_formula (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (t : ℝ) :
    pulseValue w t =
      Real.exp (-beta p * t) *
        (∫ r in Set.Iic t, Real.exp (beta p * r) * fowlerSource p w ell r) +
      Real.exp (alpha p * t) *
        (∫ r in Set.Ioi t, Real.exp (-alpha p * r) * fowlerSource p w ell r) := by
  obtain ⟨hiA, hiM⟩ := fowler_moments_integrable p w ell h.exponent
  obtain ⟨hL, hR⟩ := fastProfile_factor_limits p w h.exponent
  have hl : (∫ r in Set.Iic t, Real.exp (beta p * r) * fowlerSource p w ell r) =
      Real.exp (beta p * t) * (alpha p * pulseValue w t - deriv (pulseValue w) t) := by
    have hh := integral_Iic_of_hasDerivAt_of_tendsto' (a := t)
      (fun r _ => fastProfile_left_factor_deriv p w ell h r) hiM.integrableOn hL
    simpa only [sub_zero] using hh
  have hr : (∫ r in Set.Ioi t, Real.exp (-alpha p * r) * fowlerSource p w ell r) =
      Real.exp (-alpha p * t) * (beta p * pulseValue w t + deriv (pulseValue w) t) := by
    have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t)
      (fun r _ => fastProfile_right_factor_deriv p w ell h r) hiA.neg.integrableOn hR
    rw [integral_neg, zero_sub] at hh
    exact neg_injective hh
  have hp : 1 < p := by
    have he := h.exponent
    change 9 / 2 < p ∧ p < 11 / 2 at he
    linarith [he.1]
  have hab := (scaling_identities p hp).2.1
  have e1 : Real.exp (-beta p * t) * Real.exp (beta p * t) = 1 := by
    rw [← Real.exp_add]
    have he : -beta p * t + beta p * t = 0 := by ring
    rw [he, Real.exp_zero]
  have e2 : Real.exp (alpha p * t) * Real.exp (-alpha p * t) = 1 := by
    rw [← Real.exp_add]
    have he : alpha p * t + -alpha p * t = 0 := by ring
    rw [he, Real.exp_zero]
  rw [hl, hr, ← mul_assoc, e1, one_mul, ← mul_assoc, e2, one_mul]
  linear_combination -pulseValue w t * hab

/-- A finite full moment is positive using the phase-point positivity. -/
theorem fastProfile_positive_moment (p : ℝ) (w : FowlerX) (ell a : ℝ)
    (h : IsFowlerSolution p w ell)
    (hi : Integrable (fun r => Real.exp (a * r) * fowlerSource p w ell r)) :
    0 < ∫ r, Real.exp (a * r) * fowlerSource p w ell r := by
  have hc : Continuous (fun r => Real.exp (a * r) * fowlerSource p w ell r) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (fastProfile_source_continuous p w ell h.exponent)
  apply integral_pos_of_integrable_nonneg_nonzero (x := -ell) hc hi
  · intro r
    exact mul_nonneg (Real.exp_pos _).le (fastProfile_source_nonneg p w ell r)
  · apply ne_of_gt
    unfold fowlerSource positivePower
    rw [neg_add_cancel, max_eq_left h.origin_pos.le]
    exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h.origin_pos _)

/-- A nonzero Fowler solution is strictly positive everywhere. -/
theorem fowler_solution_pos (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (t : ℝ) : 0 < pulseValue w t := by
  obtain ⟨hiA, hiM⟩ := fowler_moments_integrable p w ell h.exponent
  let F : ℝ → ℝ := fun r => Real.exp (beta p * r) * fowlerSource p w ell r
  let G : ℝ → ℝ := fun r => Real.exp (-alpha p * r) * fowlerSource p w ell r
  have hiF : Integrable F := hiM
  have hiG : Integrable G := hiA
  have hF : ∀ r, 0 ≤ F r := fun r =>
    mul_nonneg (Real.exp_pos _).le (fastProfile_source_nonneg p w ell r)
  have hG : ∀ r, 0 ≤ G r := fun r =>
    mul_nonneg (Real.exp_pos _).le (fastProfile_source_nonneg p w ell r)
  rw [fowler_green_formula p w ell h t]
  change 0 < Real.exp (-beta p * t) * (∫ r in Set.Iic t, F r) +
    Real.exp (alpha p * t) * (∫ r in Set.Ioi t, G r)
  have hL : 0 ≤ ∫ r in Set.Iic t, F r := integral_nonneg hF
  have hR : 0 ≤ ∫ r in Set.Ioi t, G r := integral_nonneg hG
  by_contra! hn
  have hL0 : (∫ r in Set.Iic t, F r) = 0 := by
    by_contra hne
    have hp : 0 < ∫ r in Set.Iic t, F r := lt_of_le_of_ne hL (Ne.symm hne)
    linarith [mul_pos (Real.exp_pos (-beta p * t)) hp,
      mul_nonneg (Real.exp_pos (alpha p * t)).le hR]
  have hR0 : (∫ r in Set.Ioi t, G r) = 0 := by
    rw [hL0, mul_zero, zero_add] at hn
    by_contra hne
    have hp : 0 < ∫ r in Set.Ioi t, G r := lt_of_le_of_ne hR (Ne.symm hne)
    exact (not_lt_of_ge hn) (mul_pos (Real.exp_pos _) hp)
  have heR := (integral_eq_zero_iff_of_nonneg hG hiG.integrableOn).mp hR0
  have heR' : F =ᵐ[volume.restrict (Set.Ioi t)] 0 := by
    filter_upwards [heR] with r hr
    change Real.exp (-alpha p * r) * fowlerSource p w ell r = 0 at hr
    change Real.exp (beta p * r) * fowlerSource p w ell r = 0
    rcases mul_eq_zero.mp hr with hr | hr
    · exact ((Real.exp_pos _).ne' hr).elim
    · rw [hr, mul_zero]
  have hM0 : (∫ r, F r) = 0 := by
    rw [← integral_add_compl (s := Set.Iic t) measurableSet_Iic hiF,
      Set.compl_Iic, hL0, zero_add]
    exact (integral_eq_zero_iff_of_nonneg hF hiF.integrableOn).mpr heR'
  exact (ne_of_gt (fastProfile_positive_moment p w ell (beta p) h hiM)) hM0

/-- Both asymptotic moments of a nonzero Fowler solution are strictly positive. -/
theorem fowler_moments_pos (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    0 < originMoment p w ell ∧ 0 < tailMoment p w ell := by
  obtain ⟨hA, hM⟩ := fowler_moments_integrable p w ell h.exponent
  exact ⟨fastProfile_positive_moment p w ell (-alpha p) h hA,
    fastProfile_positive_moment p w ell (beta p) h hM⟩

/-- A continuous map is locally bounded in norm, uniformly within its domain. -/
theorem fastProfile_norm_bound_near {X : Type*} [NormedAddCommGroup X]
    (f : ℝ → X) (S : Set ℝ) (hf : ContinuousWithinAt f S 5) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ S, |p - 5| < d → ‖f p‖ ≤ ‖f 5‖ + 1 := by
  obtain ⟨d, hd, hnear⟩ := Metric.continuousWithinAt_iff.mp hf 1 zero_lt_one
  refine ⟨d, hd, ?_⟩
  intro p hp hdist
  have hdist' : dist p 5 < d := by
    rw [Real.dist_eq]
    exact hdist
  have h := hnear hp hdist'
  rw [dist_eq_norm] at h
  calc
    ‖f p‖ = ‖f p - f 5 + f 5‖ := by rw [sub_add_cancel]
    _ ≤ ‖f p - f 5‖ + ‖f 5‖ := norm_add_le _ _
    _ ≤ 1 + ‖f 5‖ := add_le_add h.le le_rfl
    _ = _ := add_comm _ _

/-- The zeroth weighted component has norm at most the full jet norm. -/
theorem fastProfile_component_zero_bound (w : FowlerX) :
    ‖fowlerComponent w 0‖ ≤ ‖w‖ := calc
  _ ≤ ‖fowlerComponent w 0‖ + ‖fowlerComponent w 1‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  _ ≤ ‖fowlerComponent w 0‖ + ‖fowlerComponent w 1‖ + ‖fowlerComponent w 2‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  _ = ‖w‖ := (fowlerX_norm w).symm

/-- Near criticality the pulse component and logarithmic shift have common bounds. -/
theorem fastProfile_branch_local_bounds (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ∃ sigma : ℝ, 0 < sigma ∧ sigma ≤ B.radius ∧
      ∀ p ∈ Set.Ioo (5 - sigma) (5 + sigma),
        ‖fowlerComponent (B.pulse p) 0‖ ≤ ‖B.pulse 5‖ + 1 ∧
          |B.logRatio p| ≤ 1 := by
  have h5 : (5 : ℝ) ∈ fowlerBranchInterval B := by
    change 5 - B.radius < 5 ∧ 5 < 5 + B.radius
    constructor <;> linarith only [hB.radius_pos]
  obtain ⟨d₁, hd₁, h₁⟩ := fastProfile_norm_bound_near B.pulse
    (fowlerBranchInterval B) (hB.pulse_contDiff.continuousOn 5 h5)
  obtain ⟨d₂, hd₂, h₂⟩ := fastProfile_norm_bound_near B.logRatio
    (fowlerBranchInterval B) (hB.logRatio_contDiff.continuousOn 5 h5)
  let sigma : ℝ := min B.radius (min d₁ d₂)
  have hs : 0 < sigma := lt_min hB.radius_pos (lt_min hd₁ hd₂)
  have hsB : sigma ≤ B.radius := min_le_left _ _
  refine ⟨sigma, hs, hsB, ?_⟩
  intro p hp
  have hp' : p ∈ fowlerBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    exact ⟨by linarith only [hp.1, hsB], by linarith only [hp.2, hsB]⟩
  have hpabs : |p - 5| < sigma :=
    abs_lt.mpr ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
  have hd₁' : sigma ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂' : sigma ≤ d₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hnorm := h₁ p hp' (hpabs.trans_le hd₁')
  have hell := h₂ p hp' (hpabs.trans_le hd₂')
  rw [hB.logRatio_critical, norm_zero, zero_add, Real.norm_eq_abs] at hell
  exact ⟨(fastProfile_component_zero_bound (B.pulse p)).trans hnorm, hell⟩

/-- A positive norm bound gives a uniform exponential source constant. -/
theorem fastProfile_uniform_source_constant (N : ℝ) (hN : 1 ≤ N) :
    1 ≤ Real.exp (1 / 3 : ℝ) * N := by
  have he : 1 ≤ Real.exp (1 / 3 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
  calc
    (1 : ℝ) = 1 * 1 := by norm_num
    _ ≤ _ := mul_le_mul he hN zero_le_one (Real.exp_pos _).le

/-- The source has a common exponential bound on a smaller branch interval. -/
theorem fowlerBranch_source_bound (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ∃ sigma C : ℝ, 0 < sigma ∧ sigma ≤ B.radius ∧ 0 < C ∧
      ∀ p ∈ Set.Ioo (5 - sigma) (5 + sigma), ∀ t : ℝ,
        0 ≤ fowlerSource p (B.pulse p) (B.logRatio p) t ∧
          fowlerSource p (B.pulse p) (B.logRatio p) t ≤
            C * Real.exp (-(3 / 2 : ℝ) * |t|) := by
  obtain ⟨sigma, hs, hsB, hloc⟩ := fastProfile_branch_local_bounds B hB
  let N : ℝ := ‖B.pulse 5‖ + 1
  let M : ℝ := Real.exp (1 / 3) * N
  have hN : 1 ≤ N := le_add_of_nonneg_left (norm_nonneg (B.pulse 5))
  have hM : 1 ≤ M := fastProfile_uniform_source_constant N hN
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  refine ⟨sigma, M ^ (11 / 2 : ℝ), hs, hsB,
    Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _, ?_⟩
  intro p hp t
  have hp' : p ∈ fowlerBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    exact ⟨by linarith only [hp.1, hsB], by linarith only [hp.2, hsB]⟩
  obtain ⟨hcomp, hell⟩ := hloc p hp
  have hExp : Real.exp (|B.logRatio p| / 3) ≤ Real.exp (1 / 3 : ℝ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hell (by norm_num))
  have hM' : Real.exp (|B.logRatio p| / 3) * ‖fowlerComponent (B.pulse p) 0‖ ≤ M :=
    mul_le_mul hExp hcomp (norm_nonneg _) (Real.exp_pos _).le
  have hpw := (fowlerBranch_isSolution B hB p hp').exponent
  have hpmax : p ≤ 11 / 2 := le_of_lt hpw.2
  refine ⟨fastProfile_source_nonneg _ _ _ _, ?_⟩
  exact (fastProfile_source_bound_of_norm p (B.pulse p) (B.logRatio p) M hpw
    hM0 hM' t).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM hpmax)
      (Real.exp_pos _).le)

/-- A common integrable majorant controls both branch moments. -/
theorem fowlerBranch_moment_majorant (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ∃ sigma C : ℝ, 0 < sigma ∧ sigma ≤ B.radius ∧ 0 < C ∧
      ∀ p ∈ Set.Ioo (5 - sigma) (5 + sigma), ∀ t : ℝ,
        |Real.exp (-alpha p * t) * fowlerSource p (B.pulse p) (B.logRatio p) t| ≤
            C * Real.exp (-(13 / 14 : ℝ) * |t|) ∧
          |Real.exp (beta p * t) * fowlerSource p (B.pulse p) (B.logRatio p) t| ≤
            C * Real.exp (-(13 / 14 : ℝ) * |t|) := by
  obtain ⟨sigma, C, hs, hsB, hC, hsource⟩ := fowlerBranch_source_bound B hB
  refine ⟨sigma, C, hs, hsB, hC, ?_⟩
  intro p hp t
  have hp' : p ∈ fowlerBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  obtain ⟨ha, ha', hb, hb'⟩ :=
    fowler_characteristic_bounds p (fowlerBranch_isSolution B hB p hp').exponent
  have hα : |-alpha p| ≤ 4 / 7 := by
    rw [abs_neg, abs_of_pos (by linarith : 0 < alpha p)]
    exact ha'.le
  have hβ : |beta p| ≤ 4 / 7 := by
    rw [abs_of_pos (by linarith : 0 < beta p)]
    exact hb'.le
  exact ⟨fastProfile_moment_bound p (B.pulse p) (B.logRatio p) C (-alpha p) t
      hC.le hα (hsource p hp t).2,
    fastProfile_moment_bound p (B.pulse p) (B.logRatio p) C (beta p) t
      hC.le hβ (hsource p hp t).2⟩

/-- The characteristic exponent is continuous on the open Fowler branch interval. -/
theorem fowlerBranch_alpha_continuous (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ContinuousOn alpha (fowlerBranchInterval B) := by
  unfold alpha
  exact continuousOn_const.div (continuous_id.continuousOn.sub continuousOn_const)
    (fun p hp => by
      change 5 - B.radius < p ∧ p < 5 + B.radius at hp
      exact ne_of_gt (by linarith only [hp.1, hB.radius_lt_half] : 0 < p - 1))

/-- Evaluation of the translated pulse and its positive power is continuous in the exponent. -/
theorem fowlerBranch_source_continuous_exponent (B : FowlerBranch) (hB : IsFowlerBranch B)
    (t : ℝ) :
    ContinuousOn (fun p => fowlerSource p (B.pulse p) (B.logRatio p) t)
      (fowlerBranchInterval B) := by
  let S := fowlerBranchInterval B
  let T : ℝ → FowlerY := fun p => fowlerTranslation (B.logRatio p, B.pulse p)
  have hT : ContinuousOn T S :=
    fowlerTranslation_contDiff.continuous.comp_continuousOn
      (hB.logRatio_contDiff.continuousOn.prodMk hB.pulse_contDiff.continuousOn)
  have hev : Continuous (fun f : FowlerY => f t) :=
    (BoundedContinuousFunction.lipschitz_eval_const t).continuous
  have hd : ContinuousOn (fun p => fowlerDecode (T p) t) S := by
    change ContinuousOn (fun p => Real.exp (-|t| / 3) * T p t) S
    exact continuousOn_const.mul (hev.comp_continuousOn hT)
  have he : (fun p => fowlerDecode (T p) t) =
      fun p => pulseValue (B.pulse p) (t + B.logRatio p) := by
    funext p
    unfold T fowlerTranslation fowlerTranslate
    rw [fastProfile_decode_lift]; rfl
  rw [he] at hd
  unfold fowlerSource positivePower
  have hm : Continuous (fun x : ℝ => max x 0) :=
    continuous_id.max continuous_const
  exact ContinuousOn.rpow (hm.comp_continuousOn hd) continuous_id.continuousOn
    (fun p hp => Or.inr (fastProfile_exponent_pos p
      (fowlerBranch_isSolution B hB p hp).exponent))

/-- A bound on the full jet norm gives the weighted source a uniform exponential majorant. -/
theorem fastProfile_weighted_source_bound (p : ℝ) (w : FowlerX) (ell N a : ℝ)
    (hp : p ∈ fowlerWindow) (hN : 1 ≤ N)
    (hM : Real.exp (|ell| / 3) * ‖w‖ ≤ N) (ha : |a| ≤ 4 / 7) (t : ℝ) :
    ‖Real.exp (a * t) * fowlerSource p w ell t‖ ≤
      N ^ (11 / 2 : ℝ) * Real.exp (-(13 / 14 : ℝ) * |t|) := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hcomp : Real.exp (|ell| / 3) * ‖fowlerComponent w 0‖ ≤ N :=
    (mul_le_mul_of_nonneg_left (fastProfile_component_zero_bound w)
      (Real.exp_pos _).le).trans hM
  have hsource := fastProfile_source_bound_of_norm p w ell N hp hN0 hcomp
  have hpow : N ^ p ≤ N ^ (11 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN hp.2.le
  rw [Real.norm_eq_abs]
  exact (fastProfile_moment_bound p w ell (N ^ p) a t
    (Real.rpow_nonneg hN0 _) ha (hsource t)).trans
      (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)

/-- A continuous real-valued local bound supplies an integrable exponential majorant. -/
theorem fastProfile_integral_continuous_of_bound (S : Set ℝ) (F : ℝ → ℝ → ℝ)
    (M : ℝ → ℝ) (hMc : ContinuousOn M S) (hMn : ∀ p ∈ S, 0 ≤ M p)
    (hc : ∀ p ∈ S, Continuous (F p))
    (hb : ∀ p ∈ S, ∀ N : ℝ, 1 ≤ N → M p ≤ N → ∀ t : ℝ,
      ‖F p t‖ ≤ N ^ (11 / 2 : ℝ) * Real.exp (-(13 / 14 : ℝ) * |t|))
    (ht : ∀ t : ℝ, ContinuousOn (fun p => F p t) S) :
    ContinuousOn (fun p => ∫ t, F p t) S := by
  intro p₀ hp₀
  obtain ⟨d, hd, hnear⟩ := Metric.continuousWithinAt_iff.mp (hMc p₀ hp₀) 1 zero_lt_one
  let N : ℝ := M p₀ + 1
  have hN : 1 ≤ N := le_add_of_nonneg_left (hMn p₀ hp₀)
  refine continuousWithinAt_of_dominated (μ := (volume : Measure ℝ))
    (F := F) (s := S) (x₀ := p₀)
    (bound := fun t => N ^ (11 / 2 : ℝ) * Real.exp (-(13 / 14 : ℝ) * |t|))
    ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hc p hp).aestronglyMeasurable
  · have hball : Metric.ball p₀ d ∈ 𝓝[S] p₀ :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p₀ hd)
    filter_upwards [self_mem_nhdsWithin, hball] with p hp hpd
    have hMp : M p ≤ N := by
      have hh := hnear hp (Metric.mem_ball.mp hpd)
      rw [Real.dist_eq] at hh
      change M p ≤ M p₀ + 1
      linarith only [(abs_lt.mp hh).2]
    exact Filter.Eventually.of_forall (hb p hp N hN hMp)
  · exact (fastProfile_exp_abs_integrable (13 / 14) (by norm_num)).const_mul _
  · exact Filter.Eventually.of_forall (fun t => ht t p₀ hp₀)

/-- Local exponential domination gives continuity of a characteristic weighted moment. -/
theorem fowlerBranch_weighted_moment_continuous (B : FowlerBranch) (hB : IsFowlerBranch B)
    (a : ℝ → ℝ) (ha : ContinuousOn a (fowlerBranchInterval B))
    (hab : ∀ p ∈ fowlerBranchInterval B, |a p| ≤ 4 / 7) :
    ContinuousOn (fun p => ∫ t, Real.exp (a p * t) *
      fowlerSource p (B.pulse p) (B.logRatio p) t) (fowlerBranchInterval B) := by
  let S := fowlerBranchInterval B
  let M : ℝ → ℝ := fun p => Real.exp (|B.logRatio p| / 3) * ‖B.pulse p‖
  let F : ℝ → ℝ → ℝ := fun p t =>
    Real.exp (a p * t) * fowlerSource p (B.pulse p) (B.logRatio p) t
  change ContinuousOn (fun p => ∫ t, F p t) S
  refine fastProfile_integral_continuous_of_bound S F M ?_ ?_ ?_ ?_ ?_
  · exact (Real.continuous_exp.comp_continuousOn
      (hB.logRatio_contDiff.continuousOn.abs.div_const 3)).mul
        hB.pulse_contDiff.continuousOn.norm
  · intro p _
    exact mul_nonneg (Real.exp_pos (|B.logRatio p| / 3)).le (norm_nonneg (B.pulse p))
  · intro p hp
    have hpw := (fowlerBranch_isSolution B hB p hp).exponent
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (fastProfile_source_continuous p (B.pulse p) (B.logRatio p) hpw)
  · intro p hp N hN hMp t
    exact fastProfile_weighted_source_bound p (B.pulse p) (B.logRatio p) N (a p)
      (fowlerBranch_isSolution B hB p hp).exponent hN hMp (hab p hp) t
  · intro t
    exact (Real.continuous_exp.comp_continuousOn (ha.mul continuousOn_const)).mul
      (fowlerBranch_source_continuous_exponent B hB t)

/-- The origin moment depends continuously on the exponent along the branch. -/
theorem fowlerBranch_originMoment_continuous (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ContinuousOn (fun p => originMoment p (B.pulse p) (B.logRatio p))
      (fowlerBranchInterval B) := by
  apply fowlerBranch_weighted_moment_continuous B hB (fun p => -alpha p)
    (fowlerBranch_alpha_continuous B hB).neg
  intro p hp
  obtain ⟨ha, ha', _, _⟩ :=
    fowler_characteristic_bounds p (fowlerBranch_isSolution B hB p hp).exponent
  rw [abs_neg, abs_of_pos (by linarith : 0 < alpha p)]
  exact ha'.le

/-- The tail moment depends continuously on the exponent along the branch. -/
theorem fowlerBranch_tailMoment_continuous (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ContinuousOn (fun p => tailMoment p (B.pulse p) (B.logRatio p))
      (fowlerBranchInterval B) := by
  have hc : ContinuousOn beta (fowlerBranchInterval B) := by
    unfold beta
    exact continuousOn_const.sub (fowlerBranch_alpha_continuous B hB)
  apply fowlerBranch_weighted_moment_continuous B hB beta hc
  intro p hp
  obtain ⟨_, _, hb, hb'⟩ :=
    fowler_characteristic_bounds p (fowlerBranch_isSolution B hB p hp).exponent
  rw [abs_of_pos (by linarith : 0 < beta p)]
  exact hb'.le

/-- The Green representation of each of the first three decoded jet levels. -/
theorem fowler_green_jet_formula (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (j : Fin 3) (t : ℝ) :
    fowlerValue w j t =
      (-beta p) ^ j.val * (Real.exp (-beta p * t) *
        (∫ r in Set.Iic t, Real.exp (beta p * r) * fowlerSource p w ell r)) +
      alpha p ^ j.val * (Real.exp (alpha p * t) *
        (∫ r in Set.Ioi t, Real.exp (-alpha p * r) * fowlerSource p w ell r)) -
      (if j = 2 then fowlerSource p w ell t else 0) := by
  let L := Real.exp (-beta p * t) *
    (∫ r in Set.Iic t, Real.exp (beta p * r) * fowlerSource p w ell r)
  let R := Real.exp (alpha p * t) *
    (∫ r in Set.Ioi t, Real.exp (-alpha p * r) * fowlerSource p w ell r)
  obtain ⟨_, hiM⟩ := fowler_moments_integrable p w ell h.exponent
  have hl := integral_Iic_of_hasDerivAt_of_tendsto' (a := t)
    (fun r _ => fastProfile_left_factor_deriv p w ell h r) hiM.integrableOn
    (fastProfile_factor_limits p w h.exponent).1
  rw [sub_zero] at hl
  have hL : L = alpha p * pulseValue w t - deriv (pulseValue w) t := by
    dsimp only [L]
    rw [hl, ← mul_assoc, ← Real.exp_add]
    have he : -beta p * t + beta p * t = 0 := by ring
    rw [he, Real.exp_zero, one_mul]
  have hW : pulseValue w t = L + R := fowler_green_formula p w ell h t
  have hab : alpha p + beta p = 1 := by unfold beta; ring
  have hD : deriv (pulseValue w) t = -beta p * L + alpha p * R := by
    calc
      _ = alpha p * pulseValue w t - L := by linarith only [hL]
      _ = _ := by rw [hW]; linear_combination L * hab
  change fowlerValue w j t =
    (-beta p) ^ j.val * L + alpha p ^ j.val * R -
      (if j = 2 then fowlerSource p w ell t else 0)
  fin_cases j
  · change pulseValue w t = (-beta p) ^ (0 : ℕ) * L + alpha p ^ (0 : ℕ) * R - 0
    simpa only [pow_zero, one_mul, sub_zero] using hW
  · change fowlerValue w 1 t = (-beta p) ^ (1 : ℕ) * L + alpha p ^ (1 : ℕ) * R - 0
    rw [← pulseValue_deriv]
    simpa only [pow_one, sub_zero] using hD
  · change fowlerValue w 2 t = (-beta p) ^ (2 : ℕ) * L +
      alpha p ^ (2 : ℕ) * R - fowlerSource p w ell t
    rw [← pulseValue_second_deriv]
    calc
      _ = (alpha p - beta p) * deriv (pulseValue w) t +
          alpha p * beta p * pulseValue w t - fowlerSource p w ell t := by
        linarith only [fastProfile_ode p w ell h t]
      _ = _ := by rw [hW, hD]; ring

/-- Exponential source decay bounds the scaled omitted left and right moments. -/
theorem fowler_scaled_truncated_bounds (p : ℝ) (w : FowlerX) (ell C a t : ℝ)
    (hC : 0 ≤ C) (ha : |a| ≤ 4 / 7)
    (hs : ∀ r, fowlerSource p w ell r ≤ C * Real.exp (-(3 / 2 : ℝ) * |r|))
    (hi : Integrable (fun r => Real.exp (a * r) * fowlerSource p w ell r)) :
    (t ≤ 0 →
      0 ≤ Real.exp (-a * t) *
        (∫ r in Set.Iic t, Real.exp (a * r) * fowlerSource p w ell r) ∧
      Real.exp (-a * t) *
        (∫ r in Set.Iic t, Real.exp (a * r) * fowlerSource p w ell r) ≤
          2 * (C * Real.exp (3 / 2 * t))) ∧
    (0 ≤ t →
      0 ≤ Real.exp (-a * t) *
        (∫ r in Set.Ioi t, Real.exp (a * r) * fowlerSource p w ell r) ∧
      Real.exp (-a * t) *
        (∫ r in Set.Ioi t, Real.exp (a * r) * fowlerSource p w ell r) ≤
          2 * (C * Real.exp (-(3 / 2 : ℝ) * t))) := by
  have hn (r : ℝ) : 0 ≤ Real.exp (a * r) * fowlerSource p w ell r :=
    mul_nonneg (Real.exp_pos _).le (fastProfile_source_nonneg p w ell r)
  constructor
  · intro ht
    let k := a + 3 / 2
    have hk : 0 < k := by dsimp [k]; linarith only [(abs_le.mp ha).1]
    have hk' : 1 / 2 ≤ k := by dsimp [k]; linarith only [(abs_le.mp ha).1]
    have hb : (∫ r in Set.Iic t, Real.exp (a * r) * fowlerSource p w ell r) ≤
        C * Real.exp (k * t) / k := by
      calc
        _ ≤ ∫ r in Set.Iic t, C * Real.exp (k * r) := by
          apply setIntegral_mono_on hi.integrableOn
            ((integrableOn_exp_mul_Iic hk t).const_mul C) measurableSet_Iic
          intro r hr
          have hr' : r ≤ t := hr
          have hsr := hs r
          rw [abs_of_nonpos (hr'.trans ht), neg_mul_neg] at hsr
          calc
            _ ≤ Real.exp (a * r) * (C * Real.exp (3 / 2 * r)) :=
              mul_le_mul_of_nonneg_left hsr (Real.exp_pos _).le
            _ = C * Real.exp (k * r) := by
              have he : k * r = a * r + 3 / 2 * r := by dsimp [k]; ring
              rw [he, Real.exp_add]
              ring
        _ = _ := by rw [integral_const_mul, integral_exp_mul_Iic hk]; ring
    refine ⟨mul_nonneg (Real.exp_pos _).le (integral_nonneg hn), ?_⟩
    have hdiv : C / k ≤ 2 * C := by
      apply (div_le_iff₀ hk).mpr
      nlinarith only [mul_nonneg hC (sub_nonneg.mpr hk')]
    calc
      _ ≤ Real.exp (-a * t) * (C * Real.exp (k * t) / k) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = C / k * Real.exp (3 / 2 * t) := by
        have he : -a * t + k * t = 3 / 2 * t := by dsimp [k]; ring
        rw [← he, Real.exp_add]
        ring
      _ ≤ _ := by
        calc
          _ ≤ (2 * C) * Real.exp (3 / 2 * t) :=
            mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
          _ = _ := mul_assoc _ _ _
  · intro ht
    let k := 3 / 2 - a
    have hk : 0 < k := by dsimp [k]; linarith only [(abs_le.mp ha).2]
    have hk' : 1 / 2 ≤ k := by dsimp [k]; linarith only [(abs_le.mp ha).2]
    have hb : (∫ r in Set.Ioi t, Real.exp (a * r) * fowlerSource p w ell r) ≤
        C * Real.exp (-k * t) / k := by
      calc
        _ ≤ ∫ r in Set.Ioi t, C * Real.exp (-k * r) := by
          apply setIntegral_mono_on hi.integrableOn
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) t).const_mul C)
            measurableSet_Ioi
          intro r hr
          have hr' : t < r := hr
          have hsr := hs r
          rw [abs_of_nonneg (ht.trans hr'.le)] at hsr
          calc
            _ ≤ Real.exp (a * r) * (C * Real.exp (-(3 / 2 : ℝ) * r)) :=
              mul_le_mul_of_nonneg_left hsr (Real.exp_pos _).le
            _ = C * Real.exp (-k * r) := by
              have he : -k * r = a * r + -(3 / 2 : ℝ) * r := by dsimp [k]; ring
              rw [he, Real.exp_add]
              ring
        _ = _ := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hk)]
          field_simp [hk.ne']
    refine ⟨mul_nonneg (Real.exp_pos _).le (integral_nonneg hn), ?_⟩
    have hdiv : C / k ≤ 2 * C := by
      apply (div_le_iff₀ hk).mpr
      nlinarith only [mul_nonneg hC (sub_nonneg.mpr hk')]
    calc
      _ ≤ Real.exp (-a * t) * (C * Real.exp (-k * t) / k) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = C / k * Real.exp (-(3 / 2 : ℝ) * t) := by
        have he : -a * t + -k * t = -(3 / 2 : ℝ) * t := by dsimp [k]; ring
        rw [← he, Real.exp_add]
        ring
      _ ≤ _ := by
        calc
          _ ≤ (2 * C) * Real.exp (-(3 / 2 : ℝ) * t) :=
            mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
          _ = _ := mul_assoc _ _ _

/-- Two bounded characteristic coefficients and the source term control a jet error. -/
theorem fowler_jet_error_le (a b L R E M : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hL : 0 ≤ L ∧ L ≤ 2 * M)
    (hR : 0 ≤ R ∧ R ≤ 2 * M) (hE : |E| ≤ M) :
    |a * L - b * R - E| ≤ 5 * M := by
  have h₁ : |a * L| ≤ L := by
    rw [abs_mul, abs_of_nonneg hL.1]
    exact (mul_le_mul_of_nonneg_right ha hL.1).trans_eq (one_mul L)
  have h₂ : |b * R| ≤ R := by
    rw [abs_mul, abs_of_nonneg hR.1]
    exact (mul_le_mul_of_nonneg_right hb hR.1).trans_eq (one_mul R)
  calc
    _ ≤ |a * L - b * R| + |E| := abs_sub _ _
    _ ≤ |a * L| + |b * R| + |E| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ 5 * M := by linarith only [h₁, h₂, hL.2, hR.2, hE]

/-- The characteristic jet coefficients have absolute value at most one. -/
theorem fowler_characteristic_pow_bounds (p : ℝ) (hp : p ∈ fowlerWindow) (j : Fin 3) :
    |(-beta p) ^ j.val| ≤ 1 ∧ |alpha p ^ j.val| ≤ 1 := by
  obtain ⟨ha, ha', hb, hb'⟩ := fowler_characteristic_bounds p hp
  constructor
  · rw [abs_pow, abs_neg, abs_of_pos (by linarith : 0 < beta p)]
    exact pow_le_one₀ (by linarith) (by linarith)
  · rw [abs_pow, abs_of_pos (by linarith : 0 < alpha p)]
    exact pow_le_one₀ (by linarith) (by linarith)

/-- The first three Fowler derivative levels have uniform left endpoint expansions. -/
theorem fowlerBranch_left_asymptotics (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ∃ sigma C : ℝ, 0 < sigma ∧ sigma ≤ B.radius ∧ 0 < C ∧
      ∀ p ∈ Set.Ioo (5 - sigma) (5 + sigma), ∀ j : Fin 3, ∀ t : ℝ, t ≤ 0 →
        |fowlerValue (B.pulse p) j t -
          alpha p ^ j.val * originMoment p (B.pulse p) (B.logRatio p) *
            Real.exp (alpha p * t)| ≤ C * Real.exp (3 / 2 * t) := by
  obtain ⟨sigma, C, hs, hsB, hC, hsource⟩ := fowlerBranch_source_bound B hB
  refine ⟨sigma, 5 * C, hs, hsB, by positivity, ?_⟩
  intro p hp j t ht
  have hpB : p ∈ fowlerBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    exact ⟨by linarith only [hp.1, hsB], by linarith only [hp.2, hsB]⟩
  let w := B.pulse p
  let ell := B.logRatio p
  have h := fowlerBranch_isSolution B hB p hpB
  obtain ⟨hiA, hiM⟩ := fowler_moments_integrable p w ell h.exponent
  obtain ⟨ha, ha', hb, hb'⟩ := fowler_characteristic_bounds p h.exponent
  have hα : |-alpha p| ≤ 4 / 7 := by
    rw [abs_neg, abs_of_pos (by linarith : 0 < alpha p)]
    exact ha'.le
  have hβ : |beta p| ≤ 4 / 7 := by
    rw [abs_of_pos (by linarith : 0 < beta p)]
    exact hb'.le
  let L := Real.exp (-beta p * t) *
    (∫ r in Set.Iic t, Real.exp (beta p * r) * fowlerSource p w ell r)
  let G := Real.exp (alpha p * t) *
    (∫ r in Set.Iic t, Real.exp (-alpha p * r) * fowlerSource p w ell r)
  let R := Real.exp (alpha p * t) *
    (∫ r in Set.Ioi t, Real.exp (-alpha p * r) * fowlerSource p w ell r)
  let E := if j = 2 then fowlerSource p w ell t else 0
  let M := C * Real.exp (3 / 2 * t)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL : 0 ≤ L ∧ L ≤ 2 * M :=
    (fowler_scaled_truncated_bounds p w ell C (beta p) t hC.le hβ
      (fun r => (hsource p hp r).2) hiM).1 ht
  have hG : 0 ≤ G ∧ G ≤ 2 * M := by
    have hh := (fowler_scaled_truncated_bounds p w ell C (-alpha p) t hC.le hα
      (fun r => (hsource p hp r).2) hiA).1 ht
    simpa only [neg_neg] using hh
  have hE : |E| ≤ M := by
    dsimp only [E]
    split
    · rw [abs_of_nonneg (fastProfile_source_nonneg p w ell t)]
      have hh := (hsource p hp t).2
      rw [abs_of_nonpos ht, neg_mul_neg] at hh
      exact hh
    · rw [abs_zero]
      exact hM
  have hsum := integral_add_compl (s := Set.Iic t) measurableSet_Iic hiA
  rw [Set.compl_Iic] at hsum
  have hRG : R + G = originMoment p w ell * Real.exp (alpha p * t) := by
    dsimp only [R, G]
    rw [add_comm, ← mul_add, hsum]
    exact mul_comm _ _
  have hjet : fowlerValue w j t = (-beta p) ^ j.val * L + alpha p ^ j.val * R - E :=
    fowler_green_jet_formula p w ell h j t
  have he : fowlerValue w j t -
      alpha p ^ j.val * originMoment p w ell * Real.exp (alpha p * t) =
        (-beta p) ^ j.val * L - alpha p ^ j.val * G - E := by
    rw [hjet]
    linear_combination alpha p ^ j.val * hRG
  obtain ⟨hβj, hαj⟩ := fowler_characteristic_pow_bounds p h.exponent j
  change |fowlerValue w j t -
    alpha p ^ j.val * originMoment p w ell * Real.exp (alpha p * t)| ≤ _
  rw [he]
  have hh := fowler_jet_error_le _ _ L G E M hβj hαj hL hG hE
  dsimp only [M] at hh
  convert hh using 1; ring

/-- The first three Fowler derivative levels have uniform right endpoint expansions. -/
theorem fowlerBranch_right_asymptotics (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ∃ sigma C : ℝ, 0 < sigma ∧ sigma ≤ B.radius ∧ 0 < C ∧
      ∀ p ∈ Set.Ioo (5 - sigma) (5 + sigma), ∀ j : Fin 3, ∀ t : ℝ, 0 ≤ t →
        |fowlerValue (B.pulse p) j t -
          (-beta p) ^ j.val * tailMoment p (B.pulse p) (B.logRatio p) *
            Real.exp (-beta p * t)| ≤ C * Real.exp (-(3 / 2 : ℝ) * t) := by
  obtain ⟨sigma, C, hs, hsB, hC, hsource⟩ := fowlerBranch_source_bound B hB
  refine ⟨sigma, 5 * C, hs, hsB, by positivity, ?_⟩
  intro p hp j t ht
  have hpB : p ∈ fowlerBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    exact ⟨by linarith only [hp.1, hsB], by linarith only [hp.2, hsB]⟩
  let w := B.pulse p
  let ell := B.logRatio p
  have h := fowlerBranch_isSolution B hB p hpB
  obtain ⟨hiA, hiM⟩ := fowler_moments_integrable p w ell h.exponent
  obtain ⟨ha, ha', hb, hb'⟩ := fowler_characteristic_bounds p h.exponent
  have hα : |-alpha p| ≤ 4 / 7 := by
    rw [abs_neg, abs_of_pos (by linarith : 0 < alpha p)]
    exact ha'.le
  have hβ : |beta p| ≤ 4 / 7 := by
    rw [abs_of_pos (by linarith : 0 < beta p)]
    exact hb'.le
  let L := Real.exp (-beta p * t) *
    (∫ r in Set.Iic t, Real.exp (beta p * r) * fowlerSource p w ell r)
  let F := Real.exp (-beta p * t) *
    (∫ r in Set.Ioi t, Real.exp (beta p * r) * fowlerSource p w ell r)
  let R := Real.exp (alpha p * t) *
    (∫ r in Set.Ioi t, Real.exp (-alpha p * r) * fowlerSource p w ell r)
  let E := if j = 2 then fowlerSource p w ell t else 0
  let M := C * Real.exp (-(3 / 2 : ℝ) * t)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hF : 0 ≤ F ∧ F ≤ 2 * M :=
    (fowler_scaled_truncated_bounds p w ell C (beta p) t hC.le hβ
      (fun r => (hsource p hp r).2) hiM).2 ht
  have hR : 0 ≤ R ∧ R ≤ 2 * M := by
    have hh := (fowler_scaled_truncated_bounds p w ell C (-alpha p) t hC.le hα
      (fun r => (hsource p hp r).2) hiA).2 ht
    simpa only [neg_neg] using hh
  have hE : |E| ≤ M := by
    dsimp only [E]
    split
    · rw [abs_of_nonneg (fastProfile_source_nonneg p w ell t)]
      have hh := (hsource p hp t).2
      rw [abs_of_nonneg ht] at hh
      exact hh
    · rw [abs_zero]
      exact hM
  have hsum := integral_add_compl (s := Set.Iic t) measurableSet_Iic hiM
  rw [Set.compl_Iic] at hsum
  have hLF : L + F = tailMoment p w ell * Real.exp (-beta p * t) := by
    dsimp only [L, F]
    rw [← mul_add, hsum]
    exact mul_comm _ _
  have hjet : fowlerValue w j t = (-beta p) ^ j.val * L + alpha p ^ j.val * R - E :=
    fowler_green_jet_formula p w ell h j t
  have he : fowlerValue w j t -
      (-beta p) ^ j.val * tailMoment p w ell * Real.exp (-beta p * t) =
        alpha p ^ j.val * R - (-beta p) ^ j.val * F - E := by
    rw [hjet]
    linear_combination (-beta p) ^ j.val * hLF
  obtain ⟨hβj, hαj⟩ := fowler_characteristic_pow_bounds p h.exponent j
  change |fowlerValue w j t -
    (-beta p) ^ j.val * tailMoment p w ell * Real.exp (-beta p * t)| ≤ _
  rw [he]
  have hh := fowler_jet_error_le _ _ R F E M hαj hβj hR hF hE
  dsimp only [M] at hh
  convert hh using 1; ring

/-- The even radial reconstruction, including its value at the origin. -/
def reconstructedRadial (p : ℝ) (w : FowlerX) (ell r : ℝ) : ℝ :=
  if r = 0 then originMoment p w ell
  else |r| ^ (-alpha p) * pulseValue w (Real.log |r|)

/-- The radial function on three-dimensional Euclidean space. -/
def reconstructedProfile (p : ℝ) (w : FowlerX) (ell : ℝ) (x : E3) : ℝ :=
  reconstructedRadial p w ell ‖x‖

/-- The radial right-hand side after reconstruction. -/
def radialProfileSource (p : ℝ) (w : FowlerX) (ell r : ℝ) : ℝ :=
  Real.exp ell ^ (alpha p + 2) *
    reconstructedRadial p w ell (Real.exp ell * r) ^ p

/-- The reconstructed radial function is even. -/
theorem fastProfile_radial_even (p : ℝ) (w : FowlerX) (ell r : ℝ) :
    reconstructedRadial p w ell (-r) = reconstructedRadial p w ell r := by
  simp [reconstructedRadial]

/-- The radial reconstruction is positive at every real radius. -/
theorem fastProfile_radial_pos (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (r : ℝ) :
    0 < reconstructedRadial p w ell r := by
  by_cases hr : r = 0
  · rw [hr, reconstructedRadial, if_pos rfl]
    exact (fowler_moments_pos p w ell h).1
  · rw [reconstructedRadial, if_neg hr]
    exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hr) _)
      (fowler_solution_pos p w ell h _)

/-- The reconstructed radial source is nonnegative. -/
theorem fastProfile_radialSource_nonneg (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (r : ℝ) :
    0 ≤ radialProfileSource p w ell r := by
  unfold radialProfileSource
  exact mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
    (Real.rpow_nonneg (fastProfile_radial_pos p w ell h _).le _)

/-- The Green formula in the logarithmic coordinate of a positive radius. -/
theorem reconstructedRadial_log_formula (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (r : ℝ) (hr : 0 < r) :
    reconstructedRadial p w ell r =
      (∫ t in Set.Iic (Real.log r), Real.exp (beta p * t) * fowlerSource p w ell t) / r +
      ∫ t in Set.Ioi (Real.log r), Real.exp (-alpha p * t) * fowlerSource p w ell t := by
  have hp : 1 < p := by
    have hh := h.exponent
    change 9 / 2 < p ∧ p < 11 / 2 at hh
    linarith [hh.1]
  have hab := (scaling_identities p hp).2.1
  have ha : r ^ (-alpha p) * Real.exp (-beta p * Real.log r) = r⁻¹ := by
    rw [Real.rpow_def_of_pos hr, ← Real.exp_add]
    have he : Real.log r * -alpha p + -beta p * Real.log r = -Real.log r := by
      linear_combination -Real.log r * hab
    rw [he, Real.exp_neg, Real.exp_log hr]
  have hb : r ^ (-alpha p) * Real.exp (alpha p * Real.log r) = 1 := by
    rw [Real.rpow_def_of_pos hr, ← Real.exp_add]
    have he : Real.log r * -alpha p + alpha p * Real.log r = 0 := by ring
    rw [he, Real.exp_zero]
  rw [reconstructedRadial, if_neg hr.ne', abs_of_pos hr, fowler_green_formula p w ell h]
  rw [mul_add, ← mul_assoc, ha, ← mul_assoc, hb, one_mul]
  rw [div_eq_mul_inv, mul_comm r⁻¹]

/-- The full moments dominate the radial value and its inverse-radius coefficient,
with errors bounded by the corresponding truncated moment. -/
theorem reconstructedRadial_truncated_moment_bounds (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (r : ℝ) (hr : 0 < r) :
    (0 ≤ originMoment p w ell - reconstructedRadial p w ell r ∧
      originMoment p w ell - reconstructedRadial p w ell r ≤
        ∫ s in Set.Iic (Real.log r), Real.exp (-alpha p * s) * fowlerSource p w ell s) ∧
    (0 ≤ tailMoment p w ell - r * reconstructedRadial p w ell r ∧
      tailMoment p w ell - r * reconstructedRadial p w ell r ≤
        ∫ s in Set.Ioi (Real.log r), Real.exp (beta p * s) * fowlerSource p w ell s) := by
  let t := Real.log r
  let F : ℝ → ℝ := fun s => Real.exp (beta p * s) * fowlerSource p w ell s
  let G : ℝ → ℝ := fun s => Real.exp (-alpha p * s) * fowlerSource p w ell s
  obtain ⟨hiG, hiF⟩ := fowler_moments_integrable p w ell h.exponent
  have hFi : Integrable F := hiF
  have hGi : Integrable G := hiG
  have hp : 1 < p := by
    have hh := h.exponent
    change 9 / 2 < p ∧ p < 11 / 2 at hh
    linarith [hh.1]
  have hab := (scaling_identities p hp).2.1
  have hFn (s : ℝ) : 0 ≤ F s :=
    mul_nonneg (Real.exp_pos _).le (fastProfile_source_nonneg _ _ _ _)
  have hGn (s : ℝ) : 0 ≤ G s :=
    mul_nonneg (Real.exp_pos _).le (fastProfile_source_nonneg _ _ _ _)
  have hsumF := integral_add_compl (s := Set.Iic t) measurableSet_Iic hFi
  have hsumG := integral_add_compl (s := Set.Iic t) measurableSet_Iic hGi
  rw [Set.compl_Iic] at hsumF hsumG
  change (∫ s in Set.Iic t, F s) + (∫ s in Set.Ioi t, F s) =
    tailMoment p w ell at hsumF
  change (∫ s in Set.Iic t, G s) + (∫ s in Set.Ioi t, G s) =
    originMoment p w ell at hsumG
  have hform := reconstructedRadial_log_formula p w ell h r hr
  change reconstructedRadial p w ell r =
    (∫ s in Set.Iic t, F s) / r + ∫ s in Set.Ioi t, G s at hform
  have hexp : r = Real.exp t := (Real.exp_log hr).symm
  have hinv : r⁻¹ = Real.exp (-t) := by rw [Real.exp_neg, ← hexp]
  have hleft : (∫ s in Set.Iic t, F s) / r ≤ ∫ s in Set.Iic t, G s := by
    rw [div_eq_mul_inv, ← integral_mul_const]
    apply setIntegral_mono_on (hFi.integrableOn.mul_const _) hGi.integrableOn
      measurableSet_Iic
    intro s hs
    have hse : s ≤ t := hs
    have he : (alpha p + beta p) * s = s := by rw [hab, one_mul]
    calc
      F s * r⁻¹ = Real.exp (beta p * s + -t) * fowlerSource p w ell s := by
        rw [hinv, Real.exp_add]
        dsimp only [F]
        ring
      _ ≤ G s := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith only [he, hse]))
        (fastProfile_source_nonneg _ _ _ _)
  have hright : r * (∫ s in Set.Ioi t, G s) ≤ ∫ s in Set.Ioi t, F s := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hGi.integrableOn.const_mul _) hFi.integrableOn
      measurableSet_Ioi
    intro s hs
    have hse : t < s := hs
    have he : (alpha p + beta p) * s = s := by rw [hab, one_mul]
    calc
      r * G s = Real.exp (t + -alpha p * s) * fowlerSource p w ell s := by
        rw [hexp, Real.exp_add]
        dsimp only [G]
        ring
      _ ≤ F s := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith only [he, hse]))
        (fastProfile_source_nonneg _ _ _ _)
  have hL : 0 ≤ (∫ s in Set.Iic t, F s) / r :=
    div_nonneg (integral_nonneg hFn) hr.le
  have hR : 0 ≤ r * (∫ s in Set.Ioi t, G s) :=
    mul_nonneg hr.le (integral_nonneg hGn)
  have hrform : r * reconstructedRadial p w ell r =
      (∫ s in Set.Iic t, F s) + r * (∫ s in Set.Ioi t, G s) := by
    rw [hform]
    field_simp [hr.ne']
  change (0 ≤ originMoment p w ell - reconstructedRadial p w ell r ∧
    originMoment p w ell - reconstructedRadial p w ell r ≤ ∫ s in Set.Iic t, G s) ∧
    (0 ≤ tailMoment p w ell - r * reconstructedRadial p w ell r ∧
    tailMoment p w ell - r * reconstructedRadial p w ell r ≤ ∫ s in Set.Ioi t, F s)
  constructor
  · constructor <;> linarith only [hsumG, hform, hleft, hL]
  · constructor <;> linarith only [hsumF, hrform, hright, hR]

/-- Exponential moment bounds imply quantitative radial estimates at both endpoints. -/
theorem reconstructedRadial_endpoint_bounds (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    ∃ C : ℝ, 0 < C ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 →
        |reconstructedRadial p w ell r - originMoment p w ell| ≤
          C * r ^ (13 / 14 : ℝ)) ∧
      (∀ r : ℝ, 1 ≤ r →
        |r * reconstructedRadial p w ell r - tailMoment p w ell| ≤
          C * r ^ (-(13 / 14 : ℝ))) := by
  let M : ℝ := Real.exp (|ell| / 3) * ‖fowlerComponent w 0‖ + 1
  let K : ℝ := M ^ p
  let a : ℝ := 13 / 14
  have hM : 0 < M := by dsimp [M]; positivity
  have hK : 0 < K := Real.rpow_pos_of_pos hM _
  have ha : 0 < a := by norm_num [a]
  have hs := fastProfile_source_bound_of_norm p w ell M h.exponent hM.le
    (by dsimp [M]; linarith)
  obtain ⟨hα, hα', hβ, hβ'⟩ := fowler_characteristic_bounds p h.exponent
  have hαb : |-alpha p| ≤ 4 / 7 := by
    rw [abs_neg, abs_of_pos (by linarith : 0 < alpha p)]
    exact hα'.le
  have hβb : |beta p| ≤ 4 / 7 := by
    rw [abs_of_pos (by linarith : 0 < beta p)]
    exact hβ'.le
  obtain ⟨hiG, hiF⟩ := fowler_moments_integrable p w ell h.exponent
  have hG (t : ℝ) :
      Real.exp (-alpha p * t) * fowlerSource p w ell t ≤
        K * Real.exp (-a * |t|) :=
    (le_abs_self _).trans (fastProfile_moment_bound p w ell K (-alpha p) t
      hK.le hαb (hs t))
  have hF (t : ℝ) :
      Real.exp (beta p * t) * fowlerSource p w ell t ≤
        K * Real.exp (-a * |t|) :=
    (le_abs_self _).trans (fastProfile_moment_bound p w ell K (beta p) t
      hK.le hβb (hs t))
  refine ⟨K / a, div_pos hK ha, ?_, ?_⟩
  · intro r hr hr1
    let t := Real.log r
    have ht : t ≤ 0 := Real.log_nonpos hr.le hr1
    have htr := (reconstructedRadial_truncated_moment_bounds p w ell h r hr).1
    have hi := (integrableOn_exp_mul_Iic ha t).const_mul K
    have hI : (∫ s in Set.Iic t, Real.exp (-alpha p * s) * fowlerSource p w ell s) ≤
        K * Real.exp (a * t) / a := by
      calc
        _ ≤ ∫ s in Set.Iic t, K * Real.exp (a * s) := by
          apply setIntegral_mono_on hiG.integrableOn hi measurableSet_Iic
          intro s hs
          have hst : s ≤ t := hs
          have hh := hG s
          rw [abs_of_nonpos (hst.trans ht), neg_mul_neg] at hh
          exact hh
        _ = _ := by rw [integral_const_mul, integral_exp_mul_Iic ha]; ring
    have hsign : reconstructedRadial p w ell r - originMoment p w ell ≤ 0 := by
      linarith only [htr.1]
    rw [abs_of_nonpos hsign]
    calc
      _ ≤ ∫ s in Set.Iic t, Real.exp (-alpha p * s) * fowlerSource p w ell s := by
        linarith only [htr.2]
      _ ≤ K * Real.exp (a * t) / a := hI
      _ = _ := by
        rw [Real.rpow_def_of_pos hr]
        change K * Real.exp (a * Real.log r) / a =
          K / a * Real.exp (Real.log r * a)
        rw [mul_comm a (Real.log r)]
        ring
  · intro r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    let t := Real.log r
    have ht : 0 ≤ t := Real.log_nonneg hr
    have htr := (reconstructedRadial_truncated_moment_bounds p w ell h r hr0).2
    have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) t).const_mul K
    have hI : (∫ s in Set.Ioi t, Real.exp (beta p * s) * fowlerSource p w ell s) ≤
        K * Real.exp (-a * t) / a := by
      calc
        _ ≤ ∫ s in Set.Ioi t, K * Real.exp (-a * s) := by
          apply setIntegral_mono_on hiF.integrableOn hi measurableSet_Ioi
          intro s hs
          have hst : t < s := hs
          have hh := hF s
          rw [abs_of_nonneg (ht.trans hst.le)] at hh
          exact hh
        _ = _ := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]; ring
    have hsign : r * reconstructedRadial p w ell r - tailMoment p w ell ≤ 0 := by
      linarith only [htr.1]
    rw [abs_of_nonpos hsign]
    calc
      _ ≤ ∫ s in Set.Ioi t, Real.exp (beta p * s) * fowlerSource p w ell s := by
        linarith only [htr.2]
      _ ≤ K * Real.exp (-a * t) / a := hI
      _ = _ := by
        rw [Real.rpow_def_of_pos hr0]
        change K * Real.exp (-a * Real.log r) / a =
          K / a * Real.exp (Real.log r * -a)
        rw [mul_comm (-a) (Real.log r)]
        ring

/-- The radial reconstruction is continuous, including at the origin. -/
theorem reconstructedRadial_continuous (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) : Continuous (reconstructedRadial p w ell) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    obtain ⟨C, hC, hleft, _⟩ := reconstructedRadial_endpoint_bounds p w ell h
    let g : ℝ → ℝ := fun s => C * |s| ^ (13 / 14 : ℝ)
    have hg : Continuous g := continuous_const.mul
      ((Real.continuous_rpow_const (by norm_num : 0 ≤ (13 / 14 : ℝ))).comp
        continuous_abs)
    have hg0 : g 0 = 0 := by
      simp [g, Real.zero_rpow (by norm_num : (13 / 14 : ℝ) ≠ 0)]
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨d, hd, hdg⟩ := Metric.continuousAt_iff.mp hg.continuousAt ε hε
    refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
    intro s hs
    have hs' : |s| < min d 1 := by simpa [Real.dist_eq] using hs
    have hsmall := hdg (hs.trans_le (min_le_left d 1))
    rw [Real.dist_eq, hg0, sub_zero, abs_of_nonneg (by dsimp [g]; positivity)] at hsmall
    by_cases hs0 : s = 0
    · subst s
      simpa using hε
    have he : reconstructedRadial p w ell |s| = reconstructedRadial p w ell s := by
      rcases le_or_gt 0 s with hp | hn
      · rw [abs_of_nonneg hp]
      · rw [abs_of_neg hn, fastProfile_radial_even]
    have hz : reconstructedRadial p w ell 0 = originMoment p w ell := by
      rw [reconstructedRadial, if_pos rfl]
    rw [Real.dist_eq, hz]
    change |reconstructedRadial p w ell s - originMoment p w ell| < ε
    rw [← he]
    exact (hleft |s| (abs_pos.mpr hs0) (hs'.trans_le (min_le_right d 1)).le).trans_lt
      hsmall
  · have habs : |r| ≠ 0 := (abs_pos.mpr hr).ne'
    have hc : ContinuousAt (fun s : ℝ => |s| ^ (-alpha p) *
        pulseValue w (Real.log |s|)) r :=
      ((Real.continuousAt_rpow_const |r| (-alpha p) (Or.inl habs)).comp
        continuous_abs.continuousAt).mul
        (((pulseValue_contDiff w).continuous.continuousAt.comp
          (Real.continuousAt_log habs)).comp continuous_abs.continuousAt)
    have he : reconstructedRadial p w ell =ᶠ[𝓝 r]
        (fun s : ℝ => |s| ^ (-alpha p) * pulseValue w (Real.log |s|)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds
        (by simpa using hr : r ∈ ({0} : Set ℝ)ᶜ)] with s hs
      rw [reconstructedRadial, if_neg (by simpa using hs)]
    exact hc.congr he.symm

/-- The radial source is continuous at every radius. -/
theorem radialProfileSource_continuous (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) : Continuous (radialProfileSource p w ell) := by
  unfold radialProfileSource
  exact continuous_const.mul ((Real.continuous_rpow_const
    (fastProfile_exponent_pos p h.exponent).le).comp
      ((reconstructedRadial_continuous p w ell h).comp
        (continuous_const.mul continuous_id)))

/-- The reconstructed source has the exact logarithmic Jacobian weight. -/
theorem radialProfileSource_exp (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (t : ℝ) :
    radialProfileSource p w ell (Real.exp t) =
      Real.exp (-(alpha p + 2) * t) * fowlerSource p w ell t := by
  have hp : 1 < p := by
    have hh := h.exponent
    change 9 / 2 < p ∧ p < 11 / 2 at hh
    linarith [hh.1]
  have ha := (scaling_identities p hp).1
  have hap : alpha p * p = alpha p + 2 := by nlinarith only [ha]
  have he : ell * (alpha p + 2) + ((ell + t) * -alpha p) * p =
      -(alpha p + 2) * t := by
    linear_combination -(ell + t) * hap
  unfold radialProfileSource
  rw [← Real.exp_add, reconstructedRadial, if_neg (Real.exp_pos _).ne',
    abs_of_pos (Real.exp_pos _), Real.log_exp]
  rw [Real.rpow_def_of_pos (Real.exp_pos (ell + t)), Real.log_exp]
  rw [Real.mul_rpow (Real.exp_pos _).le (fowler_solution_pos p w ell h _).le]
  rw [Real.rpow_def_of_pos (Real.exp_pos ell), Real.log_exp]
  rw [Real.rpow_def_of_pos (Real.exp_pos ((ell + t) * -alpha p)), Real.log_exp]
  rw [← mul_assoc, ← Real.exp_add, he]
  unfold fowlerSource positivePower
  rw [add_comm ell t, max_eq_left (fowler_solution_pos p w ell h _).le]

/-- The two radial moments pull back to the two characteristic Fowler moments. -/
theorem radialProfileSource_exp_moments (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (t : ℝ) :
    Real.exp t * (Real.exp t * radialProfileSource p w ell (Real.exp t)) =
        Real.exp (-alpha p * t) * fowlerSource p w ell t ∧
    Real.exp t * ((Real.exp t) ^ 2 * radialProfileSource p w ell (Real.exp t)) =
        Real.exp (beta p * t) * fowlerSource p w ell t := by
  rw [radialProfileSource_exp p w ell h t]
  constructor
  · calc
      _ = Real.exp (t + t + -(alpha p + 2) * t) * fowlerSource p w ell t := by
        simp only [Real.exp_add]
        ring
      _ = _ := by
        have he : t + t + -(alpha p + 2) * t = -alpha p * t := by ring
        rw [he]
  · calc
      _ = Real.exp (t + t + t + -(alpha p + 2) * t) * fowlerSource p w ell t := by
        simp only [Real.exp_add]
        ring
      _ = _ := by
        have he : t + t + t + -(alpha p + 2) * t = beta p * t := by
          unfold beta
          ring
        rw [he]

/-- The exponential change of variable on any measurable logarithmic interval. -/
theorem exp_moment_substitution (g : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    (IntegrableOn g (Real.exp '' S) ↔
      IntegrableOn (fun t => Real.exp t * g (Real.exp t)) S) ∧
    (∫ r in Real.exp '' S, g r) = ∫ t in S, Real.exp t * g (Real.exp t) := by
  have hd (t : ℝ) (_ : t ∈ S) :
      HasDerivWithinAt Real.exp (Real.exp t) S t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have hi : Set.InjOn Real.exp S := Real.exp_injective.injOn
  constructor
  · simpa only [abs_of_pos (Real.exp_pos _), smul_eq_mul] using
      integrableOn_image_iff_integrableOn_abs_deriv_smul hS hd hi g
  · simpa only [abs_of_pos (Real.exp_pos _), smul_eq_mul] using
      integral_image_eq_integral_abs_deriv_smul hS hd hi g

/-- The exponential image of the real line is the positive radial half-line. -/
theorem exp_image_univ_eq_Ioi : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi 0 := by
  ext r
  constructor
  · rintro ⟨t, _, rfl⟩
    exact Real.exp_pos t
  · intro hr
    exact ⟨Real.log r, Set.mem_univ _, Real.exp_log hr⟩

/-- A positive radial interval corresponds to a left logarithmic half-line. -/
theorem exp_image_Iic_log_eq_Ioc (r : ℝ) (hr : 0 < r) :
    Real.exp '' Set.Iic (Real.log r) = Set.Ioc 0 r := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos t, (Real.exp_le_exp.mpr ht).trans_eq (Real.exp_log hr)⟩
  · intro hs
    exact ⟨Real.log s, Real.log_le_log hs.1 hs.2, Real.exp_log hs.1⟩

/-- Both radial moments are finite, with the exact values of the full Fowler moments. -/
theorem radialProfileSource_moments (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    IntegrableOn (fun s => s * radialProfileSource p w ell s) (Set.Ioi 0) ∧
    IntegrableOn (fun s => s ^ 2 * radialProfileSource p w ell s) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi 0, s * radialProfileSource p w ell s) = originMoment p w ell ∧
    (∫ s in Set.Ioi 0, s ^ 2 * radialProfileSource p w ell s) = tailMoment p w ell := by
  obtain ⟨hiG, hiF⟩ := fowler_moments_integrable p w ell h.exponent
  have h₁ := exp_moment_substitution (fun s => s * radialProfileSource p w ell s)
    Set.univ MeasurableSet.univ
  have h₂ := exp_moment_substitution (fun s => s ^ 2 * radialProfileSource p w ell s)
    Set.univ MeasurableSet.univ
  have he₁ := funext fun t => (radialProfileSource_exp_moments p w ell h t).1
  have he₂ := funext fun t => (radialProfileSource_exp_moments p w ell h t).2
  simp only [exp_image_univ_eq_Ioi, integrableOn_univ, setIntegral_univ, he₁] at h₁
  simp only [exp_image_univ_eq_Ioi, integrableOn_univ, setIntegral_univ, he₂] at h₂
  exact ⟨h₁.1.mpr hiG, h₂.1.mpr hiF, h₁.2, h₂.2⟩

/-- The radial Newton formula for the reconstructed profile. -/
theorem reconstructedRadial_newton_formula (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (r : ℝ) (hr : 0 < r) :
    reconstructedRadial p w ell r =
      (∫ s in (0 : ℝ)..r, s ^ 2 * radialProfileSource p w ell s) / r +
        ∫ s in Set.Ioi r, s * radialProfileSource p w ell s := by
  have h₁ := (exp_moment_substitution
    (fun s => s ^ 2 * radialProfileSource p w ell s)
    (Set.Iic (Real.log r)) measurableSet_Iic).2
  have h₂ := integral_comp_exp_Ioi
    (fun s => s * radialProfileSource p w ell s) (Real.log r)
  have he₁ := funext fun t => (radialProfileSource_exp_moments p w ell h t).2
  have he₂ := funext fun t => (radialProfileSource_exp_moments p w ell h t).1
  rw [exp_image_Iic_log_eq_Ioc r hr, he₁] at h₁
  simp only [smul_eq_mul, he₂, Real.exp_log hr] at h₂
  rw [reconstructedRadial_log_formula p w ell h r hr,
    intervalIntegral.integral_of_le hr.le, h₁, h₂]

/-- The first radial derivative is the enclosed source mass divided by minus radius squared. -/
theorem reconstructedRadial_deriv (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (r : ℝ) (hr : 0 < r) :
    deriv (reconstructedRadial p w ell) r =
      -(∫ s in (0 : ℝ)..r, s ^ 2 * radialProfileSource p w ell s) / r ^ 2 := by
  let q := radialProfileSource p w ell
  let F : ℝ → ℝ := fun s => s ^ 2 * q s
  let G : ℝ → ℝ := fun s => s * q s
  let A : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, F t
  let B : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, G t
  have hq : Continuous q := radialProfileSource_continuous p w ell h
  have hF : Continuous F := (continuous_id.pow 2).mul hq
  have hG : Continuous G := continuous_id.mul hq
  have hM := radialProfileSource_moments p w ell h
  have hi : IntegrableOn G (Set.Ioi 0) := hM.1
  have hT (s : ℝ) (hs : 0 < s) :
      (∫ t in Set.Ioi s, G t) = originMoment p w ell - B s := by
    have hd : Disjoint (Set.Ioc (0 : ℝ) s) (Set.Ioi s) :=
      Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy)
    have hu := setIntegral_union hd measurableSet_Ioi
      (hi.mono_set (fun _ ht => ht.1)) (hi.mono_set (Set.Ioi_subset_Ioi hs.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi hs.le, ← intervalIntegral.integral_of_le hs.le] at hu
    change (∫ t in Set.Ioi 0, G t) = B s + ∫ t in Set.Ioi s, G t at hu
    have hm : (∫ t in Set.Ioi 0, G t) = originMoment p w ell := hM.2.2.1
    linarith only [hu, hm]
  have hA : HasDerivAt A (F r) r :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 r)
      hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hB : HasDerivAt B (G r) r :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 r)
      hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hD := (hA.div (hasDerivAt_id' r) hr.ne').add
    ((hasDerivAt_const r (originMoment p w ell)).sub hB)
  have he : reconstructedRadial p w ell =ᶠ[𝓝 r]
      (fun s => A s / s + (originMoment p w ell - B s)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [reconstructedRadial_newton_formula p w ell h s hs]
    change A s / s + (∫ t in Set.Ioi s, G t) = _
    rw [hT s hs]
  have hd := (hD.congr_of_eventuallyEq he).deriv
  change deriv (reconstructedRadial p w ell) r =
    (F r * r - A r * 1) / r ^ 2 + (0 - G r) at hd
  rw [hd]
  change (r ^ 2 * q r * r - A r * 1) / r ^ 2 + (0 - r * q r) = -A r / r ^ 2
  field_simp [hr.ne']; ring

/-- The second radial derivative is determined by the enclosed mass and the local source. -/
theorem reconstructedRadial_second_deriv (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (r : ℝ) (hr : 0 < r) :
    deriv (deriv (reconstructedRadial p w ell)) r =
      2 * (∫ s in (0 : ℝ)..r, s ^ 2 * radialProfileSource p w ell s) / r ^ 3 -
        radialProfileSource p w ell r := by
  let F : ℝ → ℝ := fun s => s ^ 2 * radialProfileSource p w ell s
  let A : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, F s
  have hF : Continuous F :=
    (continuous_id.pow 2).mul (radialProfileSource_continuous p w ell h)
  have hA : HasDerivAt A (F r) r :=
    intervalIntegral.integral_hasDerivAt_right
      (hF.intervalIntegrable 0 r) hF.stronglyMeasurable.stronglyMeasurableAtFilter
      hF.continuousAt
  have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    have hcoef : (2 : ℝ) * r ^ (2 - 1 : ℕ) = 2 * r := by norm_num
    rw [← hcoef]
    exact hasDerivAt_pow 2 r
  have H := hA.neg.div hd (pow_ne_zero _ hr.ne')
  have he : deriv (reconstructedRadial p w ell) =ᶠ[𝓝 r]
      (fun s => -A s / s ^ 2) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact reconstructedRadial_deriv p w ell h s hs
  have hh := (H.congr_of_eventuallyEq he).deriv
  change deriv (deriv (reconstructedRadial p w ell)) r =
    ((-(r ^ 2 * radialProfileSource p w ell r)) * r ^ 2 -
      (-A r) * (2 * r)) / (r ^ 2) ^ 2 at hh
  rw [hh]
  change _ = 2 * A r / r ^ 3 - radialProfileSource p w ell r
  field_simp [hr.ne']; ring

/-- The first radial derivative divided by radius has its expected limit at zero. -/
theorem reconstructedRadial_deriv_div_limit (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    Tendsto (fun r => deriv (reconstructedRadial p w ell) r / r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-radialProfileSource p w ell 0 / 3)) := by
  let q := radialProfileSource p w ell
  have hq : Continuous q := radialProfileSource_continuous p w ell h
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp
    (hq.continuousAt : ContinuousAt q 0) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro r hr hdist
  have hr0 : 0 < r := hr
  have hrδ : r < δ := by simpa [Real.dist_eq, abs_of_pos hr0] using hdist
  let A := ∫ s in (0 : ℝ)..r, s ^ 2 * q s
  have hpow : (∫ s in (0 : ℝ)..r, s ^ (2 : ℕ)) = r ^ 3 / 3 := by
    rw [integral_pow]
    norm_num
  have hclose (s : ℝ) (hs : s ∈ Set.Icc 0 r) : |q s - q 0| < ε := by
    have hd : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hrδ
    simpa only [Real.dist_eq] using hnear hd
  have hF : Continuous (fun s : ℝ => s ^ 2 * q s) :=
    (continuous_id.pow 2).mul hq
  have hlo : (q 0 - ε) * (r ^ 3 / 3) ≤ A := by
    rw [← hpow, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hr0.le
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 r)
      (hF.intervalIntegrable 0 r)
    intro s hs
    have hh := (abs_lt.mp (hclose s hs)).1
    change (q 0 - ε) * s ^ 2 ≤ s ^ 2 * q s
    rw [mul_comm (q 0 - ε) (s ^ 2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
  have hhi : A ≤ (q 0 + ε) * (r ^ 3 / 3) := by
    rw [← hpow, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hr0.le
      (hF.intervalIntegrable 0 r)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 r)
    intro s hs
    have hh := (abs_lt.mp (hclose s hs)).2
    change s ^ 2 * q s ≤ (q 0 + ε) * s ^ 2
    rw [mul_comm (q 0 + ε) (s ^ 2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
  have hlo' : (q 0 - ε) / 3 ≤ A / r ^ 3 := by
    apply (le_div_iff₀ (pow_pos hr0 3)).mpr
    calc
      _ = (q 0 - ε) * (r ^ 3 / 3) := by ring
      _ ≤ _ := hlo
  have hhi' : A / r ^ 3 ≤ (q 0 + ε) / 3 := by
    apply (div_le_iff₀ (pow_pos hr0 3)).mpr
    calc
      _ ≤ (q 0 + ε) * (r ^ 3 / 3) := hhi
      _ = _ := by ring
  have he : deriv (reconstructedRadial p w ell) r / r = -(A / r ^ 3) := by
    rw [reconstructedRadial_deriv p w ell h r hr0]
    change -A / r ^ 2 / r = _
    field_simp [hr0.ne']
  rw [Real.dist_eq, he]
  change |-(A / r ^ 3) - (-q 0 / 3)| < ε
  exact abs_lt.mpr ⟨by linarith only [hhi', hε], by linarith only [hlo', hε]⟩

/-- The second radial derivative has the same limit at zero. -/
theorem reconstructedRadial_second_deriv_limit (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    Tendsto (deriv (deriv (reconstructedRadial p w ell)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-radialProfileSource p w ell 0 / 3)) := by
  have h₁ := reconstructedRadial_deriv_div_limit p w ell h
  have h₂ : Tendsto (radialProfileSource p w ell)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (radialProfileSource p w ell 0)) :=
    (radialProfileSource_continuous p w ell h).continuousAt.continuousWithinAt
  have hlim := (h₁.const_mul (-2 : ℝ)).sub h₂
  have he : (-2 : ℝ) * (-radialProfileSource p w ell 0 / 3) -
      radialProfileSource p w ell 0 = -radialProfileSource p w ell 0 / 3 := by ring
  rw [he] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [reconstructedRadial_second_deriv p w ell h r hr,
    reconstructedRadial_deriv p w ell h r hr]
  field_simp [hr.ne']

/-- The radial source has a finite spatial integral, by its second radial moment. -/
theorem radialProfileSource_norm_integrable (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    Integrable (fun x : E3 => radialProfileSource p w ell ‖x‖) := by
  apply (MeasureTheory.integrable_fun_norm_addHaar
    (μ := (volume : Measure E3)) (f := radialProfileSource p w ell)).2
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  rw [hdim]
  change IntegrableOn (fun r : ℝ => r ^ (2 : ℕ) • radialProfileSource p w ell r)
    (Set.Ioi 0)
  simpa only [smul_eq_mul] using (radialProfileSource_moments p w ell h).2.1

/-- The reconstructed profile is the Newton potential of its full radial source. -/
theorem reconstructedProfile_eq_radial_potential (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (x : E3) :
    reconstructedProfile p w ell x =
      newton (fun y => radialProfileSource p w ell ‖y‖) x := by
  let q := radialProfileSource p w ell
  have hm := radialProfileSource_moments p w ell h
  have hq : Measurable q := (radialProfileSource_continuous p w ell h).measurable
  have hnon (r : ℝ) (_ : 0 ≤ r) : 0 ≤ q r :=
    fastProfile_radialSource_nonneg p w ell h r
  by_cases hx : x = 0
  · subst x
    rw [(radial_shell_formula_zero q hq hnon hm.1).2]
    change reconstructedRadial p w ell ‖(0 : E3)‖ = radialTail q 0
    rw [norm_zero, reconstructedRadial, if_pos rfl]
    exact hm.2.2.1.symm
  · have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [radial_shell_of_moments q hq hnon hm.1 hm.2.1 x hx']
    exact reconstructedRadial_newton_formula p w ell h ‖x‖ hx'

/-- Positivity of the scale identifies the radial and spatial nonlinear sources. -/
theorem radialProfileSource_norm_eq (p : ℝ) (w : FowlerX) (ell : ℝ) (x : E3) :
    radialProfileSource p w ell ‖x‖ =
      Real.exp ell ^ (alpha p + 2) *
        reconstructedProfile p w ell (Real.exp ell • x) ^ p := by
  unfold radialProfileSource reconstructedProfile
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos ell)]

/-- The reconstructed Euclidean profile is twice continuously differentiable at every point. -/
theorem reconstructedProfile_contDiff (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) : ContDiff ℝ 2 (reconstructedProfile p w ell) := by
  let q : E3 → ℝ := fun y => radialProfileSource p w ell ‖y‖
  have hqc : Continuous q := (radialProfileSource_continuous p w ell h).comp continuous_norm
  have hi : Integrable q := radialProfileSource_norm_integrable p w ell h
  have he : reconstructedProfile p w ell = newton q :=
    funext (reconstructedProfile_eq_radial_potential p w ell h)
  have hv : ContDiff ℝ 1 (reconstructedProfile p w ell) := by
    rw [he]
    exact newton_contDiff_one hqc hi
  have hs : ContDiff ℝ 1 (fun y : E3 => Real.exp ell • y) :=
    contDiff_id.const_smul _
  have hq : ContDiff ℝ 1 q := by
    have heq : q = fun y => Real.exp ell ^ (alpha p + 2) *
        reconstructedProfile p w ell (Real.exp ell • y) ^ p :=
      funext (radialProfileSource_norm_eq p w ell)
    rw [heq]
    exact contDiff_const.mul ((hv.comp hs).rpow_const_of_ne
      (fun y => (fastProfile_radial_pos p w ell h ‖Real.exp ell • y‖).ne'))
  rw [he]
  exact (newton_poisson hq hi).1

/-- Restriction of the radial spatial profile to the line of the unit shift. -/
theorem reconstructedRadial_eq_line (p : ℝ) (w : FowlerX) (ell : ℝ) :
    reconstructedRadial p w ell =
      fun r : ℝ => reconstructedProfile p w ell (r • shift) := by
  funext r
  have hs : ‖shift‖ = 1 := by simp [shift]
  rw [reconstructedProfile, norm_smul, hs, mul_one, Real.norm_eq_abs]
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg (lt_of_not_ge hr), fastProfile_radial_even p w ell r]

/-- The radial extension is twice continuously differentiable on the whole real line. -/
theorem reconstructedRadial_contDiff (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) : ContDiff ℝ 2 (reconstructedRadial p w ell) := by
  rw [reconstructedRadial_eq_line]
  have hl : ContDiff ℝ 2 (fun r : ℝ => r • shift) := by fun_prop
  exact (reconstructedProfile_contDiff p w ell h).comp hl

/-- The Euclidean profile has zero derivative at the origin. -/
theorem reconstructedProfile_deriv_zero (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    fderiv ℝ (reconstructedProfile p w ell) 0 = 0 := by
  let f := reconstructedProfile p w ell
  have hf : Differentiable ℝ f :=
    (reconstructedProfile_contDiff p w ell h).differentiable (by norm_num)
  have hline (a : E3) :
      HasDerivAt (fun t : ℝ => f (t • a)) (fderiv ℝ f 0 a) 0 := by
    have hl : HasDerivAt (fun t : ℝ => t • a) a 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const a
    have hd := (hf ((0 : ℝ) • a)).hasFDerivAt.comp_hasDerivAt 0 hl
    simpa only [zero_smul, Function.comp_def] using hd
  apply ContinuousLinearMap.ext
  intro a
  have he : (fun t : ℝ => f (t • (-a))) = fun t => f (t • a) := by
    funext t
    simp [f, reconstructedProfile, norm_smul]
  have hd := hline (-a)
  rw [he, map_neg] at hd
  have hh := (hline a).deriv.symm.trans hd.deriv
  change fderiv ℝ f 0 a = 0
  linarith only [hh]

/-- The Fréchet derivative of the Euclidean norm at a nonzero point. -/
theorem fastProfile_norm_hasFDerivAt (x : E3) (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd := (Real.hasDerivAt_sqrt (x := ‖x‖ ^ 2) (pow_ne_zero 2 hr.ne')).comp_hasFDerivAt
    x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have he : (Real.sqrt ∘ fun y : E3 => ‖y‖ ^ 2) = fun y => ‖y‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [he, Real.sqrt_sq hr.le] at hd
  have htwo : (2 : ℕ) • innerSL ℝ x = (2 : ℝ) • innerSL ℝ x := by
    simp only [two_smul]
  have hc : (1 / (2 * ‖x‖) : ℝ) * 2 = ‖x‖⁻¹ := by field_simp [hr.ne']
  rw [htwo, smul_smul, hc] at hd
  exact hd

/-- The gradient of a differentiable radial function away from the origin. -/
theorem fastProfile_fderiv_radial (v : ℝ → ℝ) (hv : Differentiable ℝ v)
    (x : E3) (hx : x ≠ 0) :
    fderiv ℝ (fun y : E3 => v ‖y‖) x = (deriv v ‖x‖ / ‖x‖) • innerSL ℝ x := by
  have hd := (hv ‖x‖).hasDerivAt.comp_hasFDerivAt x (fastProfile_norm_hasFDerivAt x hx)
  rw [div_eq_mul_inv]
  exact hd.fderiv.trans (smul_smul _ _ _)

/-- Differentiability of a radial spatial function forces its derivative at zero to vanish. -/
theorem fastProfile_fderiv_radial_zero (v : ℝ → ℝ)
    (hf : Differentiable ℝ (fun y : E3 => v ‖y‖)) :
    fderiv ℝ (fun y : E3 => v ‖y‖) 0 = 0 := by
  let f : E3 → ℝ := fun y => v ‖y‖
  have hl (a : E3) : HasDerivAt (fun t : ℝ => f (t • a)) (fderiv ℝ f 0 a) 0 := by
    have hline : HasDerivAt (fun t : ℝ => t • a) a 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const a
    have hh := (hf ((0 : ℝ) • a)).hasFDerivAt.comp_hasDerivAt 0 hline
    simpa only [zero_smul, Function.comp_def] using hh
  apply ContinuousLinearMap.ext
  intro a
  have he : (fun t : ℝ => f (t • (-a))) = fun t => f (t • a) := by
    funext t
    simp [f, norm_smul]
  have hh := hl (-a)
  rw [he, map_neg] at hh
  have hz := (hl a).deriv.symm.trans hh.deriv
  change fderiv ℝ f 0 a = 0
  linarith only [hz]

/-- A radial spatial gradient applied to the radius vector is the radial dilation derivative. -/
theorem fastProfile_fderiv_radial_self (v : ℝ → ℝ) (hv : Differentiable ℝ v) (x : E3) :
    fderiv ℝ (fun y : E3 => v ‖y‖) x x = ‖x‖ * deriv v ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [fastProfile_fderiv_radial v hv x hx]
    change deriv v ‖x‖ / ‖x‖ * inner ℝ x x = _
    rw [real_inner_self_eq_norm_sq]
    field_simp [hr.ne']

/-- The Hessian at the origin is the source value times minus one third of the metric. -/
theorem reconstructedProfile_hessian_zero (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (a b : E3) :
    fderiv ℝ (fderiv ℝ (reconstructedProfile p w ell)) 0 a b =
      -radialProfileSource p w ell 0 / 3 * inner ℝ a b := by
  let v := reconstructedRadial p w ell
  let f := reconstructedProfile p w ell
  let g := fderiv ℝ f
  let k := -radialProfileSource p w ell 0 / 3
  have hv : Differentiable ℝ v :=
    (reconstructedRadial_contDiff p w ell h).differentiable (by norm_num)
  have hg : Differentiable ℝ g :=
    ((reconstructedProfile_contDiff p w ell h).fderiv_right
      (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg0 : g 0 = 0 := reconstructedProfile_deriv_zero p w ell h
  by_cases ha : a = 0
  · simp [ha]
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hl : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const a
  have hd : HasDerivAt (fun t : ℝ => g (t • a)) (fderiv ℝ g 0 a) 0 := by
    have hh := (hg ((0 : ℝ) • a)).hasFDerivAt.comp_hasDerivAt 0 hl
    simpa only [zero_smul, Function.comp_def] using hh
  have hs := hd.tendsto_slope_zero_right
  simp only [zero_add, zero_smul, hg0, sub_zero] at hs
  have ht : Tendsto (fun t : ℝ => t * ‖a‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun t : ℝ => t * ‖a‖) 0 :=
        (continuous_id.mul continuous_const).continuousAt
      have hc' : Tendsto (fun t : ℝ => t * ‖a‖)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((0 : ℝ) * ‖a‖)) :=
        hc.continuousWithinAt
      simpa only [zero_mul] using hc'
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos ht ha0
  have hh := (reconstructedRadial_deriv_div_limit p w ell h).comp ht
  have hh' : Tendsto (fun t : ℝ => (deriv v (t * ‖a‖) / (t * ‖a‖)) • innerSL ℝ a)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (k • innerSL ℝ a)) :=
    hh.smul tendsto_const_nhds
  have he : Tendsto (fun t : ℝ => t⁻¹ • g (t • a))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (k • innerSL ℝ a)) := by
    apply hh'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hta : t • a ≠ 0 := by
      apply norm_pos_iff.mp
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      positivity
    have hnorm : ‖t • a‖ = t * ‖a‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hgrad : g (t • a) = (deriv v ‖t • a‖ / ‖t • a‖) • innerSL ℝ (t • a) :=
      fastProfile_fderiv_radial v hv (t • a) hta
    rw [hgrad, hnorm, map_smul, smul_smul, smul_smul]
    congr 1
    field_simp [ht0.ne']
  have hEq := tendsto_nhds_unique hs he
  have hb := congrArg (fun A : E3 →L[ℝ] ℝ => A b) hEq
  change fderiv ℝ g 0 a b = k * inner ℝ a b
  exact hb

/-- The radial reconstruction is positive at every Euclidean point. -/
theorem reconstructedProfile_pos (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (x : E3) :
    0 < reconstructedProfile p w ell x := by
  exact fastProfile_radial_pos p w ell h ‖x‖

/-- Newton's kernel has inverse-length homogeneity at positive scalings. -/
theorem radial_kernel_smul (s : ℝ) (hs : 0 < s) (x : E3) :
    kernel (s • x) = s⁻¹ * kernel x := by
  simp only [kernel, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · field_simp [hs.ne', hx, Real.pi_ne_zero]

/-- A positive change of scale of a density has the degree-two Newton scaling law. -/
theorem radial_potential_smul (f : E3 → ℝ) (s : ℝ) (hs : 0 < s) (x : E3) :
    s ^ 2 * newton (fun y => f (s • y)) x = newton f (s • x) := by
  let g : E3 → ℝ := fun y => kernel (s • x - y) * f y
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hi := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (volume : Measure E3) g s (hR := hs.le)
  rw [hdim] at hi
  have he : (fun y => g (s • y)) = fun y =>
      s⁻¹ * (kernel (x - y) * f (s • y)) := by
    funext y
    dsimp only [g]
    rw [← smul_sub, radial_kernel_smul s hs]
    ring
  rw [he, integral_const_mul] at hi
  change s⁻¹ * newton (fun y => f (s • y)) x =
    (s ^ (3 : ℕ))⁻¹ * newton f (s • x) at hi
  calc
    _ = s ^ 3 * (s⁻¹ * newton (fun y => f (s • y)) x) := by
      field_simp [hs.ne']
    _ = _ := by rw [hi, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]

/-- The reconstructed profile solves the dilated equation with the Euclidean Laplacian. -/
theorem reconstructedProfile_equation (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (x : E3) :
    -Laplacian.laplacian (reconstructedProfile p w ell) x =
      Real.exp ell ^ (alpha p + 2) *
        reconstructedProfile p w ell (Real.exp ell • x) ^ p := by
  let q : E3 → ℝ := fun y => radialProfileSource p w ell ‖y‖
  have hv : ContDiff ℝ 1 (reconstructedProfile p w ell) :=
    (reconstructedProfile_contDiff p w ell h).of_le (by norm_num)
  have hs : ContDiff ℝ 1 (fun y : E3 => Real.exp ell • y) :=
    contDiff_id.const_smul _
  have hq : ContDiff ℝ 1 q := by
    have he : q = fun y => Real.exp ell ^ (alpha p + 2) *
        reconstructedProfile p w ell (Real.exp ell • y) ^ p :=
      funext (radialProfileSource_norm_eq p w ell)
    rw [he]
    exact contDiff_const.mul ((hv.comp hs).rpow_const_of_ne
      (fun y => (reconstructedProfile_pos p w ell h _).ne'))
  have hi : Integrable q := radialProfileSource_norm_integrable p w ell h
  have he : reconstructedProfile p w ell = newton q :=
    funext (reconstructedProfile_eq_radial_potential p w ell h)
  calc
    -Laplacian.laplacian (reconstructedProfile p w ell) x =
        -Laplacian.laplacian (newton q) x := by rw [he]
    _ = q x := (newton_poisson hq hi).2 x
    _ = Real.exp ell ^ (alpha p + 2) *
        reconstructedProfile p w ell (Real.exp ell • x) ^ p :=
      radialProfileSource_norm_eq p w ell x

/-- The reconstructed profile satisfies the exact dilated Newton potential identity. -/
theorem reconstructedProfile_potential (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (x : E3) :
    reconstructedProfile p w ell x =
      Real.exp ell ^ alpha p *
        newton (fun y => reconstructedProfile p w ell y ^ p) (Real.exp ell • x) := by
  let s := Real.exp ell
  let f : E3 → ℝ := fun y => reconstructedProfile p w ell y ^ p
  have hs : 0 < s := Real.exp_pos ell
  have he : (fun y : E3 => radialProfileSource p w ell ‖y‖) =
      fun y => s ^ (alpha p + 2) * f (s • y) :=
    funext (radialProfileSource_norm_eq p w ell)
  have hscale := radial_potential_smul f s hs x
  have hp : s ^ (alpha p + 2) = s ^ alpha p * s ^ (2 : ℕ) := by
    rw [Real.rpow_add hs]
    congr 1
    exact Real.rpow_natCast s 2
  calc
    _ = newton (fun y => radialProfileSource p w ell ‖y‖) x :=
      reconstructedProfile_eq_radial_potential p w ell h x
    _ = s ^ (alpha p + 2) * newton (fun y => f (s • y)) x := by
      rw [he]
      unfold newton
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = _ := by rw [hp, mul_assoc, hscale]

/-- The crude endpoint expansion controls the radial value near zero. -/
theorem reconstructedRadial_origin_bound (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      |reconstructedRadial p w ell r - originMoment p w ell| ≤
        C * r ^ (13 / 14 : ℝ) := by
  obtain ⟨C, hC, hleft, _⟩ := reconstructedRadial_endpoint_bounds p w ell h
  exact ⟨C, hC, hleft⟩

/-- The crude endpoint expansion controls the inverse-radius coefficient at infinity. -/
theorem reconstructedRadial_tail_bound (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      |r * reconstructedRadial p w ell r - tailMoment p w ell| ≤
        C * r ^ (-(13 / 14 : ℝ)) := by
  obtain ⟨C, hC, _, hright⟩ := reconstructedRadial_endpoint_bounds p w ell h
  exact ⟨C, hC, hright⟩

/-- An individual reconstructed profile has a finite inverse-radius upper bound. -/
theorem fastProfile_radial_upper (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 0 ≤ r →
      reconstructedRadial p w ell r ≤ D / (1 + r) := by
  obtain ⟨C, hC, htail⟩ := reconstructedRadial_tail_bound p w ell h
  have hM := (fowler_moments_pos p w ell h).2
  let v := reconstructedRadial p w ell
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (reconstructedRadial_continuous p w ell h).continuousOn
  have hv0 : 0 < v r₀ := fastProfile_radial_pos p w ell h r₀
  refine ⟨2 * (v r₀ + tailMoment p w ell + C), by positivity, ?_⟩
  intro r hr
  apply (le_div_iff₀ (by linarith : 0 < 1 + r)).2
  change v r * (1 + r) ≤ _
  have hv : 0 < v r := fastProfile_radial_pos p w ell h r
  by_cases hr1 : r ≤ 1
  · have hm : v r ≤ v r₀ := hmax ⟨hr, hr1⟩
    calc
      _ ≤ v r₀ * 2 := mul_le_mul hm (by linarith) (by linarith) hv0.le
      _ ≤ _ := by linarith
  · have hr' : 1 ≤ r := le_of_lt (lt_of_not_ge hr1)
    have hpow : r ^ (-(13 / 14 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr' (by norm_num)
    have ht := (le_abs_self (r * v r - tailMoment p w ell)).trans (htail r hr')
    have hrv : r * v r ≤ tailMoment p w ell + C := by
      have hm := mul_le_mul_of_nonneg_left hpow hC.le
      linarith
    calc
      _ ≤ v r * (2 * r) := mul_le_mul_of_nonneg_left (by linarith) hv.le
      _ = 2 * (r * v r) := by ring
      _ ≤ _ := by linarith

/-- A power of an inverse-radius bound is integrable radially in dimension three. -/
theorem fastProfile_radial_power_integrable (p : ℝ) (v : ℝ → ℝ)
    (hp : 3 < p) (hv : Continuous v) (hpos : ∀ r ≥ 0, 0 ≤ v r)
    (D : ℝ) (hD : 0 < D) (hb : ∀ r ≥ 0, v r ≤ D / (1 + r)) :
    IntegrableOn (fun r : ℝ => r ^ 2 * v r ^ p) (Set.Ioi 0) := by
  have hcont : Continuous (fun r : ℝ => r ^ 2 * v r ^ p) :=
    (continuous_id.pow 2).mul ((Real.continuous_rpow_const (by linarith)).comp hv)
  have hcomp : IntegrableOn (fun r : ℝ => r ^ 2 * v r ^ p) (Set.Icc 0 1) :=
    hcont.continuousOn.integrableOn_Icc
  have htail : IntegrableOn (fun r : ℝ => r ^ 2 * v r ^ p) (Set.Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := 2 - p) (by linarith)
      (by norm_num : (0 : ℝ) < 1)).const_mul (D ^ p)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 1 < r at hr
    have hr0 : 0 < r := by linarith
    have hvr := hpos r hr0.le
    have hbound : v r ≤ D / r := (hb r hr0.le).trans
      (div_le_div_of_nonneg_left hD.le hr0 (by linarith))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg hvr _))]
    calc
      _ ≤ r ^ 2 * (D / r) ^ p := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hvr hbound (by linarith)) (sq_nonneg _)
      _ = D ^ p * r ^ (2 - p) := by
        have hr2 : r ^ (2 : ℝ) = r ^ (2 : ℕ) := by
          simpa only [Nat.cast_ofNat] using Real.rpow_natCast r 2
        rw [Real.div_rpow hD.le hr0.le, Real.rpow_sub hr0, hr2]
        ring
  have hu := hcomp.union htail
  apply hu.mono_set
  intro r hr
  by_cases h : r ≤ 1
  · exact Or.inl ⟨le_of_lt hr, h⟩
  · exact Or.inr (lt_of_not_ge h)

/-- The critical radial bubble on the whole real line. -/
def criticalRadial (r : ℝ) : ℝ :=
  (3 : ℝ) ^ (1 / 4 : ℝ) / (1 + r ^ 2) ^ (1 / 2 : ℝ)

/-- The explicitly lifted critical pulse is a positive Fowler solution. -/
theorem criticalPulse_isFowlerSolution : IsFowlerSolution 5 criticalPulse 0 := by
  refine ⟨?_, congrArg Prod.fst fowlerSystem_critical, ?_⟩
  · change (9 / 2 : ℝ) < 5 ∧ (5 : ℝ) < 11 / 2
    norm_num
  · have he : pulseValue criticalPulse = criticalPulseFun :=
      fowlerLiftX_value criticalPulseFun 10 criticalPulseFun_contDiff criticalPulseFun_bound
    rw [he]
    exact fowler_critical_pos 0

/-- The critical reconstruction agrees with the explicit bubble at positive radii. -/
theorem reconstructedRadial_critical_pos (r : ℝ) (hr : 0 < r) :
    reconstructedRadial 5 criticalPulse 0 r = criticalRadial r := by
  have hpulse : pulseValue criticalPulse = criticalPulseFun :=
    fowlerLiftX_value criticalPulseFun 10 criticalPulseFun_contDiff criticalPulseFun_bound
  have ha : alpha 5 = 1 / 2 := by norm_num [alpha]
  have hcosh : r * Real.cosh (Real.log r) = (1 + r ^ 2) / 2 := by
    rw [Real.cosh_eq, Real.exp_log hr, Real.exp_neg, Real.exp_log hr]
    field_simp [hr.ne']; ring
  have htwo : (2 : ℝ) ^ (1 / 2 : ℝ) = (4 : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      _ = (2 : ℝ) ^ ((2 : ℝ) * (1 / 4 : ℝ)) := by congr 1; norm_num
      _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_mul (by norm_num) _ _
      _ = _ := by rw [Real.rpow_ofNat (2 : ℝ) 2]; norm_num
  have hA : criticalPulseAmplitude * (2 : ℝ) ^ (1 / 2 : ℝ) =
      (3 : ℝ) ^ (1 / 4 : ℝ) := by
    unfold criticalPulseAmplitude
    rw [htwo, ← Real.mul_rpow (by norm_num : 0 ≤ (3 / 4 : ℝ))
      (by norm_num : 0 ≤ (4 : ℝ))]
    congr 1; norm_num
  rw [reconstructedRadial, if_neg hr.ne', abs_of_pos hr, hpulse, criticalPulseFun, ha]
  calc
    _ = criticalPulseAmplitude * (r * Real.cosh (Real.log r)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow hr.le (Real.cosh_pos _).le]
      ring
    _ = (criticalPulseAmplitude * (2 : ℝ) ^ (1 / 2 : ℝ)) /
        (1 + r ^ 2) ^ (1 / 2 : ℝ) := by
      rw [hcosh, Real.div_rpow (by positivity : 0 ≤ 1 + r ^ 2)
        (by norm_num : 0 ≤ (2 : ℝ)),
        Real.rpow_neg (by positivity : 0 ≤ 1 + r ^ 2),
        Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_inv_eq_mul]
      ring
    _ = _ := by rw [hA]; rfl

/-- Reconstructing the critical pulse gives the explicit critical radial bubble. -/
theorem reconstructedRadial_critical :
    reconstructedRadial 5 criticalPulse 0 = criticalRadial := by
  have hc : Continuous criticalRadial := by
    unfold criticalRadial
    have hb : Continuous (fun r : ℝ => (1 + r ^ 2) ^ (1 / 2 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num)).comp
        (continuous_const.add (continuous_id.pow 2))
    exact continuous_const.div hb (fun r => by positivity)
  have hclosed : IsClosed {r : ℝ | reconstructedRadial 5 criticalPulse 0 r =
      criticalRadial r} :=
    isClosed_eq (reconstructedRadial_continuous 5 criticalPulse 0
      criticalPulse_isFowlerSolution) hc
  have hsub : Set.Ioi (0 : ℝ) ⊆ {r : ℝ | reconstructedRadial 5 criticalPulse 0 r =
      criticalRadial r} :=
    fun r hr => reconstructedRadial_critical_pos r hr
  have hz : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi (0 : ℝ)]
    exact Set.mem_Ici.mpr le_rfl
  have hzero : reconstructedRadial 5 criticalPulse 0 0 = criticalRadial 0 :=
    closure_minimal hsub hclosed hz
  funext r
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hh := reconstructedRadial_critical_pos (-r) (neg_pos.mpr hr)
    rw [fastProfile_radial_even] at hh
    simpa only [criticalRadial, neg_sq] using hh
  · exact hzero
  · exact reconstructedRadial_critical_pos r hr

/-- The radial profile is decreasing, while its radius-weighted value is increasing. -/
theorem reconstructedRadial_monotonicity (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    AntitoneOn (reconstructedRadial p w ell) (Set.Ici 0) ∧
      MonotoneOn (fun r => r * reconstructedRadial p w ell r) (Set.Ici 0) := by
  let v := reconstructedRadial p w ell
  let q := radialProfileSource p w ell
  have hv : Differentiable ℝ v :=
    (reconstructedRadial_contDiff p w ell h).differentiable (by norm_num)
  constructor
  · refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      hv.continuous.continuousOn hv.differentiableOn ?_
    intro r hr
    rw [interior_Ici] at hr
    have hr0 : 0 < r := hr
    change deriv (reconstructedRadial p w ell) r ≤ 0
    rw [reconstructedRadial_deriv p w ell h r hr0]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg r)
    apply neg_nonpos.mpr
    exact intervalIntegral.integral_nonneg hr0.le
      (fun s _ => mul_nonneg (sq_nonneg s) (fastProfile_radialSource_nonneg p w ell h s))
  · have hf : Differentiable ℝ (fun r => r * v r) := differentiable_id.mul hv
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      hf.continuous.continuousOn hf.differentiableOn ?_
    intro r hr
    rw [interior_Ici] at hr
    have hr0 : 0 < r := hr
    have hd : HasDerivAt (fun t : ℝ => t * v t) (1 * v r + r * deriv v r) r :=
      (hasDerivAt_id' r).mul (hv r).hasDerivAt
    change 0 ≤ deriv (fun t => t * v t) r
    rw [hd.deriv]
    have hval := reconstructedRadial_newton_formula p w ell h r hr0
    have hder := reconstructedRadial_deriv p w ell h r hr0
    change v r = (∫ s in (0 : ℝ)..r, s ^ 2 * q s) / r +
      ∫ s in Set.Ioi r, s * q s at hval
    change deriv v r = -(∫ s in (0 : ℝ)..r, s ^ 2 * q s) / r ^ 2 at hder
    rw [hval, hder]
    have he : 1 * ((∫ s in (0 : ℝ)..r, s ^ 2 * q s) / r +
        ∫ s in Set.Ioi r, s * q s) +
        r * (-(∫ s in (0 : ℝ)..r, s ^ 2 * q s) / r ^ 2) =
          ∫ s in Set.Ioi r, s * q s := by field_simp [hr0.ne']; ring
    rw [he]
    exact setIntegral_nonneg measurableSet_Ioi (fun s hs =>
      mul_nonneg (hr0.trans hs).le (fastProfile_radialSource_nonneg p w ell h s))

/-- The phase value and full moments give explicit two-sided inverse-radius estimates. -/
theorem reconstructedRadial_two_sided (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (r : ℝ) (hr : 0 ≤ r) :
    pulseValue w 0 / (1 + r) ≤ reconstructedRadial p w ell r ∧
      reconstructedRadial p w ell r ≤
        2 * (originMoment p w ell + tailMoment p w ell) / (1 + r) := by
  let v := reconstructedRadial p w ell
  have hv : 0 < v r := fastProfile_radial_pos p w ell h r
  have hv1 : v 1 = pulseValue w 0 := by simp [v, reconstructedRadial]
  have hv0 : v 0 = originMoment p w ell := by simp [v, reconstructedRadial]
  have hA := (fowler_moments_pos p w ell h).1
  have hM := (fowler_moments_pos p w ell h).2
  obtain ⟨hanti, hmono⟩ := reconstructedRadial_monotonicity p w ell h
  have hr1 : 0 < 1 + r := by positivity
  change pulseValue w 0 / (1 + r) ≤ v r ∧ v r ≤ _
  constructor
  · apply (div_le_iff₀ hr1).mpr
    by_cases hle : r ≤ 1
    · have hh : v 1 ≤ v r := hanti hr (by norm_num) hle
      rw [← hv1]
      nlinarith only [hh, mul_nonneg hr hv.le]
    · have hh : 1 * v 1 ≤ r * v r :=
        hmono (by norm_num) hr (le_of_not_ge hle)
      rw [← hv1]
      linarith only [hh, hv.le]
  · apply (le_div_iff₀ hr1).mpr
    by_cases hle : r ≤ 1
    · have hh : v r ≤ v 0 := hanti (by norm_num) hr hr
      rw [hv0] at hh
      calc
        _ ≤ originMoment p w ell * 2 :=
          mul_le_mul hh (by linarith) (by positivity) hA.le
        _ ≤ _ := by linarith
    · have hpos : 0 < r := by linarith
      have hh := (reconstructedRadial_truncated_moment_bounds p w ell h r hpos).2.1
      change 0 ≤ tailMoment p w ell - r * v r at hh
      have hvle : v r ≤ r * v r := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hle)) hv.le]
      nlinarith only [hh, hvle, hA.le]

/-- The branch has uniform two-sided inverse-radius bounds on a smaller interval. -/
theorem fowlerBranch_fast_bounds (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ∃ sigma C : ℝ, 0 < sigma ∧ sigma ≤ B.radius ∧ 1 ≤ C ∧
      ∀ p ∈ Set.Ioo (5 - sigma) (5 + sigma), ∀ r : ℝ, 0 ≤ r →
        C⁻¹ / (1 + r) ≤ reconstructedRadial p (B.pulse p) (B.logRatio p) r ∧
          reconstructedRadial p (B.pulse p) (B.logRatio p) r ≤ C / (1 + r) := by
  have h5 : (5 : ℝ) ∈ fowlerBranchInterval B := by
    change 5 - B.radius < 5 ∧ 5 < 5 + B.radius
    constructor <;> linarith [hB.radius_pos]
  let A : ℝ → ℝ := fun p => originMoment p (B.pulse p) (B.logRatio p)
  let M : ℝ → ℝ := fun p => tailMoment p (B.pulse p) (B.logRatio p)
  obtain ⟨dA, hdA, hA⟩ := fastProfile_norm_bound_near A (fowlerBranchInterval B)
    (fowlerBranch_originMoment_continuous B hB 5 h5)
  obtain ⟨dM, hdM, hM⟩ := fastProfile_norm_bound_near M (fowlerBranchInterval B)
    (fowlerBranch_tailMoment_continuous B hB 5 h5)
  let b := criticalPulseAmplitude / 2
  have hb : 0 < b := by dsimp [b, criticalPulseAmplitude]; positivity
  let C := 1 + b⁻¹ + 2 * (‖A 5‖ + 1 + (‖M 5‖ + 1))
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith only [inv_nonneg.mpr hb.le, norm_nonneg (A 5), norm_nonneg (M 5)]
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hCb : b⁻¹ ≤ C := by
    dsimp only [C]
    linarith only [norm_nonneg (A 5), norm_nonneg (M 5)]
  have hinv : C⁻¹ ≤ b := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hC0).mpr
    have hh := mul_le_mul_of_nonneg_left hCb hb.le
    rw [mul_inv_cancel₀ hb.ne'] at hh
    exact hh
  let sigma := min B.radius (min dA dM)
  have hs : 0 < sigma := lt_min hB.radius_pos (lt_min hdA hdM)
  have hsB : sigma ≤ B.radius := min_le_left _ _
  refine ⟨sigma, C, hs, hsB, hC, ?_⟩
  intro p hp r hr
  have hpB : p ∈ fowlerBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    exact ⟨by linarith only [hp.1, hsB], by linarith only [hp.2, hsB]⟩
  have hpd : |p - 5| < sigma :=
    abs_lt.mpr ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
  have hpA := hA p hpB (hpd.trans_le
    ((min_le_right B.radius (min dA dM)).trans (min_le_left dA dM)))
  have hpM := hM p hpB (hpd.trans_le
    ((min_le_right B.radius (min dA dM)).trans (min_le_right dA dM)))
  have hA' : A p ≤ ‖A 5‖ + 1 := by
    rw [Real.norm_eq_abs] at hpA
    exact (le_abs_self _).trans hpA
  have hM' : M p ≤ ‖M 5‖ + 1 := by
    rw [Real.norm_eq_abs] at hpM
    exact (le_abs_self _).trans hpM
  have hK : 2 * (A p + M p) ≤ C := by
    dsimp only [C]
    linarith only [hA', hM', inv_nonneg.mpr hb.le]
  have hsol := fowlerBranch_isSolution B hB p hpB
  have hh := reconstructedRadial_two_sided p (B.pulse p) (B.logRatio p) hsol r hr
  have hphase : b < pulseValue (B.pulse p) 0 := hB.origin_lower p hpB
  refine ⟨?_, ?_⟩
  · exact (div_le_div_of_nonneg_right (hinv.trans hphase.le) (by positivity)).trans hh.1
  · exact hh.2.trans (div_le_div_of_nonneg_right hK (by positivity))

/-- The radial sources have a common integrable power tail. -/
theorem fowlerBranch_radialSource_bound (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ∃ sigma C : ℝ, 0 < sigma ∧ sigma ≤ B.radius ∧ 0 < C ∧
      ∀ p ∈ Set.Ioo (5 - sigma) (5 + sigma), ∀ r : ℝ, 0 ≤ r →
        0 ≤ radialProfileSource p (B.pulse p) (B.logRatio p) r ∧
          radialProfileSource p (B.pulse p) (B.logRatio p) r ≤
            C * (1 + r) ^ (-(9 / 2 : ℝ)) := by
  obtain ⟨s, C, hs, hsB, hC, hfast⟩ := fowlerBranch_fast_bounds B hB
  obtain ⟨d, hd, hdB, hloc⟩ := fastProfile_branch_local_bounds B hB
  let sigma := min s d
  let E : ℝ := Real.exp 1
  let A : ℝ := C * E
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp_iff.mpr (by norm_num)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hA0 : 0 < A := mul_pos hC0 hE
  have hA1 : 1 ≤ A := by
    calc
      (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ C * E := mul_le_mul hC hE1 zero_le_one hC0.le
  refine ⟨sigma, E ^ (3 : ℝ) * A ^ (11 / 2 : ℝ),
    lt_min hs hd, (min_le_left _ _).trans hsB, by positivity, ?_⟩
  intro p hp r hr
  change 5 - sigma < p ∧ p < 5 + sigma at hp
  have hs' : sigma ≤ s := min_le_left _ _
  have hd' : sigma ≤ d := min_le_right _ _
  have hps : p ∈ Set.Ioo (5 - s) (5 + s) :=
    ⟨by linarith only [hp.1, hs'], by linarith only [hp.2, hs']⟩
  have hpd : p ∈ Set.Ioo (5 - d) (5 + d) :=
    ⟨by linarith only [hp.1, hd'], by linarith only [hp.2, hd']⟩
  have hpB : p ∈ fowlerBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    exact ⟨by linarith only [hps.1, hsB], by linarith only [hps.2, hsB]⟩
  have hsol := fowlerBranch_isSolution B hB p hpB
  have hpw := hsol.exponent
  have hp0 := fastProfile_exponent_pos p hpw
  have hpmin : 9 / 2 < p := hpw.1
  have hpmax : p < 11 / 2 := hpw.2
  let k : ℝ := Real.exp (B.logRatio p)
  have hk0 : 0 < k := Real.exp_pos _
  have hell := (hloc p hpd).2
  have hk : k ≤ E := Real.exp_le_exp.mpr ((abs_le.mp hell).2)
  have hkinv : 1 ≤ E * k := by
    dsimp [E, k]
    rw [← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith only [(abs_le.mp hell).1])
  have hden : 1 + r ≤ E * (1 + k * r) := by
    nlinarith only [hE1, mul_nonneg (sub_nonneg.mpr hkinv) hr]
  let v := reconstructedRadial p (B.pulse p) (B.logRatio p)
  have hv0 : 0 < v (k * r) := fastProfile_radial_pos p _ _ hsol _
  have hvr : v (k * r) ≤ A / (1 + r) := by
    have hh := (hfast p hps (k * r) (mul_nonneg hk0.le hr)).2
    calc
      _ ≤ C / (1 + k * r) := hh
      _ ≤ A / (1 + r) := by
        apply (div_le_div_iff₀ (by positivity : 0 < 1 + k * r)
          (by positivity : 0 < 1 + r)).2
        dsimp only [A]
        nlinarith only [mul_le_mul_of_nonneg_left hden hC0.le]
  obtain ⟨hα, hα', _, _⟩ := fowler_characteristic_bounds p hpw
  have hkpow : k ^ (alpha p + 2) ≤ E ^ (3 : ℝ) :=
    (Real.rpow_le_rpow hk0.le hk (by linarith only [hα])).trans
      (Real.rpow_le_rpow_of_exponent_le hE1 (by linarith only [hα']))
  have hpower : (A / (1 + r)) ^ p ≤
      A ^ (11 / 2 : ℝ) * (1 + r) ^ (-(9 / 2 : ℝ)) := by
    rw [Real.div_rpow hA0.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity : 0 ≤ 1 + r)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hA1 hpmax.le)
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + r)
        (by linarith only [hpmin]))
      (Real.rpow_nonneg (by positivity : 0 ≤ 1 + r) _) (Real.rpow_nonneg hA0.le _)
  have hvpow := (Real.rpow_le_rpow hv0.le hvr hp0.le).trans hpower
  refine ⟨fastProfile_radialSource_nonneg p _ _ hsol r, ?_⟩
  change k ^ (alpha p + 2) * v (k * r) ^ p ≤
    E ^ (3 : ℝ) * A ^ (11 / 2 : ℝ) * (1 + r) ^ (-(9 / 2 : ℝ))
  calc
    _ ≤ E ^ (3 : ℝ) * (A ^ (11 / 2 : ℝ) * (1 + r) ^ (-(9 / 2 : ℝ))) :=
      mul_le_mul hkpow hvpow (Real.rpow_nonneg hv0.le _) (Real.rpow_nonneg hE.le _)
    _ = _ := by ring

/-- The tail coefficient equals the total radial source mass. -/
theorem tailMoment_radialMass (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    tailMoment p w ell = ∫ s in Set.Ioi 0, s ^ 2 * radialProfileSource p w ell s := by
  exact (radialProfileSource_moments p w ell h).2.2.2.symm

/-- The common radial source bound gives explicit tail-integral estimates. -/
theorem radialProfileSource_tail_integrals (p : ℝ) (w : FowlerX) (ell C : ℝ)
    (h : IsFowlerSolution p w ell) (hC : 0 < C)
    (hbound : ∀ s : ℝ, 0 ≤ s →
      radialProfileSource p w ell s ≤ C * (1 + s) ^ (-(9 / 2 : ℝ)))
    (r : ℝ) (hr : 1 ≤ r) :
    (∫ s in Set.Ioi r, s ^ 2 * radialProfileSource p w ell s) ≤
        2 * C / 3 * r ^ (-(3 / 2 : ℝ)) ∧
      (∫ s in Set.Ioi r, s * radialProfileSource p w ell s) ≤
        2 * C / 5 * r ^ (-(5 / 2 : ℝ)) := by
  have hr0 : 0 < r := by linarith
  have hcont := radialProfileSource_continuous p w ell h
  have H (n : ℕ) (hn : n ≤ 2) :
      (∫ s in Set.Ioi r, s ^ n * radialProfileSource p w ell s) ≤
        C * (-r ^ ((n : ℝ) - 9 / 2 + 1) / ((n : ℝ) - 9 / 2 + 1)) := by
    have ha : (n : ℝ) - 9 / 2 < -1 := by
      have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
      linarith
    have hi := (integrableOn_Ioi_rpow_of_lt ha hr0).const_mul C
    have hc : Continuous (fun s => s ^ n * radialProfileSource p w ell s) :=
      (continuous_id.pow n).mul hcont
    have hb (s : ℝ) (hs : s ∈ Set.Ioi r) :
        s ^ n * radialProfileSource p w ell s ≤ C * s ^ ((n : ℝ) - 9 / 2) := by
      have hs0 : 0 < s := hr0.trans hs
      calc
        _ ≤ s ^ n * (C * (1 + s) ^ (-(9 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hbound s hs0.le) (pow_nonneg hs0.le _)
        _ ≤ s ^ n * (C * s ^ (-(9 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by norm_num)) hC.le)
              (pow_nonneg hs0.le _)
        _ = _ := by
          rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_natCast]
          ring
    have hnn (s : ℝ) (hs : s ∈ Set.Ioi r) :
        0 ≤ s ^ n * radialProfileSource p w ell s :=
      mul_nonneg (pow_nonneg (hr0.trans hs).le _) (fastProfile_radialSource_nonneg p w ell h s)
    have hi' : IntegrableOn (fun s => s ^ n * radialProfileSource p w ell s)
        (Set.Ioi r) := by
      refine hi.mono' hc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn s hs)]
      exact hb s hs
    calc
      _ ≤ ∫ s in Set.Ioi r, C * s ^ ((n : ℝ) - 9 / 2) :=
        setIntegral_mono_on hi' hi measurableSet_Ioi hb
      _ = _ := by rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hr0]
  constructor
  · have hh := H 2 (by norm_num)
    norm_num at hh
    convert hh using 1; ring
  · have hh := H 1 (by norm_num)
    norm_num at hh
    convert hh using 1; ring

/-- Dividing a real power of a positive radius by a natural power subtracts the exponent. -/
theorem radial_rpow_div_pow (r a : ℝ) (n : ℕ) (hr : 0 < r) :
    r ^ a / r ^ n = r ^ (a - (n : ℝ)) :=
  (Real.rpow_sub_natCast hr.ne' a n).symm

/-- Refined radial tails follow from the first and second moments of the source. -/
theorem reconstructedRadial_refined_tail_bounds (p : ℝ) (w : FowlerX) (ell D : ℝ)
    (h : IsFowlerSolution p w ell) (hD : 0 < D)
    (hb : ∀ s : ℝ, 0 ≤ s →
      radialProfileSource p w ell s ≤ D * (1 + s) ^ (-(9 / 2 : ℝ)))
    (r : ℝ) (hr : 1 ≤ r) :
    |reconstructedRadial p w ell r - tailMoment p w ell / r| ≤
        (1 + 3 * D) * r ^ (-(5 / 2 : ℝ)) ∧
    |deriv (reconstructedRadial p w ell) r + tailMoment p w ell / r ^ 2| ≤
        (1 + 3 * D) * r ^ (-(7 / 2 : ℝ)) ∧
    |deriv (deriv (reconstructedRadial p w ell)) r -
      2 * tailMoment p w ell / r ^ 3| ≤
        (1 + 3 * D) * r ^ (-(9 / 2 : ℝ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let q := radialProfileSource p w ell
  let A := ∫ s in (0 : ℝ)..r, s ^ 2 * q s
  let F := ∫ s in Set.Ioi r, s ^ 2 * q s
  let G := ∫ s in Set.Ioi r, s * q s
  let M := tailMoment p w ell
  have hi := (radialProfileSource_moments p w ell h).2.1
  have hd : Disjoint (Set.Ioc (0 : ℝ) r) (Set.Ioi r) :=
    Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy)
  have hu := setIntegral_union hd measurableSet_Ioi
    (hi.mono_set (fun _ ht => ht.1)) (hi.mono_set (Set.Ioi_subset_Ioi hr0.le))
  rw [Set.Ioc_union_Ioi_eq_Ioi hr0.le, ← intervalIntegral.integral_of_le hr0.le] at hu
  have hM : M = A + F := (tailMoment_radialMass p w ell h).trans hu
  have hF0 : 0 ≤ F := integral_nonneg (fun s =>
    mul_nonneg (sq_nonneg s) (fastProfile_radialSource_nonneg p w ell h s))
  have hG0 : 0 ≤ G := setIntegral_nonneg measurableSet_Ioi (fun s hs =>
    mul_nonneg (hr0.trans hs).le (fastProfile_radialSource_nonneg p w ell h s))
  have hq0 : 0 ≤ q r := fastProfile_radialSource_nonneg p w ell h r
  obtain ⟨hF, hG⟩ := radialProfileSource_tail_integrals p w ell D h hD hb r hr
  change F ≤ 2 * D / 3 * r ^ (-(3 / 2 : ℝ)) at hF
  change G ≤ 2 * D / 5 * r ^ (-(5 / 2 : ℝ)) at hG
  have hq : q r ≤ D * r ^ (-(9 / 2 : ℝ)) :=
    (hb r hr0.le).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by norm_num)) hD.le)
  have e₁ : r ^ (-(3 / 2 : ℝ)) / r = r ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_sub_one hr0.ne']; congr 1; norm_num
  have e₂ : r ^ (-(3 / 2 : ℝ)) / r ^ 2 = r ^ (-(7 / 2 : ℝ)) := by
    rw [radial_rpow_div_pow r _ 2 hr0]; congr 1; norm_num
  have e₃ : r ^ (-(3 / 2 : ℝ)) / r ^ 3 = r ^ (-(9 / 2 : ℝ)) := by
    rw [radial_rpow_div_pow r _ 3 hr0]; congr 1; norm_num
  have hF1 : F / r ≤ (2 * D / 3) * r ^ (-(5 / 2 : ℝ)) := by
    calc
      _ ≤ (2 * D / 3 * r ^ (-(3 / 2 : ℝ))) / r :=
        (div_le_div_iff_of_pos_right hr0).2 hF
      _ = _ := by rw [mul_div_assoc, e₁]
  have hF2 : F / r ^ 2 ≤ (2 * D / 3) * r ^ (-(7 / 2 : ℝ)) := by
    calc
      _ ≤ (2 * D / 3 * r ^ (-(3 / 2 : ℝ))) / r ^ 2 :=
        (div_le_div_iff_of_pos_right (pow_pos hr0 2)).2 hF
      _ = _ := by rw [mul_div_assoc, e₂]
  have hF3 : F / r ^ 3 ≤ (2 * D / 3) * r ^ (-(9 / 2 : ℝ)) := by
    calc
      _ ≤ (2 * D / 3 * r ^ (-(3 / 2 : ℝ))) / r ^ 3 :=
        (div_le_div_iff_of_pos_right (pow_pos hr0 3)).2 hF
      _ = _ := by rw [mul_div_assoc, e₃]
  have hv : reconstructedRadial p w ell r = A / r + G :=
    reconstructedRadial_newton_formula p w ell h r hr0
  have hv₁ : deriv (reconstructedRadial p w ell) r = -A / r ^ 2 :=
    reconstructedRadial_deriv p w ell h r hr0
  have hv₂ : deriv (deriv (reconstructedRadial p w ell)) r =
      2 * A / r ^ 3 - q r := reconstructedRadial_second_deriv p w ell h r hr0
  change |reconstructedRadial p w ell r - M / r| ≤ _ ∧
    |deriv (reconstructedRadial p w ell) r + M / r ^ 2| ≤ _ ∧
    |deriv (deriv (reconstructedRadial p w ell)) r - 2 * M / r ^ 3| ≤ _
  rw [hv, hv₁, hv₂, hM]
  refine ⟨?_, ?_, ?_⟩
  · have he : A / r + G - (A + F) / r = G - F / r := by ring
    rw [he]
    calc
      _ ≤ |G| + |F / r| := abs_sub _ _
      _ = G + F / r := by rw [abs_of_nonneg hG0, abs_of_nonneg (div_nonneg hF0 hr0.le)]
      _ ≤ (2 * D / 5) * r ^ (-(5 / 2 : ℝ)) +
          (2 * D / 3) * r ^ (-(5 / 2 : ℝ)) := add_le_add hG hF1
      _ = (2 * D / 5 + 2 * D / 3) * r ^ (-(5 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _)
  · have he : -A / r ^ 2 + (A + F) / r ^ 2 = F / r ^ 2 := by ring
    rw [he, abs_of_nonneg (div_nonneg hF0 (pow_nonneg hr0.le 2))]
    exact hF2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _))
  · have he : 2 * A / r ^ 3 - q r - 2 * (A + F) / r ^ 3 =
        -(2 * (F / r ^ 3) + q r) := by ring
    rw [he, abs_neg, abs_of_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (div_nonneg hF0 (pow_nonneg hr0.le 3))) hq0)]
    calc
      _ ≤ 2 * ((2 * D / 3) * r ^ (-(9 / 2 : ℝ))) + D * r ^ (-(9 / 2 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hF3 (by norm_num)) hq
      _ = (2 * (2 * D / 3) + D) * r ^ (-(9 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _)

/-- Uniform refined tails for the radial profile and its first two derivatives. -/
theorem fowlerBranch_refined_tails (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ∃ sigma C : ℝ, 0 < sigma ∧ sigma ≤ B.radius ∧ 1 ≤ C ∧
      ∀ p ∈ Set.Ioo (5 - sigma) (5 + sigma), ∀ r : ℝ, 1 ≤ r →
        |reconstructedRadial p (B.pulse p) (B.logRatio p) r -
          tailMoment p (B.pulse p) (B.logRatio p) / r| ≤
            C * r ^ (-(5 / 2 : ℝ)) ∧
        |deriv (reconstructedRadial p (B.pulse p) (B.logRatio p)) r +
          tailMoment p (B.pulse p) (B.logRatio p) / r ^ 2| ≤
            C * r ^ (-(7 / 2 : ℝ)) ∧
        |deriv (deriv (reconstructedRadial p (B.pulse p) (B.logRatio p))) r -
          2 * tailMoment p (B.pulse p) (B.logRatio p) / r ^ 3| ≤
            C * r ^ (-(9 / 2 : ℝ)) := by
  obtain ⟨sigma, D, hs, hsB, hD, hb⟩ := fowlerBranch_radialSource_bound B hB
  refine ⟨sigma, 1 + 3 * D, hs, hsB, by linarith, ?_⟩
  intro p hp r hr
  have hpB : p ∈ fowlerBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    exact ⟨by linarith only [hp.1, hsB], by linarith only [hp.2, hsB]⟩
  exact reconstructedRadial_refined_tail_bounds p (B.pulse p) (B.logRatio p) D
    (fowlerBranch_isSolution B hB p hpB) hD (fun s hs => (hb p hp s hs).2) r hr

/-- Uniform weighted convergence of all three radial derivative levels at criticality. -/
def RadialModesConverge (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ j : Fin 3, ∀ epsilon : ℝ, 0 < epsilon →
    ∃ delta : ℝ, 0 < delta ∧ ∀ p : ℝ, |p - 5| < delta →
      ∀ r : ℝ, 0 ≤ r →
        (1 + r) ^ (1 + j.val) *
          |fowlerRawDerivative j (v p) r - fowlerRawDerivative j criticalRadial r| <
            epsilon

/-- The positive power of a reconstructed fast profile is integrable on Euclidean space. -/
theorem reconstructedProfile_power_integrable (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    Integrable (fun x : E3 => reconstructedProfile p w ell x ^ p) := by
  obtain ⟨D, hD, hb⟩ := fastProfile_radial_upper p w ell h
  have hp : 3 < p := by
    have hh := h.exponent
    change 9 / 2 < p ∧ p < 11 / 2 at hh
    linarith [hh.1]
  have hi := fastProfile_radial_power_integrable p (reconstructedRadial p w ell)
    hp (reconstructedRadial_continuous p w ell h)
    (fun r _ => (fastProfile_radial_pos p w ell h r).le) D hD hb
  change Integrable (fun x : E3 => reconstructedRadial p w ell ‖x‖ ^ p)
  apply (MeasureTheory.integrable_fun_norm_addHaar
    (μ := (volume : Measure E3)) (f := fun r => reconstructedRadial p w ell r ^ p)).2
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  rw [hdim]
  change IntegrableOn (fun r : ℝ => r ^ (2 : ℕ) •
    reconstructedRadial p w ell r ^ p) (Set.Ioi 0)
  simpa only [smul_eq_mul] using hi

/-- The reconstructed branch is jointly continuous in the exponent and nonnegative radius. -/
theorem fowlerBranch_radial_joint_continuous (B : FowlerBranch) (hB : IsFowlerBranch B) :
    ContinuousOn
      (fun z : ℝ × ℝ => reconstructedRadial z.1 (B.pulse z.1) (B.logRatio z.1) z.2)
      (fowlerBranchInterval B ×ˢ Set.Ici 0) := by
  let S := fowlerBranchInterval B
  let T := S ×ˢ Set.Ici (0 : ℝ)
  let F : ℝ × ℝ → ℝ := fun z =>
    reconstructedRadial z.1 (B.pulse z.1) (B.logRatio z.1) z.2
  have hfst : Set.MapsTo (Prod.fst : ℝ × ℝ → ℝ) T S := fun _ hz => hz.1
  have hpulse : ContinuousOn (fun z : ℝ × ℝ => B.pulse z.1) T :=
    hB.pulse_contDiff.continuousOn.comp continuous_fst.continuousOn hfst
  have hcomponent : ContinuousOn (fun z : ℝ × ℝ => fowlerComponent (B.pulse z.1) 0) T :=
    (fowlerComponentCLM 0).continuous.comp_continuousOn hpulse
  have hAlpha : ContinuousOn (fun z : ℝ × ℝ => -alpha z.1) T :=
    (fowlerBranch_alpha_continuous B hB).neg.comp continuous_fst.continuousOn hfst
  have hev : Continuous (fun z : FowlerY × ℝ => z.1 z.2) :=
    continuous_prod_of_continuous_lipschitzWith _ 1
      (fun f => f.continuous) BoundedContinuousFunction.lipschitz_eval_const
  have hpos (z : ℝ × ℝ) (hz : z.1 ∈ S) (hr : 0 < z.2) :
      ContinuousWithinAt F T z := by
    have hzT : z ∈ T := ⟨hz, hr.le⟩
    have hlog : ContinuousWithinAt (fun y : ℝ × ℝ => Real.log y.2) T z :=
      (Real.continuousAt_log hr.ne').comp_continuousWithinAt
        continuous_snd.continuousWithinAt
    have hval : ContinuousWithinAt
        (fun y : ℝ × ℝ => fowlerComponent (B.pulse y.1) 0 (Real.log y.2)) T z :=
      hev.continuousAt.comp_continuousWithinAt ((hcomponent z hzT).prodMk hlog)
    have hdecode : ContinuousWithinAt
        (fun y : ℝ × ℝ => pulseValue (B.pulse y.1) (Real.log y.2)) T z := by
      change ContinuousWithinAt
        (fun y : ℝ × ℝ => Real.exp (-|Real.log y.2| / 3) *
          fowlerComponent (B.pulse y.1) 0 (Real.log y.2)) T z
      exact (Real.continuous_exp.continuousAt.comp_continuousWithinAt
        (hlog.abs.neg.div_const 3)).mul hval
    have hpow : ContinuousWithinAt (fun y : ℝ × ℝ => y.2 ^ (-alpha y.1)) T z :=
      continuous_snd.continuousWithinAt.rpow (hAlpha z hzT) (Or.inl hr.ne')
    apply (hpow.mul hdecode).congr_of_eventuallyEq_of_mem ?_ hzT
    have hnear : {y : ℝ × ℝ | 0 < y.2} ∈ 𝓝[T] z :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_Ioi.preimage continuous_snd).mem_nhds hr)
    filter_upwards [hnear] with y hy
    change 0 < y.2 at hy
    change reconstructedRadial y.1 (B.pulse y.1) (B.logRatio y.1) y.2 =
      y.2 ^ (-alpha y.1) * pulseValue (B.pulse y.1) (Real.log y.2)
    rw [reconstructedRadial, if_neg hy.ne', abs_of_pos hy]
  change ContinuousOn F T
  rintro ⟨p, r⟩ hz
  have hp : p ∈ S := hz.1
  have hr : 0 ≤ r := hz.2
  by_cases hrp : 0 < r
  · exact hpos (p, r) hp hrp
  · have hrz : r = 0 := le_antisymm (le_of_not_gt hrp) hr
    subst r
    have hsol := fowlerBranch_isSolution B hB p hp
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp
      ((reconstructedRadial_continuous p (B.pulse p) (B.logRatio p) hsol).continuousAt
        (x := 0)) (ε / 3) (by positivity)
    let s : ℝ := d / 2
    have hs : 0 < s := by dsimp [s]; positivity
    have hsd : dist s 0 < d := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs]
      dsimp [s]
      linarith
    have hsmall : |F (p, s) - F (p, 0)| < ε / 3 := by
      have hh := hnear hsd
      rw [Real.dist_eq] at hh
      exact hh
    have hslice : ContinuousWithinAt (fun q : ℝ => F (q, s)) S p := by
      let g : ℝ → ℝ × ℝ := fun q => (q, s)
      have hg : Continuous g := continuous_id.prodMk continuous_const
      have hmap : Set.MapsTo g S T := fun q hq => ⟨hq, hs.le⟩
      change ContinuousWithinAt (F ∘ g) S p
      exact (hpos (p, s) hp hs).comp_of_eq hg.continuousWithinAt hmap rfl
    obtain ⟨d₁, hd₁, h₁⟩ := Metric.continuousWithinAt_iff.mp hslice
      (ε / 3) (by positivity)
    obtain ⟨d₂, hd₂, h₂⟩ := Metric.continuousWithinAt_iff.mp
      (fowlerBranch_originMoment_continuous B hB p hp) (ε / 3) (by positivity)
    refine ⟨min s (min d₁ d₂), lt_min hs (lt_min hd₁ hd₂), ?_⟩
    rintro ⟨q, t⟩ hqt hdist
    have hq : q ∈ S := hqt.1
    have ht : 0 ≤ t := hqt.2
    change max (dist q p) (dist t 0) < min s (min d₁ d₂) at hdist
    have hqdist := (le_max_left (dist q p) (dist t 0)).trans_lt hdist
    have htdist := (le_max_right (dist q p) (dist t 0)).trans_lt hdist
    have hts : t ≤ s := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht] at htdist
      exact htdist.le.trans (min_le_left _ _)
    have hq₁ : dist q p < d₁ := hqdist.trans_le
      ((min_le_right s (min d₁ d₂)).trans (min_le_left d₁ d₂))
    have hq₂ : dist q p < d₂ := hqdist.trans_le
      ((min_le_right s (min d₁ d₂)).trans (min_le_right d₁ d₂))
    have ha := (reconstructedRadial_monotonicity q (B.pulse q) (B.logRatio q)
      (fowlerBranch_isSolution B hB q hq)).1
    have hlo : F (q, s) ≤ F (q, t) := ha ht hs.le hts
    have hhi : F (q, t) ≤ F (q, 0) := by
      change reconstructedRadial q (B.pulse q) (B.logRatio q) t ≤
        reconstructedRadial q (B.pulse q) (B.logRatio q) 0
      have hzmem : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr (le_refl (0 : ℝ))
      exact ha hzmem (Set.mem_Ici.mpr ht) ht
    have hzero (a : ℝ) : F (a, 0) = originMoment a (B.pulse a) (B.logRatio a) := by
      dsimp only [F]
      rw [reconstructedRadial, if_pos rfl]
    have hA : |F (q, 0) - F (p, 0)| < ε / 3 := by
      rw [hzero, hzero]
      have hh := h₂ hq hq₂
      rw [Real.dist_eq] at hh
      exact hh
    have hV : |F (q, s) - F (p, s)| < ε / 3 := by
      have hh := h₁ hq hq₁
      rw [Real.dist_eq] at hh
      exact hh
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [(abs_lt.mp hV).1, (abs_lt.mp hsmall).1, hlo, hε],
      by linarith only [(abs_lt.mp hA).2, hhi, hε]⟩

/-- Joint continuity gives uniform convergence over every compact radial interval. -/
theorem fowlerBranch_compact_convergence_of_continuous (B : FowlerBranch)
    (hB : IsFowlerBranch B) (F : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2)
      (fowlerBranchInterval B ×ˢ Set.Ici 0))
    (R ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : ℝ, |p - 5| < d → ∀ r ∈ Set.Icc 0 R,
      |F p r - F 5 r| < ε := by
  let s := B.radius / 2
  have hs : 0 < s := div_pos hB.radius_pos (by norm_num)
  have hsB : s < B.radius := by dsimp [s]; linarith [hB.radius_pos]
  let K := Set.Icc (5 - s) (5 + s) ×ˢ Set.Icc (0 : ℝ) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ fowlerBranchInterval B ×ˢ Set.Ici 0 := by
    intro z hz
    have hp : z.1 ∈ Set.Icc (5 - s) (5 + s) := hz.1
    have hr : z.2 ∈ Set.Icc 0 R := hz.2
    exact ⟨⟨by linarith only [hp.1, hsB], by linarith only [hp.2, hsB]⟩, hr.1⟩
  obtain ⟨d, hd, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hF.mono hsub)) ε hε
  refine ⟨min s d, lt_min hs hd, ?_⟩
  intro p hp r hr
  have hps := abs_lt.mp (hp.trans_le (min_le_left s d))
  have hpK : (p, r) ∈ K :=
    ⟨⟨by linarith only [hps.1], by linarith only [hps.2]⟩, hr⟩
  have h5K : ((5 : ℝ), r) ∈ K := ⟨⟨by linarith, by linarith⟩, hr⟩
  have hdist : dist (p, r) ((5 : ℝ), r) < d := by
    rw [dist_prod_same_right, Real.dist_eq]
    exact hp.trans_le (min_le_right s d)
  exact hnear (p, r) hpK (5, r) h5K hdist

/-- The dilated power source is jointly continuous on the positive Fowler branch. -/
theorem fowlerBranch_radialSource_joint_continuous (B : FowlerBranch)
    (hB : IsFowlerBranch B) :
    ContinuousOn
      (fun z : ℝ × ℝ => radialProfileSource z.1 (B.pulse z.1) (B.logRatio z.1) z.2)
      (fowlerBranchInterval B ×ˢ Set.Ici 0) := by
  let S := fowlerBranchInterval B
  let T := S ×ˢ Set.Ici (0 : ℝ)
  let k : ℝ × ℝ → ℝ := fun z => Real.exp (B.logRatio z.1)
  have hfst : Set.MapsTo (Prod.fst : ℝ × ℝ → ℝ) T S := fun _ hz => hz.1
  have hk : ContinuousOn k T :=
    Real.continuous_exp.comp_continuousOn
      (hB.logRatio_contDiff.continuousOn.comp continuous_fst.continuousOn hfst)
  have hα : ContinuousOn (fun z : ℝ × ℝ => alpha z.1) T :=
    (fowlerBranch_alpha_continuous B hB).comp continuous_fst.continuousOn hfst
  let G : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, k z * z.2)
  have hG : ContinuousOn G T :=
    continuous_fst.continuousOn.prodMk (hk.mul continuous_snd.continuousOn)
  have hmap : Set.MapsTo G T T := by
    intro z hz
    exact ⟨hz.1, mul_nonneg (Real.exp_pos _).le hz.2⟩
  have hv : ContinuousOn
      (fun z : ℝ × ℝ => reconstructedRadial z.1 (B.pulse z.1) (B.logRatio z.1)
        (k z * z.2)) T :=
    (fowlerBranch_radial_joint_continuous B hB).comp hG hmap
  have hpow : ContinuousOn (fun z : ℝ × ℝ => k z ^ (alpha z.1 + 2)) T :=
    hk.rpow (hα.add continuousOn_const)
      (fun z _ => Or.inl (Real.exp_pos (B.logRatio z.1)).ne')
  have hpower := hv.rpow continuous_fst.continuousOn (fun z hz =>
    Or.inr (fastProfile_exponent_pos z.1
      (fowlerBranch_isSolution B hB z.1 hz.1).exponent))
  exact hpow.mul hpower

/-- Radial sources converge uniformly on each compact radius interval. -/
theorem fowlerBranch_source_compact_convergence (B : FowlerBranch)
    (hB : IsFowlerBranch B) (R epsilon : ℝ) (_hR : 0 < R) (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ p : ℝ, |p - 5| < delta →
      ∀ r ∈ Set.Icc 0 R,
        |radialProfileSource p (B.pulse p) (B.logRatio p) r -
          criticalRadial r ^ (5 : ℕ)| < epsilon := by
  obtain ⟨d, hd, hnear⟩ := fowlerBranch_compact_convergence_of_continuous B hB
    (fun p => radialProfileSource p (B.pulse p) (B.logRatio p))
    (fowlerBranch_radialSource_joint_continuous B hB) R epsilon he
  refine ⟨d, hd, ?_⟩
  intro p hp r hr
  have hh := hnear p hp r hr
  rw [hB.pulse_critical, hB.logRatio_critical] at hh
  have hc : radialProfileSource 5 criticalPulse 0 r = criticalRadial r ^ (5 : ℕ) := by
    simp only [radialProfileSource, Real.exp_zero, Real.one_rpow, one_mul,
      reconstructedRadial_critical, Real.rpow_ofNat]
  rw [hc] at hh
  exact hh

/-- The even radial profile has zero first derivative at the origin. -/
theorem reconstructedRadial_deriv_zero (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    deriv (reconstructedRadial p w ell) 0 = 0 := by
  let f := reconstructedProfile p w ell
  have hf := (reconstructedProfile_contDiff p w ell h).differentiable (by norm_num)
  have hl : HasDerivAt (fun t : ℝ => t • shift) shift 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const shift
  have hd := (hf ((0 : ℝ) • shift)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hz : HasDerivAt (fun t : ℝ => f (t • shift)) (0 : ℝ) 0 := by
    simpa only [zero_smul, Function.comp_def, reconstructedProfile_deriv_zero p w ell h,
      zero_apply] using hd
  rw [reconstructedRadial_eq_line]
  exact hz.deriv

/-- Continuity of the second derivative identifies its value at the radial origin. -/
theorem reconstructedRadial_second_deriv_zero (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    deriv (deriv (reconstructedRadial p w ell)) 0 =
      -radialProfileSource p w ell 0 / 3 := by
  have hv := reconstructedRadial_contDiff p w ell h
  have hd : ContDiff ℝ 1 (deriv (reconstructedRadial p w ell)) :=
    (contDiff_succ_iff_deriv.mp (hv : ContDiff ℝ (1 + 1) _)).2.2
  have ht : Tendsto (deriv (deriv (reconstructedRadial p w ell)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (deriv (deriv (reconstructedRadial p w ell)) 0)) :=
    hd.continuous_deriv_one.continuousAt.continuousWithinAt
  exact tendsto_nhds_unique ht (reconstructedRadial_second_deriv_limit p w ell h)

/-- The radial source of the critical reconstruction is the fifth power of the bubble. -/
theorem radialProfileSource_critical :
    radialProfileSource 5 criticalPulse 0 = fun r => criticalRadial r ^ (5 : ℕ) := by
  funext r
  simp only [radialProfileSource, Real.exp_zero, Real.one_rpow, one_mul,
    reconstructedRadial_critical, Real.rpow_ofNat]

/-- A uniform source error on a radius interval bounds the enclosed mass error. -/
theorem radialMass_sub_le (q g : ℝ → ℝ) (hq : Continuous q) (hg : Continuous g)
    (r d : ℝ) (hr : 0 ≤ r) (_hd : 0 ≤ d)
    (hs : ∀ s ∈ Set.Icc 0 r, |q s - g s| ≤ d) :
    |(∫ s in (0 : ℝ)..r, s ^ 2 * q s) - (∫ s in (0 : ℝ)..r, s ^ 2 * g s)| ≤
      r ^ 3 * d / 3 := by
  have hq' := (continuous_id.pow 2).mul hq
  have hg' := (continuous_id.pow 2).mul hg
  have hi : IntervalIntegrable (fun s : ℝ => s ^ 2 * q s - s ^ 2 * g s) volume 0 r :=
    (hq'.sub hg').intervalIntegrable 0 r
  have hp : (∫ s in (0 : ℝ)..r, s ^ (2 : ℕ)) = r ^ 3 / 3 := by
    rw [integral_pow]
    norm_num
  have hsub :
      (∫ s in (0 : ℝ)..r, s ^ 2 * q s) - (∫ s in (0 : ℝ)..r, s ^ 2 * g s) =
        ∫ s in (0 : ℝ)..r, s ^ 2 * q s - s ^ 2 * g s :=
    (intervalIntegral.integral_sub (hq'.intervalIntegrable 0 r)
      (hg'.intervalIntegrable 0 r)).symm
  rw [hsub]
  have hlo : (∫ s in (0 : ℝ)..r, (-d) * s ^ 2) ≤
      ∫ s in (0 : ℝ)..r, s ^ 2 * q s - s ^ 2 * g s := by
    apply intervalIntegral.integral_mono_on hr
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 r) hi
    intro s hs'
    have hh := (abs_le.mp (hs s hs')).1
    change -d * s ^ 2 ≤ s ^ 2 * q s - s ^ 2 * g s
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg s)]
  have hhi : (∫ s in (0 : ℝ)..r, s ^ 2 * q s - s ^ 2 * g s) ≤
      ∫ s in (0 : ℝ)..r, d * s ^ 2 := by
    apply intervalIntegral.integral_mono_on hr hi
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 r)
    intro s hs'
    have hh := (abs_le.mp (hs s hs')).2
    change s ^ 2 * q s - s ^ 2 * g s ≤ d * s ^ 2
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg s)]
  rw [intervalIntegral.integral_const_mul, hp] at hlo hhi
  change |∫ s in (0 : ℝ)..r, s ^ 2 * q s - s ^ 2 * g s| ≤ r ^ 3 * d / 3
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Compact source errors control both radial derivative errors, including at zero. -/
theorem reconstructedRadial_compact_derivative_error (p : ℝ) (w : FowlerX)
    (ell R d : ℝ) (h : IsFowlerSolution p w ell) (hR : 0 < R) (hd : 0 ≤ d)
    (hs : ∀ s ∈ Set.Icc 0 R,
      |radialProfileSource p w ell s - criticalRadial s ^ (5 : ℕ)| ≤ d)
    (r : ℝ) (hr : r ∈ Set.Icc 0 R) :
    |deriv (reconstructedRadial p w ell) r - deriv criticalRadial r| ≤ r * d / 3 ∧
      |deriv (deriv (reconstructedRadial p w ell)) r -
        deriv (deriv criticalRadial) r| ≤ 5 * d / 3 := by
  let v := reconstructedRadial p w ell
  let q := radialProfileSource p w ell
  let g := radialProfileSource 5 criticalPulse 0
  have hg : g = fun s => criticalRadial s ^ (5 : ℕ) := radialProfileSource_critical
  have hc := criticalPulse_isFowlerSolution
  have hr0 : 0 ≤ r := hr.1
  by_cases hz : r = 0
  · subst r
    have hq0 := reconstructedRadial_second_deriv_zero p w ell h
    have hg0 := reconstructedRadial_second_deriv_zero 5 criticalPulse 0 hc
    rw [reconstructedRadial_critical, radialProfileSource_critical] at hg0
    have hgc := reconstructedRadial_deriv_zero 5 criticalPulse 0 hc
    rw [reconstructedRadial_critical] at hgc
    rw [reconstructedRadial_deriv_zero p w ell h, hgc, hq0, hg0]
    constructor
    · simp
    · have hh := hs 0 ⟨le_rfl, hR.le⟩
      have he : -radialProfileSource p w ell 0 / 3 -
          (-criticalRadial 0 ^ (5 : ℕ) / 3) =
            -(radialProfileSource p w ell 0 - criticalRadial 0 ^ (5 : ℕ)) / 3 := by ring
      rw [he, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      linarith only [hh, hd]
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hz)
    let A := ∫ s in (0 : ℝ)..r, s ^ 2 * q s
    let G := ∫ s in (0 : ℝ)..r, s ^ 2 * g s
    have hmass : |A - G| ≤ r ^ 3 * d / 3 := by
      apply radialMass_sub_le q g (radialProfileSource_continuous p w ell h)
        (radialProfileSource_continuous 5 criticalPulse 0 hc) r d hr0 hd
      intro s hsr
      rw [hg]
      exact hs s ⟨hsr.1, hsr.2.trans hr.2⟩
    have hv₁ : deriv v r = -A / r ^ 2 := reconstructedRadial_deriv p w ell h r hrp
    have hv₂ : deriv (deriv v) r = 2 * A / r ^ 3 - q r :=
      reconstructedRadial_second_deriv p w ell h r hrp
    have hg₁ := reconstructedRadial_deriv 5 criticalPulse 0 hc r hrp
    have hg₂ := reconstructedRadial_second_deriv 5 criticalPulse 0 hc r hrp
    rw [reconstructedRadial_critical] at hg₁ hg₂
    change deriv criticalRadial r = -G / r ^ 2 at hg₁
    change deriv (deriv criticalRadial) r = 2 * G / r ^ 3 - g r at hg₂
    have hsource : |q r - g r| ≤ d := by rw [hg]; exact hs r hr
    change |deriv v r - deriv criticalRadial r| ≤ r * d / 3 ∧
      |deriv (deriv v) r - deriv (deriv criticalRadial) r| ≤ 5 * d / 3
    rw [hv₁, hv₂, hg₁, hg₂]
    constructor
    · have he : -A / r ^ 2 - -G / r ^ 2 = -(A - G) / r ^ 2 := by ring
      rw [he, abs_div, abs_neg, abs_of_nonneg (sq_nonneg r)]
      calc
        _ ≤ (r ^ 3 * d / 3) / r ^ 2 :=
          div_le_div_of_nonneg_right hmass (sq_nonneg r)
        _ = _ := by field_simp [hz]
    · have he : 2 * A / r ^ 3 - q r - (2 * G / r ^ 3 - g r) =
          2 * (A - G) / r ^ 3 - (q r - g r) := by ring
      rw [he]
      calc
        _ ≤ |2 * (A - G) / r ^ 3| + |q r - g r| := abs_sub _ _
        _ = 2 * |A - G| / r ^ 3 + |q r - g r| := by
          rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (pow_nonneg hr0 3)]
        _ ≤ 2 * (r ^ 3 * d / 3) / r ^ 3 + d :=
          add_le_add (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmass (by norm_num)) (pow_nonneg hr0 3)) hsource
        _ = _ := by field_simp [hz]; ring

/-- The weight of order at most three turns a refined tail error into an inverse-radius error. -/
theorem fastProfile_weighted_tail_comparison (C r : ℝ) (hC : 0 ≤ C) (hr : 1 ≤ r)
    (n : ℕ) (hn : n ≤ 3) (u v a b : ℝ)
    (hu : |u - a / r ^ n| ≤ C * r ^ (-((n : ℝ) + 3 / 2)))
    (hv : |v - b / r ^ n| ≤ C * r ^ (-((n : ℝ) + 3 / 2))) :
    (1 + r) ^ n * |u - v| ≤ 16 * C / r + 8 * |a - b| := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hw : (1 + r) ^ n ≤ 8 * r ^ n := by
    calc
      _ ≤ (2 * r) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 2 ^ n * r ^ n := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by interval_cases n <;> norm_num)
        (pow_nonneg hr0.le n)
  have he : u - v = (u - a / r ^ n) - (v - b / r ^ n) + (a - b) / r ^ n := by
    ring
  have hdiff : |u - v| ≤ 2 * C * r ^ (-((n : ℝ) + 3 / 2)) + |a - b| / r ^ n := by
    rw [he]
    calc
      _ ≤ |(u - a / r ^ n) - (v - b / r ^ n)| + |(a - b) / r ^ n| :=
        abs_add_le _ _
      _ ≤ |u - a / r ^ n| + |v - b / r ^ n| + |(a - b) / r ^ n| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := by
        rw [abs_div, abs_of_nonneg (pow_nonneg hr0.le n)]
        linarith only [hu, hv]
  have hpow : r ^ n * r ^ (-((n : ℝ) + 3 / 2)) = r ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast r n, ← Real.rpow_add hr0]
    congr 1
    ring
  have hsmall : r ^ (-(3 / 2 : ℝ)) ≤ r⁻¹ := by
    calc
      _ ≤ r ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
      _ = _ := by rw [Real.rpow_neg hr0.le, Real.rpow_one]
  calc
    _ ≤ 8 * r ^ n * |u - v| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ ≤ 8 * r ^ n *
        (2 * C * r ^ (-((n : ℝ) + 3 / 2)) + |a - b| / r ^ n) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = 16 * C * (r ^ n * r ^ (-((n : ℝ) + 3 / 2))) + 8 * |a - b| := by
      field_simp [hr0.ne']; ring
    _ = 16 * C * r ^ (-(3 / 2 : ℝ)) + 8 * |a - b| := by rw [hpow]
    _ ≤ 16 * C * r⁻¹ + 8 * |a - b| :=
      add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity)) le_rfl
    _ = _ := by rw [div_eq_mul_inv]

/-- The radial branch converges in all three weighted derivative norms. -/
theorem fowlerBranch_radial_modes (B : FowlerBranch) (hB : IsFowlerBranch B) :
    RadialModesConverge (fun p => reconstructedRadial p (B.pulse p) (B.logRatio p)) := by
  intro j epsilon he
  let v : ℝ → ℝ → ℝ := fun p => reconstructedRadial p (B.pulse p) (B.logRatio p)
  let M : ℝ → ℝ := fun p => tailMoment p (B.pulse p) (B.logRatio p)
  have hv5 : v 5 = criticalRadial := by
    dsimp only [v]
    rw [hB.pulse_critical, hB.logRatio_critical, reconstructedRadial_critical]
  obtain ⟨s, C, hs, hsB, hC, htail⟩ := fowlerBranch_refined_tails B hB
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let R : ℝ := 1 + 64 * C / epsilon
  have hR1 : 1 ≤ R := by
    dsimp only [R]
    exact le_add_of_nonneg_right (by positivity)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hRerr : 16 * C / R < epsilon / 2 := by
    apply (div_lt_iff₀ hR).mpr
    have hh : epsilon * R = epsilon + 64 * C := by
      dsimp only [R]
      field_simp [he.ne']
    linarith only [hh, he, hC0]
  let K := (1 + R) ^ (3 : ℕ) * (R + 6)
  have hK : 0 < K := by dsimp [K]; positivity
  let d := epsilon / (2 * K)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨dv, hdv, hval⟩ := fowlerBranch_compact_convergence_of_continuous B hB v
    (fowlerBranch_radial_joint_continuous B hB) R d hd
  obtain ⟨dq, hdq, hsource⟩ := fowlerBranch_source_compact_convergence B hB R d hR hd
  have h5B : (5 : ℝ) ∈ fowlerBranchInterval B := by
    change 5 - B.radius < 5 ∧ 5 < 5 + B.radius
    constructor <;> linarith only [hB.radius_pos]
  obtain ⟨dm, hdm, hm⟩ := Metric.continuousWithinAt_iff.mp
    (fowlerBranch_tailMoment_continuous B hB 5 h5B) (epsilon / 64) (by positivity)
  let delta := min s (min dv (min dq dm))
  have hdelta : 0 < delta := lt_min hs (lt_min hdv (lt_min hdq hdm))
  refine ⟨delta, hdelta, ?_⟩
  intro p hp r hr
  have hps := abs_lt.mp (hp.trans_le (min_le_left s (min dv (min dq dm))))
  have hpS : p ∈ Set.Ioo (5 - s) (5 + s) :=
    ⟨by linarith only [hps.1], by linarith only [hps.2]⟩
  have hpB : p ∈ fowlerBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    exact ⟨by linarith only [hpS.1, hsB], by linarith only [hpS.2, hsB]⟩
  have hpv : |p - 5| < dv := hp.trans_le
    ((min_le_right s (min dv (min dq dm))).trans (min_le_left dv (min dq dm)))
  have hpq : |p - 5| < dq := hp.trans_le
    ((min_le_right s (min dv (min dq dm))).trans
      ((min_le_right dv (min dq dm)).trans (min_le_left dq dm)))
  have hpm : |p - 5| < dm := hp.trans_le
    ((min_le_right s (min dv (min dq dm))).trans
      ((min_le_right dv (min dq dm)).trans (min_le_right dq dm)))
  have hM : |M p - M 5| < epsilon / 64 := by
    have hh := hm hpB (by simpa only [Real.dist_eq] using hpm)
    exact hh
  change (1 + r) ^ (1 + j.val) *
    |fowlerRawDerivative j (v p) r - fowlerRawDerivative j criticalRadial r| < epsilon
  by_cases hrR : r ≤ R
  · have hrc : r ∈ Set.Icc 0 R := ⟨hr, hrR⟩
    have h0 := hval p hpv r hrc
    rw [hv5] at h0
    obtain ⟨h1, h2⟩ := reconstructedRadial_compact_derivative_error
      p (B.pulse p) (B.logRatio p) R d (fowlerBranch_isSolution B hB p hpB) hR hd.le
      (fun t ht => (hsource p hpq t ht).le) r hrc
    have hbound : |fowlerRawDerivative j (v p) r -
        fowlerRawDerivative j criticalRadial r| ≤ (R + 6) * d := by
      fin_cases j
      · change |v p r - criticalRadial r| ≤ _
        exact h0.le.trans (by nlinarith only [hR, hd, mul_nonneg hR.le hd.le])
      · change |deriv (v p) r - deriv criticalRadial r| ≤ _
        exact h1.trans (by
          nlinarith only [mul_le_mul_of_nonneg_right hrR hd.le, hd,
            mul_nonneg hR.le hd.le])
      · change |deriv (deriv (v p)) r - deriv (deriv criticalRadial) r| ≤ _
        exact h2.trans (by nlinarith only [hR, hd, mul_nonneg hR.le hd.le])
    have hw : (1 + r) ^ (1 + j.val) ≤ (1 + R) ^ (3 : ℕ) := by
      have hb : 1 + r ≤ 1 + R := by linarith only [hrR]
      have hj : 1 + j.val ≤ 3 := by
        have hj' := j.isLt
        omega
      calc
        _ ≤ (1 + R) ^ (1 + j.val) := pow_le_pow_left₀ (by positivity) hb _
        _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + R) hj
    calc
      _ ≤ (1 + R) ^ (3 : ℕ) * ((R + 6) * d) :=
        mul_le_mul hw hbound (abs_nonneg _) (by positivity)
      _ = K * d := by dsimp only [K]; ring
      _ = epsilon / 2 := by dsimp only [d]; field_simp [hK.ne']
      _ < epsilon := by linarith
  · have hrR' : R ≤ r := le_of_not_ge hrR
    have hr1 : 1 ≤ r := hR1.trans hrR'
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have h5S : (5 : ℝ) ∈ Set.Ioo (5 - s) (5 + s) :=
      ⟨by linarith, by linarith⟩
    have ht : |v p r - M p / r| ≤ C * r ^ (-(5 / 2 : ℝ)) ∧
        |deriv (v p) r + M p / r ^ 2| ≤ C * r ^ (-(7 / 2 : ℝ)) ∧
        |deriv (deriv (v p)) r - 2 * M p / r ^ 3| ≤ C * r ^ (-(9 / 2 : ℝ)) :=
      htail p hpS r hr1
    have ht5 : |v 5 r - M 5 / r| ≤ C * r ^ (-(5 / 2 : ℝ)) ∧
        |deriv (v 5) r + M 5 / r ^ 2| ≤ C * r ^ (-(7 / 2 : ℝ)) ∧
        |deriv (deriv (v 5)) r - 2 * M 5 / r ^ 3| ≤ C * r ^ (-(9 / 2 : ℝ)) :=
      htail 5 h5S r hr1
    rw [hv5] at ht5
    have hRr : 16 * C / r < epsilon / 2 :=
      (div_le_div_of_nonneg_left (by positivity) hR hrR').trans_lt hRerr
    have hab (a b : ℝ) (h : |a - b| ≤ 2 * |M p - M 5|) :
        16 * C / r + 8 * |a - b| < epsilon := by
      linarith only [h, hRr, hM, he]
    fin_cases j
    · change (1 + r) ^ (1 : ℕ) * |v p r - criticalRadial r| < epsilon
      refine (fastProfile_weighted_tail_comparison C r hC0.le hr1 1 (by norm_num)
        (v p r) (criticalRadial r) (M p) (M 5) ?_ ?_).trans_lt ?_
      · convert ht.1 using 1 <;> norm_num
      · convert ht5.1 using 1 <;> norm_num
      · exact hab _ _ (by linarith only [abs_nonneg (M p - M 5)])
    · change (1 + r) ^ (2 : ℕ) * |deriv (v p) r - deriv criticalRadial r| < epsilon
      refine (fastProfile_weighted_tail_comparison C r hC0.le hr1 2 (by norm_num)
        (deriv (v p) r) (deriv criticalRadial r) (-M p) (-M 5) ?_ ?_).trans_lt ?_
      · rw [neg_div, sub_neg_eq_add]
        convert ht.2.1 using 1; norm_num
      · rw [neg_div, sub_neg_eq_add]
        convert ht5.2.1 using 1; norm_num
      · apply hab
        have heq : -M p - -M 5 = -(M p - M 5) := by ring
        rw [heq, abs_neg]
        linarith only [abs_nonneg (M p - M 5)]
    · change (1 + r) ^ (3 : ℕ) *
        |deriv (deriv (v p)) r - deriv (deriv criticalRadial) r| < epsilon
      refine (fastProfile_weighted_tail_comparison C r hC0.le hr1 3 (by norm_num)
        (deriv (deriv (v p)) r) (deriv (deriv criticalRadial) r)
        (2 * M p) (2 * M 5) ?_ ?_).trans_lt ?_
      · convert ht.2.2 using 1; norm_num
      · convert ht5.2.2 using 1; norm_num
      · apply hab
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- The dilation ratio, radial function, and bounded weighted core of a fast profile. -/
structure ProfileData where
  /-- The positive radial dilation ratio. -/
  ratio : ℝ
  /-- The radial function, extended evenly to the real line. -/
  radial : ℝ → ℝ
  /-- The Euclidean profile represented relative to the fixed critical bubble. -/
  core : Core

/-- The Euclidean function represented by the profile data. -/
def profileValue (P : ProfileData) : E3 → ℝ := decodeCore P.core

/-- The analytic properties of a positive fast profile. -/
structure IsFastProfile (p : ℝ) (P : ProfileData) : Prop where
  /-- The source power is integrable for inverse-radius decay. -/
  exponent_gt_three : 3 < p
  /-- The dilation ratio is strictly positive. -/
  ratio_pos : 0 < P.ratio
  /-- The radial representative is even. -/
  radial_even : ∀ r : ℝ, P.radial (-r) = P.radial r
  /-- The even radial representative is C². -/
  radial_contDiff : ContDiff ℝ 2 P.radial
  /-- The radial and Euclidean representatives agree. -/
  radial_eq : ∀ x : E3, P.radial ‖x‖ = profileValue P x
  /-- The Euclidean profile is everywhere positive. -/
  positive : ∀ x : E3, 0 < profileValue P x
  /-- The Euclidean profile is C². -/
  contDiff : ContDiff ℝ 2 (profileValue P)
  /-- The profile has global two-sided inverse-radius bounds. -/
  fast_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : E3,
    c / (1 + ‖x‖) ≤ profileValue P x ∧ profileValue P x ≤ C / (1 + ‖x‖)
  /-- The gradient and Hessian have the expected fast decay. -/
  derivative_bounds : ∃ C : ℝ, 0 < C ∧ ∀ x : E3,
    ‖fderiv ℝ (profileValue P) x‖ ≤ C / (1 + ‖x‖) ^ 2 ∧
      ‖fderiv ℝ (fderiv ℝ (profileValue P)) x‖ ≤ C / (1 + ‖x‖) ^ 3
  /-- The nonlinear source is integrable over Euclidean space. -/
  integrable : Integrable (fun x : E3 => profileValue P x ^ p)
  /-- The exact dilated Newton potential identity. -/
  potential : ∀ x : E3, profileValue P x =
    P.ratio ^ alpha p * newton (fun y => profileValue P y ^ p) (P.ratio • x)
  /-- The exact dilated equation with the Euclidean Laplacian. -/
  equation : ∀ x : E3, -Laplacian.laplacian (profileValue P) x =
    P.ratio ^ (alpha p + 2) * profileValue P (P.ratio • x) ^ p

/-- The critical profile data with ratio one. -/
def criticalProfile : ProfileData where
  ratio := 1
  radial := criticalRadial
  core := 1

/-- The reconstructed profile in coordinates relative to the critical bubble. -/
def reconstructedCoreFun (p : ℝ) (w : FowlerX) (ell : ℝ) (x : E3) : ℝ :=
  reconstructedProfile p w ell x / criticalBubble x

/-- A reconstructed profile has continuous critical-bubble coordinates. -/
theorem reconstructedCore_continuous (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) : Continuous (reconstructedCoreFun p w ell) := by
  unfold reconstructedCoreFun reconstructedProfile
  exact ((reconstructedRadial_continuous p w ell h).comp continuous_norm).div
    criticalBubble_smooth.continuous (fun x => (criticalBubble_pos x).ne')

/-- The reconstructed critical-bubble coordinates admit a finite explicit bound parameter. -/
theorem reconstructedCore_bounded (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E3, ‖reconstructedCoreFun p w ell x‖ ≤ C := by
  obtain ⟨D, hD, hb⟩ := fastProfile_radial_upper p w ell h
  let b : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  have hb0 : 0 < b := by dsimp [b]; positivity
  refine ⟨D / b, div_pos hD hb0, ?_⟩
  intro x
  have hw : 0 < 1 + ‖x‖ := by positivity
  have hB : b / (1 + ‖x‖) ≤ criticalBubble x := (criticalBubble_bounds x).1
  unfold reconstructedCoreFun
  rw [norm_div, Real.norm_eq_abs (reconstructedProfile p w ell x),
    abs_of_pos (reconstructedProfile_pos p w ell h x),
    Real.norm_eq_abs (criticalBubble x), abs_of_pos (criticalBubble_pos x)]
  calc
    _ ≤ (D / (1 + ‖x‖)) / criticalBubble x :=
      div_le_div_of_nonneg_right (hb ‖x‖ (norm_nonneg _)) (criticalBubble_pos x).le
    _ ≤ (D / (1 + ‖x‖)) / (b / (1 + ‖x‖)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hB
    _ = D / b := by field_simp [hw.ne', hb0.ne']

/-- Concrete profile data from a radial reconstruction and an explicit core bound. -/
def profileDataOf (p : ℝ) (w : FowlerX) (ell C : ℝ)
    (hc : Continuous (reconstructedCoreFun p w ell))
    (hb : ∀ x : E3, ‖reconstructedCoreFun p w ell x‖ ≤ C) : ProfileData where
  ratio := Real.exp ell
  radial := reconstructedRadial p w ell
  core := BoundedContinuousFunction.ofNormedAddCommGroup
    (reconstructedCoreFun p w ell) hc C hb

/-- The concrete core representation recovers the radial reconstruction. -/
theorem profileDataOf_value (p : ℝ) (w : FowlerX) (ell C : ℝ)
    (hc : Continuous (reconstructedCoreFun p w ell))
    (hb : ∀ x : E3, ‖reconstructedCoreFun p w ell x‖ ≤ C) :
    profileValue (profileDataOf p w ell C hc hb) = reconstructedProfile p w ell := by
  funext x
  change criticalBubble x * (reconstructedProfile p w ell x / criticalBubble x) = _
  field_simp [(criticalBubble_pos x).ne']

/-- The spatial radial gradient has norm equal to the absolute radial derivative. -/
theorem fastProfile_radial_gradient_norm (v : ℝ → ℝ) (hv : Differentiable ℝ v)
    (x : E3) (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : E3 => v ‖y‖) x‖ = |deriv v ‖x‖| := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [fastProfile_fderiv_radial v hv x hx, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos hr, innerSL_apply_norm]
  exact div_mul_cancel₀ _ hr.ne'

/-- Away from the origin the Hessian is bounded by the two radial derivative levels. -/
theorem fastProfile_radial_hessian_norm_le (v : ℝ → ℝ) (hv : ContDiff ℝ 2 v)
    (x : E3) (hx : x ≠ 0) :
    ‖fderiv ℝ (fderiv ℝ (fun y : E3 => v ‖y‖)) x‖ ≤
      |deriv (deriv v) ‖x‖| + 2 * |deriv v ‖x‖| / ‖x‖ := by
  let r := ‖x‖
  let A := deriv v r / r
  let B := (deriv (deriv v) r * r - deriv v r) / r ^ 2
  let L : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hA : HasDerivAt (fun t : ℝ => deriv v t / t) B r := by
    apply ((hv.differentiable_deriv_two r).hasDerivAt.div
      (hasDerivAt_id' r) hr.ne').congr_deriv
    dsimp only [B]
    ring
  have hAd : HasFDerivAt (fun y : E3 => deriv v ‖y‖ / ‖y‖)
      (B • (r⁻¹ • L x)) x := by
    change HasFDerivAt ((fun t : ℝ => deriv v t / t) ∘ fun y : E3 => ‖y‖)
      (B • (‖x‖⁻¹ • innerSL ℝ x)) x
    exact hA.comp_hasFDerivAt_of_eq x (fastProfile_norm_hasFDerivAt x hx) rfl
  have hprod : HasFDerivAt (fun y : E3 => (deriv v ‖y‖ / ‖y‖) • L y)
      (A • L + (B • (r⁻¹ • L x)).smulRight (L x)) x :=
    hAd.smul L.hasFDerivAt
  have he : fderiv ℝ (fun y : E3 => v ‖y‖) =ᶠ[𝓝 x]
      (fun y => (deriv v ‖y‖ / ‖y‖) • L y) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds
      (by simpa using hx : x ∈ ({0} : Set E3)ᶜ)] with y hy
    exact fastProfile_fderiv_radial v (hv.differentiable (by norm_num)) y
      (by simpa using hy)
  rw [(hprod.congr_of_eventuallyEq he).fderiv]
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun y => by
    change ‖innerSL ℝ y‖ ≤ 1 * ‖y‖
    rw [innerSL_apply_norm, one_mul])
  have hLx : ‖L x‖ = r := innerSL_apply_norm ℝ x
  have hcoef : ‖B • (r⁻¹ • L x)‖ = |B| := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs B, Real.norm_eq_abs r⁻¹,
      abs_of_pos (inv_pos.mpr hr), hLx, inv_mul_cancel₀ hr.ne', mul_one]
  have hB : |B| * r ≤ |deriv (deriv v) r| + |deriv v r| / r := by
    calc
      _ = |deriv (deriv v) r * r - deriv v r| / r := by
        dsimp only [B]
        rw [abs_div, abs_of_nonneg (sq_nonneg r)]
        field_simp [hr.ne']
      _ ≤ (|deriv (deriv v) r * r| + |deriv v r|) / r :=
        div_le_div_of_nonneg_right (abs_sub _ _) hr.le
      _ = _ := by
        rw [abs_mul, abs_of_pos hr]
        field_simp [hr.ne']
  have hAeq : |A| = |deriv v r| / r := by
    dsimp only [A]
    rw [abs_div, abs_of_pos hr]
  change ‖A • L + (B • (r⁻¹ • L x)).smulRight (L x)‖ ≤ _
  calc
    _ ≤ ‖A • L‖ + ‖(B • (r⁻¹ • L x)).smulRight (L x)‖ := by
      apply ContinuousLinearMap.opNorm_add_le
    _ ≤ |A| * ‖L‖ + |B| * r := by
      apply add_le_add
      · rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.opNorm_smul_le A L
      · rw [ContinuousLinearMap.norm_smulRight_apply, hcoef, hLx]
    _ ≤ |A| * 1 + (|deriv (deriv v) r| + |deriv v r| / r) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) hB
    _ = _ := by rw [hAeq]; ring

/-- The radial source of an individual fast reconstruction decays at least cubically. -/
theorem reconstructedRadial_source_cubic_bound (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 1 ≤ r → radialProfileSource p w ell r ≤ D / r ^ 3 := by
  obtain ⟨C, hC, hb⟩ := fastProfile_radial_upper p w ell h
  have hp : 3 < p := by linarith [h.exponent.1]
  let k := Real.exp ell
  have hk : 0 < k := Real.exp_pos ell
  let D := k ^ (alpha p + 2) * (C / k) ^ p
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hk _)
    (Real.rpow_pos_of_pos (div_pos hC hk) _)
  refine ⟨D, hD, ?_⟩
  intro r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let v := reconstructedRadial p w ell
  have hvr : v (k * r) ≤ C / (k * r) :=
    (hb (k * r) (mul_nonneg hk.le hr0.le)).trans
      (div_le_div_of_nonneg_left hC.le (mul_pos hk hr0) (by linarith))
  change k ^ (alpha p + 2) * v (k * r) ^ p ≤ D / r ^ 3
  calc
    _ ≤ k ^ (alpha p + 2) * (C / (k * r)) ^ p :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (fastProfile_radial_pos p w ell h _).le hvr
          (by linarith)) (Real.rpow_nonneg hk.le _)
    _ = D * r ^ (-p) := by
      have he : C / (k * r) = (C / k) / r := by ring
      rw [he, Real.div_rpow (div_nonneg hC.le hk.le) hr0.le, Real.rpow_neg hr0.le]
      dsimp only [D]
      ring
    _ ≤ D * r ^ (-(3 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) hD.le
    _ = _ := by rw [Real.rpow_neg hr0.le, Real.rpow_ofNat, div_eq_mul_inv]

/-- The enclosed nonnegative source mass is bounded by its full moment. -/
theorem reconstructedRadial_mass_bounds (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) (r : ℝ) (hr : 0 < r) :
    0 ≤ radialMass (radialProfileSource p w ell) r ∧
      radialMass (radialProfileSource p w ell) r ≤ tailMoment p w ell := by
  let q := radialProfileSource p w ell
  have hi := (radialProfileSource_moments p w ell h).2.1
  have hd : Disjoint (Set.Ioc (0 : ℝ) r) (Set.Ioi r) :=
    Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy)
  have hu := setIntegral_union hd measurableSet_Ioi
    (hi.mono_set (fun _ ht => ht.1)) (hi.mono_set (Set.Ioi_subset_Ioi hr.le))
  rw [Set.Ioc_union_Ioi_eq_Ioi hr.le, ← intervalIntegral.integral_of_le hr.le] at hu
  have hm : tailMoment p w ell = radialMass q r + ∫ s in Set.Ioi r, s ^ 2 * q s :=
    (tailMoment_radialMass p w ell h).trans hu
  have htail : 0 ≤ ∫ s in Set.Ioi r, s ^ 2 * q s :=
    integral_nonneg (fun s => mul_nonneg (sq_nonneg s)
      (fastProfile_radialSource_nonneg p w ell h s))
  refine ⟨?_, ?_⟩
  · unfold radialMass
    exact intervalIntegral.integral_nonneg hr.le
      (fun s _ => mul_nonneg (sq_nonneg s) (fastProfile_radialSource_nonneg p w ell h s))
  · change radialMass q r ≤ tailMoment p w ell
    linarith only [hm, htail]

/-- The first two radial derivatives of an individual reconstruction have fast decay. -/
theorem reconstructedRadial_derivative_tail_bounds (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 1 ≤ r →
      |deriv (reconstructedRadial p w ell) r| ≤ D / r ^ 2 ∧
      |deriv (deriv (reconstructedRadial p w ell)) r| ≤ D / r ^ 3 := by
  obtain ⟨C, hC, hb⟩ := reconstructedRadial_source_cubic_bound p w ell h
  let M := tailMoment p w ell
  have hM : 0 < M := (fowler_moments_pos p w ell h).2
  refine ⟨2 * M + C, by positivity, ?_⟩
  intro r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let q := radialProfileSource p w ell
  let A := radialMass q r
  obtain ⟨hA, hAM⟩ := reconstructedRadial_mass_bounds p w ell h r hr0
  have hA' : 0 ≤ A := hA
  have hAM' : A ≤ M := hAM
  have hq0 := fastProfile_radialSource_nonneg p w ell h r
  have hq : q r ≤ C / r ^ 3 := hb r hr
  constructor
  · rw [reconstructedRadial_deriv p w ell h r hr0]
    change |-A / r ^ 2| ≤ _
    rw [abs_div, abs_neg, abs_of_nonneg hA', abs_of_nonneg (sq_nonneg r)]
    exact div_le_div_of_nonneg_right (by linarith only [hAM', hM, hC]) (sq_nonneg r)
  · rw [reconstructedRadial_second_deriv p w ell h r hr0]
    change |2 * A / r ^ 3 - q r| ≤ _
    calc
      _ ≤ |2 * A / r ^ 3| + |q r| := abs_sub _ _
      _ = 2 * A / r ^ 3 + q r := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 * A / r ^ 3),
          abs_of_nonneg hq0]
      _ ≤ 2 * M / r ^ 3 + C / r ^ 3 :=
        add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAM' (by norm_num)) (pow_nonneg hr0.le 3)) hq
      _ = _ := by ring

/-- The reconstructed Euclidean gradient and Hessian have uniform inverse-power decay. -/
theorem reconstructedProfile_derivative_bounds (p : ℝ) (w : FowlerX) (ell : ℝ)
    (h : IsFowlerSolution p w ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E3,
      ‖fderiv ℝ (reconstructedProfile p w ell) x‖ ≤ C / (1 + ‖x‖) ^ 2 ∧
      ‖fderiv ℝ (fderiv ℝ (reconstructedProfile p w ell)) x‖ ≤ C / (1 + ‖x‖) ^ 3 := by
  let v := reconstructedRadial p w ell
  let f := reconstructedProfile p w ell
  let G := fderiv ℝ f
  let H := fderiv ℝ G
  let F : E3 → ℝ := fun x => ‖G x‖ + ‖H x‖
  have hf : ContDiff ℝ 2 f := reconstructedProfile_contDiff p w ell h
  have hv : ContDiff ℝ 2 v := reconstructedRadial_contDiff p w ell h
  have hG : ContDiff ℝ 1 G := hf.fderiv_right (by norm_num)
  have hF : Continuous F :=
    (hG.continuous.norm).add (hG.continuous_fderiv one_ne_zero).norm
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : E3) 1).exists_isMaxOn
    (by exact ⟨0, by simp⟩) hF.continuousOn
  have hFz : 0 ≤ F z :=
    add_nonneg (ContinuousLinearMap.opNorm_nonneg (G z))
      (ContinuousLinearMap.opNorm_nonneg (H z))
  obtain ⟨D, hD, htail⟩ := reconstructedRadial_derivative_tail_bounds p w ell h
  let C := 1 + 8 * F z + 24 * D
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x
  let r := ‖x‖
  have hr : 0 ≤ r := norm_nonneg _
  have hden : 0 < 1 + r := by positivity
  change ‖G x‖ ≤ C / (1 + r) ^ 2 ∧ ‖H x‖ ≤ C / (1 + r) ^ 3
  by_cases hr1 : r ≤ 1
  · have hx : x ∈ Metric.closedBall (0 : E3) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hr1
    have hFx : F x ≤ F z := hmax hx
    have hGx : ‖G x‖ ≤ F z :=
      (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg (H x))).trans hFx
    have hHx : ‖H x‖ ≤ F z :=
      (le_add_of_nonneg_left (norm_nonneg (G x))).trans hFx
    have h2 : (1 + r) ^ 2 ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hden.le (by linarith) 2
        _ = _ := by norm_num
    have h3 : (1 + r) ^ 3 ≤ 8 := by
      calc
        _ ≤ (2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hden.le (by linarith) 3
        _ = _ := by norm_num
    constructor
    · apply (le_div_iff₀ (pow_pos hden 2)).mpr
      exact (mul_le_mul hGx h2 (pow_nonneg hden.le 2) hFz).trans
        (by dsimp only [C]; linarith only [hFz, hD])
    · apply (le_div_iff₀ (pow_pos hden 3)).mpr
      exact (mul_le_mul hHx h3 (pow_nonneg hden.le 3) hFz).trans
        (by dsimp only [C]; linarith only [hFz, hD])
  · have hr' : 1 ≤ r := le_of_not_ge hr1
    have hr0 : 0 < r := zero_lt_one.trans_le hr'
    have hx : x ≠ 0 := norm_pos_iff.mp hr0
    obtain ⟨hv1, hv2⟩ := htail r hr'
    have hGx : ‖G x‖ ≤ D / r ^ 2 := by
      change ‖fderiv ℝ (fun y : E3 => v ‖y‖) x‖ ≤ _
      rw [fastProfile_radial_gradient_norm v (hv.differentiable (by norm_num)) x hx]
      exact hv1
    have hHx : ‖H x‖ ≤ 3 * D / r ^ 3 := by
      calc
        _ ≤ |deriv (deriv v) r| + 2 * |deriv v r| / r :=
          fastProfile_radial_hessian_norm_le v hv x hx
        _ ≤ D / r ^ 3 + 2 * (D / r ^ 2) / r :=
          add_le_add hv2 (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hv1 (by norm_num)) hr0.le)
        _ = _ := by ring
    have h2 : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by
      calc
        _ ≤ (2 * r) ^ (2 : ℕ) := pow_le_pow_left₀ hden.le (by linarith) 2
        _ = _ := by ring
    have h3 : (1 + r) ^ 3 ≤ 8 * r ^ 3 := by
      calc
        _ ≤ (2 * r) ^ (3 : ℕ) := pow_le_pow_left₀ hden.le (by linarith) 3
        _ = _ := by ring
    constructor
    · apply (le_div_iff₀ (pow_pos hden 2)).mpr
      calc
        _ ≤ (D / r ^ 2) * (4 * r ^ 2) :=
          mul_le_mul hGx h2 (pow_nonneg hden.le 2) (by positivity)
        _ = 4 * D := by field_simp [hr0.ne']
        _ ≤ C := by dsimp only [C]; linarith only [hFz, hD]
    · apply (le_div_iff₀ (pow_pos hden 3)).mpr
      calc
        _ ≤ (3 * D / r ^ 3) * (8 * r ^ 3) :=
          mul_le_mul hHx h3 (pow_nonneg hden.le 3) (by positivity)
        _ = 24 * D := by field_simp [hr0.ne']; ring
        _ ≤ C := by dsimp only [C]; linarith only [hFz]

/-- Every nonzero Fowler solution reconstructs a positive fast profile. -/
theorem profileDataOf_isFastProfile (p : ℝ) (w : FowlerX) (ell C : ℝ)
    (h : IsFowlerSolution p w ell)
    (hc : Continuous (reconstructedCoreFun p w ell))
    (hb : ∀ x : E3, ‖reconstructedCoreFun p w ell x‖ ≤ C) :
    IsFastProfile p (profileDataOf p w ell C hc hb) := by
  let P := profileDataOf p w ell C hc hb
  let f := reconstructedProfile p w ell
  have he : profileValue P = f := profileDataOf_value p w ell C hc hb
  have hp : 3 < p := by linarith [h.exponent.1]
  refine ⟨hp, Real.exp_pos ell, fastProfile_radial_even p w ell,
    reconstructedRadial_contDiff p w ell h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [he]
    rfl
  · rw [he]
    exact reconstructedProfile_pos p w ell h
  · rw [he]
    exact reconstructedProfile_contDiff p w ell h
  · rw [he]
    obtain ⟨hA, hM⟩ := fowler_moments_pos p w ell h
    refine ⟨pulseValue w 0, 2 * (originMoment p w ell + tailMoment p w ell),
      h.origin_pos, by positivity, ?_⟩
    intro x
    exact reconstructedRadial_two_sided p w ell h ‖x‖ (norm_nonneg x)
  · rw [he]
    exact reconstructedProfile_derivative_bounds p w ell h
  · rw [he]
    exact reconstructedProfile_power_integrable p w ell h
  · rw [he]
    exact reconstructedProfile_potential p w ell h
  · rw [he]
    exact reconstructedProfile_equation p w ell h

/-- The explicit critical bubble satisfies the fast profile properties. -/
theorem criticalProfile_isFastProfile : IsFastProfile 5 criticalProfile := by
  let h := criticalPulse_isFowlerSolution
  obtain ⟨C, _, hb⟩ := reconstructedCore_bounded 5 criticalPulse 0 h
  let hc := reconstructedCore_continuous 5 criticalPulse 0 h
  let P := profileDataOf 5 criticalPulse 0 C hc hb
  have hP : IsFastProfile 5 P := profileDataOf_isFastProfile 5 criticalPulse 0 C h hc hb
  have hcore : P.core = 1 := by
    apply BoundedContinuousFunction.ext
    intro x
    change reconstructedProfile 5 criticalPulse 0 x / criticalBubble x = 1
    rw [reconstructedProfile, reconstructedRadial_critical]
    change criticalBubble x / criticalBubble x = 1
    exact div_self (criticalBubble_pos x).ne'
  have he : P = criticalProfile := by
    change ProfileData.mk (Real.exp 0) (reconstructedRadial 5 criticalPulse 0) P.core =
      ProfileData.mk 1 criticalRadial 1
    rw [Real.exp_zero, reconstructedRadial_critical, hcore]
  rw [← he]
  exact hP

/-- Data of the reconstructed fast profile branch. -/
structure ProfileBranch where
  /-- The radius of the exponent interval. -/
  radius : ℝ
  /-- The Fowler pulses indexed by the exponent. -/
  pulse : ℝ → FowlerX
  /-- The logarithmic dilation ratios indexed by the exponent. -/
  logRatio : ℝ → ℝ
  /-- The reconstructed positive fast profiles. -/
  profile : ℝ → ProfileData

/-- The Fowler data underlying a reconstructed profile branch. -/
def profileFowlerBranch (B : ProfileBranch) : FowlerBranch where
  radius := B.radius
  pulse := B.pulse
  logRatio := B.logRatio

/-- The open exponent interval of a reconstructed profile branch. -/
def profileBranchInterval (B : ProfileBranch) : Set ℝ :=
  Set.Ioo (5 - B.radius) (5 + B.radius)

/-- The uniform analytic conclusions of the reconstructed implicit branch. -/
structure IsProfileBranch (B : ProfileBranch) : Prop where
  /-- The exponent interval has positive radius. -/
  radius_pos : 0 < B.radius
  /-- The exponent interval remains in the fixed Fowler window. -/
  radius_lt_half : B.radius < 1 / 2
  /-- The underlying Fowler family solves the implicit equations. -/
  fowler : IsFowlerBranch (profileFowlerBranch B)
  /-- Every profile in the interval is a positive fast profile. -/
  fast : ∀ p ∈ profileBranchInterval B, IsFastProfile p (B.profile p)
  /-- Exponentiating logarithmic dilation gives the actual profile ratio. -/
  ratio_eq_exp : ∀ p ∈ profileBranchInterval B,
    (B.profile p).ratio = Real.exp (B.logRatio p)
  /-- The radial family is the concrete Fowler reconstruction. -/
  radial_eq_reconstruction : ∀ p ∈ profileBranchInterval B,
    (B.profile p).radial = reconstructedRadial p (B.pulse p) (B.logRatio p)
  /-- The critical member is exactly the explicit bubble data. -/
  critical : B.profile 5 = criticalProfile
  /-- A common constant controls both sides of the inverse-radius bound. -/
  uniform_fast : ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ profileBranchInterval B,
    ∀ r : ℝ, 0 ≤ r →
      C⁻¹ / (1 + r) ≤ (B.profile p).radial r ∧
        (B.profile p).radial r ≤ C / (1 + r)
  /-- A common constant controls all three refined radial tails. -/
  uniform_tail : ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ profileBranchInterval B,
    ∀ r : ℝ, 1 ≤ r →
      |(B.profile p).radial r - tailMoment p (B.pulse p) (B.logRatio p) / r| ≤
        C * r ^ (-(5 / 2 : ℝ)) ∧
      |deriv ((B.profile p).radial) r + tailMoment p (B.pulse p) (B.logRatio p) / r ^ 2| ≤
        C * r ^ (-(7 / 2 : ℝ)) ∧
      |deriv (deriv ((B.profile p).radial)) r -
        2 * tailMoment p (B.pulse p) (B.logRatio p) / r ^ 3| ≤
        C * r ^ (-(9 / 2 : ℝ))
  /-- All three radial derivative levels converge in their weighted supremum norms. -/
  radial_derivatives_tendsto : RadialModesConverge (fun p => (B.profile p).radial)
  /-- The core representatives converge in the fixed bounded continuous norm. -/
  core_tendsto : Tendsto (fun p => (B.profile p).core) (𝓝 5) (𝓝 (1 : Core))
  /-- The logarithmic dilation has the explicit negative slope at criticality. -/
  logRatio_deriv : deriv B.logRatio 5 = -4 / 15

/-- There exists a reconstructed branch with uniform tails and weighted derivative convergence. -/
theorem exists_profile_branch : ∃ B : ProfileBranch, IsProfileBranch B := by
  classical
  obtain ⟨A, hA⟩ := exists_fowler_branch
  obtain ⟨s, C, hs, hsA, hC, hfast⟩ := fowlerBranch_fast_bounds A hA
  obtain ⟨t, D, ht, htA, hD, htail⟩ := fowlerBranch_refined_tails A hA
  let ρ := min s t
  have hρ : 0 < ρ := lt_min hs ht
  have hρA : ρ ≤ A.radius := (min_le_left s t).trans hsA
  let S := Set.Ioo (5 - ρ) (5 + ρ)
  have hsub : S ⊆ fowlerBranchInterval A := by
    intro p hp
    change 5 - A.radius < p ∧ p < 5 + A.radius
    exact ⟨by linarith only [hp.1, hρA], by linarith only [hp.2, hρA]⟩
  have hdata (p : ℝ) (hp : p ∈ fowlerBranchInterval A) :
      ∃ P : ProfileData, IsFastProfile p P ∧
        P.ratio = Real.exp (A.logRatio p) ∧
        P.radial = reconstructedRadial p (A.pulse p) (A.logRatio p) := by
    have h := fowlerBranch_isSolution A hA p hp
    obtain ⟨K, _, hb⟩ := reconstructedCore_bounded p (A.pulse p) (A.logRatio p) h
    let hc := reconstructedCore_continuous p (A.pulse p) (A.logRatio p) h
    exact ⟨profileDataOf p (A.pulse p) (A.logRatio p) K hc hb,
      profileDataOf_isFastProfile p (A.pulse p) (A.logRatio p) K h hc hb, rfl, rfl⟩
  let P : ℝ → ProfileData := fun p =>
    if p = 5 then criticalProfile
    else if hp : p ∈ fowlerBranchInterval A then Classical.choose (hdata p hp)
    else criticalProfile
  have hP (p : ℝ) (hp : p ∈ fowlerBranchInterval A) :
      IsFastProfile p (P p) ∧ (P p).ratio = Real.exp (A.logRatio p) ∧
        (P p).radial = reconstructedRadial p (A.pulse p) (A.logRatio p) := by
    by_cases h5 : p = 5
    · subst p
      dsimp only [P]
      rw [if_pos rfl, hA.pulse_critical, hA.logRatio_critical, reconstructedRadial_critical,
        Real.exp_zero]
      exact ⟨criticalProfile_isFastProfile, rfl, rfl⟩
    · dsimp only [P]
      rw [if_neg h5, dif_pos hp]
      exact Classical.choose_spec (hdata p hp)
  let B : ProfileBranch := ⟨ρ, A.pulse, A.logRatio, P⟩
  have hF : IsFowlerBranch (profileFowlerBranch B) := by
    exact ⟨hρ, hρA.trans_lt hA.radius_lt_half,
      hA.pulse_contDiff.mono hsub, hA.logRatio_contDiff.mono hsub,
      hA.pulse_critical, hA.logRatio_critical,
      fun p hp => hA.equation p (hsub hp),
      fun p hp => hA.origin_lower p (hsub hp)⟩
  have h5 : (5 : ℝ) ∈ fowlerBranchInterval A := by
    change 5 - A.radius < 5 ∧ 5 < 5 + A.radius
    constructor <;> linarith only [hA.radius_pos]
  have hcritical : P 5 = criticalProfile := by simp [P]
  have hrad : RadialModesConverge (fun p => (P p).radial) := by
    intro j ε hε
    obtain ⟨d, hd, hh⟩ := fowlerBranch_radial_modes A hA j ε hε
    refine ⟨min A.radius d, lt_min hA.radius_pos hd, ?_⟩
    intro p hp r hr
    have hp' := abs_lt.mp (hp.trans_le (min_le_left A.radius d))
    have hpA : p ∈ fowlerBranchInterval A := by
      change 5 - A.radius < p ∧ p < 5 + A.radius
      exact ⟨by linarith only [hp'.1], by linarith only [hp'.2]⟩
    change (1 + r) ^ (1 + j.val) *
      |fowlerRawDerivative j (P p).radial r - fowlerRawDerivative j criticalRadial r| < ε
    rw [(hP p hpA).2.2]
    exact hh p (hp.trans_le (min_le_right A.radius d)) r hr
  have hcore : Tendsto (fun p => (P p).core) (𝓝 5) (𝓝 (1 : Core)) := by
    let b : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
    have hb : 0 < b := by dsimp [b]; positivity
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨d, hd, hh⟩ := hrad 0 (ε * b / 2) (by positivity)
    let δ := min A.radius d
    have hδ : 0 < δ := lt_min hA.radius_pos hd
    filter_upwards [Metric.ball_mem_nhds (5 : ℝ) hδ] with p hp
    have hpdist : |p - 5| < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hp
    have hp' := abs_lt.mp (hpdist.trans_le (min_le_left A.radius d))
    have hpA : p ∈ fowlerBranchInterval A := by
      change 5 - A.radius < p ∧ p < 5 + A.radius
      exact ⟨by linarith only [hp'.1], by linarith only [hp'.2]⟩
    rw [dist_eq_norm]
    have hbound : ‖(P p).core - 1‖ ≤ ε / 2 := by
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      intro x
      let r := ‖x‖
      have hr : 0 ≤ r := norm_nonneg _
      have hden : 0 < 1 + r := by positivity
      have hweighted : (1 + r) * |(P p).radial r - criticalRadial r| < ε * b / 2 := by
        have h := hh p (hpdist.trans_le (min_le_right A.radius d)) r hr
        simpa [fowlerRawDerivative] using h
      have hbub : b / (1 + r) ≤ criticalBubble x := (criticalBubble_bounds x).1
      have hx : 0 < criticalBubble x := criticalBubble_pos x
      have hval : criticalBubble x * (P p).core x = (P p).radial r :=
        ((hP p hpA).1.radial_eq x).symm
      have heq : (P p).core x - 1 =
          ((P p).radial r - criticalRadial r) / criticalBubble x := by
        apply (eq_div_iff hx.ne').mpr
        have he : criticalRadial r = criticalBubble x := rfl
        rw [he, sub_mul, one_mul, mul_comm ((P p).core x), hval]
      change ‖(P p).core x - 1‖ ≤ ε / 2
      rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hx]
      apply (div_le_iff₀ hx).mpr
      calc
        _ ≤ (ε * b / 2) / (1 + r) := (le_div_iff₀ hden).mpr
          (by rw [mul_comm]; exact hweighted.le)
        _ = (ε / 2) * (b / (1 + r)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbub (by positivity)
    exact hbound.trans_lt (by linarith)
  refine ⟨B, hρ, hρA.trans_lt hA.radius_lt_half, hF,
    (fun p hp => (hP p (hsub hp)).1), (fun p hp => (hP p (hsub hp)).2.1),
    (fun p hp => (hP p (hsub hp)).2.2), hcritical, ?_, ?_, hrad, hcore,
    fowlerBranch_logRatio_deriv A hA⟩
  · refine ⟨C, hC, ?_⟩
    intro p hp r hr
    have hp' : p ∈ Set.Ioo (5 - s) (5 + s) :=
      ⟨by linarith only [hp.1, min_le_left s t],
        by linarith only [hp.2, min_le_left s t]⟩
    change C⁻¹ / (1 + r) ≤ (P p).radial r ∧ (P p).radial r ≤ C / (1 + r)
    rw [(hP p (hsub hp)).2.2]
    exact hfast p hp' r hr
  · refine ⟨D, hD, ?_⟩
    intro p hp r hr
    have hp' : p ∈ Set.Ioo (5 - t) (5 + t) :=
      ⟨by linarith only [hp.1, min_le_right s t],
        by linarith only [hp.2, min_le_right s t]⟩
    change |(P p).radial r - tailMoment p (A.pulse p) (A.logRatio p) / r| ≤
        D * r ^ (-(5 / 2 : ℝ)) ∧
      |deriv (P p).radial r + tailMoment p (A.pulse p) (A.logRatio p) / r ^ 2| ≤
        D * r ^ (-(7 / 2 : ℝ)) ∧
      |deriv (deriv (P p).radial) r -
        2 * tailMoment p (A.pulse p) (A.logRatio p) / r ^ 3| ≤
        D * r ^ (-(9 / 2 : ℝ))
    rw [(hP p (hsub hp)).2.2]
    exact htail p hp' r hr

/-- Dilation ratios are greater than one and less than four thirds on a left subinterval. -/
theorem profileBranch_ratio_bounds_left (B : ProfileBranch) (hB : IsProfileBranch B) :
    ∃ sigma : ℝ, 0 < sigma ∧ sigma ≤ B.radius ∧
      ∀ p ∈ Set.Ioo (5 - sigma) 5, 1 < (B.profile p).ratio ∧
        (B.profile p).ratio < 4 / 3 := by
  obtain ⟨s, hs, hsB, hleft⟩ :=
    fowlerBranch_logRatio_pos_left (profileFowlerBranch B) hB.fowler
  change s ≤ B.radius at hsB
  have h5 : (5 : ℝ) ∈ fowlerBranchInterval (profileFowlerBranch B) := by
    change 5 - B.radius < 5 ∧ 5 < 5 + B.radius
    constructor <;> linarith [hB.radius_pos]
  have hc : ContinuousOn (fun p => Real.exp (B.logRatio p))
      (fowlerBranchInterval (profileFowlerBranch B)) :=
    Real.continuous_exp.comp_continuousOn hB.fowler.logRatio_contDiff.continuousOn
  obtain ⟨d, hd, hnear⟩ := Metric.continuousWithinAt_iff.mp (hc 5 h5)
    (1 / 3) (by norm_num)
  have hcrit : B.logRatio 5 = 0 := hB.fowler.logRatio_critical
  refine ⟨min s d, lt_min hs hd, (min_le_left _ _).trans hsB, ?_⟩
  intro p hp
  have hps : p ∈ Set.Ioo (5 - s) 5 :=
    ⟨by linarith [hp.1, min_le_left s d], hp.2⟩
  have hpB : p ∈ profileBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    constructor <;> linarith only [hps.1, hps.2, hsB, hB.radius_pos]
  have hpdist : dist p 5 < d := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hp.2)]
    linarith [hp.1, min_le_right s d]
  have he := hnear hpB hpdist
  change dist (Real.exp (B.logRatio p)) (Real.exp (B.logRatio 5)) < 1 / 3 at he
  rw [hcrit, Real.exp_zero, Real.dist_eq] at he
  rw [hB.ratio_eq_exp p hpB]
  exact ⟨Real.one_lt_exp_iff.mpr (hleft p hps), by linarith [(abs_lt.mp he).2]⟩

/-- The dilation mode of a fast profile. -/
def radialDilationMode (p : ℝ) (P : ProfileData) (x : E3) : ℝ :=
  alpha p * profileValue P x + fderiv ℝ (profileValue P) x x

/-- A coordinate translation mode of a fast profile. -/
def radialTranslationMode (P : ProfileData) (i : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ (profileValue P) x (WithLp.toLp 2 (fun j => if j = i then 1 else 0))

/-- The spatial profile represented by fast data is its radial function composed with norm. -/
theorem profileValue_eq_radial (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P) :
    profileValue P = fun x : E3 => P.radial ‖x‖ := funext (fun x => (hP.radial_eq x).symm)

/-- The dilation mode is the sum of the radial value and radial dilation derivative. -/
theorem radialDilationMode_eq (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P) (x : E3) :
    radialDilationMode p P x = alpha p * P.radial ‖x‖ + ‖x‖ * deriv P.radial ‖x‖ := by
  unfold radialDilationMode
  rw [profileValue_eq_radial p P hP, fastProfile_fderiv_radial_self P.radial
    (hP.radial_contDiff.differentiable (by norm_num)) x]

/-- The radial value and derivative convergence estimates follow from their jet levels. -/
theorem profileBranch_radial_value_deriv_near (B : ProfileBranch) (hB : IsProfileBranch B)
    (e : ℝ) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : ℝ, |p - 5| < d → ∀ r : ℝ, 0 ≤ r →
      (1 + r) * |(B.profile p).radial r - criticalRadial r| < e ∧
      (1 + r) ^ 2 * |deriv (B.profile p).radial r - deriv criticalRadial r| < e := by
  obtain ⟨d₀, hd₀, h₀⟩ := hB.radial_derivatives_tendsto 0 e he
  obtain ⟨d₁, hd₁, h₁⟩ := hB.radial_derivatives_tendsto 1 e he
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, ?_⟩
  intro p hp r hr
  have h0 := h₀ p (hp.trans_le (min_le_left d₀ d₁)) r hr
  have h1 := h₁ p (hp.trans_le (min_le_right d₀ d₁)) r hr
  constructor
  · simpa [fowlerRawDerivative] using h0
  · simpa [fowlerRawDerivative] using h1

/-- The dilation modes converge in the inverse-radius weighted supremum norm. -/
theorem profileBranch_dilation_convergence (B : ProfileBranch) (hB : IsProfileBranch B)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ p : ℝ, |p - 5| < delta →
      ∀ x : E3, (1 + ‖x‖) *
        |radialDilationMode p (B.profile p) x -
          radialDilationMode 5 criticalProfile x| < epsilon := by
  obtain ⟨C, hC, hfast⟩ := hB.uniform_fast
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h5 : (5 : ℝ) ∈ profileBranchInterval B := by
    change 5 - B.radius < 5 ∧ 5 < 5 + B.radius
    constructor <;> linarith [hB.radius_pos]
  have hc : ContinuousAt alpha 5 := by
    unfold alpha
    exact continuousAt_const.div (continuous_id.continuousAt.sub continuousAt_const)
      (by norm_num)
  obtain ⟨da, hda, ha⟩ := Metric.continuousAt_iff.mp hc (epsilon / (3 * C)) (by positivity)
  obtain ⟨d, hd, hrad⟩ := profileBranch_radial_value_deriv_near B hB (epsilon / 3)
    (by positivity)
  let delta := min B.radius (min da d)
  have hdelta : 0 < delta := lt_min hB.radius_pos (lt_min hda hd)
  refine ⟨delta, hdelta, ?_⟩
  intro p hp x
  have hpB : p ∈ profileBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    have h := abs_lt.mp (hp.trans_le (min_le_left B.radius (min da d)))
    constructor <;> linarith only [h.1, h.2]
  have hpa : |p - 5| < da :=
    hp.trans_le ((min_le_right B.radius (min da d)).trans (min_le_left da d))
  have hpd : |p - 5| < d :=
    hp.trans_le ((min_le_right B.radius (min da d)).trans (min_le_right da d))
  have hαerr : |alpha p - alpha 5| < epsilon / (3 * C) := by
    have hpdist : dist p 5 < da := by simpa only [Real.dist_eq] using hpa
    simpa only [Real.dist_eq] using ha hpdist
  have hpw := (fowlerBranch_isSolution (profileFowlerBranch B) hB.fowler p hpB).exponent
  obtain ⟨hα, hα', _, _⟩ := fowler_characteristic_bounds p hpw
  have hα1 : |alpha p| ≤ 1 := by
    rw [abs_of_pos (by linarith : 0 < alpha p)]
    linarith
  let r := ‖x‖
  let v := (B.profile p).radial
  let V := criticalRadial
  have hr : 0 ≤ r := norm_nonneg _
  have hr1 : 0 < 1 + r := by positivity
  obtain ⟨h₀, h₁⟩ := hrad p hpd r hr
  change (1 + r) * |v r - V r| < epsilon / 3 at h₀
  change (1 + r) ^ 2 * |deriv v r - deriv V r| < epsilon / 3 at h₁
  have hV0 : 0 ≤ V r := by dsimp [V, criticalRadial]; positivity
  have hV : (1 + r) * |V r| ≤ C := by
    have hh := (hfast 5 h5 r hr).2
    rw [hB.critical] at hh
    change V r ≤ C / (1 + r) at hh
    rw [abs_of_nonneg hV0, mul_comm]
    exact (le_div_iff₀ hr1).mp hh
  rw [radialDilationMode_eq p (B.profile p) (hB.fast p hpB) x,
    radialDilationMode_eq 5 criticalProfile criticalProfile_isFastProfile x]
  change (1 + r) * |alpha p * v r + r * deriv v r -
    (alpha 5 * V r + r * deriv V r)| < epsilon
  have hE : alpha p * v r + r * deriv v r - (alpha 5 * V r + r * deriv V r) =
      alpha p * (v r - V r) + (alpha p - alpha 5) * V r +
        r * (deriv v r - deriv V r) := by ring
  rw [hE]
  have hA : |alpha p| * ((1 + r) * |v r - V r|) < epsilon / 3 :=
    ((mul_le_mul_of_nonneg_right hα1 (by positivity)).trans_eq (one_mul _)).trans_lt h₀
  have hB' : |alpha p - alpha 5| * ((1 + r) * |V r|) < epsilon / 3 := by
    calc
      _ ≤ |alpha p - alpha 5| * C :=
        mul_le_mul_of_nonneg_left hV (abs_nonneg _)
      _ < (epsilon / (3 * C)) * C := mul_lt_mul_of_pos_right hαerr hC0
      _ = _ := by field_simp [hC0.ne']
  have hD : (1 + r) * r * |deriv v r - deriv V r| < epsilon / 3 := by
    calc
      _ ≤ (1 + r) ^ 2 * |deriv v r - deriv V r| :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hr]) (abs_nonneg _)
      _ < _ := h₁
  calc
    _ ≤ (1 + r) *
        (|alpha p * (v r - V r)| + |(alpha p - alpha 5) * V r| +
          |r * (deriv v r - deriv V r)|) :=
      mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) hr1.le
    _ = |alpha p| * ((1 + r) * |v r - V r|) +
        |alpha p - alpha 5| * ((1 + r) * |V r|) +
          (1 + r) * r * |deriv v r - deriv V r| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr]
      ring
    _ < _ := by linarith only [hA, hB', hD]

/-- The coordinate translation modes converge in the weighted supremum norm. -/
theorem profileBranch_translation_convergence (B : ProfileBranch)
    (hB : IsProfileBranch B) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ p : ℝ, |p - 5| < delta →
      ∀ i : Fin 3, ∀ x : E3, (1 + ‖x‖) *
        |radialTranslationMode (B.profile p) i x -
          radialTranslationMode criticalProfile i x| < epsilon := by
  let e : Fin 3 → E3 := fun i => WithLp.toLp 2 (fun j => if j = i then 1 else 0)
  let M := 1 + ‖e 0‖ + ‖e 1‖ + ‖e 2‖
  have hM : 0 < M := by dsimp only [M]; positivity
  have hMe (i : Fin 3) : ‖e i‖ ≤ M := by
    fin_cases i
    · change ‖e 0‖ ≤ M
      dsimp only [M]
      linarith only [norm_nonneg (e 1), norm_nonneg (e 2)]
    · change ‖e 1‖ ≤ M
      dsimp only [M]
      linarith only [norm_nonneg (e 0), norm_nonneg (e 2)]
    · change ‖e 2‖ ≤ M
      dsimp only [M]
      linarith only [norm_nonneg (e 0), norm_nonneg (e 1)]
  obtain ⟨d, hd, hrad⟩ := profileBranch_radial_value_deriv_near B hB (epsilon / M)
    (div_pos he hM)
  let delta := min B.radius d
  refine ⟨delta, lt_min hB.radius_pos hd, ?_⟩
  intro p hp i x
  have hpB : p ∈ profileBranchInterval B := by
    change 5 - B.radius < p ∧ p < 5 + B.radius
    have hh := abs_lt.mp (hp.trans_le (min_le_left B.radius d))
    constructor <;> linarith only [hh.1, hh.2]
  let v := (B.profile p).radial
  let V := criticalRadial
  have hv : Differentiable ℝ v := (hB.fast p hpB).radial_contDiff.differentiable
    (by norm_num)
  have hV : Differentiable ℝ V :=
    criticalProfile_isFastProfile.radial_contDiff.differentiable (by norm_num)
  have hfv : profileValue (B.profile p) = fun y : E3 => v ‖y‖ :=
    profileValue_eq_radial p (B.profile p) (hB.fast p hpB)
  have hfV : profileValue criticalProfile = fun y : E3 => V ‖y‖ :=
    profileValue_eq_radial 5 criticalProfile criticalProfile_isFastProfile
  unfold radialTranslationMode
  rw [hfv, hfV]
  by_cases hx : x = 0
  · subst x
    have h₀ : Differentiable ℝ (fun y : E3 => v ‖y‖) := by
      rw [← hfv]
      exact (hB.fast p hpB).contDiff.differentiable (by norm_num)
    have h₁ : Differentiable ℝ (fun y : E3 => V ‖y‖) := by
      rw [← hfV]
      exact criticalProfile_isFastProfile.contDiff.differentiable (by norm_num)
    rw [fastProfile_fderiv_radial_zero v h₀, fastProfile_fderiv_radial_zero V h₁]
    simpa using he
  · let r := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    have hr1 : 0 < 1 + r := by positivity
    have h₁ := (hrad p (hp.trans_le (min_le_right B.radius d)) r hr.le).2
    change (1 + r) ^ 2 * |deriv v r - deriv V r| < epsilon / M at h₁
    rw [fastProfile_fderiv_radial v hv x hx, fastProfile_fderiv_radial V hV x hx]
    change (1 + r) * |deriv v r / r * inner ℝ x (e i) -
      deriv V r / r * inner ℝ x (e i)| < epsilon
    have hfactor : |inner ℝ x (e i)| / r ≤ M := by
      have hh := (innerSL ℝ x).le_opNorm (e i)
      rw [innerSL_apply_norm, Real.norm_eq_abs] at hh
      change |inner ℝ x (e i)| ≤ r * ‖e i‖ at hh
      apply (div_le_iff₀ hr).mpr
      exact hh.trans ((mul_le_mul_of_nonneg_left (hMe i) hr.le).trans_eq (mul_comm _ _))
    have heq : deriv v r / r * inner ℝ x (e i) - deriv V r / r * inner ℝ x (e i) =
        (deriv v r - deriv V r) * (inner ℝ x (e i) / r) := by ring
    rw [heq, abs_mul, abs_div, abs_of_pos hr]
    calc
      _ ≤ (1 + r) * (|deriv v r - deriv V r| * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfactor (abs_nonneg _)) hr1.le
      _ = M * ((1 + r) * |deriv v r - deriv V r|) := by ring
      _ ≤ M * ((1 + r) ^ 2 * |deriv v r - deriv V r|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by nlinarith only [hr.le, sq_nonneg r]) (abs_nonneg _)) hM.le
      _ < M * (epsilon / M) := mul_lt_mul_of_pos_left h₁ hM
      _ = _ := by field_simp [hM.ne']

end QED.E109
end

end

section
-- source module QED.E109.CriticalCore

/-!
# The critical Newton operator and its harmonic decomposition

The critical bubble identifies the core with bounded continuous functions on the punctured sphere.
Explicit harmonic polynomial eigenvalues give the stable power estimate in the supremum norm.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators BoundedContinuousFunction Topology
open scoped Pointwise

namespace QED.E109

/-- The unit sphere in four-dimensional Euclidean space. -/
abbrev Sphere3 := Metric.sphere (0 : E4) 1

/-- The unit sphere in three-dimensional Euclidean space. -/
abbrev Sphere2 := Metric.sphere (0 : E3) 1

/-- Surface measure on the three-dimensional unit sphere. -/
def sphereMeasure : Measure Sphere3 := (volume : Measure E4).toSphere

/-- Surface measure on the two-dimensional unit sphere. -/
def sphere2Measure : Measure Sphere2 := (volume : Measure E3).toSphere

/-- The coordinate vectors in three-dimensional Euclidean space. -/
def coordinateVector3 (i : Fin 3) : E3 :=
  WithLp.toLp 2 (Pi.single i 1)

/-- The north pole as a Euclidean vector. -/
def northPoleVector : E4 :=
  WithLp.toLp 2 (fun i : Fin 4 => if i = 3 then 1 else 0)

/-- The north-pole vector lies on the unit sphere. -/
theorem northPoleVector_mem : northPoleVector ∈ Metric.sphere (0 : E4) 1 := by
  have h : northPoleVector = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
    apply PiLp.ext
    intro i
    simp [northPoleVector, PiLp.toLp_apply, PiLp.single_apply]
  rw [Metric.mem_sphere, dist_zero_right, h]
  simp

/-- The north pole of the three-dimensional sphere. -/
def northPole : Sphere3 := ⟨northPoleVector, northPoleVector_mem⟩

/-- The Euclidean formula for inverse stereographic projection. -/
def stereographicVector (x : E3) : E4 :=
  WithLp.toLp 2 fun i : Fin 4 =>
    if h : i.val < 3 then 2 * x ⟨i.val, h⟩ / (1 + ‖x‖ ^ 2)
    else (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)

/-- The horizontal coordinates of stereographic projection. -/
theorem criticalCore_stereo_castSucc (x : E3) (i : Fin 3) :
    stereographicVector x i.castSucc = 2 * x i / (1 + ‖x‖ ^ 2) := by
  simp [stereographicVector, PiLp.toLp_apply, i.isLt]

/-- The vertical coordinate of stereographic projection. -/
theorem criticalCore_stereo_last (x : E3) :
    stereographicVector x 3 = (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) := by
  norm_num [stereographicVector, PiLp.toLp_apply]

/-- Inverse stereographic projection takes values on the unit sphere. -/
theorem stereographicVector_mem (x : E3) :
    stereographicVector x ∈ Metric.sphere (0 : E4) 1 := by
  have hd : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hsq : ‖stereographicVector x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    change (∑ i : Fin 3, (stereographicVector x i.castSucc) ^ 2) +
      (stereographicVector x 3) ^ 2 = 1
    simp_rw [criticalCore_stereo_castSucc, criticalCore_stereo_last, div_pow, mul_pow]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    field_simp [hd]; ring
  rw [Metric.mem_sphere, dist_zero_right]
  calc
    ‖stereographicVector x‖ = Real.sqrt (‖stereographicVector x‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = 1 := by rw [hsq, Real.sqrt_one]

/-- Inverse stereographic projection onto the punctured sphere. -/
def stereographic (x : E3) : Sphere3 :=
  ⟨stereographicVector x, stereographicVector_mem x⟩

/-- Stereographic projection, with the totalized formula also used at the north pole. -/
def stereographicInverse (ω : Sphere3) : E3 :=
  WithLp.toLp 2 fun i : Fin 3 => (ω : E4) i.castSucc / (1 - (ω : E4) 3)

/-- The two stereographic formulas are inverse on Euclidean space. -/
theorem stereographic_left_inverse (x : E3) :
    stereographicInverse (stereographic x) = x := by
  have hd : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  apply PiLp.ext
  intro i
  change stereographicVector x i.castSucc / (1 - stereographicVector x 3) = x i
  rw [criticalCore_stereo_castSucc, criticalCore_stereo_last]
  have h : 1 - (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) = 2 / (1 + ‖x‖ ^ 2) := by
    field_simp [hd]; ring
  rw [h]
  field_simp [hd]

/-- A point of the unit sphere has Euclidean norm one. -/
theorem criticalCore_sphere_norm (ω : Sphere3) : ‖(ω : E4)‖ = 1 := by
  have h := ω.property
  rwa [Metric.mem_sphere, dist_zero_right] at h

/-- Each spherical coordinate has norm at most one. -/
theorem criticalCore_sphere_coord_bound (ω : Sphere3) (i : Fin 4) :
    ‖(ω : E4) i‖ ≤ 1 :=
  (PiLp.norm_apply_le (ω : E4) i).trans_eq (criticalCore_sphere_norm ω)

/-- The horizontal squares sum to one minus the vertical square. -/
theorem criticalCore_sphere_horizontal (ω : Sphere3) :
    (∑ i : Fin 3, ((ω : E4) i.castSucc) ^ 2) = 1 - ((ω : E4) 3) ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq (ω : E4)
  rw [criticalCore_sphere_norm, one_pow, Fin.sum_univ_castSucc] at h
  change (1 : ℝ) = (∑ i : Fin 3, ((ω : E4) i.castSucc) ^ 2) + ((ω : E4) 3) ^ 2 at h
  linarith only [h]

/-- The final coordinate is strictly less than one away from the north pole. -/
theorem criticalCore_last_lt_one (ω : Sphere3) (hω : ω ≠ northPole) :
    (ω : E4) 3 < 1 := by
  have hb := criticalCore_sphere_coord_bound ω 3
  rw [Real.norm_eq_abs] at hb
  apply lt_of_le_of_ne (le_trans (le_abs_self _) hb)
  intro he
  apply hω
  apply Subtype.ext
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (ω : E4) 3 = northPoleVector 3
    norm_num [northPoleVector, PiLp.toLp_apply, he]
  · have hsum := criticalCore_sphere_horizontal ω
    rw [he] at hsum
    norm_num at hsum
    have hle : ((ω : E4) j.castSucc) ^ 2 ≤
        ∑ k : Fin 3, ((ω : E4) k.castSucc) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin 3 => ((ω : E4) k.castSucc) ^ 2)
        (fun k _ => sq_nonneg ((ω : E4) k.castSucc)) (Finset.mem_univ j)
    have hj : ((ω : E4) j.castSucc) = 0 := by
      rw [hsum] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hne : j.castSucc ≠ (3 : Fin 4) := by
      intro h
      have hv := congrArg Fin.val h
      have hjlt := j.isLt
      simp at hv
      omega
    change (ω : E4) j.castSucc = northPoleVector j.castSucc
    simp [northPoleVector, PiLp.toLp_apply, hj, hne]

/-- The stereographic formulas are right inverse away from the pole. -/
theorem criticalCore_stereo_right (ω : Sphere3) (hω : ω ≠ northPole) :
    stereographic (stereographicInverse ω) = ω := by
  let t : ℝ := (ω : E4) 3
  have hd : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr (criticalCore_last_lt_one ω hω))
  have hn : ‖stereographicInverse ω‖ ^ 2 = (1 + t) / (1 - t) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin 3, ((ω : E4) i.castSucc / (1 - t)) ^ 2) = _
    simp_rw [div_pow]
    rw [← Finset.sum_div, criticalCore_sphere_horizontal]
    change (1 - t ^ 2) / (1 - t) ^ 2 = (1 + t) / (1 - t)
    field_simp [hd]; ring
  have hden : 1 + ‖stereographicInverse ω‖ ^ 2 = 2 / (1 - t) := by
    rw [hn]
    field_simp [hd]; ring
  apply Subtype.ext
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change stereographicVector (stereographicInverse ω) 3 = t
    rw [criticalCore_stereo_last, hden, hn]
    field_simp [hd]; ring
  · change stereographicVector (stereographicInverse ω) j.castSucc =
      (ω : E4) j.castSucc
    rw [criticalCore_stereo_castSucc, hden]
    change 2 * ((ω : E4) j.castSucc / (1 - t)) / (2 / (1 - t)) = _
    field_simp [hd]

/-- Inverse stereographic projection omits precisely the north pole. -/
theorem stereographic_range :
    Set.range stereographic = {ω : Sphere3 | ω ≠ northPole} := by
  ext ω
  constructor
  · rintro ⟨x, rfl⟩ he
    have h := congrArg (fun ν : Sphere3 => (ν : E4) 3) he
    change stereographicVector x 3 = northPoleVector 3 at h
    rw [criticalCore_stereo_last] at h
    norm_num [northPoleVector, PiLp.toLp_apply] at h
    have hp : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have h' := (div_eq_iff hp.ne').mp h
    linarith only [h']
  · intro hω
    exact ⟨stereographicInverse ω, criticalCore_stereo_right ω hω⟩

/-- The spherical extension of a core function; its value at the pole is immaterial. -/
def sphereExtension (q : Core) (ω : Sphere3) : ℝ :=
  q (stereographicInverse ω)

/-- The totalized stereographic inverse is measurable, even at the pole. -/
theorem criticalCore_inverse_measurable : Measurable stereographicInverse := by
  have h : ∀ i : Fin 4, Measurable (fun ω : Sphere3 => (ω : E4) i) := by
    intro i
    exact ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val).measurable
  have hm : Measurable (fun ω : Sphere3 => fun i : Fin 3 =>
      (ω : E4) i.castSucc / (1 - (ω : E4) 3)) :=
    measurable_pi_lambda _ (fun i => (h i.castSucc).div (measurable_const.sub (h 3)))
  unfold stereographicInverse
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp hm

/-- The spherical surface measure is finite. -/
theorem criticalCore_sphere_finite : IsFiniteMeasure sphereMeasure := by
  unfold sphereMeasure
  infer_instance

/-- The spherical extension is square integrable. -/
theorem sphereExtension_memLp (q : Core) :
    MemLp (sphereExtension q) 2 sphereMeasure := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  have hm : Measurable (sphereExtension q) :=
    q.continuous.measurable.comp criticalCore_inverse_measurable
  exact MemLp.of_bound hm.aestronglyMeasurable ‖q‖
    (Filter.Eventually.of_forall (fun ω => q.norm_coe_le_norm (stereographicInverse ω)))

/-- The spherical extension is bounded by the core norm. -/
theorem sphereExtension_bound (q : Core) (ω : Sphere3) :
    |sphereExtension q ω| ≤ ‖q‖ := by
  rw [← Real.norm_eq_abs]
  exact q.norm_coe_le_norm (stereographicInverse ω)

/-- The north pole has zero surface measure. -/
theorem sphereMeasure_northPole : sphereMeasure {northPole} = 0 := by
  let L : E4 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hL : L.ker ≠ ⊤ := by
    intro h
    have hm : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ L.ker := by
      rw [h]
      exact Submodule.mem_top
    change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = 0 at hm
    simp at hm
  have hz : (volume : Measure E4) (L.ker : Set E4) = 0 :=
    Measure.addHaar_submodule volume L.ker hL
  unfold sphereMeasure
  rw [Measure.toSphere_apply' _ (measurableSet_singleton northPole)]
  have hs : Set.Ioo (0 : ℝ) 1 • ((↑) '' ({northPole} : Set Sphere3)) ⊆
      (L.ker : Set E4) := by
    rintro _ ⟨r, _, w, ⟨ω, hω, rfl⟩, rfl⟩
    have he : ω = northPole := Set.mem_singleton_iff.mp hω
    subst ω
    change L (r • northPoleVector) = 0
    rw [map_smul]
    change r • northPoleVector 0 = 0
    have h03 : (0 : Fin 4) ≠ 3 := by decide
    have h0 : northPoleVector (0 : Fin 4) = 0 := by
      simp [northPoleVector, PiLp.toLp_apply, h03]
    rw [h0, smul_zero]
  rw [measure_mono_null hs hz, mul_zero]

/-- Stereographic projection preserves the exact bubble-relative supremum norm. -/
theorem core_norm_eq_bubble_sup (q : Core) :
    ‖q‖ = ⨆ x : E3, |decodeCore q x| / criticalBubble x := by
  have h (x : E3) : |decodeCore q x| / criticalBubble x = ‖q x‖ := by
    have hp := criticalBubble_pos x
    rw [decodeCore, abs_mul, abs_of_pos hp, Real.norm_eq_abs]
    field_simp [hp.ne']
  simp_rw [h]
  exact q.norm_eq_iSup_norm

/-- The bubble-relative norm is equivalent to the usual fast-decay supremum norm. -/
theorem core_fast_norm_equivalence (q : Core) :
    (3 : ℝ) ^ (1 / 4 : ℝ) * ‖q‖ ≤
      (⨆ x : E3, (1 + ‖x‖) * |decodeCore q x|) ∧
    (⨆ x : E3, (1 + ‖x‖) * |decodeCore q x|) ≤
      Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * ‖q‖ := by
  let a : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  let F : E3 → ℝ := fun x => (1 + ‖x‖) * |decodeCore q x|
  have ha : 0 < a := by unfold a; positivity
  have hu (x : E3) : F x ≤ Real.sqrt 2 * a * ‖q‖ := by
    have hd : 0 < 1 + ‖x‖ := by positivity
    have hh := (le_div_iff₀ hd).mp (criticalBubble_bounds x).2
    dsimp [F]
    calc
      _ ≤ (1 + ‖x‖) * (‖q‖ * criticalBubble x) :=
        mul_le_mul_of_nonneg_left (decodeCore_bound q x) hd.le
      _ = ‖q‖ * (criticalBubble x * (1 + ‖x‖)) := by ring
      _ ≤ ‖q‖ * (Real.sqrt 2 * a) :=
        mul_le_mul_of_nonneg_left hh (norm_nonneg q)
      _ = _ := by ring
  have hb : BddAbove (Set.range F) := ⟨_, by rintro _ ⟨x, rfl⟩; exact hu x⟩
  have hS : 0 ≤ ⨆ x : E3, F x :=
    (by unfold F; positivity : 0 ≤ F (0 : E3)).trans (le_ciSup hb 0)
  have hq : ‖q‖ ≤ (⨆ x : E3, F x) / a := by
    apply (BoundedContinuousFunction.norm_le (div_nonneg hS ha.le)).mpr
    intro x
    apply (le_div_iff₀ ha).mpr
    have hd : 0 < 1 + ‖x‖ := by positivity
    have hl := (div_le_iff₀ hd).mp (criticalBubble_bounds x).1
    calc
      ‖q x‖ * a ≤ ‖q x‖ * (criticalBubble x * (1 + ‖x‖)) :=
        mul_le_mul_of_nonneg_left hl (norm_nonneg _)
      _ = F x := by
        change ‖q x‖ * (criticalBubble x * (1 + ‖x‖)) =
          (1 + ‖x‖) * |decodeCore q x|
        rw [decodeCore, abs_mul, abs_of_pos (criticalBubble_pos x), Real.norm_eq_abs]
        ring
      _ ≤ _ := le_ciSup hb x
  constructor
  · change a * ‖q‖ ≤ ⨆ x : E3, F x
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp hq
  · exact ciSup_le hu

/-- The stereographic chord-length identity. -/
theorem stereographic_chord (x y : E3) :
    ‖stereographicVector x - stereographicVector y‖ =
      2 * ‖x - y‖ /
        (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) := by
  have hx : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hy : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hs (z : E3) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hsq : ‖stereographicVector x - stereographicVector y‖ ^ 2 =
      4 * ‖x - y‖ ^ 2 / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
    rw [EuclideanSpace.real_norm_sq_eq (stereographicVector x - stereographicVector y),
      Fin.sum_univ_castSucc]
    change (∑ i : Fin 3, (stereographicVector x i.castSucc -
      stereographicVector y i.castSucc) ^ 2) +
      (stereographicVector x 3 - stereographicVector y 3) ^ 2 = _
    simp_rw [criticalCore_stereo_castSucc, criticalCore_stereo_last]
    rw [Fin.sum_univ_three]
    rw [hs (x - y), hs x, hs y]
    simp only [PiLp.sub_apply]
    have hx' : 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := by positivity
    have hy' : 1 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ≠ 0 := by positivity
    field_simp [hx', hy']; ring
  have hright : 0 ≤ 2 * ‖x - y‖ /
      (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) := by positivity
  have he : (2 * ‖x - y‖ /
      (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2))) ^ 2 =
      4 * ‖x - y‖ ^ 2 / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
    norm_num [div_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  have h := hsq.trans he.symm
  calc
    _ = Real.sqrt (‖stereographicVector x - stereographicVector y‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [h, Real.sqrt_sq hright]

/-- Stereographic projection is differentiable in ambient Euclidean coordinates. -/
theorem stereographicVector_differentiableAt (x : E3) :
    DifferentiableAt ℝ stereographicVector x := by
  have hn : DifferentiableAt ℝ (fun z : E3 => ‖z‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt
  have hd : DifferentiableAt ℝ (fun z : E3 => 1 + ‖z‖ ^ 2) x :=
    hn.const_add 1
  have hD : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hi : DifferentiableAt ℝ (fun z : E3 => (1 + ‖z‖ ^ 2)⁻¹) x :=
    hd.inv hD
  have hc : DifferentiableAt ℝ (fun z : E3 => fun k : Fin 4 => stereographicVector z k)
      x := by
    apply differentiableAt_pi.mpr
    intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · change DifferentiableAt ℝ (fun z : E3 => stereographicVector z 3) x
      simp_rw [criticalCore_stereo_last, div_eq_mul_inv]
      exact (hn.sub_const 1).mul hi
    · simp_rw [criticalCore_stereo_castSucc, div_eq_mul_inv]
      have hj : DifferentiableAt ℝ (fun z : E3 => 2 * z j) x :=
        (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).differentiableAt.const_mul 2
      exact hj.mul hi
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.differentiableAt.comp x hc

/-- The coordinate basis vector is a Euclidean singleton. -/
theorem coordinateVector3_eq_single (i : Fin 3) :
    coordinateVector3 i = EuclideanSpace.single i (1 : ℝ) := by
  apply PiLp.ext
  intro k
  simp [coordinateVector3, PiLp.single_apply]

/-- The horizontal and vertical derivatives of the stereographic coordinate formula. -/
theorem stereographicVector_fderiv_coordinate (x : E3) (i : Fin 3) :
    (∀ k : Fin 3, fderiv ℝ stereographicVector x (coordinateVector3 i) k.castSucc =
      (2 * (if k = i then 1 else 0) * (1 + ‖x‖ ^ 2) - 4 * x k * x i) /
        (1 + ‖x‖ ^ 2) ^ 2) ∧
    fderiv ℝ stereographicVector x (coordinateVector3 i) 3 =
      4 * x i / (1 + ‖x‖ ^ 2) ^ 2 := by
  let v := coordinateVector3 i
  have hv (k : Fin 3) : v k = if k = i then 1 else 0 := by
    change coordinateVector3 i k = _
    rw [coordinateVector3_eq_single]
    simp [PiLp.single_apply, eq_comm]
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hzero : x = x + (0 : ℝ) • v := by simp
  have hn : HasDerivAt (fun t : ℝ => ‖x + t • v‖ ^ 2) (2 * x i) 0 := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline hzero
    have hi : inner ℝ x v = x i := by
      change inner ℝ x (coordinateVector3 i) = x i
      rw [coordinateVector3_eq_single, EuclideanSpace.inner_single_right]
      simp
    have heq : ((2 : ℕ) • innerSL ℝ x) v = 2 * x i := by
      rw [two_smul, add_apply, innerSL_apply_apply, hi, two_mul]
    exact h.congr_deriv heq
  have hc (k : Fin 3) : HasDerivAt (fun t : ℝ => (x + t • v) k) (v k) 0 :=
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hF : HasDerivAt (fun t : ℝ => stereographicVector (x + t • v))
      (fderiv ℝ stereographicVector x v) 0 :=
    (stereographicVector_differentiableAt x).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline hzero
  have he (k : Fin 4) : fderiv ℝ stereographicVector x v k =
      deriv (fun t : ℝ => stereographicVector (x + t • v) k) 0 :=
    ((EuclideanSpace.proj k : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hF).deriv.symm
  have hD : (fun t : ℝ => 1 + ‖x + t • v‖ ^ 2) 0 ≠ 0 := by
    simp only [zero_smul, add_zero]
    positivity
  have hd : HasDerivAt (fun t : ℝ => 1 + ‖x + t • v‖ ^ 2) (2 * x i) 0 :=
    hn.const_add 1
  constructor
  · intro k
    change fderiv ℝ stereographicVector x v k.castSucc = _
    have hfun : (fun t : ℝ => stereographicVector (x + t • v) k.castSucc) =
        fun t => 2 * (x + t • v) k / (1 + ‖x + t • v‖ ^ 2) :=
      funext fun t => criticalCore_stereo_castSucc (x + t • v) k
    have hder := ((hc k).const_mul 2).fun_div hd hD
    rw [he, hfun, hder.deriv]
    simp only [zero_smul, add_zero, hv]
    ring
  · change fderiv ℝ stereographicVector x v 3 = _
    have hfun : (fun t : ℝ => stereographicVector (x + t • v) 3) =
        fun t => (‖x + t • v‖ ^ 2 - 1) / (1 + ‖x + t • v‖ ^ 2) :=
      funext fun t => criticalCore_stereo_last (x + t • v)
    have hder := (hn.sub_const 1).fun_div hd hD
    rw [he, hfun, hder.deriv]
    simp only [zero_smul, add_zero]
    ring

/-- The stereographic differential has a scalar Gram matrix. -/
theorem stereographic_gram (x : E3) (i j : Fin 3) :
    inner ℝ (fderiv ℝ stereographicVector x (coordinateVector3 i))
        (fderiv ℝ stereographicVector x (coordinateVector3 j)) =
      if i = j then 4 / (1 + ‖x‖ ^ 2) ^ 2 else 0 := by
  classical
  let D : ℝ := 1 + ‖x‖ ^ 2
  let δ : Fin 3 → Fin 3 → ℝ := fun k l => if k = l then 1 else 0
  let A : Fin 3 → Fin 3 → ℝ := fun l k => 2 * δ k l * D - 4 * x k * x l
  let u := fderiv ℝ stereographicVector x (coordinateVector3 i)
  let v := fderiv ℝ stereographicVector x (coordinateVector3 j)
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hu (k : Fin 3) : u k.castSucc = A i k / D ^ 2 :=
    (stereographicVector_fderiv_coordinate x i).1 k
  have hv (k : Fin 3) : v k.castSucc = A j k / D ^ 2 :=
    (stereographicVector_fderiv_coordinate x j).1 k
  have hu3 : u (3 : Fin 4) = 4 * x i / D ^ 2 :=
    (stereographicVector_fderiv_coordinate x i).2
  have hv3 : v (3 : Fin 4) = 4 * x j / D ^ 2 :=
    (stereographicVector_fderiv_coordinate x j).2
  have hδ (l : Fin 3) (f : Fin 3 → ℝ) :
      (∑ k : Fin 3, δ k l * f k) = f l := by
    rw [Finset.sum_eq_single l]
    · simp [δ]
    · intro k _ hkl
      simp [δ, hkl]
    · simp
  have hδδ : (∑ k : Fin 3, δ k i * δ k j) = δ i j :=
    hδ i (fun k => δ k j)
  have hδi : (∑ k : Fin 3, δ k i * x k) = x i :=
    hδ i (fun k => x k)
  have hδj : (∑ k : Fin 3, δ k j * x k) = x j :=
    hδ j (fun k => x k)
  have hs : (∑ k : Fin 3, A i k * A j k) =
      4 * D ^ 2 * δ i j - (8 * D * x j) * x i -
        (8 * D * x i) * x j + (16 * x i * x j) * ‖x‖ ^ 2 := by
    calc
      _ = ∑ k : Fin 3, (4 * D ^ 2 * (δ k i * δ k j) -
          (8 * D * x j) * (δ k i * x k) -
          (8 * D * x i) * (δ k j * x k) + (16 * x i * x j) * (x k) ^ 2) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [A]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hδδ, hδi, hδj, ← EuclideanSpace.real_norm_sq_eq]
  have ht : (if i = j then 4 / D ^ 2 else 0) = 4 * δ i j / D ^ 2 := by
    by_cases hij : i = j <;> simp [δ, hij]
  change inner ℝ u v = if i = j then 4 / D ^ 2 else 0
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  change (∑ k : Fin 3, inner ℝ (u k.castSucc) (v k.castSucc)) +
    inner ℝ (u (3 : Fin 4)) (v (3 : Fin 4)) = _
  simp only [Real.inner_apply, hu, hv, hu3, hv3, div_mul_div_comm, ← Finset.sum_div]
  rw [hs, ht]
  field_simp [hD]; dsimp only [D]; ring

/-- The first three coordinates of the four-dimensional ambient space. -/
def stereographicHorizontal : E4 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin 3 => z i.castSucc)
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }

/-- The cone extension of stereographic projection, with the last coordinate as radius. -/
def stereographicCone (z : E4) : E4 :=
  z 3 • stereographicVector (stereographicHorizontal z)

/-- The differential of the cone extension. -/
def stereographicConeDerivative (z : E4) : E4 →L[ℝ] E4 :=
  z 3 • (fderiv ℝ stereographicVector (stereographicHorizontal z)).comp
      stereographicHorizontal +
    (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).smulRight
      (stereographicVector (stereographicHorizontal z))

/-- The cone extension has its stated product-rule differential. -/
theorem stereographicCone_hasFDerivAt (z : E4) :
    HasFDerivAt stereographicCone (stereographicConeDerivative z) z := by
  have h := (stereographicVector_differentiableAt
    (stereographicHorizontal z)).hasFDerivAt.comp z stereographicHorizontal.hasFDerivAt
  exact (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).hasFDerivAt.smul h

/-- The chart differential is orthogonal to the spherical radius. -/
theorem stereographicVector_inner_fderiv (x : E3) (i : Fin 3) :
    inner ℝ (stereographicVector x)
      (fderiv ℝ stereographicVector x (coordinateVector3 i)) = 0 := by
  have h := (hasStrictFDerivAt_norm_sq (stereographicVector x)).hasFDerivAt.comp x
    (stereographicVector_differentiableAt x).hasFDerivAt
  have he : (fun y : E3 => ‖stereographicVector y‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext y
    change ‖(stereographic y : E4)‖ ^ 2 = 1
    rw [criticalCore_sphere_norm, one_pow]
  change HasFDerivAt (fun y : E3 => ‖stereographicVector y‖ ^ 2)
    (((2 : ℕ) • innerSL ℝ (stereographicVector x)).comp
      (fderiv ℝ stereographicVector x)) x at h
  rw [he] at h
  have hh := h.unique (hasFDerivAt_const (1 : ℝ) x)
  have hv := congrArg (fun L : E3 →L[ℝ] ℝ => L (coordinateVector3 i)) hh
  simp only [ContinuousLinearMap.comp_apply, two_smul, add_apply,
    innerSL_apply_apply, zero_apply] at hv
  linarith only [hv]

/-- The tangential columns of the cone differential are the scaled chart columns. -/
theorem stereographicConeDerivative_castSucc (z : E4) (i : Fin 3) :
    stereographicConeDerivative z (EuclideanSpace.single i.castSucc (1 : ℝ)) =
      z 3 • fderiv ℝ stereographicVector (stereographicHorizontal z)
        (coordinateVector3 i) := by
  have hx : stereographicHorizontal (EuclideanSpace.single i.castSucc (1 : ℝ)) =
      coordinateVector3 i := by
    apply PiLp.ext
    intro j
    change (EuclideanSpace.single i.castSucc (1 : ℝ) : E4) j.castSucc =
      coordinateVector3 i j
    rw [coordinateVector3_eq_single]
    fin_cases i <;> fin_cases j <;> simp (disch := decide)
  have hr : (EuclideanSpace.single i.castSucc (1 : ℝ) : E4) 3 = 0 := by
    fin_cases i <;> simp (disch := decide)
  change z 3 • fderiv ℝ stereographicVector (stereographicHorizontal z)
      (stereographicHorizontal (EuclideanSpace.single i.castSucc (1 : ℝ))) +
    (EuclideanSpace.single i.castSucc (1 : ℝ) : E4) 3 •
      stereographicVector (stereographicHorizontal z) = _
  rw [hx, hr, zero_smul, add_zero]

/-- The radial column of the cone differential is the unit spherical radius. -/
theorem stereographicConeDerivative_last (z : E4) :
    stereographicConeDerivative z (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) =
      stereographicVector (stereographicHorizontal z) := by
  have hx : stereographicHorizontal (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = 0 := by
    apply PiLp.ext
    intro j
    change (EuclideanSpace.single (3 : Fin 4) (1 : ℝ) : E4) j.castSucc = 0
    fin_cases j <;> simp (disch := decide)
  change z 3 • fderiv ℝ stereographicVector (stereographicHorizontal z)
      (stereographicHorizontal (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) +
    (EuclideanSpace.single (3 : Fin 4) (1 : ℝ) : E4) 3 •
      stereographicVector (stereographicHorizontal z) = _
  rw [hx, map_zero, smul_zero, zero_add]
  simp

/-- The Euclidean Jacobian of the cone chart at a positive radius. -/
theorem stereographicCone_abs_det (z : E4) (hz : 0 < z 3) :
    |(stereographicConeDerivative z).det| =
      (z 3) ^ 3 * (8 / (1 + ‖stereographicHorizontal z‖ ^ 2) ^ 3) := by
  let x := stereographicHorizontal z
  let D := stereographicConeDerivative z
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M := LinearMap.toMatrix b b D.toLinearMap
  let a : ℝ := 2 * z 3 / (1 + ‖x‖ ^ 2)
  let d : Fin 4 → ℝ := fun i => if i = 3 then 1 else a ^ 2
  have hM (i j : Fin 4) : M i j = D (EuclideanSpace.single j (1 : ℝ)) i := by
    simp [M, b, LinearMap.toMatrix_apply]
  have hG (i j : Fin 4) :
      (M.transpose * M) i j =
        inner ℝ (D (EuclideanSpace.single i (1 : ℝ)))
          (D (EuclideanSpace.single j (1 : ℝ))) := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.transpose_apply, hM, Real.inner_apply]
  have hC (i : Fin 3) : D (EuclideanSpace.single i.castSucc (1 : ℝ)) =
      z 3 • fderiv ℝ stereographicVector x (coordinateVector3 i) :=
    stereographicConeDerivative_castSucc z i
  have hR : D (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) =
      stereographicVector x := stereographicConeDerivative_last z
  have hlast (i : Fin 3) : i.castSucc ≠ (3 : Fin 4) := by
    fin_cases i <;> decide
  have hGram : M.transpose * M = Matrix.diagonal d := by
    ext i j
    rw [hG, Matrix.diagonal_apply]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · change inner ℝ (D (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))
          (D (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) =
            if (3 : Fin 4) = 3 then d 3 else 0
        rw [hR, real_inner_self_eq_norm_sq]
        change ‖(stereographic x : E4)‖ ^ 2 = _
        rw [criticalCore_sphere_norm]
        simp [d]
      · change inner ℝ (D (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))
          (D (EuclideanSpace.single j.castSucc (1 : ℝ))) =
            if (3 : Fin 4) = j.castSucc then d 3 else 0
        rw [hR, hC, real_inner_smul_right, stereographicVector_inner_fderiv]
        simp [Ne.symm (hlast j)]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · change inner ℝ (D (EuclideanSpace.single i.castSucc (1 : ℝ)))
          (D (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) =
            if i.castSucc = (3 : Fin 4) then d i.castSucc else 0
        rw [hC, hR, real_inner_smul_left, real_inner_comm,
          stereographicVector_inner_fderiv]
        simp [hlast i]
      · rw [hC, hC, real_inner_smul_left, real_inner_smul_right, stereographic_gram]
        by_cases hij : i = j
        · subst j
          simp [d, hlast i, a, div_pow]
          ring
        · have hij' : i.castSucc ≠ j.castSucc := by
            intro h
            apply hij
            apply Fin.ext
            exact congrArg (fun k : Fin 4 => k.val) h
          simp [hij, hij']
  have hsq : M.det ^ 2 = (a ^ 3) ^ 2 := by
    calc
      _ = (M.transpose * M).det := by rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
      _ = (Matrix.diagonal d).det := congrArg Matrix.det hGram
      _ = _ := by
        rw [Matrix.det_diagonal, Fin.prod_univ_four]
        simp (disch := decide) [d]
        ring
  have ha : 0 ≤ a ^ 3 := by dsimp [a]; positivity
  change |LinearMap.det D.toLinearMap| = _
  rw [← LinearMap.det_toMatrix b D.toLinearMap]
  change |M.det| = _
  calc
    _ = Real.sqrt (M.det ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ = a ^ 3 := by rw [hsq, Real.sqrt_sq ha]
    _ = _ := by dsimp [a, x]; rw [div_pow]; ring

/-- The last coordinate and the horizontal coordinates split Euclidean volume. -/
def stereographicConeCoordinates : E4 ≃ᵐ ℝ × E3 :=
  ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (3 : Fin 4))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

/-- The coordinate splitting preserves product Lebesgue measure. -/
theorem stereographicConeCoordinates_measurePreserving :
    MeasurePreserving stereographicConeCoordinates := by
  unfold stereographicConeCoordinates
  have h₁ : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h₂ : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (3 : Fin 4)) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (3 : Fin 4)
  have h₃ : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) :=
    MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
      (PiLp.volume_preserving_toLp (Fin 3))
  exact h₃.comp (h₂.comp h₁)

/-- The radial component of the coordinate splitting is the last coordinate. -/
theorem stereographicConeCoordinates_fst (z : E4) :
    (stereographicConeCoordinates z).1 = z 3 := rfl

/-- The tangential component of the coordinate splitting is the horizontal projection. -/
theorem stereographicConeCoordinates_snd (z : E4) :
    (stereographicConeCoordinates z).2 = stereographicHorizontal z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- The cone extension is injective at positive radii. -/
theorem stereographicCone_injOn :
    Set.InjOn stereographicCone {z : E4 | 0 < z 3} := by
  have hn (z : E4) (hz : 0 < z 3) : ‖stereographicCone z‖ = z 3 := by
    unfold stereographicCone
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hz]
    change z 3 * ‖(stereographic (stereographicHorizontal z) : E4)‖ = _
    rw [criticalCore_sphere_norm, mul_one]
  intro z hz y hy hzy
  have hz' : 0 < z 3 := hz
  have hy' : 0 < y 3 := hy
  have hr : z 3 = y 3 := by rw [← hn z hz', hzy, hn y hy']
  have hs : stereographic (stereographicHorizontal z) =
      stereographic (stereographicHorizontal y) := by
    apply Subtype.ext
    have h := congrArg (fun v : E4 => (z 3)⁻¹ • v) hzy
    change (z 3)⁻¹ • (z 3 • stereographicVector (stereographicHorizontal z)) =
      (z 3)⁻¹ • (y 3 • stereographicVector (stereographicHorizontal y)) at h
    rw [← hr] at h
    change stereographicVector (stereographicHorizontal z) =
      stereographicVector (stereographicHorizontal y)
    simpa only [smul_smul, inv_mul_cancel₀ hz'.ne', one_smul] using h
  have hx : stereographicHorizontal z = stereographicHorizontal y := by
    simpa only [stereographic_left_inverse] using congrArg stereographicInverse hs
  apply PiLp.ext
  intro i
  refine Fin.lastCases hr (fun j => ?_) i
  exact congrArg (fun v : E3 => v j) hx

/-- The unit-radius integral of the three-dimensional radial density. -/
theorem stereographicCone_radial_lintegral :
    (∫⁻ t : ℝ in Set.Ioo 0 1, ENNReal.ofReal (t ^ 3)) =
      ENNReal.ofReal (1 / 4 : ℝ) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ 3) (Set.Ioo 0 1) :=
    ((continuous_id.pow 3).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hn : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioo 0 1), 0 ≤ t ^ 3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact pow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_pow]; norm_num

/-- Stereographic projection transports its chart density to spherical surface measure. -/
theorem stereographicCone_measurePreserving :
    MeasurePreserving stereographic
      (volume.withDensity (fun x : E3 => ENNReal.ofReal (8 / (1 + ‖x‖ ^ 2) ^ 3)))
      sphereMeasure := by
  let w : E3 → ℝ := fun x => 8 / (1 + ‖x‖ ^ 2) ^ 3
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hc : Continuous stereographicVector :=
    continuous_iff_continuousAt.mpr fun x =>
      (stereographicVector_differentiableAt x).continuousAt
  have hm : Measurable stereographic := hc.measurable.subtype_mk
  have hn (x : E3) : stereographic x ≠ northPole := by
    have h : stereographic x ∈ Set.range stereographic := ⟨x, rfl⟩
    rw [stereographic_range] at h
    exact h
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro S hS
  let T : Set Sphere3 := S \ {northPole}
  let U : Set E3 := stereographic ⁻¹' S
  let D : Set E4 := {z | z 3 ∈ Set.Ioo (0 : ℝ) 1 ∧ stereographicHorizontal z ∈ U}
  have hT : MeasurableSet T := hS.diff (measurableSet_singleton northPole)
  have hU : MeasurableSet U := hm hS
  have hD : MeasurableSet D :=
    ((EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).continuous.measurable
      measurableSet_Ioo).inter (stereographicHorizontal.continuous.measurable hU)
  have hinj : Set.InjOn stereographicCone D :=
    stereographicCone_injOn.mono (fun _ hz => hz.1.1)
  have himage : stereographicCone '' D = Set.Ioo (0 : ℝ) 1 • ((↑) '' T) := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z 3, hz.1, (stereographic (stereographicHorizontal z) : E4),
        ⟨stereographic (stereographicHorizontal z), ?_, rfl⟩, rfl⟩
      exact ⟨hz.2, fun h => hn _ (Set.mem_singleton_iff.mp h)⟩
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
      let z := stereographicConeCoordinates.symm (r, stereographicInverse ω)
      have hz₁ : z 3 = r := by
        rw [← stereographicConeCoordinates_fst z]
        change (stereographicConeCoordinates
          (stereographicConeCoordinates.symm (r, stereographicInverse ω))).1 = r
        rw [MeasurableEquiv.apply_symm_apply]
      have hz₂ : stereographicHorizontal z = stereographicInverse ω := by
        rw [← stereographicConeCoordinates_snd z]
        change (stereographicConeCoordinates
          (stereographicConeCoordinates.symm (r, stereographicInverse ω))).2 = _
        rw [MeasurableEquiv.apply_symm_apply]
      have hω' : ω ≠ northPole := fun h => hω.2 (Set.mem_singleton_iff.mpr h)
      have hst : stereographic (stereographicHorizontal z) = ω := by
        rw [hz₂, criticalCore_stereo_right ω hω']
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · rw [hz₁]
        exact hr
      · change stereographic (stereographicHorizontal z) ∈ S
        rw [hst]
        exact hω.1
      · change z 3 • (stereographic (stereographicHorizontal z) : E4) = r • (ω : E4)
        rw [hz₁, hst]
  let p : ℝ → ENNReal := (Set.Ioo (0 : ℝ) 1).indicator
    (fun r => ENNReal.ofReal (r ^ 3))
  let q : E3 → ENNReal := U.indicator (fun x => ENNReal.ofReal (w x))
  have hp : Measurable p :=
    (continuous_id.pow 3).measurable.ennreal_ofReal.indicator measurableSet_Ioo
  have hq : Measurable q := hw.ennreal_ofReal.indicator hU
  have hfactor : D.indicator (fun z : E4 =>
      ENNReal.ofReal ((z 3) ^ 3 * w (stereographicHorizontal z))) =
        fun z => p (stereographicConeCoordinates z).1 *
          q (stereographicConeCoordinates z).2 := by
    funext z
    rw [stereographicConeCoordinates_fst, stereographicConeCoordinates_snd]
    by_cases hr : z 3 ∈ Set.Ioo (0 : ℝ) 1
    · by_cases hu : stereographicHorizontal z ∈ U
      · have hz : z ∈ D := ⟨hr, hu⟩
        simp only [p, q, Set.indicator_of_mem hz, Set.indicator_of_mem hr,
          Set.indicator_of_mem hu, ENNReal.ofReal_mul (pow_nonneg hr.1.le 3)]
      · have hz : z ∉ D := fun h => hu h.2
        simp only [p, q, Set.indicator_of_notMem hz, Set.indicator_of_mem hr,
          Set.indicator_of_notMem hu, mul_zero]
    · have hz : z ∉ D := fun h => hr h.1
      simp only [p, Set.indicator_of_notMem hz, Set.indicator_of_notMem hr, zero_mul]
  have hJac : (volume : Measure E4) (stereographicCone '' D) =
      ∫⁻ z in D, ENNReal.ofReal ((z 3) ^ 3 * w (stereographicHorizontal z)) := by
    have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (volume : Measure E4) hD
      (fun z _ => (stereographicCone_hasFDerivAt z).hasFDerivWithinAt)
      hinj (fun _ : E4 => (1 : ENNReal))
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at h
    rw [h]
    apply setLIntegral_congr_fun hD
    intro z hz
    exact congrArg ENNReal.ofReal (stereographicCone_abs_det z hz.1.1)
  have hprod : (volume : Measure E4) (stereographicCone '' D) =
      (∫⁻ r : ℝ, p r) * ∫⁻ x : E3, q x := by
    calc
      _ = ∫⁻ z in D, ENNReal.ofReal ((z 3) ^ 3 * w (stereographicHorizontal z)) := hJac
      _ = ∫⁻ z : E4, D.indicator
          (fun z => ENNReal.ofReal ((z 3) ^ 3 * w (stereographicHorizontal z))) z :=
        (lintegral_indicator hD _).symm
      _ = ∫⁻ z : ℝ × E3, p z.1 * q z.2 := by
        rw [hfactor]
        exact stereographicConeCoordinates_measurePreserving.lintegral_comp_emb
          stereographicConeCoordinates.measurableEmbedding (fun z => p z.1 * q z.2)
      _ = _ := lintegral_prod_mul hp.aemeasurable hq.aemeasurable
  have hrad : (∫⁻ r : ℝ, p r) = ENNReal.ofReal (1 / 4 : ℝ) := by
    unfold p
    rw [lintegral_indicator measurableSet_Ioo, stereographicCone_radial_lintegral]
  have hfour : (4 : ENNReal) * ENNReal.ofReal (1 / 4 : ℝ) = 1 := by
    calc
      _ = ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal (1 / 4 : ℝ) := by norm_num
      _ = ENNReal.ofReal ((4 : ℝ) * (1 / 4)) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ = 1 := by norm_num
  calc
    _ = ∫⁻ x in U, ENNReal.ofReal (w x) := by
      rw [Measure.map_apply hm hS, withDensity_apply _ hU]
    _ = ∫⁻ x : E3, q x := (lintegral_indicator hU _).symm
    _ = 4 * (volume : Measure E4) (stereographicCone '' D) := by
      rw [hprod, hrad, ← mul_assoc, hfour, one_mul]
    _ = sphereMeasure T := by
      rw [himage, sphereMeasure, Measure.toSphere_apply' _ hT]
      norm_num [E4]
    _ = sphereMeasure S := by
      apply measure_sdiff_null'
      exact measure_mono_null Set.inter_subset_right sphereMeasure_northPole

/-- The stereographic change-of-variables formula for integrable functions. -/
theorem stereographic_integral (f : Sphere3 → ℝ)
    (hf : Integrable f sphereMeasure) :
    Integrable (fun x : E3 => 8 / (1 + ‖x‖ ^ 2) ^ 3 * f (stereographic x)) ∧
      (∫ ω, f ω ∂sphereMeasure) =
        ∫ x : E3, 8 / (1 + ‖x‖ ^ 2) ^ 3 * f (stereographic x) := by
  let w : E3 → ℝ := fun x => 8 / (1 + ‖x‖ ^ 2) ^ 3
  let μ : Measure E3 := volume.withDensity (fun x => ENNReal.ofReal (w x))
  have hw (x : E3) : 0 ≤ w x := by dsimp [w]; positivity
  have hm : Measurable w := by dsimp [w]; fun_prop
  have hmp : MeasurePreserving stereographic μ sphereMeasure :=
    stereographicCone_measurePreserving
  have hi : Integrable (fun x => f (stereographic x)) μ :=
    (hmp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hmul := (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
  change Integrable (fun x : E3 => (ENNReal.ofReal (w x)).toReal * f (stereographic x))
    at hmul
  simp_rw [ENNReal.toReal_ofReal (hw _)] at hmul
  refine ⟨hmul, ?_⟩
  have hfmap : AEStronglyMeasurable f (Measure.map stereographic μ) := by
    rw [hmp.map_eq]
    exact hf.aestronglyMeasurable
  calc
    _ = ∫ ω, f ω ∂Measure.map stereographic μ := by rw [hmp.map_eq]
    _ = ∫ x, f (stereographic x) ∂μ :=
      integral_map hmp.measurable.aemeasurable hfmap
    _ = _ := by
      unfold μ
      rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (hw _), smul_eq_mul]
      rfl

/-- Stereographic projection pushes its Jacobian-weighted volume to surface measure. -/
theorem stereographic_measurePreserving :
    MeasurePreserving stereographic
      (volume.withDensity (fun x : E3 => ENNReal.ofReal (8 / (1 + ‖x‖ ^ 2) ^ 3)))
      sphereMeasure := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  let w : E3 → ℝ := fun x => 8 / (1 + ‖x‖ ^ 2) ^ 3
  have hw (x : E3) : 0 ≤ w x := by dsimp [w]; positivity
  have hc : Continuous stereographicVector :=
    continuous_iff_continuousAt.mpr fun x =>
      (stereographicVector_differentiableAt x).continuousAt
  have hm : Measurable stereographic := hc.measurable.subtype_mk
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS)]
  let f : Sphere3 → ℝ := S.indicator (fun _ => 1)
  have hf : Integrable f sphereMeasure := (integrable_const (1 : ℝ)).indicator hS
  have h := stereographic_integral f hf
  change Integrable (fun x => w x * f (stereographic x)) ∧
    (∫ ω, f ω ∂sphereMeasure) = ∫ x, w x * f (stereographic x) at h
  have he : (fun x => w x * f (stereographic x)) =
      (stereographic ⁻¹' S).indicator w := by
    funext x
    by_cases hx : stereographic x ∈ S
    · simp [f, hx, Set.mem_preimage]
    · simp [f, hx, Set.mem_preimage]
  rw [he] at h
  have hi : IntegrableOn w (stereographic ⁻¹' S) :=
    (integrable_indicator_iff (hm hS)).mp h.1
  have heq := h.2
  rw [integral_indicator (hm hS)] at heq
  change (∫⁻ x in stereographic ⁻¹' S, ENNReal.ofReal (w x)) = sphereMeasure S
  calc
    _ = ENNReal.ofReal (∫ x in stereographic ⁻¹' S, w x) :=
      (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hw)).symm
    _ = ENNReal.ofReal (∫ ω, f ω ∂sphereMeasure) := congrArg ENNReal.ofReal heq.symm
    _ = sphereMeasure S := by
      change ENNReal.ofReal (∫ ω, S.indicator (fun _ => (1 : ℝ)) ω
        ∂sphereMeasure) = _
      rw [integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top sphereMeasure S)]

/-- Weighted integrability in the chart implies integrability on the sphere. -/
theorem stereographic_integrable_of_integrable_pullback (f : Sphere3 → ℝ)
    (hf : Measurable f)
    (hi : Integrable (fun x : E3 => 8 / (1 + ‖x‖ ^ 2) ^ 3 * f (stereographic x))) :
    Integrable f sphereMeasure := by
  let w : E3 → ℝ := fun x => 8 / (1 + ‖x‖ ^ 2) ^ 3
  have hw (x : E3) : 0 ≤ w x := by dsimp [w]; positivity
  have hm : Measurable w := by dsimp [w]; fun_prop
  apply (stereographic_measurePreserving.integrable_comp hf.aestronglyMeasurable).mp
  apply (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  change Integrable (fun x : E3 => (ENNReal.ofReal (w x)).toReal * f (stereographic x))
  simp_rw [ENNReal.toReal_ofReal (hw _)]
  exact hi


/-- A Euclidean linear isometry restricts to a map of the unit sphere. -/
def sphereIsometryPoint (A : E4 ≃ₗᵢ[ℝ] E4) (ω : Sphere3) : Sphere3 :=
  ⟨A (ω : E4), by
    rw [Metric.mem_sphere, dist_zero_right, A.norm_map, criticalCore_sphere_norm]⟩

/-- The restriction of a Euclidean linear isometry is a measurable equivalence. -/
def sphereIsometry (A : E4 ≃ₗᵢ[ℝ] E4) : Sphere3 ≃ᵐ Sphere3 where
  toFun := sphereIsometryPoint A
  invFun := sphereIsometryPoint A.symm
  left_inv := by
    intro ω
    apply Subtype.ext
    exact A.symm_apply_apply (ω : E4)
  right_inv := by
    intro ω
    apply Subtype.ext
    exact A.apply_symm_apply (ω : E4)
  measurable_toFun :=
    (A.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun :=
    (A.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

/-- Spherical surface measure is invariant under Euclidean linear isometries. -/
theorem sphereIsometry_measurePreserving (A : E4 ≃ₗᵢ[ℝ] E4) :
    MeasurePreserving (sphereIsometry A) sphereMeasure sphereMeasure := by
  let F := sphereIsometry A
  refine ⟨F.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply F.measurable hs]
  unfold sphereMeasure
  rw [Measure.toSphere_apply' _ (F.measurable hs), Measure.toSphere_apply' _ hs]
  let C : Set E4 := Set.Ioo (0 : ℝ) 1 • ((↑) '' s)
  have he : Set.Ioo (0 : ℝ) 1 • ((↑) '' (F ⁻¹' s)) = A ⁻¹' C := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
      change A (r • (ω : E4)) ∈ C
      rw [map_smul]
      exact ⟨r, hr, (F ω : E4), ⟨F ω, hω, rfl⟩, rfl⟩
    · intro hx
      change A x ∈ C at hx
      rcases hx with ⟨r, hr, _, ⟨ω, hω, rfl⟩, hx⟩
      let ν := F.symm ω
      have hν : F ν = ω := F.apply_symm_apply ω
      refine ⟨r, hr, (ν : E4), ⟨ν, ?_, rfl⟩, ?_⟩
      · change F ν ∈ s
        rwa [hν]
      · apply A.injective
        rw [map_smul]
        change r • A (A.symm (ω : E4)) = A x
        rw [A.apply_symm_apply]
        exact hx
  have hv : (volume : Measure E4) (A ⁻¹' C) = volume C := by
    change (volume : Measure E4) (A.toHomeomorph ⁻¹' C) = volume C
    rw [← A.toHomeomorph.measurableEmbedding.map_apply volume C]
    exact congrArg (fun μ : Measure E4 => μ C) A.measurePreserving.map_eq
  rw [he, hv]

/-- Any two points of the unit sphere are related by an ambient orthogonal reflection. -/
theorem exists_sphereIsometry_eq (a b : Sphere3) :
    ∃ A : E4 ≃ₗᵢ[ℝ] E4, sphereIsometry A a = b := by
  let K : Submodule ℝ E4 := (Submodule.span ℝ {(a : E4) - (b : E4)}).orthogonal
  refine ⟨K.reflection, ?_⟩
  apply Subtype.ext
  change K.reflection (a : E4) = (b : E4)
  exact Submodule.reflection_sub ((criticalCore_sphere_norm a).trans
    (criticalCore_sphere_norm b).symm)

/-- Moving the pole by an isometry preserves the distance to the transported point. -/
theorem sphereIsometry_distance (A : E4 ≃ₗᵢ[ℝ] E4) (a b ν : Sphere3)
    (h : sphereIsometry A a = b) :
    ‖(b : E4) - (sphereIsometry A ν : E4)‖ = ‖(a : E4) - (ν : E4)‖ := by
  have hab : A (a : E4) = (b : E4) := congrArg Subtype.val h
  change ‖(b : E4) - A (ν : E4)‖ = _
  rw [← hab, ← map_sub, A.norm_map]

/-- The spherical integral of a function of distance is independent of the pole. -/
theorem sphere_distance_integral_eq (a b : Sphere3) (F : ℝ → ℝ) :
    (∫ ν, F ‖(a : E4) - (ν : E4)‖ ∂sphereMeasure) =
      ∫ ν, F ‖(b : E4) - (ν : E4)‖ ∂sphereMeasure := by
  obtain ⟨A, hA⟩ := exists_sphereIsometry_eq a b
  have h := (sphereIsometry_measurePreserving A).integral_comp'
    (fun ν : Sphere3 => F ‖(b : E4) - (ν : E4)‖)
  simpa only [sphereIsometry_distance A a b _ hA] using h

/-- Integrability of a measurable distance function is independent of the pole. -/
theorem sphere_distance_integrable_iff (a b : Sphere3) (F : ℝ → ℝ)
    (hF : Measurable F) :
    Integrable (fun ν : Sphere3 => F ‖(a : E4) - (ν : E4)‖) sphereMeasure ↔
      Integrable (fun ν : Sphere3 => F ‖(b : E4) - (ν : E4)‖) sphereMeasure := by
  obtain ⟨A, hA⟩ := exists_sphereIsometry_eq a b
  have hm : Measurable (fun ν : Sphere3 => F ‖(b : E4) - (ν : E4)‖) :=
    hF.comp (continuous_const.sub continuous_subtype_val).norm.measurable
  have h := (sphereIsometry_measurePreserving A).integrable_comp hm.aestronglyMeasurable
  have he : (fun ν : Sphere3 => F ‖(b : E4) - (sphereIsometry A ν : E4)‖) =
      fun ν : Sphere3 => F ‖(a : E4) - (ν : E4)‖ := by
    funext ν
    rw [sphereIsometry_distance A a b ν hA]
  change Integrable (fun ν : Sphere3 => F ‖(b : E4) - (sphereIsometry A ν : E4)‖)
    sphereMeasure ↔ _ at h
  rw [he] at h
  exact h

/-- The squared chord distance from the north pole in stereographic coordinates. -/
theorem northPole_stereographic_norm_sq (y : E3) :
    ‖northPoleVector - stereographicVector y‖ ^ 2 = 4 / (1 + ‖y‖ ^ 2) := by
  have hN : northPoleVector = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
    apply PiLp.ext
    intro k
    simp [northPoleVector, PiLp.toLp_apply, PiLp.single_apply]
  have hn : ‖northPoleVector‖ = 1 := criticalCore_sphere_norm northPole
  have hy : ‖stereographicVector y‖ = 1 := criticalCore_sphere_norm (stereographic y)
  have hi : inner ℝ northPoleVector (stereographicVector y) = stereographicVector y 3 := by
    rw [hN, EuclideanSpace.inner_single_left]
    simp
  rw [norm_sub_sq_real, hn, hy, hi, criticalCore_stereo_last]
  have hd : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  field_simp [hd]; ring

/-- The squared reciprocal chord times the chart density at the north pole. -/
theorem northPole_reciprocal_sq_density (y : E3) :
    8 / (1 + ‖y‖ ^ 2) ^ 3 * (‖northPoleVector - stereographicVector y‖ ^ 2)⁻¹ =
      2 * ((1 + ‖y‖ ^ 2) ^ 2)⁻¹ := by
  rw [northPole_stereographic_norm_sq]
  have hd : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  field_simp [hd]; ring

/-- The squared reciprocal chord is absolutely integrable at the north pole. -/
theorem northPole_reciprocal_sq_integrable :
    Integrable (fun ν : Sphere3 => (‖northPoleVector - (ν : E4)‖ ^ 2)⁻¹)
      sphereMeasure := by
  apply stereographic_integrable_of_integrable_pullback
  · exact ((continuous_const.sub continuous_subtype_val).norm.measurable.pow_const 2).inv
  · change Integrable (fun y : E3 => 8 / (1 + ‖y‖ ^ 2) ^ 3 *
        (‖northPoleVector - stereographicVector y‖ ^ 2)⁻¹)
    simp_rw [northPole_reciprocal_sq_density]
    have hi : Integrable (fun y : E3 => (1 + ‖y‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
      integrable_rpow_neg_one_add_norm_sq (by norm_num [E3])
    have he : -(4 : ℝ) / 2 = (-2 : ℝ) := by norm_num
    rw [he] at hi
    have hpow (y : E3) : (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) =
        ((1 + ‖y‖ ^ 2) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y‖ ^ 2), Real.rpow_two]
    simp_rw [hpow] at hi
    exact hi.const_mul 2

/-- Reciprocal chord distance belongs to the real square-integrable space at every pole. -/
theorem sphere_reciprocalDistance_memLp (ω : Sphere3) :
    MemLp (fun ν : Sphere3 => ‖(ω : E4) - (ν : E4)‖⁻¹) 2 sphereMeasure := by
  have hm : Measurable (fun ν : Sphere3 => ‖(ω : E4) - (ν : E4)‖⁻¹) :=
    (continuous_const.sub continuous_subtype_val).norm.measurable.inv
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simp_rw [inv_pow]
  apply (sphere_distance_integrable_iff ω northPole (fun t : ℝ => (t ^ 2)⁻¹)
    ((continuous_id.pow 2).measurable.inv)).mpr
  exact northPole_reciprocal_sq_integrable


/-- The normalized spherical Newton operator. -/
def sphereOperator (φ : Sphere3 → ℝ) (ω : Sphere3) : ℝ :=
  15 / (16 * Real.pi) *
    ∫ ν, φ ν / ‖(ω : E4) - (ν : E4)‖ ∂sphereMeasure

/-- The critical Newton operator in bubble-relative coordinates. -/
def criticalValue (q : Core) (x : E3) : ℝ :=
  5 * newton (fun y => criticalBubble y ^ 4 * decodeCore q y) x /
    criticalBubble x

/-- The Euclidean critical source is continuous. -/
theorem criticalCore_source_continuous (q : Core) :
    Continuous (fun y => criticalBubble y ^ 4 * decodeCore q y) :=
  (criticalBubble_smooth.continuous.pow 4).mul (decodeCore_continuous q)

/-- The Euclidean critical source has an absolutely integrable majorant. -/
theorem criticalCore_source_integrable (q : Core) :
    Integrable (fun y => criticalBubble y ^ 4 * decodeCore q y) := by
  let C : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  have hg : Integrable (fun y : E3 => (1 + ‖y‖ ^ 2) ^ (-(5 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [E3])
  refine (hg.const_mul (C ^ 5 * ‖q‖)).mono'
    (criticalCore_source_continuous q).aestronglyMeasurable ?_
  filter_upwards [] with y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ criticalBubble y ^ 4)]
  calc
    criticalBubble y ^ 4 * |decodeCore q y| ≤
        criticalBubble y ^ 4 * (‖q‖ * criticalBubble y) :=
      mul_le_mul_of_nonneg_left (decodeCore_bound q y) (by positivity)
    _ = ‖q‖ * criticalBubble y ^ 5 := by ring
    _ = _ := by
      have hb : 0 < 1 + ‖y‖ ^ 2 := by positivity
      change ‖q‖ * (C / (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 5 = _
      rw [div_pow, ← Real.rpow_mul_natCast hb.le, div_eq_mul_inv,
        ← Real.rpow_neg hb.le]
      have he : -((1 / 2 : ℝ) * ((5 : ℕ) : ℝ)) = -(5 : ℝ) / 2 := by norm_num
      rw [he]
      ring

/-- The critical Newton operator produces continuous relative functions. -/
theorem criticalValue_continuous (q : Core) : Continuous (criticalValue q) := by
  have hc := (newton_contDiff_one (criticalCore_source_continuous q)
    (criticalCore_source_integrable q)).continuous
  unfold criticalValue
  exact (continuous_const.mul hc).div criticalBubble_smooth.continuous
    (fun x => (criticalBubble_pos x).ne')

/-- The fifth power of the critical bubble as a radial source. -/
theorem criticalBubble_pow_five (x : E3) :
    criticalBubble x ^ 5 =
      3 * (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(5 : ℝ) / 2) := by
  let C : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  have hc : C ^ 4 = 3 := by
    dsimp [C]
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (3 : ℝ))]
    norm_num
  have hc' : C ^ 5 = 3 * C := by rw [pow_succ, hc]
  have hb : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  change (C / (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 5 =
    3 * C * (1 + ‖x‖ ^ 2) ^ (-(5 : ℝ) / 2)
  rw [div_pow, hc', ← Real.rpow_mul_natCast hb, div_eq_mul_inv, ← Real.rpow_neg hb]
  norm_num

/-- The Newton potential of the fifth power of the critical bubble is the bubble. -/
theorem criticalBubble_newton (x : E3) :
    newton (fun y => criticalBubble y ^ 5) x = criticalBubble x := by
  let C : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  let a : ℝ → ℝ := fun t => 3 * C * (1 + t ^ 2) ^ (-(5 : ℝ) / 2)
  have ha : Continuous a := by
    have hb : Continuous (fun t : ℝ => 1 + t ^ 2) := by fun_prop
    apply continuous_const.mul
    apply continuous_iff_continuousAt.mpr
    intro t
    exact hb.continuousAt.rpow_const (Or.inl (by positivity))
  have han (t : ℝ) : 0 ≤ a t := by dsimp [a, C]; positivity
  have hsource : (fun y : E3 => criticalBubble y ^ 5) =
      fun y => a ‖y‖ := funext criticalBubble_pow_five
  have hmass_integrand (t : ℝ) : t ^ 2 * a t = C * poissonRadialDensity 1 t := by
    simp only [a, poissonRadialDensity, one_pow, mul_one, add_comm (t ^ 2) 1]
    ring
  have hmass_int : IntegrableOn (fun t => t ^ 2 * a t) (Set.Ioi 0) := by
    simp_rw [hmass_integrand]
    exact (poissonRadialDensity_integrableOn 1 zero_lt_one 0).const_mul C
  have hmass (r : ℝ) : radialMass a r = C * poissonRadialPrimitive 1 r := by
    have hd (t : ℝ) : HasDerivAt (fun s => C * poissonRadialPrimitive 1 s)
        (t ^ 2 * a t) t := by
      rw [hmass_integrand]
      exact (poissonRadialPrimitive_hasDerivAt 1 zero_lt_one t).const_mul C
    have hi : IntervalIntegrable (fun t => t ^ 2 * a t) volume 0 r :=
      ((continuous_id.pow 2).mul ha).intervalIntegrable 0 r
    unfold radialMass
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
    simp [poissonRadialPrimitive]
  let G : ℝ → ℝ := fun t => -(C * (1 + t ^ 2) ^ (-(3 / 2 : ℝ)))
  have hG (t : ℝ) : HasDerivAt G (t * a t) t := by
    have hb : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num)
    have hd := ((hb.rpow_const (p := -(3 / 2 : ℝ))
      (Or.inl (by positivity))).const_mul C).neg
    apply hd.congr_deriv
    have he : -(3 / 2 : ℝ) - 1 = -(5 : ℝ) / 2 := by norm_num
    rw [he]
    dsimp [a]
    ring
  have hGt : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun t : ℝ => 1 + t ^ 2) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      change t ≤ 1 + t ^ 2
      nlinarith only [mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr ht)]
    have hp := (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 2 : ℝ))).comp hbase
    simpa [G, Function.comp_def] using (hp.const_mul C).neg
  have htail_int (r : ℝ) (hr : 0 ≤ r) :
      IntegrableOn (fun t => t * a t) (Set.Ioi r) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hG t)
      (fun t ht => mul_nonneg (hr.trans (Set.mem_Ioi.mp ht).le) (han t)) hGt
  have htail (r : ℝ) (hr : 0 ≤ r) :
      radialTail a r = C * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) := by
    unfold radialTail
    have he := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ => hG t) (htail_int r hr) hGt
    simpa [G] using he
  rw [hsource]
  by_cases hx : x = 0
  · subst x
    rw [(radial_shell_formula_zero a ha.measurable (fun t _ => han t)
      (htail_int 0 le_rfl)).2, htail 0 le_rfl]
    simp [criticalBubble, C]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [radial_shell_of_moments a ha.measurable (fun t _ => han t)
      (htail_int 0 le_rfl) hmass_int x hr, hmass, htail _ hr.le]
    have hb : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hp : (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) =
        (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) * (1 + ‖x‖ ^ 2) := by
      calc
        _ = (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) + 1) := by congr 1; norm_num
        _ = _ := by rw [Real.rpow_add hb, Real.rpow_one]
    change C * poissonRadialPrimitive 1 ‖x‖ / ‖x‖ +
      C * (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) = C / (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)
    rw [div_eq_mul_inv C, ← Real.rpow_neg hb.le, hp]
    simp only [poissonRadialPrimitive, one_pow, add_comm (‖x‖ ^ 2) 1]
    field_simp [hr.ne']; ring

/-- Positivity of the critical kernel gives the exact pointwise norm bound. -/
theorem criticalValue_bound (q : Core) (x : E3) :
    ‖criticalValue q x‖ ≤ 5 * ‖q‖ := by
  have hb : Integrable (fun y => criticalBubble y ^ 5) := by
    have he : (fun y => criticalBubble y ^ 4 * decodeCore (1 : Core) y) =
        fun y => criticalBubble y ^ 5 := by
      funext y
      simp [decodeCore, pow_succ]
    rw [← he]
    exact criticalCore_source_integrable 1
  have hg := (newton_integrable (criticalBubble_smooth.continuous.pow 5) hb x).1
  have hq := (newton_integrable (criticalCore_source_continuous q)
    (criticalCore_source_integrable q) x).1
  have hbound : ‖newton (fun y => criticalBubble y ^ 4 * decodeCore q y) x‖ ≤
      ‖q‖ * criticalBubble x := by
    unfold newton
    calc
      _ ≤ ∫ y, ‖kernel (x - y) * (criticalBubble y ^ 4 * decodeCore q y)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖q‖ * (kernel (x - y) * criticalBubble y ^ 5) := by
        apply integral_mono hq.norm (hg.const_mul ‖q‖)
        intro y
        change ‖kernel (x - y) * (criticalBubble y ^ 4 * decodeCore q y)‖ ≤
          ‖q‖ * (kernel (x - y) * criticalBubble y ^ 5)
        rw [norm_mul, Real.norm_of_nonneg (kernel_nonneg _), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ criticalBubble y ^ 4)]
        calc
          _ ≤ kernel (x - y) * (criticalBubble y ^ 4 * (‖q‖ * criticalBubble y)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (decodeCore_bound q y) (by positivity))
              (kernel_nonneg _)
          _ = _ := by ring
      _ = _ := by
        rw [integral_const_mul]
        change ‖q‖ * newton (fun y => criticalBubble y ^ 5) x = _
        rw [criticalBubble_newton]
  unfold criticalValue
  rw [norm_div, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
    Real.norm_of_nonneg (criticalBubble_pos x).le]
  apply (div_le_iff₀ (criticalBubble_pos x)).mpr
  calc
    _ ≤ 5 * (‖q‖ * criticalBubble x) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = _ := by ring

/-- The critical Newton operator as a bounded continuous function. -/
def criticalMap (q : Core) : Core :=
  BoundedContinuousFunction.ofNormedAddCommGroup (criticalValue q)
    (criticalValue_continuous q) (5 * ‖q‖) (criticalValue_bound q)

/-- Additivity of the critical Newton operator. -/
theorem criticalMap_add (q r : Core) :
    criticalMap (q + r) = criticalMap q + criticalMap r := by
  ext x
  change criticalValue (q + r) x = criticalValue q x + criticalValue r x
  have hq := (newton_integrable (criticalCore_source_continuous q)
    (criticalCore_source_integrable q) x).1
  have hr := (newton_integrable (criticalCore_source_continuous r)
    (criticalCore_source_integrable r) x).1
  have he : (fun y => kernel (x - y) * (criticalBubble y ^ 4 * decodeCore (q + r) y)) =
      fun y => kernel (x - y) * (criticalBubble y ^ 4 * decodeCore q y) +
        kernel (x - y) * (criticalBubble y ^ 4 * decodeCore r y) := by
    funext y
    simp [decodeCore, mul_add]
  unfold criticalValue newton
  rw [he, integral_add hq hr]
  ring

/-- Real homogeneity of the critical Newton operator. -/
theorem criticalMap_smul (c : ℝ) (q : Core) :
    criticalMap (c • q) = c • criticalMap q := by
  ext x
  change criticalValue (c • q) x = c * criticalValue q x
  have he : (fun y => kernel (x - y) * (criticalBubble y ^ 4 * decodeCore (c • q) y)) =
      fun y => c * (kernel (x - y) * (criticalBubble y ^ 4 * decodeCore q y)) := by
    funext y
    simp [decodeCore, smul_eq_mul]; ring
  unfold criticalValue newton
  rw [he, integral_const_mul]
  ring

/-- The critical Newton operator as a linear map. -/
def criticalLinearMap : Core →ₗ[ℝ] Core where
  toFun := criticalMap
  map_add' := criticalMap_add
  map_smul' := criticalMap_smul

/-- The linear critical operator satisfies the bound five. -/
theorem criticalLinearMap_bound (q : Core) :
    ‖criticalLinearMap q‖ ≤ 5 * ‖q‖ := by
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr
    (criticalValue_bound q)

/-- The bounded critical Newton operator. -/
def criticalOperator : Core →L[ℝ] Core :=
  criticalLinearMap.mkContinuous 5 criticalLinearMap_bound

/-- Stereographic conjugation identifies the two explicit kernels. -/
theorem criticalOperator_conjugation (q : Core) (x : E3) :
    criticalOperator q x = sphereOperator (sphereExtension q) (stereographic x) := by
  let f : Sphere3 → ℝ := fun ν => sphereExtension q ν /
    ‖(stereographic x : E4) - (ν : E4)‖
  have hf : Integrable f sphereMeasure := by
    dsimp only [f]
    simp only [div_eq_mul_inv]
    exact (sphereExtension_memLp q).integrable_mul
      (sphere_reciprocalDistance_memLp (stereographic x))
  let C : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC4 : C ^ 4 = 3 := by
    dsimp [C]
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (3 : ℝ))]
    norm_num
  have hC5 : C ^ 5 = 3 * C := by rw [pow_succ, hC4]
  have hB (z : E3) : criticalBubble z = C / Real.sqrt (1 + ‖z‖ ^ 2) := by
    unfold criticalBubble
    rw [Real.sqrt_eq_rpow]
  have hB5 (z : E3) : criticalBubble z ^ 5 = 3 * C / Real.sqrt (1 + ‖z‖ ^ 2) ^ 5 := by
    rw [hB, div_pow, hC5]
  change criticalValue q x = sphereOperator (sphereExtension q) (stereographic x)
  unfold criticalValue newton
  change 5 * (∫ y : E3, kernel (x - y) * (criticalBubble y ^ 4 * decodeCore q y)) /
    criticalBubble x = (15 / (16 * Real.pi)) * (∫ ν, f ν ∂sphereMeasure)
  rw [(stereographic_integral f hf).2]
  calc
    _ = ∫ y : E3, (5 / criticalBubble x) *
        (kernel (x - y) * (criticalBubble y ^ 4 * decodeCore q y)) := by
      rw [integral_const_mul]
      ring
    _ = ∫ y : E3, (15 / (16 * Real.pi)) * (8 / (1 + ‖y‖ ^ 2) ^ 3 *
        f (stereographic y)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hsource : criticalBubble y ^ 4 * decodeCore q y =
          criticalBubble y ^ 5 * q y := by rw [decodeCore]; ring
      dsimp only [f]
      rw [sphereExtension, stereographic_left_inverse, hsource]
      change (5 / criticalBubble x) * (kernel (x - y) * (criticalBubble y ^ 5 * q y)) =
        (15 / (16 * Real.pi)) * (8 / (1 + ‖y‖ ^ 2) ^ 3 *
          (q y / ‖stereographicVector x - stereographicVector y‖))
      by_cases hxy : x = y
      · subst y
        simp [kernel]
      · let A := Real.sqrt (1 + ‖x‖ ^ 2)
        let B := Real.sqrt (1 + ‖y‖ ^ 2)
        have hA : 0 < A := by dsimp [A]; positivity
        have hBp : 0 < B := by dsimp [B]; positivity
        have hR : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hBs : 1 + ‖y‖ ^ 2 = B ^ 2 := (Real.sq_sqrt (by positivity)).symm
        rw [hB x, hB5 y, kernel, stereographic_chord]
        change (5 / (C / A)) * ((4 * Real.pi * ‖x - y‖)⁻¹ *
          (3 * C / B ^ 5 * q y)) =
          (15 / (16 * Real.pi)) * (8 / (1 + ‖y‖ ^ 2) ^ 3 *
            (q y / (2 * ‖x - y‖ / (A * B))))
        rw [hBs]
        field_simp [hC.ne', hA.ne', hBp.ne', hR.ne', Real.pi_ne_zero]; ring
    _ = _ := integral_const_mul _ _

/-- Stereographic conjugation also holds almost everywhere on the whole sphere. -/
theorem criticalOperator_extension (q : Core) :
    sphereExtension (criticalOperator q) =ᵐ[sphereMeasure]
      sphereOperator (sphereExtension q) := by
  have hae : ∀ᵐ ω ∂sphereMeasure, ω ≠ northPole := by
    rw [ae_iff]
    have he : {ω : Sphere3 | ¬ ω ≠ northPole} = {northPole} := by
      ext ω
      simp
    rw [he, sphereMeasure_northPole]
  filter_upwards [hae] with ω hω
  have hmem : ω ∈ Set.range stereographic := by
    rw [stereographic_range]
    exact hω
  obtain ⟨x, rfl⟩ := hmem
  rw [sphereExtension, stereographic_left_inverse, criticalOperator_conjugation]

/-- The reciprocal-distance kernel is square integrable on the sphere. -/
theorem sphere_kernel_memLp (ω : Sphere3) :
    MemLp (fun ν : Sphere3 => ‖(ω : E4) - (ν : E4)‖⁻¹) 2 sphereMeasure := by
  exact sphere_reciprocalDistance_memLp ω

/-- The reciprocal-distance kernel has the stated spherical integral. -/
theorem sphere_kernel_integral (ω : Sphere3) :
    (∫ ν, ‖(ω : E4) - (ν : E4)‖⁻¹ ∂sphereMeasure) =
      16 * Real.pi / 3 := by
  have h := criticalOperator_conjugation (1 : Core) (0 : E3)
  have hv : criticalOperator (1 : Core) (0 : E3) = 5 := by
    change criticalValue (1 : Core) (0 : E3) = 5
    have he : (fun y => criticalBubble y ^ 4 * decodeCore (1 : Core) y) =
        fun y => criticalBubble y ^ 5 := by
      funext y
      simp [decodeCore, pow_succ]
    rw [criticalValue, he, criticalBubble_newton]
    field_simp [(criticalBubble_pos (0 : E3)).ne']
  rw [hv] at h
  change (5 : ℝ) = (15 / (16 * Real.pi)) *
    (∫ ν : Sphere3, 1 / ‖(stereographic (0 : E3) : E4) - (ν : E4)‖ ∂sphereMeasure) at h
  simp only [one_div] at h
  have he := sphere_distance_integral_eq ω (stereographic (0 : E3))
    (fun t : ℝ => t⁻¹)
  change (∫ ν : Sphere3, ‖(ω : E4) - (ν : E4)‖⁻¹ ∂sphereMeasure) =
    (∫ ν : Sphere3, ‖(stereographic (0 : E3) : E4) - (ν : E4)‖⁻¹ ∂sphereMeasure) at he
  rw [he]
  let I : ℝ := ∫ ν : Sphere3, ‖(stereographic (0 : E3) : E4) - (ν : E4)‖⁻¹
    ∂sphereMeasure
  have hI : (5 : ℝ) = (15 / (16 * Real.pi)) * I := by
    simpa only [I, one_div] using h
  change I = 16 * Real.pi / 3
  calc
    I = (16 * Real.pi / 15) * ((15 / (16 * Real.pi)) * I) := by
      field_simp [Real.pi_ne_zero]
    _ = _ := by rw [← hI]; ring

/-- The radial integral of the squared Japanese bracket in dimension three. -/
theorem integral_radial_inv_one_add_sq_sq :
    (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹) = Real.pi / 4 := by
  let G : ℝ → ℝ := fun t => (Real.arctan t - t / (1 + t ^ 2)) / 2
  have hd (t : ℝ) : HasDerivAt G (t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹) t := by
    have hb : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num)
    have hn : 1 + t ^ 2 ≠ 0 := by positivity
    have h := (Real.hasDerivAt_arctan t).sub
      ((hasDerivAt_id' t).fun_div hb hn)
    apply (h.div_const 2).congr_deriv
    field_simp [hn]; ring
  have hi : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have ht : Filter.Tendsto (fun t : ℝ => t / (1 + t ^ 2)) Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun t : ℝ => 1 + (t⁻¹) ^ 2) Filter.atTop (nhds 1) := by
      simpa using (hi.pow 2).const_add 1
    have h := hi.div hden one_ne_zero
    have h' : Filter.Tendsto (fun t : ℝ => t⁻¹ / (1 + (t⁻¹) ^ 2))
        Filter.atTop (nhds 0) := by
      change Filter.Tendsto (fun t : ℝ => t⁻¹ / (1 + (t⁻¹) ^ 2))
        Filter.atTop (nhds ((0 : ℝ) / 1)) at h
      rw [zero_div] at h
      exact h
    apply h'.congr'
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hn : 1 + t ^ 2 ≠ 0 := by positivity
    have hn' : 1 + (t⁻¹) ^ 2 ≠ 0 := by positivity
    field_simp [ht.ne', hn, hn']; ring
  have ha : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have hG : Filter.Tendsto G Filter.atTop (nhds (Real.pi / 4)) := by
    have h := (ha.sub ht).div_const 2
    have he : (Real.pi / 2 - 0) / 2 = Real.pi / 4 := by ring
    rw [he] at h
    exact h
  have hnonneg (t : ℝ) : 0 ≤ t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹ := by positivity
  have hI : IntegrableOn (fun t : ℝ => t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hd t) (fun t _ => hnonneg t) hG
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hI hG
  simpa [G] using h


/-- The squared reciprocal-distance kernel has the stated spherical integral. -/
theorem sphere_kernel_square_integral (ω : Sphere3) :
    (∫ ν, (‖(ω : E4) - (ν : E4)‖ ^ 2)⁻¹ ∂sphereMeasure) =
      2 * Real.pi ^ 2 := by
  let F : ℝ → ℝ := fun t => (t ^ 2)⁻¹
  have he := sphere_distance_integral_eq ω northPole F
  change (∫ ν : Sphere3, (‖(ω : E4) - (ν : E4)‖ ^ 2)⁻¹ ∂sphereMeasure) =
    ∫ ν : Sphere3, (‖northPoleVector - (ν : E4)‖ ^ 2)⁻¹ ∂sphereMeasure at he
  rw [he, (stereographic_integral _ northPole_reciprocal_sq_integrable).2]
  change (∫ y : E3, 8 / (1 + ‖y‖ ^ 2) ^ 3 *
    (‖northPoleVector - stereographicVector y‖ ^ 2)⁻¹) = _
  simp_rw [northPole_reciprocal_sq_density]
  rw [integral_const_mul]
  let a : ℝ → ℝ := fun t => ((1 + t ^ 2) ^ 2)⁻¹
  change 2 * (∫ y : E3, a ‖y‖) = _
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure E3) a]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
  have hvol : (volume : Measure E3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  rw [hvol]
  change 2 * ((3 : ℝ) * ((Real.pi * 4 / 3) *
    (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹))) = _
  rw [integral_radial_inv_one_add_sq_sq]
  ring

/-- The area of the three-dimensional unit sphere. -/
theorem sphere_area :
    (sphereMeasure Set.univ).toReal = 2 * Real.pi ^ 2 := by
  have hv : (volume : Measure E4) (Metric.ball 0 1) =
      ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by norm_num [E4])]
    norm_num [E4]
  unfold sphereMeasure
  rw [Measure.toSphere_apply_univ, hv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num [E4]; ring

/-- The area of the two-dimensional unit sphere. -/
theorem sphere2_area :
    (sphere2Measure Set.univ).toReal = 4 * Real.pi := by
  have hv : (volume : Measure E3) (Metric.ball 0 1) =
      ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [EuclideanSpace.volume_ball_fin_three]
    norm_num
  unfold sphere2Measure
  rw [Measure.toSphere_apply_univ, hv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num [E3]; ring

/-- The real square-integral norm of a spherical function. -/
def sphereL2Norm (φ : Sphere3 → ℝ) : ℝ :=
  Real.sqrt (∫ ω, (φ ω) ^ 2 ∂sphereMeasure)


/-- The real L2 pairing agrees with the integral of the pointwise product. -/
theorem sphereL2_inner_eq (f g : Sphere3 → ℝ)
    (hf : MemLp f 2 sphereMeasure) (hg : MemLp g 2 sphereMeasure) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ ω, f ω * g ω ∂sphereMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hω hω'
  rw [hω, hω']
  simp [mul_comm]

/-- The square-integral norm is the norm of the corresponding L2 element. -/
theorem sphereL2Norm_eq_norm (f : Sphere3 → ℝ) (hf : MemLp f 2 sphereMeasure) :
    sphereL2Norm f = ‖hf.toLp f‖ := by
  unfold sphereL2Norm
  rw [norm_eq_sqrt_real_inner, sphereL2_inner_eq f f hf hf]
  simp only [pow_two]

/-- Pointwise bounds on a square-integrable function bound its square-integral norm. -/
theorem sphereL2Norm_le_of_abs_le (f : Sphere3 → ℝ) (hf : MemLp f 2 sphereMeasure)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ω, |f ω| ≤ C) :
    sphereL2Norm f ≤ Real.sqrt 2 * Real.pi * C := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  have h : (∫ ω, f ω ^ 2 ∂sphereMeasure) ≤ 2 * Real.pi ^ 2 * C ^ 2 := by
    calc
      _ ≤ ∫ _ : Sphere3, C ^ 2 ∂sphereMeasure := by
        apply integral_mono hf.integrable_sq (integrable_const _)
        intro ω
        change f ω ^ 2 ≤ C ^ 2
        rw [← sq_abs (f ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2
      _ = _ := by rw [integral_const, Measure.real, sphere_area, smul_eq_mul]
  unfold sphereL2Norm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, h.trans_eq ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]

/-- Multiplication by the reciprocal-distance kernel is integrable for an L2 function. -/
theorem sphere_kernel_mul_integrable (f : Sphere3 → ℝ)
    (hf : MemLp f 2 sphereMeasure) (ω : Sphere3) :
    Integrable (fun ν => f ν / ‖(ω : E4) - (ν : E4)‖) sphereMeasure := by
  simp only [div_eq_mul_inv]
  change Integrable (f * (fun ν : Sphere3 => ‖(ω : E4) - (ν : E4)‖⁻¹)) sphereMeasure
  exact hf.integrable_mul (sphere_kernel_memLp ω)

/-- The spherical Newton operator maps square-integrable functions to bounded functions. -/
theorem sphereOperator_L2_bound (φ : Sphere3 → ℝ)
    (hφ : MemLp φ 2 sphereMeasure) (ω : Sphere3) :
    |sphereOperator φ ω| ≤ 15 * Real.sqrt 2 / 16 * sphereL2Norm φ := by
  let k : Sphere3 → ℝ := fun ν => ‖(ω : E4) - (ν : E4)‖⁻¹
  have hk : MemLp k 2 sphereMeasure := sphere_kernel_memLp ω
  have hkn : sphereL2Norm k = Real.sqrt 2 * Real.pi := by
    unfold sphereL2Norm
    have he : (fun ν : Sphere3 => k ν ^ 2) =
        fun ν : Sphere3 => (‖(ω : E4) - (ν : E4)‖ ^ 2)⁻¹ := by
      funext ν
      simp [k, inv_pow]
    rw [he, sphere_kernel_square_integral, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq Real.pi_pos.le]
  have hi := abs_real_inner_le_norm (hφ.toLp φ) (hk.toLp k)
  rw [sphereL2_inner_eq φ k hφ hk, ← sphereL2Norm_eq_norm φ hφ,
    ← sphereL2Norm_eq_norm k hk, hkn] at hi
  unfold sphereOperator
  change |(15 / (16 * Real.pi)) * ∫ ν, φ ν * k ν ∂sphereMeasure| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 15 / (16 * Real.pi))]
  calc
    _ ≤ (15 / (16 * Real.pi)) * (sphereL2Norm φ * (Real.sqrt 2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero]


/-- Almost everywhere equality of densities preserves the integral operator pointwise. -/
theorem sphereOperator_congr_ae {φ ψ : Sphere3 → ℝ}
    (h : φ =ᵐ[sphereMeasure] ψ) : sphereOperator φ = sphereOperator ψ := by
  funext ω
  unfold sphereOperator
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with ν hν
  rw [hν]

/-- A square-integrable density gives a measurable spherical potential. -/
theorem sphereOperator_aestronglyMeasurable (φ : Sphere3 → ℝ)
    (hφ : MemLp φ 2 sphereMeasure) :
    AEStronglyMeasurable (sphereOperator φ) sphereMeasure := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  let g := hφ.1.mk φ
  have hg : Measurable g := hφ.1.stronglyMeasurable_mk.measurable
  have hfg : φ =ᵐ[sphereMeasure] g := hφ.1.ae_eq_mk
  rw [sphereOperator_congr_ae hfg]
  let F : Sphere3 × Sphere3 → ℝ := fun z => g z.2 / ‖(z.1 : E4) - (z.2 : E4)‖
  have hden : Continuous (fun z : Sphere3 × Sphere3 => ‖(z.1 : E4) - (z.2 : E4)‖) :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm
  have hF : Measurable F := (hg.comp measurable_snd).div hden.measurable
  have hI : StronglyMeasurable (fun ω : Sphere3 => ∫ ν, F (ω, ν) ∂sphereMeasure) :=
    hF.stronglyMeasurable.integral_prod_right'
  exact (hI.const_mul (15 / (16 * Real.pi))).aestronglyMeasurable

/-- The spherical Newton operator preserves square integrability. -/
theorem sphereOperator_memLp (φ : Sphere3 → ℝ)
    (hφ : MemLp φ 2 sphereMeasure) :
    MemLp (sphereOperator φ) 2 sphereMeasure := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  refine MemLp.of_bound (sphereOperator_aestronglyMeasurable φ hφ)
    (15 * Real.sqrt 2 / 16 * sphereL2Norm φ) ?_
  exact Filter.Eventually.of_forall fun ω => sphereOperator_L2_bound φ hφ ω


/-- The spherical integral operator is additive under subtraction of L2 densities. -/
theorem sphereOperator_sub (φ ψ : Sphere3 → ℝ)
    (hφ : MemLp φ 2 sphereMeasure) (hψ : MemLp ψ 2 sphereMeasure) (ω : Sphere3) :
    sphereOperator (fun ν => φ ν - ψ ν) ω =
      sphereOperator φ ω - sphereOperator ψ ω := by
  unfold sphereOperator
  simp only [sub_div]
  rw [integral_sub (sphere_kernel_mul_integrable φ hφ ω)
    (sphere_kernel_mul_integrable ψ hψ ω), mul_sub]

/-- The spherical Newton operator is continuous in the square-integral norm. -/
theorem sphereOperator_L2_continuous (φ ψ : Sphere3 → ℝ)
    (hφ : MemLp φ 2 sphereMeasure) (hψ : MemLp ψ 2 sphereMeasure) :
    sphereL2Norm (fun ω => sphereOperator φ ω - sphereOperator ψ ω) ≤
      15 * Real.pi / 8 * sphereL2Norm (fun ω => φ ω - ψ ω) := by
  have hsub : MemLp (fun ω => φ ω - ψ ω) 2 sphereMeasure := hφ.sub hψ
  have hmem := sphereOperator_memLp (fun ω => φ ω - ψ ω) hsub
  have he : (fun ω => sphereOperator φ ω - sphereOperator ψ ω) =
      sphereOperator (fun ω => φ ω - ψ ω) :=
    funext fun ω => (sphereOperator_sub φ ψ hφ hψ ω).symm
  rw [he]
  have hb := sphereL2Norm_le_of_abs_le _ hmem
    (15 * Real.sqrt 2 / 16 * sphereL2Norm (fun ω => φ ω - ψ ω))
    (by unfold sphereL2Norm; positivity)
    (sphereOperator_L2_bound _ hsub)
  calc
    _ ≤ _ := hb
    _ = _ := by
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [congrArg (fun t : ℝ =>
        15 * Real.pi * sphereL2Norm (fun ω => φ ω - ψ ω) * t / 16) hs]

/-- The square-integral norm of a core extension is bounded by the sphere area. -/
theorem sphereExtension_L2_bound (q : Core) :
    sphereL2Norm (sphereExtension q) ≤ Real.sqrt 2 * Real.pi * ‖q‖ := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  have h : (∫ ω, sphereExtension q ω ^ 2 ∂sphereMeasure) ≤
      (2 * Real.pi ^ 2) * ‖q‖ ^ 2 := by
    calc
      _ ≤ ∫ _ : Sphere3, ‖q‖ ^ 2 ∂sphereMeasure := by
        apply integral_mono (sphereExtension_memLp q).integrable_sq (integrable_const _)
        intro ω
        have hb := sphereExtension_bound q ω
        change sphereExtension q ω ^ 2 ≤ ‖q‖ ^ 2
        rw [← sq_abs (sphereExtension q ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = _ := by rw [integral_const, Measure.real, sphere_area, smul_eq_mul]
  unfold sphereL2Norm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, h.trans_eq ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]

/-- The spherical Newton operator is symmetric for the square-integral pairing. -/
theorem sphereOperator_symmetric (φ ψ : Sphere3 → ℝ)
    (hφ : MemLp φ 2 sphereMeasure) (hψ : MemLp ψ 2 sphereMeasure) :
    (∫ ω, sphereOperator φ ω * ψ ω ∂sphereMeasure) =
      ∫ ω, φ ω * sphereOperator ψ ω ∂sphereMeasure := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  let K : Sphere3 × Sphere3 → ℝ := fun z => ‖(z.1 : E4) - (z.2 : E4)‖⁻¹
  have hden : Continuous (fun z : Sphere3 × Sphere3 => ‖(z.1 : E4) - (z.2 : E4)‖) :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm
  have hKm : Measurable K := hden.measurable.inv
  have hKi : Integrable (fun z => K z ^ 2) (sphereMeasure.prod sphereMeasure) := by
    apply (integrable_prod_iff (hKm.pow_const 2).aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall fun ω => (sphere_kernel_memLp ω).integrable_sq, ?_⟩
    have he (ω : Sphere3) : (∫ ν, ‖K (ω, ν) ^ 2‖ ∂sphereMeasure) =
        2 * Real.pi ^ 2 := by
      calc
        _ = ∫ ν, (‖(ω : E4) - (ν : E4)‖ ^ 2)⁻¹ ∂sphereMeasure := by
          apply integral_congr_ae
          filter_upwards [] with ν
          change ‖(‖(ω : E4) - (ν : E4)‖⁻¹) ^ 2‖ = _
          rw [Real.norm_of_nonneg (sq_nonneg _), inv_pow]
        _ = _ := sphere_kernel_square_integral ω
    simp_rw [he]
    exact integrable_const _
  have hK : MemLp K 2 (sphereMeasure.prod sphereMeasure) :=
    (memLp_two_iff_integrable_sq hKm.aestronglyMeasurable).2 hKi
  let D : Sphere3 × Sphere3 → ℝ := fun z => ψ z.1 * φ z.2
  have hDm : AEStronglyMeasurable D (sphereMeasure.prod sphereMeasure) :=
    ((hψ.comp_fst sphereMeasure).1.mul (hφ.comp_snd sphereMeasure).1)
  have hD : MemLp D 2 (sphereMeasure.prod sphereMeasure) := by
    apply (memLp_two_iff_integrable_sq hDm).2
    have hi := hψ.integrable_sq.mul_prod hφ.integrable_sq
    simpa only [D, mul_pow] using hi
  let F : Sphere3 → Sphere3 → ℝ := fun ω ν => ψ ω * φ ν * K (ω, ν)
  have hF : Integrable (Function.uncurry F) (sphereMeasure.prod sphereMeasure) := by
    change Integrable (D * K) (sphereMeasure.prod sphereMeasure)
    exact hD.integrable_mul hK
  have hleft (ω : Sphere3) : (∫ ν, F ω ν ∂sphereMeasure) =
      ψ ω * (∫ ν, φ ν / ‖(ω : E4) - (ν : E4)‖ ∂sphereMeasure) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with ν
    dsimp [F, K]
    rw [div_eq_mul_inv, mul_assoc]
  have hright (ν : Sphere3) : (∫ ω, F ω ν ∂sphereMeasure) =
      φ ν * (∫ ω, ψ ω / ‖(ν : E4) - (ω : E4)‖ ∂sphereMeasure) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with ω
    dsimp [F, K]
    rw [norm_sub_rev (ω : E4) (ν : E4), div_eq_mul_inv]
    ring
  calc
    _ = (15 / (16 * Real.pi)) * ∫ ω, ∫ ν, F ω ν ∂sphereMeasure ∂sphereMeasure := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [hleft]
      unfold sphereOperator
      ring
    _ = (15 / (16 * Real.pi)) * ∫ ν, ∫ ω, F ω ν ∂sphereMeasure ∂sphereMeasure := by
      rw [integral_integral_swap hF]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ν
      rw [hright]
      unfold sphereOperator
      ring

/-- The spherical Newton operator has eigenvalue five on constants. -/
theorem sphereOperator_one (ω : Sphere3) :
    sphereOperator (fun _ => 1) ω = 5 := by
  unfold sphereOperator
  simp only [one_div]
  rw [sphere_kernel_integral]
  field_simp [Real.pi_ne_zero]; ring

/-- The critical core operator has operator norm five. -/
theorem criticalOperator_norm : ‖criticalOperator‖ = 5 := by
  have hupper : ‖criticalOperator‖ ≤ 5 :=
    criticalLinearMap.mkContinuous_norm_le (by norm_num) criticalLinearMap_bound
  have hone : criticalOperator (1 : Core) (0 : E3) = 5 := by
    rw [criticalOperator_conjugation]
    change sphereOperator (fun _ => 1) (stereographic 0) = 5
    exact sphereOperator_one _
  have hn := (criticalOperator (1 : Core)).norm_coe_le_norm (0 : E3)
  rw [hone, Real.norm_eq_abs] at hn
  norm_num at hn
  have hop := criticalOperator.le_opNorm (1 : Core)
  have hnorm : ‖(1 : Core)‖ = 1 := by
    change ‖BoundedContinuousFunction.const E3 (1 : ℝ)‖ = 1
    simp
  rw [hnorm, mul_one] at hop
  exact le_antisymm hupper (hn.trans hop)

/-- The normalized spherical mean. -/
def sphereMean (φ : Sphere3 → ℝ) : ℝ :=
  (∫ ω, φ ω ∂sphereMeasure) / (2 * Real.pi ^ 2)

/-- The coordinate functions are continuous on the sphere. -/
theorem criticalCore_sphere_coord_continuous (i : Fin 4) :
    Continuous (fun ω : Sphere3 => (ω : E4) i) :=
  (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val

/-- Spherical coordinates are square integrable. -/
theorem criticalCore_sphere_coord_memLp (i : Fin 4) :
    MemLp (fun ω : Sphere3 => (ω : E4) i) 2 sphereMeasure := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  exact MemLp.of_bound (criticalCore_sphere_coord_continuous i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun ω => criticalCore_sphere_coord_bound ω i))

/-- Square integrability implies integrability for this finite measure. -/
theorem criticalCore_sphere_integrable (f : Sphere3 → ℝ)
    (hf : MemLp f 2 sphereMeasure) : Integrable f sphereMeasure := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  exact memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num))

/-- The spherical mean of an integrable bounded function satisfies the same bound. -/
theorem criticalCore_mean_bound (f : Sphere3 → ℝ) (hf : Integrable f sphereMeasure)
    (M : ℝ) (hb : ∀ ω, ‖f ω‖ ≤ M) : ‖sphereMean f‖ ≤ M := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  have harea : 0 < 2 * Real.pi ^ 2 := by positivity
  have h : ‖∫ ω, f ω ∂sphereMeasure‖ ≤ (2 * Real.pi ^ 2) * M := by
    calc
      _ ≤ ∫ ω, ‖f ω‖ ∂sphereMeasure := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Sphere3, M ∂sphereMeasure :=
        integral_mono hf.norm (integrable_const M) hb
      _ = _ := by rw [integral_const, Measure.real, sphere_area, smul_eq_mul]
  unfold sphereMean
  rw [norm_div, Real.norm_eq_abs (2 * Real.pi ^ 2), abs_of_pos harea]
  apply (div_le_iff₀ harea).mpr
  simpa only [mul_comm] using h

/-- The normalized spherical mean is additive for integrable functions. -/
theorem criticalCore_mean_add (f g : Sphere3 → ℝ)
    (hf : Integrable f sphereMeasure) (hg : Integrable g sphereMeasure) :
    sphereMean (fun ω => f ω + g ω) = sphereMean f + sphereMean g := by
  unfold sphereMean
  rw [integral_add hf hg, add_div]

/-- A scalar factors out of the spherical mean. -/
theorem criticalCore_mean_mul (c : ℝ) (f : Sphere3 → ℝ) :
    sphereMean (fun ω => c * f ω) = c * sphereMean f := by
  unfold sphereMean
  rw [integral_const_mul, mul_div_assoc]

/-- The spherical mean is invariant under a linear isometry of the ambient space. -/
theorem sphereMean_isometry (A : E4 ≃ₗᵢ[ℝ] E4) (f : Sphere3 → ℝ) :
    sphereMean (fun ω => f (sphereIsometry A ω)) = sphereMean f := by
  unfold sphereMean
  rw [(sphereIsometry_measurePreserving A).integral_comp' f]

/-- Reflection changing the sign of one Euclidean coordinate. -/
def coordinateReflection4 (i : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun j : Fin 4 =>
      if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The coordinate formula for a reflection. -/
theorem coordinateReflection4_apply (i j : Fin 4) (x : E4) :
    coordinateReflection4 i x j = if j = i then -x j else x j := by
  unfold coordinateReflection4
  rw [LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  split_ifs <;> rfl

/-- The coordinates have zero spherical mean. -/
theorem sphere_coordinate_mean (i : Fin 4) :
    sphereMean (fun ω => (ω : E4) i) = 0 := by
  have h := sphereMean_isometry (coordinateReflection4 i) (fun ω => (ω : E4) i)
  have he : (fun ω : Sphere3 => (sphereIsometry (coordinateReflection4 i) ω : E4) i) =
      fun ω : Sphere3 => -(ω : E4) i := by
    funext ω
    change coordinateReflection4 i (ω : E4) i = -(ω : E4) i
    simp [coordinateReflection4_apply]
  rw [he] at h
  unfold sphereMean at h ⊢
  rw [integral_neg, neg_div] at h
  linarith

/-- The spherical coordinate covariance is one quarter of the identity. -/
theorem sphere_coordinate_covariance (i j : Fin 4) :
    sphereMean (fun ω => (ω : E4) i * (ω : E4) j) =
      if i = j then 1 / 4 else 0 := by
  classical
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    have hdiag (k : Fin 4) :
        sphereMean (fun ω => (ω : E4) k * (ω : E4) k) =
          sphereMean (fun ω => (ω : E4) i * (ω : E4) i) := by
      let A : E4 ≃ₗᵢ[ℝ] E4 :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)
      have he (x : E4) : A x k = x i := by
        change x ((Equiv.swap i k).symm k) = x i
        simp
      have h := sphereMean_isometry A (fun ω => (ω : E4) k * (ω : E4) k)
      have hfun :
          (fun ω : Sphere3 => (sphereIsometry A ω : E4) k *
            (sphereIsometry A ω : E4) k) =
            fun ω : Sphere3 => (ω : E4) i * (ω : E4) i := by
        funext ω
        change A (ω : E4) k * A (ω : E4) k = _
        rw [he]
      rw [hfun] at h
      exact h.symm
    have hsum : (∑ k : Fin 4, sphereMean (fun ω => (ω : E4) k * (ω : E4) k)) = 1 := by
      have hi (k : Fin 4) : Integrable (fun ω : Sphere3 => (ω : E4) k * (ω : E4) k)
          sphereMeasure :=
        (criticalCore_sphere_coord_memLp k).integrable_mul
          (criticalCore_sphere_coord_memLp k)
      unfold sphereMean
      rw [← Finset.sum_div, ← integral_finsetSum Finset.univ (fun k _ => hi k)]
      have he : (fun ω : Sphere3 => ∑ k : Fin 4, (ω : E4) k * (ω : E4) k) =
          fun _ => (1 : ℝ) := by
        funext ω
        simp_rw [← pow_two]
        rw [← EuclideanSpace.real_norm_sq_eq, criticalCore_sphere_norm, one_pow]
      rw [he, integral_const, Measure.real, sphere_area, smul_eq_mul, mul_one]
      exact div_self (by positivity)
    have hsum' : (∑ k : Fin 4, sphereMean (fun ω => (ω : E4) k * (ω : E4) k)) =
        4 * sphereMean (fun ω => (ω : E4) i * (ω : E4) i) := by
      simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    linarith only [hsum, hsum']
  · rw [if_neg hij]
    have h := sphereMean_isometry (coordinateReflection4 i)
      (fun ω => (ω : E4) i * (ω : E4) j)
    have he : (fun ω : Sphere3 => (sphereIsometry (coordinateReflection4 i) ω : E4) i *
        (sphereIsometry (coordinateReflection4 i) ω : E4) j) =
        fun ω : Sphere3 => -((ω : E4) i * (ω : E4) j) := by
      funext ω
      change coordinateReflection4 i (ω : E4) i * coordinateReflection4 i (ω : E4) j = _
      simp [coordinateReflection4_apply, Ne.symm hij]
    rw [he] at h
    unfold sphereMean at h ⊢
    rw [integral_neg, neg_div] at h
    linarith

/-- The explicit projection onto constants and coordinate functions. -/
def sphereLowProjection (φ : Sphere3 → ℝ) (ω : Sphere3) : ℝ :=
  sphereMean φ +
    4 * ∑ i : Fin 4, sphereMean (fun ν => φ ν * (ν : E4) i) * (ω : E4) i

/-- A constant plus a linear combination of spherical coordinates. -/
def sphereAffine (c : ℝ) (a : Fin 4 → ℝ) (ω : Sphere3) : ℝ :=
  c + ∑ i : Fin 4, a i * (ω : E4) i

/-- Affine functions of the spherical coordinates are square integrable. -/
theorem sphereAffine_memLp (c : ℝ) (a : Fin 4 → ℝ) :
    MemLp (sphereAffine c a) 2 sphereMeasure := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  have h0 : MemLp (fun _ : Sphere3 => c) 2 sphereMeasure := memLp_const c
  have h1 : MemLp (fun ω : Sphere3 => ∑ i : Fin 4, a i * (ω : E4) i)
      2 sphereMeasure := by
    apply memLp_finsetSum Finset.univ
    intro i _
    exact (criticalCore_sphere_coord_memLp i).const_mul (a i)
  exact h0.add h1

/-- The mean of the constant one is one. -/
theorem sphereMean_one : sphereMean (fun _ => 1) = 1 := by
  unfold sphereMean
  rw [integral_const, Measure.real, sphere_area, smul_eq_mul, mul_one]
  exact div_self (by positivity)

/-- Integration of a finite sum commutes with the normalized mean. -/
theorem sphereMean_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Sphere3 → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) sphereMeasure) :
    sphereMean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, sphereMean (f i) := by
  unfold sphereMean
  rw [integral_finsetSum s hf, Finset.sum_div]

/-- Subtraction commutes with the mean for integrable functions. -/
theorem sphereMean_sub (f g : Sphere3 → ℝ)
    (hf : Integrable f sphereMeasure) (hg : Integrable g sphereMeasure) :
    sphereMean (fun ω => f ω - g ω) = sphereMean f - sphereMean g := by
  unfold sphereMean
  rw [integral_sub hf hg, sub_div]

/-- The pairing with an affine function is expressed by the five moments. -/
theorem sphereMean_affine_mul (c : ℝ) (a : Fin 4 → ℝ) (f : Sphere3 → ℝ)
    (hf : MemLp f 2 sphereMeasure) :
    sphereMean (fun ω => sphereAffine c a ω * f ω) =
      c * sphereMean f +
        ∑ i : Fin 4, a i * sphereMean (fun ω => (ω : E4) i * f ω) := by
  let g : Fin 4 → Sphere3 → ℝ := fun i ω => (ω : E4) i * f ω
  have hg (i : Fin 4) : Integrable (g i) sphereMeasure :=
    (criticalCore_sphere_coord_memLp i).integrable_mul hf
  have ha (i : Fin 4) : Integrable (fun ω => a i * g i ω) sphereMeasure :=
    (hg i).const_mul (a i)
  have hc : Integrable (fun ω => c * f ω) sphereMeasure :=
    (criticalCore_sphere_integrable f hf).const_mul c
  have he : (fun ω => sphereAffine c a ω * f ω) =
      fun ω => c * f ω + ∑ i : Fin 4, a i * g i ω := by
    funext ω
    simp only [sphereAffine, add_mul, Finset.sum_mul, g, mul_assoc]
  rw [he, criticalCore_mean_add _ _ hc (integrable_finsetSum _ (fun i _ => ha i)),
    criticalCore_mean_mul c f,
    sphereMean_finsetSum Finset.univ _ (fun i _ => ha i)]
  simp only [criticalCore_mean_mul, g]

/-- The mean of an affine spherical function is its constant coefficient. -/
theorem sphereMean_affine (c : ℝ) (a : Fin 4 → ℝ) :
    sphereMean (sphereAffine c a) = c := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  have h := sphereMean_affine_mul c a (fun _ => 1) (memLp_const (1 : ℝ))
  simpa only [mul_one, sphereMean_one, sphere_coordinate_mean, mul_zero,
    Finset.sum_const_zero, add_zero] using h

/-- A coordinate moment of an affine spherical function extracts one fourth of a coefficient. -/
theorem sphereMean_affine_coordinate (c : ℝ) (a : Fin 4 → ℝ) (j : Fin 4) :
    sphereMean (fun ω => sphereAffine c a ω * (ω : E4) j) = a j / 4 := by
  rw [sphereMean_affine_mul c a _ (criticalCore_sphere_coord_memLp j),
    sphere_coordinate_mean, mul_zero, zero_add]
  simp only [sphere_coordinate_covariance]
  rw [Finset.sum_eq_single j]
  · simp [div_eq_mul_inv]
  · intro i _ hij
    simp [hij]
  · simp

/-- The low projection is affine with coefficients determined by the five moments. -/
theorem sphereLowProjection_eq_affine (φ : Sphere3 → ℝ) :
    sphereLowProjection φ =
      sphereAffine (sphereMean φ)
        (fun i => 4 * sphereMean (fun ω => φ ω * (ω : E4) i)) := by
  funext ω
  simp only [sphereLowProjection, sphereAffine, Finset.mul_sum, mul_assoc]

/-- The low projection is square integrable, even when its input is not. -/
theorem sphereLowProjection_memLp (φ : Sphere3 → ℝ) :
    MemLp (sphereLowProjection φ) 2 sphereMeasure := by
  rw [sphereLowProjection_eq_affine]
  exact sphereAffine_memLp _ _

/-- The low projection preserves the constant moment. -/
theorem sphereLowProjection_mean (φ : Sphere3 → ℝ) :
    sphereMean (sphereLowProjection φ) = sphereMean φ := by
  rw [sphereLowProjection_eq_affine, sphereMean_affine]

/-- The low projection preserves each coordinate moment. -/
theorem sphereLowProjection_coordinate_mean (φ : Sphere3 → ℝ) (j : Fin 4) :
    sphereMean (fun ω => sphereLowProjection φ ω * (ω : E4) j) =
      sphereMean (fun ω => φ ω * (ω : E4) j) := by
  rw [sphereLowProjection_eq_affine, sphereMean_affine_coordinate]
  ring

/-- Almost everywhere equal inputs have identical low projections. -/
theorem sphereLowProjection_congr_ae {φ ψ : Sphere3 → ℝ}
    (h : φ =ᵐ[sphereMeasure] ψ) : sphereLowProjection φ = sphereLowProjection ψ := by
  have h0 : sphereMean φ = sphereMean ψ := by
    unfold sphereMean
    rw [integral_congr_ae h]
  have h1 (i : Fin 4) :
      sphereMean (fun ω => φ ω * (ω : E4) i) =
        sphereMean (fun ω => ψ ω * (ω : E4) i) := by
    unfold sphereMean
    apply congrArg (fun z : ℝ => z / (2 * Real.pi ^ 2))
    apply integral_congr_ae
    filter_upwards [h] with ω hω
    rw [hω]
  funext ω
  simp only [sphereLowProjection, h0, h1]

/-- The explicit low-mode projection is idempotent. -/
theorem sphereLowProjection_idempotent (φ : Sphere3 → ℝ) :
    sphereLowProjection (sphereLowProjection φ) = sphereLowProjection φ := by
  have hcoeff :
      (fun i : Fin 4 => 4 * sphereMean (fun ν => sphereLowProjection φ ν * (ν : E4) i)) =
        (fun i : Fin 4 => 4 * sphereMean (fun ν => φ ν * (ν : E4) i)) := by
    funext i
    rw [sphereLowProjection_coordinate_mean φ i]
  calc
    sphereLowProjection (sphereLowProjection φ) =
        sphereAffine (sphereMean φ)
          (fun i => 4 * sphereMean (fun ν => φ ν * (ν : E4) i)) := by
      rw [sphereLowProjection_eq_affine (sphereLowProjection φ),
        sphereLowProjection_mean, hcoeff]
    _ = sphereLowProjection φ := (sphereLowProjection_eq_affine φ).symm

/-- Subtracting the low projection removes its five spherical moments. -/
theorem sphereLowProjection_moments (φ : Sphere3 → ℝ)
    (hφ : MemLp φ 2 sphereMeasure) :
    sphereMean (fun ω => φ ω - sphereLowProjection φ ω) = 0 ∧
      ∀ i : Fin 4,
        sphereMean (fun ω => (φ ω - sphereLowProjection φ ω) * (ω : E4) i) = 0 := by
  have hp := sphereLowProjection_memLp φ
  constructor
  · rw [sphereMean_sub _ _ (criticalCore_sphere_integrable φ hφ)
      (criticalCore_sphere_integrable _ hp), sphereLowProjection_mean, sub_self]
  · intro i
    have hφi : Integrable (fun ω : Sphere3 => φ ω * (ω : E4) i) sphereMeasure :=
      hφ.integrable_mul (criticalCore_sphere_coord_memLp i)
    have hpi : Integrable
        (fun ω : Sphere3 => sphereLowProjection φ ω * (ω : E4) i) sphereMeasure :=
      hp.integrable_mul (criticalCore_sphere_coord_memLp i)
    simp only [sub_mul]
    calc
      _ = sphereMean (fun ω => φ ω * (ω : E4) i) -
          sphereMean (fun ω => sphereLowProjection φ ω * (ω : E4) i) :=
        sphereMean_sub _ _ hφi hpi
      _ = 0 := by rw [sphereLowProjection_coordinate_mean φ i, sub_self]

/-- The normalized pairing of a projected function is a symmetric moment expression. -/
theorem sphereMean_lowProjection_mul (φ ψ : Sphere3 → ℝ)
    (hψ : MemLp ψ 2 sphereMeasure) :
    sphereMean (fun ω => sphereLowProjection φ ω * ψ ω) =
      sphereMean φ * sphereMean ψ + ∑ i : Fin 4,
        4 * sphereMean (fun ω => φ ω * (ω : E4) i) *
          sphereMean (fun ω => ψ ω * (ω : E4) i) := by
  rw [sphereLowProjection_eq_affine φ, sphereMean_affine_mul _ _ ψ hψ]
  have h (i : Fin 4) : sphereMean (fun ω => (ω : E4) i * ψ ω) =
      sphereMean (fun ω => ψ ω * (ω : E4) i) := by
    apply congrArg sphereMean
    funext ω
    exact mul_comm _ _
  simp only [h]

/-- The low projection is symmetric in the square-integral pairing. -/
theorem sphereLowProjection_symmetric (φ ψ : Sphere3 → ℝ)
    (hφ : MemLp φ 2 sphereMeasure) (hψ : MemLp ψ 2 sphereMeasure) :
    (∫ ω, sphereLowProjection φ ω * ψ ω ∂sphereMeasure) =
      ∫ ω, φ ω * sphereLowProjection ψ ω ∂sphereMeasure := by
  have he : sphereMean (fun ω => sphereLowProjection φ ω * ψ ω) =
      sphereMean (fun ω => sphereLowProjection ψ ω * φ ω) := by
    rw [sphereMean_lowProjection_mul φ ψ hψ, sphereMean_lowProjection_mul ψ φ hφ,
      mul_comm (sphereMean ψ) (sphereMean φ)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold sphereMean at he
  have hden : 2 * Real.pi ^ 2 ≠ 0 := by positivity
  field_simp [hden] at he
  calc
    _ = ∫ ω, sphereLowProjection ψ ω * φ ω ∂sphereMeasure := he
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact mul_comm _ _

/-- The low-mode projection in Euclidean coordinates. -/
def coreLowValue (q : Core) (x : E3) : ℝ :=
  sphereLowProjection (sphereExtension q) (stereographic x)

/-- The stereographic coordinate functions are continuous. -/
theorem criticalCore_stereo_coord_cont (i : Fin 4) :
    Continuous (fun x : E3 => stereographicVector x i) := by
  by_cases hi : i.val < 3
  · simp only [stereographicVector, PiLp.toLp_apply, dif_pos hi]
    have hc : Continuous (fun x : E3 => x (⟨i.val, hi⟩ : Fin 3)) :=
      (EuclideanSpace.proj ⟨i.val, hi⟩ : E3 →L[ℝ] ℝ).continuous
    exact (continuous_const.mul hc).div
      (continuous_const.add (continuous_norm.pow 2)) (fun _ => by positivity)
  · simp only [stereographicVector, PiLp.toLp_apply, dif_neg hi]
    exact ((continuous_norm.pow 2).sub continuous_const).div
      (continuous_const.add (continuous_norm.pow 2)) (fun _ => by positivity)

/-- The coordinate moments of a core extension are integrable. -/
theorem criticalCore_extension_coord_integrable (q : Core) (i : Fin 4) :
    Integrable (fun ω => sphereExtension q ω * (ω : E4) i) sphereMeasure :=
  (sphereExtension_memLp q).integrable_mul (criticalCore_sphere_coord_memLp i)

/-- The low-mode projection is continuous in Euclidean coordinates. -/
theorem coreLowValue_continuous (q : Core) : Continuous (coreLowValue q) := by
  unfold coreLowValue sphereLowProjection
  change Continuous (fun x : E3 => sphereMean (sphereExtension q) +
    4 * ∑ i : Fin 4, sphereMean (fun ν => sphereExtension q ν * (ν : E4) i) *
      stereographicVector x i)
  exact continuous_const.add (continuous_const.mul
    (continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (criticalCore_stereo_coord_cont i))))

/-- The explicit low projection has supremum bound seventeen. -/
theorem coreLowValue_bound (q : Core) (x : E3) :
    ‖coreLowValue q x‖ ≤ 17 * ‖q‖ := by
  have hmean : ‖sphereMean (sphereExtension q)‖ ≤ ‖q‖ := by
    apply criticalCore_mean_bound _ (criticalCore_sphere_integrable _
      (sphereExtension_memLp q))
    intro ω
    rw [Real.norm_eq_abs]
    exact sphereExtension_bound q ω
  have hm (i : Fin 4) : ‖sphereMean (fun ν => sphereExtension q ν * (ν : E4) i)‖ ≤ ‖q‖ := by
    apply criticalCore_mean_bound _ (criticalCore_extension_coord_integrable q i)
    intro ω
    rw [norm_mul, Real.norm_eq_abs (sphereExtension q ω)]
    calc
      _ ≤ ‖q‖ * ‖(ω : E4) i‖ :=
        mul_le_mul_of_nonneg_right (sphereExtension_bound q ω) (norm_nonneg _)
      _ ≤ ‖q‖ := mul_le_of_le_one_right (norm_nonneg _) (criticalCore_sphere_coord_bound ω i)
  let g : Fin 4 → ℝ := fun i =>
    sphereMean (fun ν => sphereExtension q ν * (ν : E4) i) * (stereographic x : E4) i
  have hg (i : Fin 4) : ‖g i‖ ≤ ‖q‖ := by
    unfold g
    rw [norm_mul]
    calc
      _ ≤ ‖q‖ * ‖(stereographic x : E4) i‖ :=
        mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)
      _ ≤ ‖q‖ := mul_le_of_le_one_right (norm_nonneg _) (criticalCore_sphere_coord_bound _ _)
  have hs : ‖∑ i : Fin 4, g i‖ ≤ 4 * ‖q‖ := by
    calc
      _ ≤ ∑ i : Fin 4, ‖g i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 4, ‖q‖ := Finset.sum_le_sum (fun i _ => hg i)
      _ = _ := by simp
  change ‖sphereMean (sphereExtension q) + 4 * (∑ i : Fin 4, g i)‖ ≤ _
  calc
    _ ≤ ‖sphereMean (sphereExtension q)‖ + ‖4 * (∑ i : Fin 4, g i)‖ :=
      norm_add_le _ _
    _ = ‖sphereMean (sphereExtension q)‖ + 4 * ‖∑ i : Fin 4, g i‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    _ ≤ ‖q‖ + 4 * (4 * ‖q‖) :=
      add_le_add hmean (mul_le_mul_of_nonneg_left hs (by norm_num))
    _ = _ := by ring

/-- The low projection as a bounded continuous function. -/
def coreLowMap (q : Core) : Core :=
  BoundedContinuousFunction.ofNormedAddCommGroup (coreLowValue q)
    (coreLowValue_continuous q) (17 * ‖q‖) (coreLowValue_bound q)

/-- Additivity of the low-mode projection. -/
theorem coreLowMap_add (q r : Core) : coreLowMap (q + r) = coreLowMap q + coreLowMap r := by
  ext x
  change coreLowValue (q + r) x = coreLowValue q x + coreLowValue r x
  have h0 : sphereMean (sphereExtension (q + r)) =
      sphereMean (sphereExtension q) + sphereMean (sphereExtension r) := by
    exact criticalCore_mean_add _ _ (criticalCore_sphere_integrable _
      (sphereExtension_memLp q)) (criticalCore_sphere_integrable _ (sphereExtension_memLp r))
  have h1 (i : Fin 4) : sphereMean (fun ω => sphereExtension (q + r) ω * (ω : E4) i) =
      sphereMean (fun ω => sphereExtension q ω * (ω : E4) i) +
        sphereMean (fun ω => sphereExtension r ω * (ω : E4) i) := by
    have he : (fun ω => sphereExtension (q + r) ω * (ω : E4) i) =
        fun ω => sphereExtension q ω * (ω : E4) i +
          sphereExtension r ω * (ω : E4) i := by
      funext ω
      simp [sphereExtension, add_mul]
    rw [he, criticalCore_mean_add _ _ (criticalCore_extension_coord_integrable q i)
      (criticalCore_extension_coord_integrable r i)]
  simp only [coreLowValue, sphereLowProjection, h0, h1, add_mul, Finset.sum_add_distrib]
  ring

/-- Real homogeneity of the low-mode projection. -/
theorem coreLowMap_smul (c : ℝ) (q : Core) :
    coreLowMap (c • q) = c • coreLowMap q := by
  ext x
  change coreLowValue (c • q) x = c * coreLowValue q x
  have h0 : sphereMean (sphereExtension (c • q)) = c * sphereMean (sphereExtension q) :=
    criticalCore_mean_mul c _
  have h1 (i : Fin 4) : sphereMean (fun ω => sphereExtension (c • q) ω * (ω : E4) i) =
      c * sphereMean (fun ω => sphereExtension q ω * (ω : E4) i) := by
    have he : (fun ω => sphereExtension (c • q) ω * (ω : E4) i) =
        fun ω => c * (sphereExtension q ω * (ω : E4) i) := by
      funext ω
      simp [sphereExtension, smul_eq_mul, mul_assoc]
    rw [he, criticalCore_mean_mul]
  simp only [coreLowValue, sphereLowProjection, h0, h1, mul_assoc, ← Finset.mul_sum]
  ring

/-- The low-mode projection as a linear map. -/
def coreLowLinearMap : Core →ₗ[ℝ] Core where
  toFun := coreLowMap
  map_add' := coreLowMap_add
  map_smul' := coreLowMap_smul

/-- The low-mode linear map has norm bound seventeen. -/
theorem coreLowLinearMap_bound (q : Core) :
    ‖coreLowLinearMap q‖ ≤ 17 * ‖q‖ := by
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (coreLowValue_bound q)

/-- The bounded projection onto the five critical low modes. -/
def coreLowProjection : Core →L[ℝ] Core :=
  coreLowLinearMap.mkContinuous 17 coreLowLinearMap_bound

/-- The bounded low-mode projection has operator norm at most seventeen. -/
theorem coreLowProjection_norm : ‖coreLowProjection‖ ≤ 17 := by
  exact coreLowLinearMap.mkContinuous_norm_le (by norm_num) coreLowLinearMap_bound

/-- The core projection extends to the spherical low projection almost everywhere. -/
theorem coreLowProjection_extension (q : Core) :
    sphereExtension (coreLowProjection q) =ᵐ[sphereMeasure]
      sphereLowProjection (sphereExtension q) := by
  have hae : ∀ᵐ ω ∂sphereMeasure, ω ≠ northPole := by
    rw [ae_iff]
    have he : {ω : Sphere3 | ¬ ω ≠ northPole} = {northPole} := by
      ext ω
      simp
    rw [he, sphereMeasure_northPole]
  filter_upwards [hae] with ω hω
  have hmem : ω ∈ Set.range stereographic := by
    rw [stereographic_range]
    exact hω
  obtain ⟨x, rfl⟩ := hmem
  rw [sphereExtension, stereographic_left_inverse]
  rfl

/-- The bounded core projection is idempotent. -/
theorem coreLowProjection_idempotent :
    coreLowProjection * coreLowProjection = coreLowProjection := by
  apply ContinuousLinearMap.ext
  intro q
  apply BoundedContinuousFunction.ext
  intro x
  change sphereLowProjection (sphereExtension (coreLowProjection q)) (stereographic x) =
    sphereLowProjection (sphereExtension q) (stereographic x)
  rw [sphereLowProjection_congr_ae (coreLowProjection_extension q),
    sphereLowProjection_idempotent]

/-- The stable core is the closed kernel of the five-mode projection. -/
abbrev StableCore := ↥(coreLowProjection.ker)

/-- The stable kernel inherits its normed additive group from the core space. -/
instance stableCoreNormedAddCommGroup : NormedAddCommGroup StableCore := inferInstance

/-- The stable kernel inherits its real normed structure from the core space. -/
instance stableCoreNormedSpace : NormedSpace ℝ StableCore := inferInstance

/-- The stable kernel is closed in the core space. -/
theorem stableCore_closed : IsClosed (coreLowProjection.ker : Set Core) := by
  exact coreLowProjection.isClosed_ker

/-- The stable core is complete in the inherited norm. -/
theorem stableCore_complete : CompleteSpace StableCore := by
  exact coreLowProjection.isComplete_ker.completeSpace_coe

attribute [instance] stableCore_complete

/-- Vanishing of the projection is equivalent to vanishing of the five moments. -/
theorem stableCore_iff (q : Core) :
    q ∈ coreLowProjection.ker ↔
      sphereMean (sphereExtension q) = 0 ∧
        ∀ i : Fin 4,
          sphereMean (fun ω => sphereExtension q ω * (ω : E4) i) = 0 := by
  change coreLowProjection q = 0 ↔ _
  constructor
  · intro hq
    have he := coreLowProjection_extension q
    rw [hq] at he
    have hz : sphereLowProjection (sphereExtension q) =ᵐ[sphereMeasure] (fun _ => 0) := by
      filter_upwards [he] with ω hω
      exact hω.symm
    have hm : sphereMean (sphereLowProjection (sphereExtension q)) = 0 := by
      unfold sphereMean
      rw [integral_congr_ae hz, integral_zero, zero_div]
    rw [sphereLowProjection_mean] at hm
    refine ⟨hm, ?_⟩
    intro i
    have hi : (fun ω => sphereLowProjection (sphereExtension q) ω * (ω : E4) i)
        =ᵐ[sphereMeasure] (fun _ => 0) := by
      filter_upwards [hz] with ω hω
      simp only [hω, zero_mul]
    have hm' : sphereMean (fun ω => sphereLowProjection (sphereExtension q) ω *
        (ω : E4) i) = 0 := by
      unfold sphereMean
      rw [integral_congr_ae hi, integral_zero, zero_div]
    rwa [sphereLowProjection_coordinate_mean] at hm'
  · rintro ⟨h0, h1⟩
    apply BoundedContinuousFunction.ext
    intro x
    change sphereLowProjection (sphereExtension q) (stereographic x) = 0
    simp only [sphereLowProjection, h0, h1, zero_mul, Finset.sum_const_zero,
      mul_zero, add_zero]

/-- A stereographic coordinate is continuous on Euclidean space. -/
theorem criticalCoordinate_continuous (i : Fin 4) :
    Continuous (fun x : E3 => stereographicVector x i) := by
  exact criticalCore_stereo_coord_cont i

/-- A stereographic coordinate is bounded by one. -/
theorem criticalCoordinate_bound (i : Fin 4) (x : E3) :
    ‖stereographicVector x i‖ ≤ 1 := by
  exact criticalCore_sphere_coord_bound (stereographic x) i

/-- A spherical coordinate represented in the core space. -/
def criticalCoordinate (i : Fin 4) : Core :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : E3 => stereographicVector x i)
    (criticalCoordinate_continuous i) 1 (criticalCoordinate_bound i)

/-- The amplitude, dilation, and three translation modes at criticality. -/
def criticalMode (i : Fin 5) : Core :=
  if i = 0 then 1
  else if i = 1 then (-1 / 2 : ℝ) • criticalCoordinate 3
  else if i = 2 then (-1 / 2 : ℝ) • criticalCoordinate 0
  else if i = 3 then (-1 / 2 : ℝ) • criticalCoordinate 1
  else (-1 / 2 : ℝ) • criticalCoordinate 2

/-- Real polynomials in four Euclidean coordinates. -/
abbrev Polynomial4 := MvPolynomial (Fin 4) ℝ

/-- Evaluation of a polynomial on Euclidean space. -/
def polynomialValue (P : Polynomial4) (x : E4) : ℝ :=
  MvPolynomial.eval (fun i => x i) P

/-- Restriction of a polynomial to the unit sphere. -/
def spherePolynomial (P : Polynomial4) (ω : Sphere3) : ℝ :=
  polynomialValue P (ω : E4)

/-- The algebraic Euclidean Laplacian on polynomials. -/
def polynomialLaplacian (P : Polynomial4) : Polynomial4 :=
  ∑ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)

/-- The algebraic Euler differentiation operator. -/
def polynomialEuler (P : Polynomial4) : Polynomial4 :=
  ∑ i : Fin 4, MvPolynomial.X i * MvPolynomial.pderiv i P

/-- The squared Euclidean radius as a polynomial. -/
def radiusSquaredPolynomial : Polynomial4 :=
  ∑ i : Fin 4, MvPolynomial.X i ^ 2

/-- Homogeneity of an exact degree, including the zero polynomial. -/
def IsHomogeneousDegree (l : ℕ) (P : Polynomial4) : Prop :=
  ∀ d ∈ P.support, d.sum (fun _ k => k) = l

/-- A homogeneous harmonic polynomial of a prescribed degree. -/
def IsHarmonicDegree (l : ℕ) (P : Polynomial4) : Prop :=
  IsHomogeneousDegree l P ∧ polynomialLaplacian P = 0

/-- Euler's identity for a homogeneous polynomial. -/
theorem homogeneous_euler (l : ℕ) (P : Polynomial4)
    (hP : IsHomogeneousDegree l P) :
    polynomialEuler P = MvPolynomial.C (l : ℝ) * P := by
  have h : P.IsHomogeneous l := by
    intro d hd
    have hh := hP d (MvPolynomial.mem_support_iff.mpr hd)
    simpa [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul] using hh
  unfold polynomialEuler
  rw [h.sum_X_mul_pderiv, nsmul_eq_mul]
  simp

/-- The support formulation of homogeneity agrees with Mathlib's formulation. -/
theorem isHomogeneousDegree_iff (l : ℕ) (P : Polynomial4) :
    IsHomogeneousDegree l P ↔ P.IsHomogeneous l := by
  constructor
  · intro h d hd
    have hh := h d (MvPolynomial.mem_support_iff.mpr hd)
    simpa [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul] using hh
  · intro h d hd
    have hh := h (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul] using hh

/-- The squared radius is homogeneous of degree two. -/
theorem radiusSquaredPolynomial_isHomogeneous :
    radiusSquaredPolynomial.IsHomogeneous 2 := by
  unfold radiusSquaredPolynomial
  exact MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ =>
    MvPolynomial.isHomogeneous_X_pow i 2

/-- Applying the polynomial Laplacian lowers the homogeneous degree by two. -/
theorem polynomialLaplacian_isHomogeneous {l : ℕ} {P : Polynomial4}
    (h : P.IsHomogeneous l) : (polynomialLaplacian P).IsHomogeneous (l - 2) := by
  unfold polynomialLaplacian
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  rw [show l - 2 = l - 1 - 1 by omega]
  exact (h.pderiv (i := i)).pderiv

/-- A homogeneous polynomial of degree zero has zero partial derivatives. -/
theorem pderiv_eq_zero_of_isHomogeneous_zero {P : Polynomial4}
    (h : P.IsHomogeneous 0) (i : Fin 4) : MvPolynomial.pderiv i P = 0 := by
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  rw [h, MvPolynomial.pderiv_C]

/-- Homogeneous polynomials of degree less than two are harmonic. -/
theorem polynomialLaplacian_eq_zero_of_degree_lt_two {l : ℕ} {P : Polynomial4}
    (h : P.IsHomogeneous l) (hl : l < 2) : polynomialLaplacian P = 0 := by
  unfold polynomialLaplacian
  apply Finset.sum_eq_zero
  intro i _
  have hh := h.pderiv (i := i)
  rw [show l - 1 = 0 by omega] at hh
  exact pderiv_eq_zero_of_isHomogeneous_zero hh i

/-- An iterated Laplacian has its corresponding reduced homogeneous degree. -/
theorem polynomialLaplacian_iterate_isHomogeneous {l : ℕ} {P : Polynomial4}
    (j : ℕ) (h : P.IsHomogeneous l) :
    ((polynomialLaplacian^[j]) P).IsHomogeneous (l - 2 * j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hh := polynomialLaplacian_isHomogeneous ih
      rwa [show l - 2 * j - 2 = l - 2 * (j + 1) by omega] at hh

/-- An iterated Laplacian vanishes when its order exceeds the homogeneous degree. -/
theorem polynomialLaplacian_iterate_eq_zero {l : ℕ} {P : Polynomial4}
    (h : P.IsHomogeneous l) (j : ℕ) :
    l < 2 * j → (polynomialLaplacian^[j]) P = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply']
      by_cases hl : l < 2 * j
      · rw [ih hl]
        simp [polynomialLaplacian]
      · apply polynomialLaplacian_eq_zero_of_degree_lt_two
          (polynomialLaplacian_iterate_isHomogeneous j h)
        omega

/-- Partial differentiation of the squared radius. -/
theorem pderiv_radiusSquaredPolynomial (i : Fin 4) :
    MvPolynomial.pderiv i radiusSquaredPolynomial =
      MvPolynomial.C (2 : ℝ) * MvPolynomial.X i := by
  classical
  unfold radiusSquaredPolynomial
  rw [map_sum, Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
    norm_num [map_ofNat]
  · intro j _ hji
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hji, mul_zero]
  · simp

/-- The product rule for a squared radius times a polynomial in four dimensions. -/
theorem polynomialLaplacian_radius_mul (P : Polynomial4) :
    polynomialLaplacian (radiusSquaredPolynomial * P) =
      radiusSquaredPolynomial * polynomialLaplacian P +
        4 * polynomialEuler P + 8 * P := by
  classical
  calc
    _ = ∑ i : Fin 4, (radiusSquaredPolynomial *
        MvPolynomial.pderiv i (MvPolynomial.pderiv i P) +
        4 * (MvPolynomial.X i * MvPolynomial.pderiv i P) + 2 * P) := by
      unfold polynomialLaplacian
      apply Finset.sum_congr rfl
      intro i _
      simp only [MvPolynomial.pderiv_mul, map_add, pderiv_radiusSquaredPolynomial,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self]
      norm_num [map_ofNat]; ring
    _ = _ := by
      simp only [polynomialLaplacian, polynomialEuler, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num; ring

/-- The product rule for positive powers of the squared radius. -/
theorem polynomialLaplacian_radius_pow_succ (d j : ℕ) (P : Polynomial4)
    (hP : P.IsHomogeneous d) :
    polynomialLaplacian (radiusSquaredPolynomial ^ (j + 1) * P) =
      radiusSquaredPolynomial ^ (j + 1) * polynomialLaplacian P +
        MvPolynomial.C (4 * ((j : ℝ) + 1) * ((d : ℝ) + j + 2)) *
          radiusSquaredPolynomial ^ j * P := by
  induction j with
  | zero =>
      simp only [Nat.cast_zero, zero_add, add_zero, pow_zero, pow_one, mul_one]
      rw [polynomialLaplacian_radius_mul, homogeneous_euler d P
        ((isHomogeneousDegree_iff d P).mpr hP)]
      norm_num [map_add, map_mul, map_ofNat]; ring
  | succ j ih =>
      have hh : (radiusSquaredPolynomial ^ (j + 1) * P).IsHomogeneous
          (2 * (j + 1) + d) := (radiusSquaredPolynomial_isHomogeneous.pow _).mul hP
      have he := homogeneous_euler _ _
        ((isHomogeneousDegree_iff _ _).mpr hh)
      have hp : radiusSquaredPolynomial ^ (j + 1 + 1) * P =
          radiusSquaredPolynomial * (radiusSquaredPolynomial ^ (j + 1) * P) := by
        rw [pow_succ]
        ring
      rw [hp, polynomialLaplacian_radius_mul, ih, he]
      push_cast
      norm_num [map_add, map_mul, map_ofNat, pow_succ]; ring

/-- The Laplacian of a radius power times an iterated polynomial Laplacian. -/
theorem radius_laplacian_identity (l j : ℕ) (P : Polynomial4)
    (hP : IsHomogeneousDegree l P) :
    polynomialLaplacian
        (radiusSquaredPolynomial ^ j * (polynomialLaplacian^[j]) P) =
      radiusSquaredPolynomial ^ j * (polynomialLaplacian^[j + 1]) P +
        MvPolynomial.C (4 * (j : ℝ) * ((l : ℝ) - j + 1)) *
          radiusSquaredPolynomial ^ (j - 1) * (polynomialLaplacian^[j]) P := by
  have h := (isHomogeneousDegree_iff l P).mp hP
  cases j with
  | zero => simp
  | succ j =>
      by_cases hj : 2 * (j + 1) ≤ l
      · let Q := (polynomialLaplacian^[j + 1]) P
        have hQ : Q.IsHomogeneous (l - 2 * (j + 1)) :=
          polynomialLaplacian_iterate_isHomogeneous (j + 1) h
        have hnext : (polynomialLaplacian^[j + 1 + 1]) P =
            polynomialLaplacian Q :=
          Function.iterate_succ_apply' polynomialLaplacian (j + 1) P
        rw [hnext]
        change polynomialLaplacian (radiusSquaredPolynomial ^ (j + 1) * Q) = _
        rw [polynomialLaplacian_radius_pow_succ _ _ Q hQ]
        have hc : 4 * ((j : ℝ) + 1) *
            (((l - 2 * (j + 1) : ℕ) : ℝ) + j + 2) =
            4 * ((j + 1 : ℕ) : ℝ) * ((l : ℝ) - ((j + 1 : ℕ) : ℝ) + 1) := by
          rw [Nat.cast_sub hj]
          push_cast
          ring
        rw [hc]
        rfl
      · have hz := polynomialLaplacian_iterate_eq_zero h (j + 1) (by omega)
        have hz' := polynomialLaplacian_iterate_eq_zero h (j + 1 + 1) (by omega)
        simp [hz, hz', polynomialLaplacian]

/-- The coefficients cancelling successive Laplacian terms. -/
def harmonicCoefficient (l : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => -harmonicCoefficient l j / (4 * ((j : ℝ) + 1) * ((l : ℝ) - j))

/-- The explicit highest-degree harmonic projection of a homogeneous polynomial. -/
def harmonicPolynomialPart (l : ℕ) (P : Polynomial4) : Polynomial4 :=
  ∑ j ∈ Finset.range (l / 2 + 1),
    MvPolynomial.C (harmonicCoefficient l j) *
      radiusSquaredPolynomial ^ j * (polynomialLaplacian^[j]) P

/-- The polynomial Laplacian commutes with finite sums. -/
theorem polynomialLaplacian_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Polynomial4) :
    polynomialLaplacian (∑ i ∈ s, f i) = ∑ i ∈ s, polynomialLaplacian (f i) := by
  classical
  unfold polynomialLaplacian
  simp only [map_sum]
  exact Finset.sum_comm

/-- The polynomial Laplacian commutes with multiplication by constants. -/
theorem polynomialLaplacian_C_mul (c : ℝ) (P : Polynomial4) :
    polynomialLaplacian (MvPolynomial.C c * P) =
      MvPolynomial.C c * polynomialLaplacian P := by
  unfold polynomialLaplacian
  simp only [MvPolynomial.pderiv_C_mul, Finset.mul_sum]

/-- The explicit highest-degree projection is homogeneous and harmonic. -/
theorem harmonicPolynomialPart_harmonic (l : ℕ) (P : Polynomial4)
    (hP : IsHomogeneousDegree l P) :
    IsHarmonicDegree l (harmonicPolynomialPart l P) := by
  classical
  have h := (isHomogeneousDegree_iff l P).mp hP
  constructor
  · apply (isHomogeneousDegree_iff _ _).mpr
    unfold harmonicPolynomialPart
    apply MvPolynomial.IsHomogeneous.sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hh := (radiusSquaredPolynomial_isHomogeneous.pow j).mul
      (polynomialLaplacian_iterate_isHomogeneous j h)
    have hh' := hh.C_mul (harmonicCoefficient l j)
    rw [show 2 * j + (l - 2 * j) = l by omega] at hh'
    simpa only [mul_assoc] using hh'
  · let m := l / 2
    let A : ℕ → Polynomial4 := fun j =>
      MvPolynomial.C (harmonicCoefficient l j) *
        radiusSquaredPolynomial ^ j * (polynomialLaplacian^[j + 1]) P
    let B : ℕ → Polynomial4 := fun j =>
      MvPolynomial.C (harmonicCoefficient l j *
          (4 * (j : ℝ) * ((l : ℝ) - j + 1))) *
        radiusSquaredPolynomial ^ (j - 1) * (polynomialLaplacian^[j]) P
    have hterm (j : ℕ) :
        polynomialLaplacian (MvPolynomial.C (harmonicCoefficient l j) *
          radiusSquaredPolynomial ^ j * (polynomialLaplacian^[j]) P) = A j + B j := by
      rw [mul_assoc, polynomialLaplacian_C_mul, radius_laplacian_identity l j P hP,
        mul_add]
      simp only [A, B, map_mul, mul_assoc]
    have hB0 : B 0 = 0 := by simp [B]
    have hB (j : ℕ) (hj : j ∈ Finset.range m) : B (j + 1) = -A j := by
      have hj' := Finset.mem_range.mp hj
      have hjl : j < l := by dsimp [m] at hj'; omega
      have hp : 0 < (l : ℝ) - (j : ℝ) :=
        sub_pos.mpr (by exact_mod_cast hjl)
      have hq : 0 < (j : ℝ) + 1 := by positivity
      have hc : harmonicCoefficient l (j + 1) *
          (4 * ((j + 1 : ℕ) : ℝ) * ((l : ℝ) - ((j + 1 : ℕ) : ℝ) + 1)) =
          -harmonicCoefficient l j := by
        simp only [harmonicCoefficient, Nat.cast_succ]
        field_simp [hp.ne', hq.ne']; ring
      dsimp only [A, B]
      rw [hc, map_neg]
      simp only [Nat.add_sub_cancel, neg_mul]
    have hAm : A m = 0 := by
      have hz := polynomialLaplacian_iterate_eq_zero h (m + 1)
        (by dsimp [m]; omega)
      dsimp only [A]
      rw [hz, mul_zero]
    change polynomialLaplacian (∑ j ∈ Finset.range (m + 1),
      MvPolynomial.C (harmonicCoefficient l j) * radiusSquaredPolynomial ^ j *
        (polynomialLaplacian^[j]) P) = 0
    rw [polynomialLaplacian_finsetSum]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ A m, Finset.sum_range_succ' B m,
      hB0, add_zero, hAm, add_zero]
    have hsum : (∑ j ∈ Finset.range m, B (j + 1)) =
        -(∑ j ∈ Finset.range m, A j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hB
    rw [hsum, add_neg_cancel]

/-- Removing the harmonic part leaves a squared-radius multiple of lower degree. -/
theorem homogeneous_harmonic_remainder (l : ℕ) (P : Polynomial4)
    (hP : IsHomogeneousDegree l P) :
    ∃ R : Polynomial4, IsHomogeneousDegree (l - 2) R ∧
      P - harmonicPolynomialPart l P = radiusSquaredPolynomial * R := by
  classical
  have h := (isHomogeneousDegree_iff l P).mp hP
  let F : ℕ → Polynomial4 := fun j =>
    MvPolynomial.C (harmonicCoefficient l (j + 1)) *
      radiusSquaredPolynomial ^ j * (polynomialLaplacian^[j + 1]) P
  refine ⟨-(∑ j ∈ Finset.range (l / 2), F j), ?_, ?_⟩
  · apply (isHomogeneousDegree_iff _ _).mpr
    apply MvPolynomial.IsHomogeneous.neg
    apply MvPolynomial.IsHomogeneous.sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hh := (radiusSquaredPolynomial_isHomogeneous.pow j).mul
      (polynomialLaplacian_iterate_isHomogeneous (j + 1) h)
    have hh' := hh.C_mul (harmonicCoefficient l (j + 1))
    rw [show 2 * j + (l - 2 * (j + 1)) = l - 2 by omega] at hh'
    simpa only [F, mul_assoc] using hh'
  · unfold harmonicPolynomialPart
    rw [Finset.sum_range_succ']
    have hzero : MvPolynomial.C (harmonicCoefficient l 0) *
        radiusSquaredPolynomial ^ 0 * (polynomialLaplacian^[0]) P = P := by
      simp [harmonicCoefficient]
    rw [hzero, mul_neg, Finset.mul_sum]
    have he : (∑ j ∈ Finset.range (l / 2), MvPolynomial.C
        (harmonicCoefficient l (j + 1)) * radiusSquaredPolynomial ^ (j + 1) *
          (polynomialLaplacian^[j + 1]) P) =
        ∑ j ∈ Finset.range (l / 2), radiusSquaredPolynomial * F j := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [F, pow_succ]
      ring
    rw [he]
    ring

/-- The zero polynomial is harmonic and homogeneous of every degree. -/
theorem isHarmonicDegree_zero (l : ℕ) : IsHarmonicDegree l 0 :=
  ⟨(isHomogeneousDegree_iff _ _).mpr (MvPolynomial.isHomogeneous_zero (Fin 4) ℝ l),
    by simp [polynomialLaplacian]⟩

/-- Adding harmonic polynomials of one degree preserves their degree and harmonicity. -/
theorem isHarmonicDegree_add {l : ℕ} {P Q : Polynomial4}
    (hP : IsHarmonicDegree l P) (hQ : IsHarmonicDegree l Q) :
    IsHarmonicDegree l (P + Q) := by
  constructor
  · exact (isHomogeneousDegree_iff _ _).mpr
      (((isHomogeneousDegree_iff _ _).mp hP.1).add
        ((isHomogeneousDegree_iff _ _).mp hQ.1))
  · have he : polynomialLaplacian (P + Q) =
        polynomialLaplacian P + polynomialLaplacian Q := by
      unfold polynomialLaplacian
      simp only [map_add, Finset.sum_add_distrib]
    rw [he, hP.2, hQ.2, add_zero]

/-- Summing harmonic polynomials of a fixed degree preserves harmonicity and degree. -/
theorem isHarmonicDegree_finsetSum {ι : Type*} (l : ℕ) (s : Finset ι)
    (H : ι → Polynomial4) (hH : ∀ i ∈ s, IsHarmonicDegree l (H i)) :
    IsHarmonicDegree l (∑ i ∈ s, H i) := by
  constructor
  · apply (isHomogeneousDegree_iff _ _).mpr
    exact MvPolynomial.IsHomogeneous.sum s H l
      (fun i hi => (isHomogeneousDegree_iff _ _).mp (hH i hi).1)
  · rw [polynomialLaplacian_finsetSum]
    exact Finset.sum_eq_zero (fun i hi => (hH i hi).2)

/-- The squared-radius polynomial restricts to one on the unit sphere. -/
theorem spherePolynomial_radiusSquared (ω : Sphere3) :
    spherePolynomial radiusSquaredPolynomial ω = 1 := by
  unfold spherePolynomial polynomialValue radiusSquaredPolynomial
  simp only [map_sum, map_pow, MvPolynomial.eval_X]
  rw [← EuclideanSpace.real_norm_sq_eq, criticalCore_sphere_norm, one_pow]

/-- Restricting a finite polynomial sum to the sphere commutes with the sum. -/
theorem spherePolynomial_finsetSum {ι : Type*} (s : Finset ι)
    (H : ι → Polynomial4) (ω : Sphere3) :
    spherePolynomial (∑ i ∈ s, H i) ω = ∑ i ∈ s, spherePolynomial (H i) ω := by
  simp only [spherePolynomial, polynomialValue, map_sum]

/-- A polynomial placed at its own degree gives a single nonzero harmonic summand. -/
theorem spherePolynomial_sum_ite_degree (N l : ℕ) (hl : l ≤ N)
    (P : Polynomial4) (ω : Sphere3) :
    (∑ i : Fin (N + 1), spherePolynomial (if i.val = l then P else 0) ω) =
      spherePolynomial P ω := by
  classical
  let k : Fin (N + 1) := ⟨l, by omega⟩
  rw [Finset.sum_eq_single k]
  · simp [k]
  · intro i _ hi
    have hne : i.val ≠ l := fun h => hi (Fin.ext h)
    simp [hne, spherePolynomial, polynomialValue]
  · simp

/-- A homogeneous restriction decomposes into harmonic degrees up to any upper degree bound. -/
theorem homogeneous_spherePolynomial_decomposition (N l : ℕ) (hl : l ≤ N)
    (P : Polynomial4) (hP : IsHomogeneousDegree l P) :
    ∃ H : Fin (N + 1) → Polynomial4,
      (∀ i, IsHarmonicDegree i.val (H i)) ∧
        ∀ ω : Sphere3, spherePolynomial P ω = ∑ i, spherePolynomial (H i) ω := by
  classical
  induction l using Nat.strong_induction_on generalizing P with
  | h l ih =>
    by_cases hsmall : l < 2
    · let H : Fin (N + 1) → Polynomial4 := fun i => if i.val = l then P else 0
      refine ⟨H, ?_, ?_⟩
      · intro i
        by_cases hi : i.val = l
        · simp only [H, if_pos hi, hi]
          exact ⟨hP, polynomialLaplacian_eq_zero_of_degree_lt_two
            ((isHomogeneousDegree_iff _ _).mp hP) hsmall⟩
        · simp only [H, if_neg hi]
          exact isHarmonicDegree_zero _
      · intro ω
        exact (spherePolynomial_sum_ite_degree N l hl P ω).symm
    · obtain ⟨R, hR, he⟩ := homogeneous_harmonic_remainder l P hP
      obtain ⟨H, hH, hsum⟩ := ih (l - 2) (by omega) (by omega) R hR
      let A := harmonicPolynomialPart l P
      have hA : IsHarmonicDegree l A := harmonicPolynomialPart_harmonic l P hP
      let J : Fin (N + 1) → Polynomial4 := fun i =>
        H i + if i.val = l then A else 0
      refine ⟨J, ?_, ?_⟩
      · intro i
        apply isHarmonicDegree_add (hH i)
        by_cases hi : i.val = l
        · simp only [hi]
          exact hA
        · simp only [if_neg hi]
          exact isHarmonicDegree_zero _
      · intro ω
        have hP' : P = A + radiusSquaredPolynomial * R := by
          dsimp [A]
          rw [← he]
          ring
        have hres : spherePolynomial P ω = spherePolynomial A ω + spherePolynomial R ω := by
          rw [hP']
          have hrad := spherePolynomial_radiusSquared ω
          change MvPolynomial.eval (fun i => (ω : E4) i) radiusSquaredPolynomial = 1 at hrad
          simp only [spherePolynomial, polynomialValue, map_add, map_mul, hrad, one_mul]
        calc
          spherePolynomial P ω = spherePolynomial A ω + spherePolynomial R ω := hres
          _ = (∑ i : Fin (N + 1),
              spherePolynomial (if i.val = l then A else 0) ω) +
              ∑ i : Fin (N + 1), spherePolynomial (H i) ω := by
            rw [spherePolynomial_sum_ite_degree N l hl A ω, ← hsum ω]
          _ = ∑ i, spherePolynomial (J i) ω := by
            simp only [J, spherePolynomial, polynomialValue, map_add, Finset.sum_add_distrib]
            exact add_comm _ _

/-- Every polynomial restriction is a finite sum of homogeneous harmonic restrictions. -/
theorem spherePolynomial_decomposition (P : Polynomial4) :
    ∃ N : ℕ, ∃ H : Fin (N + 1) → Polynomial4,
      (∀ i, IsHarmonicDegree i.val (H i)) ∧
        ∀ ω : Sphere3, spherePolynomial P ω = ∑ i, spherePolynomial (H i) ω := by
  classical
  let N := P.totalDegree
  let U : Fin (N + 1) → Polynomial4 := fun i => MvPolynomial.homogeneousComponent i.val P
  have hU (i : Fin (N + 1)) : IsHomogeneousDegree i.val (U i) :=
    (isHomogeneousDegree_iff _ _).mpr (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
  have h (i : Fin (N + 1)) : ∃ H : Fin (N + 1) → Polynomial4,
      (∀ j, IsHarmonicDegree j.val (H j)) ∧
        ∀ ω : Sphere3, spherePolynomial (U i) ω = ∑ j, spherePolynomial (H j) ω :=
    homogeneous_spherePolynomial_decomposition N i.val (by omega) (U i) (hU i)
  choose H hH he using h
  refine ⟨N, fun j => ∑ i, H i j, ?_, ?_⟩
  · intro j
    exact isHarmonicDegree_finsetSum j.val Finset.univ (fun i => H i j)
      (fun i _ => hH i j)
  · intro ω
    have hP : (∑ i : Fin (N + 1), U i) = P := by
      change (∑ i : Fin (P.totalDegree + 1), MvPolynomial.homogeneousComponent i.val P) = P
      rw [Fin.sum_univ_eq_sum_range
        (fun n : ℕ => MvPolynomial.homogeneousComponent n P) (P.totalDegree + 1)]
      exact MvPolynomial.sum_homogeneousComponent P
    calc
      spherePolynomial P ω = ∑ i, spherePolynomial (U i) ω := by
        rw [← spherePolynomial_finsetSum, hP]
      _ = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), spherePolynomial (H i j) ω := by
        simp_rw [he]
      _ = ∑ j : Fin (N + 1), ∑ i : Fin (N + 1), spherePolynomial (H i j) ω :=
        Finset.sum_comm
      _ = _ := by simp_rw [spherePolynomial_finsetSum]

/-- A polynomial has at most polynomial growth in the Euclidean norm. -/
theorem polynomial_growth (P : Polynomial4) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
      ∀ x : E4, |polynomialValue P x| ≤ C * (1 + ‖x‖) ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      refine ⟨|a| + 1, by positivity, 0, ?_⟩
      intro x
      simp [polynomialValue]
  | add P Q hP hQ =>
      obtain ⟨C, hC, d, hd⟩ := hP
      obtain ⟨D, hD, e, he⟩ := hQ
      refine ⟨C + D, add_pos hC hD, d + e, ?_⟩
      intro x
      have hb : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
      have hpd : (1 + ‖x‖) ^ d ≤ (1 + ‖x‖) ^ (d + e) :=
        pow_le_pow_right₀ hb (by omega)
      have hpe : (1 + ‖x‖) ^ e ≤ (1 + ‖x‖) ^ (d + e) :=
        pow_le_pow_right₀ hb (by omega)
      have h₁ := (hd x).trans (mul_le_mul_of_nonneg_left hpd hC.le)
      have h₂ := (he x).trans (mul_le_mul_of_nonneg_left hpe hD.le)
      simp only [polynomialValue, map_add] at h₁ h₂ ⊢
      calc
        _ ≤ |MvPolynomial.eval (fun i => x i) P| +
            |MvPolynomial.eval (fun i => x i) Q| := abs_add_le _ _
        _ ≤ _ := by linarith only [h₁, h₂]
  | mul_X P i hP =>
      obtain ⟨C, hC, d, hd⟩ := hP
      refine ⟨C, hC, d + 1, ?_⟩
      intro x
      have hi : |x i| ≤ 1 + ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le x i).trans (by linarith)
      simp only [polynomialValue, map_mul, MvPolynomial.eval_X, abs_mul]
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul (hd x) hi (abs_nonneg _) (by positivity)

/-- Polynomial products are integrable against the Gaussian density. -/
theorem gaussian_polynomial_integrable (P Q : Polynomial4) :
    Integrable
      (fun x : E4 => polynomialValue P x * polynomialValue Q x *
        Real.exp (-‖x‖ ^ 2)) := by
  have hc (R : Polynomial4) : Continuous (polynomialValue R) := by
    induction R using MvPolynomial.induction_on with
    | C a =>
        change Continuous (fun x : E4 => MvPolynomial.eval (fun i => x i) (MvPolynomial.C a))
        simp only [MvPolynomial.eval_C]
        exact continuous_const
    | add R S hR hS =>
        change Continuous (fun x : E4 => MvPolynomial.eval (fun i => x i) (R + S))
        simp only [map_add]
        exact hR.add hS
    | mul_X R i hR =>
        have hi : Continuous (fun x : E4 => x i) :=
          (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous
        change Continuous (fun x : E4 => MvPolynomial.eval (fun j => x j)
          (R * MvPolynomial.X i))
        simp only [map_mul, MvPolynomial.eval_X]
        exact hR.mul hi
  have hi (n : ℕ) :
      Integrable (fun x : E4 => ‖x‖ ^ n * Real.exp (-‖x‖ ^ 2)) := by
    apply (MeasureTheory.integrable_fun_norm_addHaar (volume : Measure E4)
      (f := fun t : ℝ => t ^ n * Real.exp (-t ^ 2))).2
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
    have hn : (-1 : ℝ) < ((3 + n : ℕ) : ℝ) :=
      lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)
    simpa only [Real.rpow_natCast, neg_mul, one_mul, pow_add, mul_assoc] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) (s := ((3 + n : ℕ) : ℝ))
        zero_lt_one hn)
  obtain ⟨C, hC, d, hd⟩ := polynomial_growth (P * Q)
  have hmaj := ((hi 0).add (hi d)).const_mul (C * (2 : ℝ) ^ d)
  have hf : Continuous (fun x : E4 => polynomialValue P x * polynomialValue Q x *
      Real.exp (-‖x‖ ^ 2)) :=
    ((hc P).mul (hc Q)).mul (by fun_prop)
  refine hmaj.mono' hf.aestronglyMeasurable ?_
  filter_upwards [] with x
  change ‖polynomialValue P x * polynomialValue Q x * Real.exp (-‖x‖ ^ 2)‖ ≤
    (C * (2 : ℝ) ^ d) * (‖x‖ ^ 0 * Real.exp (-‖x‖ ^ 2) +
      ‖x‖ ^ d * Real.exp (-‖x‖ ^ 2))
  have hprod : |polynomialValue P x * polynomialValue Q x| ≤ C * (1 + ‖x‖) ^ d := by
    simpa only [polynomialValue, map_mul] using hd x
  have hp : (1 + ‖x‖) ^ d ≤ (2 : ℝ) ^ d * (1 + ‖x‖ ^ d) := by
    rcases le_total ‖x‖ 1 with h | h
    · calc
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity)
          (by linarith : 1 + ‖x‖ ≤ 2) d
        _ = (2 : ℝ) ^ d * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (pow_nonneg (norm_nonneg x) d)) (by positivity)
    · calc
        _ ≤ (2 * ‖x‖) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        _ = (2 : ℝ) ^ d * ‖x‖ ^ d := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ (C * (1 + ‖x‖) ^ d) * Real.exp (-‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ ≤ (C * ((2 : ℝ) ^ d * (1 + ‖x‖ ^ d))) * Real.exp (-‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) (Real.exp_pos _).le
    _ = _ := by rw [pow_zero]; ring

/-- Evaluation of a polynomial differentiates in a coordinate direction by partial derivation. -/
theorem polynomialValue_hasLineDerivAt (P : Polynomial4) (x : E4) (i : Fin 4) :
    HasLineDerivAt ℝ (polynomialValue P) (polynomialValue (MvPolynomial.pderiv i P) x)
      x (EuclideanSpace.single i (1 : ℝ)) := by
  let v : E4 := EuclideanSpace.single i (1 : ℝ)
  change HasDerivAt (fun t : ℝ => polynomialValue P (x + t • v))
    (polynomialValue (MvPolynomial.pderiv i P) x) 0
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hc (j : Fin 4) : HasDerivAt
      (fun t : ℝ => polynomialValue (MvPolynomial.X j) (x + t • v))
      (polynomialValue (MvPolynomial.pderiv i (MvPolynomial.X j)) x) 0 := by
    have hj : HasDerivAt (fun t : ℝ => (x + t • v) j) (v j) 0 :=
      (EuclideanSpace.proj j : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    by_cases h : j = i
    · subst j
      rw [MvPolynomial.pderiv_X_self]
      simpa [polynomialValue, v, PiLp.single_apply] using hj
    · rw [MvPolynomial.pderiv_X_of_ne h]
      simpa [polynomialValue, v, PiLp.single_apply, h, Ne.symm h] using hj
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [polynomialValue, MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero]
      exact hasDerivAt_const (0 : ℝ) a
  | add R S hR hS =>
      simpa only [polynomialValue, map_add] using hR.fun_add hS
  | mul_X R j hR =>
      have h := hR.fun_mul (hc j)
      simp only [zero_smul, add_zero] at h
      simpa only [polynomialValue, MvPolynomial.pderiv_mul, map_add, map_mul] using h

/-- The partial derivative of a polynomial times the Gaussian is again Gaussian-weighted. -/
theorem gaussian_polynomial_hasLineDerivAt (P : Polynomial4) (x : E4) (i : Fin 4) :
    HasLineDerivAt ℝ (fun y : E4 => polynomialValue P y * Real.exp (-‖y‖ ^ 2))
      (polynomialValue (MvPolynomial.pderiv i P -
        MvPolynomial.C (2 : ℝ) * MvPolynomial.X i * P) x * Real.exp (-‖x‖ ^ 2))
      x (EuclideanSpace.single i (1 : ℝ)) := by
  let v : E4 := EuclideanSpace.single i (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hzero : x = x + (0 : ℝ) • v := by simp
  have hn : HasDerivAt (fun t : ℝ => ‖x + t • v‖ ^ 2) (2 * x i) 0 := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline hzero
    have hi : inner ℝ x v = x i := by
      unfold v
      rw [EuclideanSpace.inner_single_right]
      simp
    have heq : ((2 : ℕ) • innerSL ℝ x) v = 2 * x i := by
      rw [two_smul, add_apply, innerSL_apply_apply, hi, two_mul]
    exact h.congr_deriv heq
  have hp : HasDerivAt (fun t : ℝ => polynomialValue P (x + t • v))
      (polynomialValue (MvPolynomial.pderiv i P) x) 0 :=
    polynomialValue_hasLineDerivAt P x i
  have hn' : HasDerivAt (fun t : ℝ => -‖x + t • v‖ ^ 2) (-(2 * x i)) 0 :=
    hn.fun_neg
  have h := hp.fun_mul hn'.exp
  simp only [zero_smul, add_zero] at h
  change HasDerivAt
    (fun t : ℝ => polynomialValue P (x + t • v) * Real.exp (-‖x + t • v‖ ^ 2))
    _ 0
  apply h.congr_deriv
  simp only [polynomialValue, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  ring

/-- Integration by parts for a single Gaussian-weighted polynomial coordinate. -/
theorem gaussian_polynomial_coordinate_energy (P Q : Polynomial4) (i : Fin 4) :
    (∫ x : E4, polynomialValue (MvPolynomial.C (2 : ℝ) * MvPolynomial.X i *
        MvPolynomial.pderiv i P - MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) x *
        polynomialValue Q x * Real.exp (-‖x‖ ^ 2)) =
      ∫ x : E4, polynomialValue (MvPolynomial.pderiv i P) x *
        polynomialValue (MvPolynomial.pderiv i Q) x * Real.exp (-‖x‖ ^ 2) := by
  let R := MvPolynomial.pderiv i P
  let D := MvPolynomial.pderiv i R - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i * R
  let f : E4 → ℝ := polynomialValue Q
  let g : E4 → ℝ := fun x => polynomialValue R x * Real.exp (-‖x‖ ^ 2)
  let f' : E4 → ℝ := polynomialValue (MvPolynomial.pderiv i Q)
  let g' : E4 → ℝ := fun x => polynomialValue D x * Real.exp (-‖x‖ ^ 2)
  have hf'g : Integrable (fun x => f' x * g x) := by
    simpa only [f', g, mul_assoc] using
      gaussian_polynomial_integrable (MvPolynomial.pderiv i Q) R
  have hfg' : Integrable (fun x => f x * g' x) := by
    simpa only [f, g', mul_assoc] using gaussian_polynomial_integrable Q D
  have hfg : Integrable (fun x => f x * g x) := by
    simpa only [f, g, mul_assoc] using gaussian_polynomial_integrable Q R
  have h : (∫ x, f x * g' x) = -(∫ x, f' x * g x) :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure E4)) (v := EuclideanSpace.single i (1 : ℝ))
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := f) (f' := f') (g := g) (g' := g')
      hf'g hfg' hfg (fun x _ => polynomialValue_hasLineDerivAt Q x i)
      (fun x _ => gaussian_polynomial_hasLineDerivAt R x i)
  have he : (fun x : E4 => polynomialValue
      (MvPolynomial.C (2 : ℝ) * MvPolynomial.X i * R - MvPolynomial.pderiv i R) x *
        polynomialValue Q x * Real.exp (-‖x‖ ^ 2)) = fun x => -(f x * g' x) := by
    funext x
    simp only [f, g', D, polynomialValue, map_sub, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  change (∫ x : E4, polynomialValue
      (MvPolynomial.C (2 : ℝ) * MvPolynomial.X i * R - MvPolynomial.pderiv i R) x *
        polynomialValue Q x * Real.exp (-‖x‖ ^ 2)) = _
  rw [he, integral_neg, h, neg_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  dsimp only [f', g, R]
  ring

/-- Gaussian integration by parts identifies the polynomial energy pairing. -/
theorem gaussian_polynomial_energy (P Q : Polynomial4) :
    (∫ x : E4,
      polynomialValue (-polynomialLaplacian P + 2 • polynomialEuler P) x *
        polynomialValue Q x * Real.exp (-‖x‖ ^ 2)) =
      ∫ x : E4,
        (∑ i : Fin 4, polynomialValue (MvPolynomial.pderiv i P) x *
          polynomialValue (MvPolynomial.pderiv i Q) x) * Real.exp (-‖x‖ ^ 2) := by
  let S : Fin 4 → Polynomial4 := fun i => MvPolynomial.C (2 : ℝ) *
    MvPolynomial.X i * MvPolynomial.pderiv i P -
      MvPolynomial.pderiv i (MvPolynomial.pderiv i P)
  have hval (x : E4) : polynomialValue (-polynomialLaplacian P + 2 • polynomialEuler P) x =
      ∑ i, polynomialValue (S i) x := by
    calc
      _ = -(∑ i : Fin 4, polynomialValue (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) x) +
          2 * (∑ i : Fin 4, x i * polynomialValue (MvPolynomial.pderiv i P) x) := by
        simp only [polynomialLaplacian, polynomialEuler, two_smul, polynomialValue,
          map_add, map_neg, map_sum, map_mul, MvPolynomial.eval_X]
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        simp only [S, polynomialValue, map_sub, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, Finset.sum_sub_distrib, ← mul_assoc]
        ring
  calc
    _ = ∫ x : E4, ∑ i : Fin 4,
        polynomialValue (S i) x * polynomialValue Q x * Real.exp (-‖x‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hval x, Finset.sum_mul, Finset.sum_mul]
    _ = ∑ i : Fin 4, ∫ x : E4,
        polynomialValue (S i) x * polynomialValue Q x * Real.exp (-‖x‖ ^ 2) :=
      integral_finsetSum _ (fun i _ => gaussian_polynomial_integrable (S i) Q)
    _ = ∑ i : Fin 4, ∫ x : E4,
        polynomialValue (MvPolynomial.pderiv i P) x *
          polynomialValue (MvPolynomial.pderiv i Q) x * Real.exp (-‖x‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact gaussian_polynomial_coordinate_energy P Q i
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => gaussian_polynomial_integrable
        (MvPolynomial.pderiv i P) (MvPolynomial.pderiv i Q))]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Finset.sum_mul]

/-- Coordinate integration by parts makes the Gaussian polynomial operator symmetric. -/
theorem gaussian_polynomial_symmetry (P Q : Polynomial4) :
    (∫ x : E4,
      polynomialValue (-polynomialLaplacian P + 2 • polynomialEuler P) x *
        polynomialValue Q x * Real.exp (-‖x‖ ^ 2)) =
      ∫ x : E4,
        polynomialValue P x *
          polynomialValue (-polynomialLaplacian Q + 2 • polynomialEuler Q) x *
            Real.exp (-‖x‖ ^ 2) := by
  rw [gaussian_polynomial_energy P Q]
  calc
    _ = ∫ x : E4, (∑ i : Fin 4, polynomialValue (MvPolynomial.pderiv i Q) x *
        polynomialValue (MvPolynomial.pderiv i P) x) * Real.exp (-‖x‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards [] with x
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [← gaussian_polynomial_energy Q P]
      apply integral_congr_ae
      filter_upwards [] with x
      ring


/-- Evaluating a homogeneous polynomial on a scalar multiple extracts its degree. -/
theorem polynomialValue_smul_of_homogeneous (l : ℕ) (P : Polynomial4)
    (hP : IsHomogeneousDegree l P) (r : ℝ) (x : E4) :
    polynomialValue P (r • x) = r ^ l * polynomialValue P x := by
  classical
  unfold polynomialValue
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, MvPolynomial.eval_monomial, PiLp.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have he := hP d hd
  change (∑ i ∈ d.support, d i) = l at he
  simp only [Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [he]
  ring

/-- Polar integration separates the Gaussian pairing of homogeneous polynomials. -/
theorem homogeneous_gaussian_polar (l m : ℕ) (P Q : Polynomial4)
    (hP : IsHomogeneousDegree l P) (hQ : IsHomogeneousDegree m Q) :
    (∫ x : E4, polynomialValue P x * polynomialValue Q x * Real.exp (-‖x‖ ^ 2)) =
      (∫ r in Set.Ioi (0 : ℝ), r ^ (l + m + 3) * Real.exp (-r ^ 2)) *
        ∫ ω, spherePolynomial P ω * spherePolynomial Q ω ∂sphereMeasure := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  let f : E4 → ℝ := fun x =>
    polynomialValue P x * polynomialValue Q x * Real.exp (-‖x‖ ^ 2)
  let g : Sphere3 → ℝ := fun ω => spherePolynomial P ω * spherePolynomial Q ω
  let h : Set.Ioi (0 : ℝ) → ℝ := fun r =>
    (r : ℝ) ^ (l + m) * Real.exp (-(r : ℝ) ^ 2)
  let e := homeomorphUnitSphereProd E4
  have hp : MeasurePreserving e ((volume : Measure E4).comap Subtype.val)
      (sphereMeasure.prod (Measure.volumeIoiPow 3)) := by
    simpa only [e, sphereMeasure, finrank_euclideanSpace_fin, Nat.reduceSub] using
      (volume : Measure E4).measurePreserving_homeomorphUnitSphereProd
  have hr : (∫ r, h r ∂Measure.volumeIoiPow 3) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (l + m + 3) * Real.exp (-r ^ 2) := by
    unfold Measure.volumeIoiPow
    have hm : Measurable (fun r : Set.Ioi (0 : ℝ) =>
        ENNReal.ofReal ((r : ℝ) ^ 3)) :=
      (measurable_subtype_coe.pow_const 3).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) h]
    calc
      _ = ∫ r : Set.Ioi (0 : ℝ), (r : ℝ) ^ (l + m + 3) *
          Real.exp (-(r : ℝ) ^ 2) ∂(volume.comap Subtype.val) := by
        apply integral_congr_ae
        filter_upwards [] with r
        rw [ENNReal.toReal_ofReal (pow_nonneg r.property.le _), smul_eq_mul]
        dsimp [h]
        rw [pow_add]
        ring
      _ = _ := integral_subtype_comap (μ := (volume : Measure ℝ))
        (measurableSet_Ioi (a := (0 : ℝ)))
        (fun r : ℝ => r ^ (l + m + 3) * Real.exp (-r ^ 2))
  calc
    (∫ x, f x) =
        ∫ x : ({(0 : E4)}ᶜ : Set E4), f (x : E4) ∂(volume.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,
        restrict_compl_singleton]
    _ = ∫ z, f (e.symm z : E4) ∂sphereMeasure.prod (Measure.volumeIoiPow 3) := by
      rw [← hp.integral_comp (Homeomorph.measurableEmbedding e)]
      simp
    _ = ∫ z, g z.1 * h z.2 ∂sphereMeasure.prod (Measure.volumeIoiPow 3) := by
      apply integral_congr_ae
      filter_upwards [] with z
      change f ((homeomorphUnitSphereProd E4).symm z : E4) = g z.1 * h z.2
      rw [homeomorphUnitSphereProd_symm_apply_coe]
      dsimp [f, g, h, spherePolynomial]
      rw [polynomialValue_smul_of_homogeneous l P hP,
        polynomialValue_smul_of_homogeneous m Q hQ, norm_smul, Real.norm_eq_abs,
        abs_of_pos z.2.property, criticalCore_sphere_norm, mul_one, pow_add]
      ring
    _ = (∫ ω, g ω ∂sphereMeasure) * ∫ r, h r ∂Measure.volumeIoiPow 3 :=
      integral_prod_mul g h
    _ = _ := by rw [hr, mul_comm]

/-- The radial Gaussian factor is finite and strictly positive. -/
theorem gaussian_radial_factor_pos (d : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ d * Real.exp (-r ^ 2)) (Set.Ioi 0) ∧
      0 < ∫ r in Set.Ioi (0 : ℝ), r ^ d * Real.exp (-r ^ 2) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ d * Real.exp (-r ^ 2)) (Set.Ioi 0) := by
    have hd : (-1 : ℝ) < (d : ℝ) :=
      lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg d)
    simpa only [Real.rpow_natCast, neg_mul, one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) (s := (d : ℝ)) zero_lt_one hd)
  refine ⟨hi, ?_⟩
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun r : ℝ => r ^ d * Real.exp (-r ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    positivity
  rw [integral_pos_iff_support_of_nonneg_ae hn hi]
  have hs : Set.Ioo (1 : ℝ) 2 ⊆ Function.support (fun r : ℝ => r ^ d * Real.exp (-r ^ 2)) := by
    intro r hr
    have hr' : 0 < r := zero_lt_one.trans hr.1
    exact ne_of_gt (by positivity)
  have hmeas : 0 < (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Ioo (1 : ℝ) 2) := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    have he : Set.Ioo (1 : ℝ) 2 ∩ Set.Ioi 0 = Set.Ioo 1 2 :=
      Set.inter_eq_left.mpr (fun r hr => zero_lt_one.trans hr.1)
    rw [he, Real.volume_Ioo]
    norm_num
  exact hmeas.trans_le (measure_mono hs)

/-- On a homogeneous harmonic polynomial the Gaussian operator acts by twice the degree. -/
theorem gaussian_polynomial_harmonic_value (l : ℕ) (P : Polynomial4)
    (hP : IsHarmonicDegree l P) (x : E4) :
    polynomialValue (-polynomialLaplacian P + 2 • polynomialEuler P) x =
      2 * (l : ℝ) * polynomialValue P x := by
  rw [hP.2, neg_zero, zero_add, homogeneous_euler l P hP.1]
  unfold polynomialValue
  simp only [two_smul, map_add, map_mul, MvPolynomial.eval_C]
  ring

/-- Distinct homogeneous harmonic degrees have zero Gaussian pairing. -/
theorem gaussian_harmonic_orthogonal (l m : ℕ) (P Q : Polynomial4)
    (hP : IsHarmonicDegree l P) (hQ : IsHarmonicDegree m Q) (hlm : l ≠ m) :
    (∫ x : E4, polynomialValue P x * polynomialValue Q x * Real.exp (-‖x‖ ^ 2)) = 0 := by
  let g : E4 → ℝ := fun x =>
    polynomialValue P x * polynomialValue Q x * Real.exp (-‖x‖ ^ 2)
  have hs := gaussian_polynomial_symmetry P Q
  simp_rw [gaussian_polynomial_harmonic_value l P hP,
    gaussian_polynomial_harmonic_value m Q hQ] at hs
  have hL : (fun x : E4 => 2 * (l : ℝ) * polynomialValue P x *
        polynomialValue Q x * Real.exp (-‖x‖ ^ 2)) =
      fun x => (2 * (l : ℝ)) * g x := by
    funext x
    dsimp [g]
    ring
  have hR : (fun x : E4 => polynomialValue P x *
        (2 * (m : ℝ) * polynomialValue Q x) * Real.exp (-‖x‖ ^ 2)) =
      fun x => (2 * (m : ℝ)) * g x := by
    funext x
    dsimp [g]
    ring
  rw [hL, hR, integral_const_mul, integral_const_mul] at hs
  have hne : (l : ℝ) ≠ (m : ℝ) := by exact_mod_cast hlm
  have hne' : 2 * (l : ℝ) - 2 * (m : ℝ) ≠ 0 := by
    intro hh
    apply hne
    linarith only [hh]
  have hzero : (2 * (l : ℝ) - 2 * (m : ℝ)) * (∫ x, g x) = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact hs
  exact (mul_eq_zero.mp hzero).resolve_left hne'

/-- Different homogeneous harmonic degrees are orthogonal on the sphere. -/
theorem harmonic_degrees_orthogonal (l m : ℕ) (P Q : Polynomial4)
    (hP : IsHarmonicDegree l P) (hQ : IsHarmonicDegree m Q) (hlm : l ≠ m) :
    (∫ ω, spherePolynomial P ω * spherePolynomial Q ω ∂sphereMeasure) = 0 := by
  have hz := gaussian_harmonic_orthogonal l m P Q hP hQ hlm
  rw [homogeneous_gaussian_polar l m P Q hP.1 hQ.1] at hz
  exact (mul_eq_zero.mp hz).resolve_left (gaussian_radial_factor_pos (l + m + 3)).2.ne'

/-- Polynomial restrictions are uniformly dense among continuous spherical functions. -/
theorem spherePolynomial_dense (φ : Sphere3 → ℝ) (hφ : Continuous φ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Polynomial4, ∀ ω : Sphere3, |spherePolynomial P ω - φ ω| < ε := by
  classical
  let c : Fin 4 → C(Sphere3, ℝ) := fun i =>
    ⟨fun ω => (ω : E4) i, criticalCore_sphere_coord_continuous i⟩
  let F : Polynomial4 →ₐ[ℝ] C(Sphere3, ℝ) := MvPolynomial.aeval c
  let A : Subalgebra ℝ C(Sphere3, ℝ) := F.range
  have hsep : A.SeparatesPoints := by
    intro ω ν hne
    have h : ∃ i : Fin 4, (ω : E4) i ≠ (ν : E4) i := by
      by_contra! h
      apply hne
      exact Subtype.ext (PiLp.ext h)
    obtain ⟨i, hi⟩ := h
    refine ⟨(c i : Sphere3 → ℝ), ⟨c i, ?_, rfl⟩, hi⟩
    change ∃ P : Polynomial4, F P = c i
    exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X c i⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A hsep φ hφ ε hε
  obtain ⟨P, hP⟩ := g.property
  refine ⟨P, fun ω => ?_⟩
  have he : (F P) ω = spherePolynomial P ω := by
    have hh := MvPolynomial.comp_aeval_apply (f := c)
      (ContinuousMap.evalAlgHom ℝ ℝ ω) P
    change (F P) ω = spherePolynomial P ω at hh
    exact hh
  have hP' : F P = (g : C(Sphere3, ℝ)) := hP
  have hh := hg ω
  change ‖(g : C(Sphere3, ℝ)) ω - φ ω‖ < ε at hh
  rw [← hP'] at hh
  change ‖(F P) ω - φ ω‖ < ε at hh
  rw [he, Real.norm_eq_abs] at hh
  exact hh

/-- Four-dimensional spherical coordinates away from the angular poles. -/
def polarPoint4 (r θ φ ψ : ℝ) : E4 :=
  WithLp.toLp 2 fun i : Fin 4 =>
    if i = 0 then r * Real.cos θ
    else if i = 1 then r * Real.sin θ * Real.cos φ
    else if i = 2 then r * Real.sin θ * Real.sin φ * Real.cos ψ
    else r * Real.sin θ * Real.sin φ * Real.sin ψ

/-- The derivative of polynomial evaluation along a differentiable coordinate curve. -/
theorem polynomialValue_hasDerivAt_curve (P : Polynomial4) (c : ℝ → E4)
    (v : Fin 4 → ℝ) (t : ℝ) (hc : ∀ i, HasDerivAt (fun s => c s i) (v i) t) :
    HasDerivAt (fun s => polynomialValue P (c s))
      (∑ i, polynomialValue (MvPolynomial.pderiv i P) (c t) * v i) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [polynomialValue, MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero,
        zero_mul, Finset.sum_const_zero]
      exact hasDerivAt_const t a
  | add R S hR hS =>
      simpa only [polynomialValue, map_add, add_mul, Finset.sum_add_distrib] using
        hR.fun_add hS
  | mul_X R j hR =>
      have hXsum : (∑ i : Fin 4,
          polynomialValue (MvPolynomial.pderiv i (MvPolynomial.X j)) (c t) * v i) =
            v j := by
        rw [Finset.sum_eq_single j]
        · simp [polynomialValue]
        · intro i _ hij
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
          simp [polynomialValue]
        · simp
      have hX : HasDerivAt (fun s => polynomialValue (MvPolynomial.X j) (c s))
          (∑ i : Fin 4, polynomialValue (MvPolynomial.pderiv i (MvPolynomial.X j))
            (c t) * v i) t := by
        rw [hXsum]
        simpa only [polynomialValue, MvPolynomial.eval_X] using hc j
      have h := hR.fun_mul hX
      have he : (fun s => polynomialValue (R * MvPolynomial.X j) (c s)) =
          fun s => polynomialValue R (c s) * polynomialValue (MvPolynomial.X j) (c s) := by
        funext s
        simp only [polynomialValue, map_mul]
      rw [he]
      apply h.congr_deriv
      simp only [polynomialValue, MvPolynomial.pderiv_mul, map_add, map_mul,
        add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; ring

/-- The second curve derivative has a Hessian term and an acceleration term. -/
theorem polynomialValue_deriv_deriv_curve (P : Polynomial4) (c : ℝ → E4)
    (v a : ℝ → Fin 4 → ℝ)
    (hc : ∀ t i, HasDerivAt (fun s => c s i) (v t i) t)
    (hv : ∀ t i, HasDerivAt (fun s => v s i) (a t i) t) (t : ℝ) :
    deriv (deriv (fun s => polynomialValue P (c s))) t =
      ∑ i, ((∑ j, polynomialValue (MvPolynomial.pderiv j (MvPolynomial.pderiv i P))
        (c t) * v t j) * v t i + polynomialValue (MvPolynomial.pderiv i P) (c t) * a t i) := by
  have he : deriv (fun s => polynomialValue P (c s)) =
      fun s => ∑ i, polynomialValue (MvPolynomial.pderiv i P) (c s) * v s i := by
    funext s
    exact (polynomialValue_hasDerivAt_curve P c (v s) s (hc s)).deriv
  rw [he]
  have hd (i : Fin 4) := (polynomialValue_hasDerivAt_curve
    (MvPolynomial.pderiv i P) c (v t) t (hc t)).fun_mul (hv t i)
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).deriv

/-- The normalized coordinate frame of four-dimensional polar coordinates. -/
def polarFrame4 (θ φ ψ : ℝ) (k i : Fin 4) : ℝ :=
  if k = 0 then
    if i = 0 then Real.cos θ
    else if i = 1 then Real.sin θ * Real.cos φ
    else if i = 2 then Real.sin θ * Real.sin φ * Real.cos ψ
    else Real.sin θ * Real.sin φ * Real.sin ψ
  else if k = 1 then
    if i = 0 then -(Real.sin θ)
    else if i = 1 then Real.cos θ * Real.cos φ
    else if i = 2 then Real.cos θ * Real.sin φ * Real.cos ψ
    else Real.cos θ * Real.sin φ * Real.sin ψ
  else if k = 2 then
    if i = 0 then 0
    else if i = 1 then -(Real.sin φ)
    else if i = 2 then Real.cos φ * Real.cos ψ
    else Real.cos φ * Real.sin ψ
  else
    if i = 0 then 0
    else if i = 1 then 0
    else if i = 2 then -(Real.sin ψ)
    else Real.cos ψ

/-- The lengths of the four polar coordinate derivatives. -/
def polarScale4 (r θ φ : ℝ) (k : Fin 4) : ℝ :=
  if k = 0 then 1 else if k = 1 then r
  else if k = 2 then r * Real.sin θ else r * Real.sin θ * Real.sin φ

/-- The first derivatives of the four polar coordinate curves. -/
def polarVelocity4 (r θ φ ψ : ℝ) (k i : Fin 4) : ℝ :=
  polarScale4 r θ φ k * polarFrame4 θ φ ψ k i

/-- The second derivatives of the four polar coordinate curves. -/
def polarAcceleration4 (r θ φ ψ : ℝ) (k i : Fin 4) : ℝ :=
  if k = 0 then
    if i = 0 then 0
    else if i = 1 then 0
    else if i = 2 then 0
    else 0
  else if k = 1 then
    if i = 0 then -(r * Real.cos θ)
    else if i = 1 then -(r * Real.sin θ * Real.cos φ)
    else if i = 2 then -(r * Real.sin θ * Real.sin φ * Real.cos ψ)
    else -(r * Real.sin θ * Real.sin φ * Real.sin ψ)
  else if k = 2 then
    if i = 0 then 0
    else if i = 1 then -(r * Real.sin θ * Real.cos φ)
    else if i = 2 then -(r * Real.sin θ * Real.sin φ * Real.cos ψ)
    else -(r * Real.sin θ * Real.sin φ * Real.sin ψ)
  else
    if i = 0 then 0
    else if i = 1 then 0
    else if i = 2 then -(r * Real.sin θ * Real.sin φ * Real.cos ψ)
    else -(r * Real.sin θ * Real.sin φ * Real.sin ψ)

/-- The coefficients of the second derivatives in the polar Laplacian. -/
def polarWeight4 (r θ φ : ℝ) (k : Fin 4) : ℝ :=
  if k = 0 then 1
  else if k = 1 then 1 / r ^ 2
  else if k = 2 then (1 / r ^ 2) * (1 / Real.sin θ ^ 2)
  else (1 / r ^ 2) * (1 / Real.sin θ ^ 2) * (1 / Real.sin φ ^ 2)

/-- The coefficients of the first derivatives in the polar Laplacian. -/
def polarDrift4 (r θ φ : ℝ) (k : Fin 4) : ℝ :=
  if k = 0 then 3 / r
  else if k = 1 then (1 / r ^ 2) * (2 * Real.cos θ / Real.sin θ)
  else if k = 2 then (1 / r ^ 2) * (1 / Real.sin θ ^ 2) * (Real.cos φ / Real.sin φ)
  else 0

/-- The coordinate parameter belonging to a polar coordinate curve. -/
def polarParameter4 (r θ φ ψ : ℝ) (k : Fin 4) : ℝ :=
  if k = 0 then r else if k = 1 then θ else if k = 2 then φ else ψ

/-- A polar coordinate curve varies exactly one of the four parameters. -/
def polarCurve4 (k : Fin 4) (r θ φ ψ t : ℝ) : E4 :=
  if k = 0 then polarPoint4 t θ φ ψ
  else if k = 1 then polarPoint4 r t φ ψ
  else if k = 2 then polarPoint4 r θ t ψ
  else polarPoint4 r θ φ t

/-- The velocity of a polar coordinate curve as a function of its parameter. -/
def polarCurveVelocity4 (k : Fin 4) (r θ φ ψ t : ℝ) (i : Fin 4) : ℝ :=
  if k = 0 then polarVelocity4 t θ φ ψ k i
  else if k = 1 then polarVelocity4 r t φ ψ k i
  else if k = 2 then polarVelocity4 r θ t ψ k i
  else polarVelocity4 r θ φ t k i

/-- The acceleration of a polar coordinate curve as a function of its parameter. -/
def polarCurveAcceleration4 (k : Fin 4) (r θ φ ψ t : ℝ) (i : Fin 4) : ℝ :=
  if k = 0 then polarAcceleration4 t θ φ ψ k i
  else if k = 1 then polarAcceleration4 r t φ ψ k i
  else if k = 2 then polarAcceleration4 r θ t ψ k i
  else polarAcceleration4 r θ φ t k i

/-- Each polar coordinate curve passes through its given base point. -/
theorem polarCurve4_parameter (k : Fin 4) (r θ φ ψ : ℝ) :
    polarCurve4 k r θ φ ψ (polarParameter4 r θ φ ψ k) = polarPoint4 r θ φ ψ := by
  fin_cases k <;> simp [polarCurve4, polarParameter4]

/-- The polar coordinate velocity at the base point. -/
theorem polarCurveVelocity4_parameter (k i : Fin 4) (r θ φ ψ : ℝ) :
    polarCurveVelocity4 k r θ φ ψ (polarParameter4 r θ φ ψ k) i =
      polarVelocity4 r θ φ ψ k i := by
  fin_cases k <;> simp [polarCurveVelocity4, polarParameter4]

/-- The polar coordinate acceleration at the base point. -/
theorem polarCurveAcceleration4_parameter (k i : Fin 4) (r θ φ ψ : ℝ) :
    polarCurveAcceleration4 k r θ φ ψ (polarParameter4 r θ φ ψ k) i =
      polarAcceleration4 r θ φ ψ k i := by
  fin_cases k <;> simp [polarCurveAcceleration4, polarParameter4]

/-- Each component of a polar coordinate curve has the stated velocity. -/
theorem polarCurve4_hasDerivAt (k i : Fin 4) (r θ φ ψ t : ℝ) :
    HasDerivAt (fun s => polarCurve4 k r θ φ ψ s i)
      (polarCurveVelocity4 k r θ φ ψ t i) t := by
  fin_cases k <;> fin_cases i
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      ((hasDerivAt_id' t).mul_const (Real.cos θ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      (((hasDerivAt_id' t).mul_const (Real.sin θ)).mul_const (Real.cos φ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      ((((hasDerivAt_id' t).mul_const (Real.sin θ)).mul_const (Real.sin φ)).mul_const (Real.cos ψ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      ((((hasDerivAt_id' t).mul_const (Real.sin θ)).mul_const (Real.sin φ)).mul_const (Real.sin ψ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      ((Real.hasDerivAt_cos t).const_mul (r))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      (((Real.hasDerivAt_sin t).const_mul (r)).mul_const (Real.cos φ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      ((((Real.hasDerivAt_sin t).const_mul (r)).mul_const (Real.sin φ)).mul_const (Real.cos ψ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      ((((Real.hasDerivAt_sin t).const_mul (r)).mul_const (Real.sin φ)).mul_const (Real.sin ψ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      (hasDerivAt_const t (r * Real.cos θ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      ((Real.hasDerivAt_cos t).const_mul (r * Real.sin θ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      (((Real.hasDerivAt_sin t).const_mul (r * Real.sin θ)).mul_const (Real.cos ψ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      (((Real.hasDerivAt_sin t).const_mul (r * Real.sin θ)).mul_const (Real.sin ψ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      (hasDerivAt_const t (r * Real.cos θ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      (hasDerivAt_const t (r * Real.sin θ * Real.cos φ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      ((Real.hasDerivAt_cos t).const_mul (r * Real.sin θ * Real.sin φ))
  · simpa [polarCurve4, polarCurveVelocity4, polarVelocity4, polarScale4, polarFrame4,
      polarPoint4, PiLp.toLp_apply, mul_assoc] using
      ((Real.hasDerivAt_sin t).const_mul (r * Real.sin θ * Real.sin φ))

/-- Each component of the polar coordinate velocity has the stated acceleration. -/
theorem polarCurveVelocity4_hasDerivAt (k i : Fin 4) (r θ φ ψ t : ℝ) :
    HasDerivAt (fun s => polarCurveVelocity4 k r θ φ ψ s i)
      (polarCurveAcceleration4 k r θ φ ψ t i) t := by
  fin_cases k <;> fin_cases i
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (hasDerivAt_const t (1 * Real.cos θ))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (hasDerivAt_const t (1 * (Real.sin θ * Real.cos φ)))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (hasDerivAt_const t (1 * (Real.sin θ * Real.sin φ * Real.cos ψ)))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (hasDerivAt_const t (1 * (Real.sin θ * Real.sin φ * Real.sin ψ)))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (((Real.hasDerivAt_sin t).fun_neg).const_mul (r))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (((Real.hasDerivAt_cos t).mul_const (Real.cos φ)).const_mul (r))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      ((((Real.hasDerivAt_cos t).mul_const (Real.sin φ)).mul_const (Real.cos ψ)).const_mul (r))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      ((((Real.hasDerivAt_cos t).mul_const (Real.sin φ)).mul_const (Real.sin ψ)).const_mul (r))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (hasDerivAt_const t (r * Real.sin θ * 0))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (((Real.hasDerivAt_sin t).fun_neg).const_mul (r * Real.sin θ))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (((Real.hasDerivAt_cos t).mul_const (Real.cos ψ)).const_mul (r * Real.sin θ))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (((Real.hasDerivAt_cos t).mul_const (Real.sin ψ)).const_mul (r * Real.sin θ))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (hasDerivAt_const t (r * Real.sin θ * Real.sin φ * 0))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (hasDerivAt_const t (r * Real.sin θ * Real.sin φ * 0))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      (((Real.hasDerivAt_sin t).fun_neg).const_mul (r * Real.sin θ * Real.sin φ))
  · simpa [polarCurveVelocity4, polarCurveAcceleration4, polarVelocity4, polarAcceleration4,
      polarScale4, polarFrame4, mul_assoc] using
      ((Real.hasDerivAt_cos t).const_mul (r * Real.sin θ * Real.sin φ))

/-- The normalized polar coordinate frame has orthonormal columns. -/
theorem polarFrame4_column_inner (θ φ ψ : ℝ) (i j : Fin 4) :
    (∑ k : Fin 4, polarFrame4 θ φ ψ k i * polarFrame4 θ φ ψ k j) =
      if i = j then 1 else 0 := by
  have ht := Real.sin_sq_add_cos_sq θ
  have hp := Real.sin_sq_add_cos_sq φ
  have hq := Real.sin_sq_add_cos_sq ψ
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) only [polarFrame4, if_pos, if_neg]
  · linear_combination ht
  · ring
  · ring
  · ring
  · ring
  · linear_combination Real.cos φ ^ 2 * ht + hp
  · linear_combination Real.cos φ * Real.sin φ * Real.cos ψ * ht
  · linear_combination Real.cos φ * Real.sin φ * Real.sin ψ * ht
  · ring
  · linear_combination Real.cos φ * Real.sin φ * Real.cos ψ * ht
  · linear_combination Real.sin φ ^ 2 * Real.cos ψ ^ 2 * ht + Real.cos ψ ^ 2 * hp + hq
  · linear_combination Real.sin φ ^ 2 * Real.cos ψ * Real.sin ψ * ht +
      Real.cos ψ * Real.sin ψ * hp
  · ring
  · linear_combination Real.cos φ * Real.sin φ * Real.sin ψ * ht
  · linear_combination Real.sin φ ^ 2 * Real.cos ψ * Real.sin ψ * ht +
      Real.cos ψ * Real.sin ψ * hp
  · linear_combination Real.sin φ ^ 2 * Real.sin ψ ^ 2 * ht + Real.sin ψ ^ 2 * hp + hq

/-- The weighted polar velocities reproduce the inverse Euclidean metric. -/
theorem polarVelocity4_weighted_inner (r θ φ ψ : ℝ)
    (hr : r ≠ 0) (ht : Real.sin θ ≠ 0) (hp : Real.sin φ ≠ 0) (i j : Fin 4) :
    (∑ k : Fin 4, polarWeight4 r θ φ k * polarVelocity4 r θ φ ψ k i *
      polarVelocity4 r θ φ ψ k j) = if i = j then 1 else 0 := by
  have hs (k : Fin 4) : polarWeight4 r θ φ k * polarScale4 r θ φ k ^ 2 = 1 := by
    fin_cases k <;>
      simp (disch := decide) only [polarWeight4, polarScale4, if_pos, if_neg] <;>
      field_simp [hr, ht, hp]
  calc
    _ = ∑ k : Fin 4, polarFrame4 θ φ ψ k i * polarFrame4 θ φ ψ k j := by
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = (polarWeight4 r θ φ k * polarScale4 r θ φ k ^ 2) *
            (polarFrame4 θ φ ψ k i * polarFrame4 θ φ ψ k j) := by
          unfold polarVelocity4
          ring
        _ = _ := by rw [hs k, one_mul]
    _ = _ := polarFrame4_column_inner θ φ ψ i j

/-- The weighted polar accelerations and first-order drift cancel in every coordinate. -/
theorem polarAcceleration4_weighted_add_drift (r θ φ ψ : ℝ)
    (hr : r ≠ 0) (ht : Real.sin θ ≠ 0) (hp : Real.sin φ ≠ 0) (i : Fin 4) :
    (∑ k : Fin 4, (polarWeight4 r θ φ k * polarAcceleration4 r θ φ ψ k i +
      polarDrift4 r θ φ k * polarVelocity4 r θ φ ψ k i)) = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases i <;>
    simp (disch := decide) only [polarWeight4, polarAcceleration4, polarDrift4,
      polarVelocity4, polarScale4, polarFrame4, if_pos, if_neg]
  · field_simp [hr, ht, hp]; ring
  · calc
      _ = 2 * Real.cos φ / (r * Real.sin θ) *
          (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) := by
        field_simp [hr, ht, hp]; ring
      _ = 0 := by rw [Real.sin_sq_add_cos_sq, sub_self, mul_zero]
  · calc
      _ = Real.cos ψ / (r * Real.sin θ * Real.sin φ) *
          (2 * Real.sin φ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) +
            (Real.sin φ ^ 2 + Real.cos φ ^ 2 - 1)) := by
        field_simp [hr, ht, hp]; ring
      _ = 0 := by simp only [Real.sin_sq_add_cos_sq, sub_self, mul_zero, add_zero]
  · calc
      _ = Real.sin ψ / (r * Real.sin θ * Real.sin φ) *
          (2 * Real.sin φ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) +
            (Real.sin φ ^ 2 + Real.cos φ ^ 2 - 1)) := by
        field_simp [hr, ht, hp]; ring
      _ = 0 := by simp only [Real.sin_sq_add_cos_sq, sub_self, mul_zero, add_zero]

/-- A weighted coordinate chain rule reduces to the Hessian trace under metric cancellation. -/
theorem weighted_coordinate_hessian_trace
    (w d D : Fin 4 → ℝ) (V A H : Fin 4 → Fin 4 → ℝ)
    (hV : ∀ i j, (∑ k : Fin 4, w k * V k i * V k j) = if i = j then 1 else 0)
    (hA : ∀ i, (∑ k : Fin 4, (w k * A k i + d k * V k i)) = 0) :
    (∑ k : Fin 4, (w k * (∑ i : Fin 4, ((∑ j : Fin 4, H i j * V k j) *
      V k i + D i * A k i)) + d k * (∑ i : Fin 4, D i * V k i))) =
      ∑ i : Fin 4, H i i := by
  calc
    _ = ∑ k : Fin 4, ∑ i : Fin 4,
        ((∑ j : Fin 4, H i j * (w k * V k j * V k i)) +
          D i * (w k * A k i + d k * V k i)) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      ring
    _ = ∑ i : Fin 4, ∑ k : Fin 4,
        ((∑ j : Fin 4, H i j * (w k * V k j * V k i)) +
          D i * (w k * A k i + d k * V k i)) := Finset.sum_comm
    _ = ∑ i : Fin 4, ((∑ j : Fin 4, H i j * (∑ k : Fin 4, w k * V k j * V k i)) +
        D i * (∑ k : Fin 4, (w k * A k i + d k * V k i))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hA, mul_zero, add_zero, hV]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp

/-- The polynomial Laplacian in four-dimensional spherical coordinates. -/
theorem polynomial_laplacian_polar (P : Polynomial4) (r θ φ ψ : ℝ)
    (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    polynomialValue (polynomialLaplacian P) (polarPoint4 r θ φ ψ) =
      deriv (deriv (fun s => polynomialValue P (polarPoint4 s θ φ ψ))) r +
        3 / r * deriv (fun s => polynomialValue P (polarPoint4 s θ φ ψ)) r +
        1 / r ^ 2 *
          (deriv (deriv (fun t => polynomialValue P (polarPoint4 r t φ ψ))) θ +
            2 * Real.cos θ / Real.sin θ *
              deriv (fun t => polynomialValue P (polarPoint4 r t φ ψ)) θ +
            1 / Real.sin θ ^ 2 *
              (deriv (deriv (fun t => polynomialValue P (polarPoint4 r θ t ψ))) φ +
                Real.cos φ / Real.sin φ *
                  deriv (fun t => polynomialValue P (polarPoint4 r θ t ψ)) φ +
                1 / Real.sin φ ^ 2 *
                  deriv (deriv (fun t => polynomialValue P (polarPoint4 r θ φ t))) ψ)) := by
  have hr0 : r ≠ 0 := hr.ne'
  have ht0 : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hp0 : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
  let x := polarPoint4 r θ φ ψ
  let D : Fin 4 → ℝ := fun i => polynomialValue (MvPolynomial.pderiv i P) x
  let H : Fin 4 → Fin 4 → ℝ := fun i j =>
    polynomialValue (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) x
  let V := polarVelocity4 r θ φ ψ
  let A := polarAcceleration4 r θ φ ψ
  let w := polarWeight4 r θ φ
  let d := polarDrift4 r θ φ
  let T := polarParameter4 r θ φ ψ
  let C : Fin 4 → ℝ → E4 := fun k => polarCurve4 k r θ φ ψ
  let U : Fin 4 → ℝ → Fin 4 → ℝ := fun k => polarCurveVelocity4 k r θ φ ψ
  let W : Fin 4 → ℝ → Fin 4 → ℝ := fun k => polarCurveAcceleration4 k r θ φ ψ
  have hc (k : Fin 4) : C k (T k) = x := polarCurve4_parameter k r θ φ ψ
  have hu (k i : Fin 4) : U k (T k) i = V k i :=
    polarCurveVelocity4_parameter k i r θ φ ψ
  have hw (k i : Fin 4) : W k (T k) i = A k i :=
    polarCurveAcceleration4_parameter k i r θ φ ψ
  have h₁ (k : Fin 4) :
      deriv (fun t => polynomialValue P (C k t)) (T k) = ∑ i, D i * V k i := by
    have h := (polynomialValue_hasDerivAt_curve P (C k) (U k (T k)) (T k)
      (fun i => polarCurve4_hasDerivAt k i r θ φ ψ (T k))).deriv
    simpa only [hc k, hu k, D] using h
  have h₂ (k : Fin 4) :
      deriv (deriv (fun t => polynomialValue P (C k t))) (T k) =
        ∑ i, ((∑ j, H i j * V k j) * V k i + D i * A k i) := by
    have h := polynomialValue_deriv_deriv_curve P (C k) (U k) (W k)
      (fun t i => polarCurve4_hasDerivAt k i r θ φ ψ t)
      (fun t i => polarCurveVelocity4_hasDerivAt k i r θ φ ψ t) (T k)
    simpa only [hc k, hu k, hw k, H, D] using h
  have hs : (∑ k : Fin 4, (w k *
      deriv (deriv (fun t => polynomialValue P (C k t))) (T k) +
        d k * deriv (fun t => polynomialValue P (C k t)) (T k))) =
        ∑ i : Fin 4, H i i := by
    simp only [h₁, h₂]
    exact weighted_coordinate_hessian_trace w d D V A H
      (polarVelocity4_weighted_inner r θ φ ψ hr0 ht0 hp0)
      (polarAcceleration4_weighted_add_drift r θ φ ψ hr0 ht0 hp0)
  calc
    _ = ∑ i : Fin 4, H i i := by
      simp only [H, x, polynomialValue, polynomialLaplacian, map_sum]
    _ = ∑ k : Fin 4, (w k *
        deriv (deriv (fun t => polynomialValue P (C k t))) (T k) +
          d k * deriv (fun t => polynomialValue P (C k t)) (T k)) := hs.symm
    _ = _ := by
      simp [w, d, C, T, polarWeight4, polarDrift4, polarCurve4, polarParameter4,
        Fin.sum_univ_succ]; ring

/-- Spherical coordinates on the two-dimensional unit sphere. -/
def sphere2Point (φ ψ : ℝ) : E3 :=
  WithLp.toLp 2 fun i : Fin 3 =>
    if i = 0 then Real.cos φ
    else if i = 1 then Real.sin φ * Real.cos ψ
    else Real.sin φ * Real.sin ψ

/-- The angular divergence integrand on the two-dimensional sphere. -/
def sphere2AngularIntegrand (f : E3 → ℝ) (φ ψ : ℝ) : ℝ :=
  deriv (fun t => Real.sin t * deriv (fun s => f (sphere2Point s ψ)) t) φ +
    (Real.sin φ)⁻¹ * deriv (deriv (fun t => f (sphere2Point φ t))) ψ

/-- The spherical parametrization is jointly twice continuously differentiable. -/
theorem sphere2Point_contDiff :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => sphere2Point z.1 z.2) := by
  let c : ℝ × ℝ → Fin 3 → ℝ := fun z i =>
    if i = 0 then Real.cos z.1
    else if i = 1 then Real.sin z.1 * Real.cos z.2
    else Real.sin z.1 * Real.sin z.2
  have hc : ContDiff ℝ 2 c := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [c] <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp hc

/-- A derivative along the first coordinate of a product is the corresponding line derivative. -/
theorem hasDerivAt_prod_fst_slice (g : ℝ × ℝ → ℝ) (hg : Differentiable ℝ g)
    (s t : ℝ) :
    HasDerivAt (fun x => g (x, t)) (fderiv ℝ g (s, t) (1, 0)) s := by
  have h : HasDerivAt (fun x : ℝ => (x, t)) ((1, 0) : ℝ × ℝ) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s t)
  exact (hg (s, t)).hasFDerivAt.comp_hasDerivAt s h

/-- A derivative along the second coordinate of a product is the corresponding line derivative. -/
theorem hasDerivAt_prod_snd_slice (g : ℝ × ℝ → ℝ) (hg : Differentiable ℝ g)
    (s t : ℝ) :
    HasDerivAt (fun x => g (s, x)) (fderiv ℝ g (s, t) (0, 1)) t := by
  have h : HasDerivAt (fun x : ℝ => (s, x)) ((0, 1) : ℝ × ℝ) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
  exact (hg (s, t)).hasFDerivAt.comp_hasDerivAt t h

/-- Integrating the first-coordinate derivative gives its boundary values. -/
theorem integral_fderiv_prod_fst_slice (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (s₁ s₂ t : ℝ) :
    (∫ s in s₁..s₂, fderiv ℝ g (s, t) (1, 0)) = g (s₂, t) - g (s₁, t) := by
  have hc : Continuous (fun s : ℝ => fderiv ℝ g (s, t) (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp
      (hg.continuous_fderiv one_ne_zero)).comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => g (s, t)) (f' := fun s => fderiv ℝ g (s, t) (1, 0))
    (fun s _ => hasDerivAt_prod_fst_slice g (hg.differentiable one_ne_zero) s t)
    (hc.intervalIntegrable _ _)

/-- Integrating the second-coordinate derivative gives its boundary values. -/
theorem integral_fderiv_prod_snd_slice (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (s t₁ t₂ : ℝ) :
    (∫ t in t₁..t₂, fderiv ℝ g (s, t) (0, 1)) = g (s, t₂) - g (s, t₁) := by
  have hc : Continuous (fun t : ℝ => fderiv ℝ g (s, t) (0, 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp
      (hg.continuous_fderiv one_ne_zero)).comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => g (s, t)) (f' := fun t => fderiv ℝ g (s, t) (0, 1))
    (fun t _ => hasDerivAt_prod_snd_slice g (hg.differentiable one_ne_zero) s t)
    (hc.intervalIntegrable _ _)

/-- A continuous function on a compact rectangle admits either order of integration. -/
theorem integral_prod_rectangle_swap (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ s in a..b, ∫ t in c..d, g (s, t)) =
      ∫ t in c..d, ∫ s in a..b, g (s, t) := by
  have hi : Integrable g (((volume : Measure ℝ).restrict (Set.Ioc a b)).prod
      ((volume : Measure ℝ).restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    have hc : IntegrableOn g (Set.Icc a b ×ˢ Set.Icc c d)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply hc.mono_set
    rintro ⟨s, t⟩ h
    exact ⟨Set.Ioc_subset_Icc_self h.1, Set.Ioc_subset_Icc_self h.2⟩
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact integral_integral_swap (f := fun s t => g (s, t)) hi

/-- The angular Laplacian has zero integral on the two-dimensional sphere. -/
theorem sphere2_angular_integral_zero (f : E3 → ℝ) (hf : ContDiff ℝ 2 f) :
    (∫ φ in (0 : ℝ)..Real.pi,
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), sphere2AngularIntegrand f φ ψ) = 0 := by
  let F : ℝ × ℝ → ℝ := fun z => f (sphere2Point z.1 z.2)
  have hF : ContDiff ℝ 2 F := hf.comp sphere2Point_contDiff
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF₂ : ContDiff ℝ (1 + 1) F := hF
  have hF' : ContDiff ℝ 1 (fderiv ℝ F) := (contDiff_succ_iff_fderiv.mp hF₂).2.2
  let A : ℝ × ℝ → ℝ := fun z => Real.sin z.1 * fderiv ℝ F z (1, 0)
  let B : ℝ × ℝ → ℝ := fun z => fderiv ℝ F z (0, 1)
  have hAc : ContDiff ℝ 1 A :=
    (Real.contDiff_sin.comp contDiff_fst).mul
      ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp hF')
  have hBc : ContDiff ℝ 1 B :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp hF'
  have hAd : Differentiable ℝ A := hAc.differentiable one_ne_zero
  have hBd : Differentiable ℝ B := hBc.differentiable one_ne_zero
  let a : ℝ × ℝ → ℝ := fun z => fderiv ℝ A z (1, 0)
  let b : ℝ × ℝ → ℝ := fun z => fderiv ℝ B z (0, 1)
  have haC : Continuous a :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp
      (hAc.continuous_fderiv one_ne_zero)
  have hbC : Continuous b :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp
      (hBc.continuous_fderiv one_ne_zero)
  have hAeq (φ ψ : ℝ) : A (φ, ψ) =
      Real.sin φ * deriv (fun s => f (sphere2Point s ψ)) φ :=
    congrArg (fun r : ℝ => Real.sin φ * r)
      (hasDerivAt_prod_fst_slice F hFd φ ψ).deriv.symm
  have hBeq (φ ψ : ℝ) : B (φ, ψ) = deriv (fun t => F (φ, t)) ψ :=
    (hasDerivAt_prod_snd_slice F hFd φ ψ).deriv.symm
  have hsplit (φ ψ : ℝ) : sphere2AngularIntegrand f φ ψ =
      a (φ, ψ) + (Real.sin φ)⁻¹ * b (φ, ψ) := by
    have h₁ : (fun t => Real.sin t * deriv (fun s => f (sphere2Point s ψ)) t) =
        fun t => A (t, ψ) := funext fun t => (hAeq t ψ).symm
    have h₂ : deriv (fun s => f (sphere2Point φ s)) =
        fun t => B (φ, t) := funext fun t => (hBeq φ t).symm
    unfold sphere2AngularIntegrand
    rw [h₁, h₂, (hasDerivAt_prod_fst_slice A hAd φ ψ).deriv,
      (hasDerivAt_prod_snd_slice B hBd φ ψ).deriv]
  have hperiod (φ : ℝ) : (fun t => F (φ, t + 2 * Real.pi)) = fun t => F (φ, t) := by
    funext t
    change f (sphere2Point φ (t + 2 * Real.pi)) = f (sphere2Point φ t)
    simp only [sphere2Point, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hBbd (φ : ℝ) : B (φ, 2 * Real.pi) = B (φ, 0) := by
    have h := congrArg (fun g : ℝ → ℝ => deriv g 0) (hperiod φ)
    change deriv (fun t => (fun s : ℝ => F (φ, s)) (t + 2 * Real.pi)) 0 =
      deriv (fun t => F (φ, t)) 0 at h
    rw [deriv_comp_add_const (fun t : ℝ => F (φ, t)) (2 * Real.pi) 0, zero_add] at h
    rw [hBeq φ (2 * Real.pi), hBeq φ 0]
    exact h
  have hbzero (φ : ℝ) : (∫ ψ in (0 : ℝ)..(2 * Real.pi), b (φ, ψ)) = 0 := by
    calc
      _ = B (φ, 2 * Real.pi) - B (φ, 0) :=
        integral_fderiv_prod_snd_slice B hBc φ 0 (2 * Real.pi)
      _ = 0 := sub_eq_zero.mpr (hBbd φ)
  have hazero (ψ : ℝ) : (∫ φ in (0 : ℝ)..Real.pi, a (φ, ψ)) = 0 := by
    calc
      _ = A (Real.pi, ψ) - A (0, ψ) := integral_fderiv_prod_fst_slice A hAc 0 Real.pi ψ
      _ = 0 := by simp [A, Real.sin_pi]
  have hinner (φ : ℝ) :
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), sphere2AngularIntegrand f φ ψ) =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), a (φ, ψ) := by
    have hca : Continuous (fun ψ : ℝ => a (φ, ψ)) :=
      haC.comp (continuous_const.prodMk continuous_id)
    have hcb : Continuous (fun ψ : ℝ => (Real.sin φ)⁻¹ * b (φ, ψ)) :=
      continuous_const.mul (hbC.comp (continuous_const.prodMk continuous_id))
    calc
      _ = ∫ ψ in (0 : ℝ)..(2 * Real.pi), a (φ, ψ) + (Real.sin φ)⁻¹ * b (φ, ψ) := by
        apply intervalIntegral.integral_congr
        intro ψ _
        exact hsplit φ ψ
      _ = (∫ ψ in (0 : ℝ)..(2 * Real.pi), a (φ, ψ)) +
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), (Real.sin φ)⁻¹ * b (φ, ψ)) :=
        intervalIntegral.integral_add (hca.intervalIntegrable _ _) (hcb.intervalIntegrable _ _)
      _ = _ := by rw [intervalIntegral.integral_const_mul, hbzero φ, mul_zero, add_zero]
  calc
    _ = ∫ φ in (0 : ℝ)..Real.pi, ∫ ψ in (0 : ℝ)..(2 * Real.pi), a (φ, ψ) := by
      apply intervalIntegral.integral_congr
      intro φ _
      exact hinner φ
    _ = ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi, a (φ, ψ) :=
      integral_prod_rectangle_swap a haC 0 Real.pi 0 (2 * Real.pi)
        Real.pi_pos.le (by positivity)
    _ = 0 := by simp only [hazero, intervalIntegral.integral_zero]

/-- Every pole admits an isometric parametrization of its orthogonal three-dimensional space. -/
theorem exists_tangent_isometry (ω : Sphere3) :
    ∃ J : E3 →ₗᵢ[ℝ] E4, ∀ z : E3, inner ℝ (ω : E4) (J z) = 0 := by
  let : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by norm_num [E4]⟩
  have hne : (ω : E4) ≠ 0 := by
    intro h
    have hn := criticalCore_sphere_norm ω
    rw [h, norm_zero] at hn
    norm_num at hn
  let S : Submodule ℝ E4 := (Submodule.span ℝ {(ω : E4)}).orthogonal
  let b : OrthonormalBasis (Fin 3) ℝ S :=
    OrthonormalBasis.fromOrthogonalSpanSingleton 3 hne
  let J : E3 →ₗᵢ[ℝ] E4 := S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨J, fun z => ?_⟩
  change inner ℝ (ω : E4) ((b.repr.symm z : S) : E4) = 0
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b.repr.symm z).property

/-- The latitude average of a polynomial around a chosen pole and tangent isometry. -/
def latitudeAverage (P : Polynomial4) (ω : Sphere3)
    (J : E3 →ₗᵢ[ℝ] E4) (θ : ℝ) : ℝ :=
  (∫ ζ, polynomialValue P
    (Real.cos θ • (ω : E4) + Real.sin θ • J (ζ : E3)) ∂sphere2Measure) /
      (4 * Real.pi)

/-- Polynomial latitude averages are twice continuously differentiable. -/
theorem latitudeAverage_contDiff (P : Polynomial4) (ω : Sphere3)
    (J : E3 →ₗᵢ[ℝ] E4) :
    ContDiff ℝ 2 (latitudeAverage P ω J) := by

  let : IsFiniteMeasure sphere2Measure := by
    unfold sphere2Measure
    infer_instance
  have hi (g : C(Sphere2, ℝ)) : Integrable (fun ζ => g ζ) sphere2Measure :=
    (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ => g.norm_coe_le_norm ζ)
  let A : C(Sphere2, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ ζ, g ζ ∂sphere2Measure
      map_add' := fun g h => integral_add (hi g) (hi h)
      map_smul' := fun a g => integral_const_mul a (fun ζ => g ζ) }
  have hA (g : C(Sphere2, ℝ)) : ‖A g‖ ≤ (4 * Real.pi) * ‖g‖ := by
    change ‖∫ ζ, g ζ ∂sphere2Measure‖ ≤ _
    calc
      _ ≤ ∫ ζ, ‖g ζ‖ ∂sphere2Measure := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Sphere2, ‖g‖ ∂sphere2Measure :=
        integral_mono (hi g).norm (integrable_const _) g.norm_coe_le_norm
      _ = _ := by rw [integral_const, Measure.real, sphere2_area, smul_eq_mul]
  let L : C(Sphere2, ℝ) →L[ℝ] ℝ := A.mkContinuous (4 * Real.pi) hA
  let c (i : Fin 4) (t : ℝ) : C(Sphere2, ℝ) :=
    Real.cos t • ContinuousMap.const Sphere2 ((ω : E4) i) +
      Real.sin t • ⟨fun ζ => (J (ζ : E3)) i,
        (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp
          (J.continuous.comp continuous_subtype_val)⟩
  have hc (i : Fin 4) : ContDiff ℝ 2 (c i) := by
    unfold c
    exact (Real.contDiff_cos.smul contDiff_const).add
      (Real.contDiff_sin.smul contDiff_const)
  have hd (R : Polynomial4) :
      ContDiff ℝ 2 (fun t : ℝ => MvPolynomial.aeval (fun i => c i t) R) := by
    induction R using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.aeval_C]
      exact contDiff_const
    | add R S hR hS =>
      simp only [map_add]
      exact hR.add hS
    | mul_X R i hR =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact hR.mul (hc i)
  have he : (fun t => L (MvPolynomial.aeval (fun i => c i t) P) / (4 * Real.pi)) =
      latitudeAverage P ω J := by
    funext t
    change (∫ ζ, (MvPolynomial.aeval (fun i => c i t) P) ζ ∂sphere2Measure) /
      (4 * Real.pi) = _
    unfold latitudeAverage
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ζ
    have hh := MvPolynomial.comp_aeval_apply (f := fun i => c i t)
      (ContinuousMap.evalAlgHom ℝ ℝ ζ) P
    have hcoord : (fun i => c i t ζ) =
        fun i => (Real.cos t • (ω : E4) + Real.sin t • J (ζ : E3)) i := by
      funext i
      rfl
    change (MvPolynomial.aeval (fun i => c i t) P) ζ =
      MvPolynomial.aeval (fun i => c i t ζ) P at hh
    rw [hcoord] at hh
    exact hh
  rw [← he]
  exact (L.contDiff.comp (hd P)).div_const _

/-- A continuous scalar function on the compact two-sphere is integrable. -/
theorem sphere2_integrable_continuous (f : Sphere2 → ℝ) (hf : Continuous f) :
    Integrable f sphere2Measure := by
  let : IsFiniteMeasure sphere2Measure := by
    unfold sphere2Measure
    infer_instance
  let g : C(Sphere2, ℝ) := ⟨f, hf⟩
  exact (integrable_const ‖g‖).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ζ => g.norm_coe_le_norm ζ)

/-- Integration on the two-sphere as a bounded linear functional. -/
def sphere2IntegralCLM : C(Sphere2, ℝ) →L[ℝ] ℝ := by
  letI : IsFiniteMeasure sphere2Measure := by
    unfold sphere2Measure
    infer_instance
  let A : C(Sphere2, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ ζ, g ζ ∂sphere2Measure
      map_add' := fun g h => integral_add
        (sphere2_integrable_continuous _ g.continuous)
        (sphere2_integrable_continuous _ h.continuous)
      map_smul' := fun a g => integral_const_mul a (fun ζ => g ζ) }
  refine A.mkContinuous (4 * Real.pi) ?_
  intro g
  change ‖∫ ζ, g ζ ∂sphere2Measure‖ ≤ _
  calc
    _ ≤ ∫ ζ, ‖g ζ‖ ∂sphere2Measure := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Sphere2, ‖g‖ ∂sphere2Measure :=
      integral_mono (sphere2_integrable_continuous _ g.continuous).norm
        (integrable_const _) g.norm_coe_le_norm
    _ = _ := by rw [integral_const, Measure.real, sphere2_area, smul_eq_mul]

/-- A continuous linear functional commutes with the derivative of a differentiable curve. -/
theorem sphere2_clm_deriv (L : C(Sphere2, ℝ) →L[ℝ] ℝ)
    (F : ℝ → C(Sphere2, ℝ)) (hF : Differentiable ℝ F) (t : ℝ) :
    deriv (fun s => L (F s)) t = L (deriv F t) :=
  (L.hasFDerivAt.comp_hasDerivAt t (hF t).hasDerivAt).deriv

/-- A continuous linear functional commutes with the second derivative. -/
theorem sphere2_clm_deriv_deriv (L : C(Sphere2, ℝ) →L[ℝ] ℝ)
    (F : ℝ → C(Sphere2, ℝ)) (hF : ContDiff ℝ 2 F) (t : ℝ) :
    deriv (deriv (fun s => L (F s))) t = L (deriv (deriv F) t) := by
  have hF₂ : ContDiff ℝ (1 + 1) F := hF
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF' : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF₂).2.2
  rw [funext (sphere2_clm_deriv L F hFd)]
  exact sphere2_clm_deriv L (deriv F) (hF'.differentiable one_ne_zero) t

/-- The first derivative may pass under integration of a continuous-map-valued curve. -/
theorem sphere2_integral_deriv (F : ℝ → C(Sphere2, ℝ))
    (hF : Differentiable ℝ F) (t : ℝ) :
    deriv (fun s => ∫ ζ, F s ζ ∂sphere2Measure) t =
      ∫ ζ, deriv (fun s => F s ζ) t ∂sphere2Measure := by
  change deriv (fun s => sphere2IntegralCLM (F s)) t = _
  rw [sphere2_clm_deriv sphere2IntegralCLM F hF]
  change (∫ ζ, deriv F t ζ ∂sphere2Measure) = _
  apply integral_congr_ae
  filter_upwards [] with ζ
  exact (sphere2_clm_deriv (ContinuousMap.evalCLM ℝ ζ) F hF t).symm

/-- The second derivative may pass under integration of a twice differentiable curve. -/
theorem sphere2_integral_deriv_deriv (F : ℝ → C(Sphere2, ℝ))
    (hF : ContDiff ℝ 2 F) (t : ℝ) :
    deriv (deriv (fun s => ∫ ζ, F s ζ ∂sphere2Measure)) t =
      ∫ ζ, deriv (deriv (fun s => F s ζ)) t ∂sphere2Measure := by
  change deriv (deriv (fun s => sphere2IntegralCLM (F s))) t = _
  rw [sphere2_clm_deriv_deriv sphere2IntegralCLM F hF]
  change (∫ ζ, deriv (deriv F) t ζ ∂sphere2Measure) = _
  apply integral_congr_ae
  filter_upwards [] with ζ
  exact (sphere2_clm_deriv_deriv (ContinuousMap.evalCLM ℝ ζ) F hF t).symm

/-- A coordinate of a continuous vector-valued function on the two-sphere. -/
def sphere2CoordinateMap (f : C(Sphere2, E4)) (i : Fin 4) : C(Sphere2, ℝ) :=
  ⟨fun ζ => f ζ i, (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp f.continuous⟩

/-- Polynomial evaluation on a trigonometric curve of continuous vector-valued maps. -/
def sphere2TrigPolynomial (P : Polynomial4) (a b c : C(Sphere2, E4)) (t : ℝ) :
    C(Sphere2, ℝ) :=
  MvPolynomial.aeval
    (fun i => sphere2CoordinateMap a i + Real.cos t • sphere2CoordinateMap b i +
      Real.sin t • sphere2CoordinateMap c i) P

/-- The continuous-map polynomial agrees with pointwise polynomial evaluation. -/
theorem sphere2TrigPolynomial_apply (P : Polynomial4) (a b c : C(Sphere2, E4))
    (t : ℝ) (ζ : Sphere2) :
    sphere2TrigPolynomial P a b c t ζ =
      polynomialValue P (a ζ + Real.cos t • b ζ + Real.sin t • c ζ) := by
  let v : Fin 4 → C(Sphere2, ℝ) := fun i =>
    sphere2CoordinateMap a i + Real.cos t • sphere2CoordinateMap b i +
      Real.sin t • sphere2CoordinateMap c i
  have h := MvPolynomial.comp_aeval_apply (f := v)
    (ContinuousMap.evalAlgHom ℝ ℝ ζ) P
  change sphere2TrigPolynomial P a b c t ζ =
    MvPolynomial.aeval (fun i => v i ζ) P at h
  have he : (fun i => v i ζ) =
      fun i => (a ζ + Real.cos t • b ζ + Real.sin t • c ζ) i := by
    funext i
    rfl
  rw [he] at h
  exact h

/-- Evaluation of a polynomial along the trigonometric curve is twice differentiable. -/
theorem sphere2TrigPolynomial_contDiff (P : Polynomial4) (a b c : C(Sphere2, E4)) :
    ContDiff ℝ 2 (sphere2TrigPolynomial P a b c) := by
  let v (i : Fin 4) (t : ℝ) : C(Sphere2, ℝ) :=
    sphere2CoordinateMap a i + Real.cos t • sphere2CoordinateMap b i +
      Real.sin t • sphere2CoordinateMap c i
  have hv (i : Fin 4) : ContDiff ℝ 2 (v i) :=
    (contDiff_const.add (Real.contDiff_cos.smul contDiff_const)).add
      (Real.contDiff_sin.smul contDiff_const)
  change ContDiff ℝ 2 (fun t => MvPolynomial.aeval (fun i => v i t) P)
  induction P using MvPolynomial.induction_on with
  | C d =>
      simp only [MvPolynomial.aeval_C]
      exact contDiff_const
  | add R S hR hS =>
      simp only [map_add]
      exact hR.add hS
  | mul_X R i hR =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact hR.mul (hv i)

/-- The unnormalized integral of a polynomial along a trigonometric curve. -/
def sphere2TrigIntegral (P : Polynomial4) (a b c : C(Sphere2, E4)) (t : ℝ) : ℝ :=
  ∫ ζ, polynomialValue P (a ζ + Real.cos t • b ζ + Real.sin t • c ζ) ∂sphere2Measure

/-- The integral of the polynomial curve is twice continuously differentiable. -/
theorem sphere2TrigIntegral_contDiff (P : Polynomial4) (a b c : C(Sphere2, E4)) :
    ContDiff ℝ 2 (sphere2TrigIntegral P a b c) := by
  have he : (fun t => sphere2IntegralCLM (sphere2TrigPolynomial P a b c t)) =
      sphere2TrigIntegral P a b c := by
    funext t
    change (∫ ζ, sphere2TrigPolynomial P a b c t ζ ∂sphere2Measure) = _
    apply integral_congr_ae
    filter_upwards [] with ζ
    exact sphere2TrigPolynomial_apply P a b c t ζ
  rw [← he]
  exact sphere2IntegralCLM.contDiff.comp (sphere2TrigPolynomial_contDiff P a b c)

/-- The first coordinate-chain-rule expression of a polynomial. -/
def polynomialCurveFirst (P : Polynomial4) (x v : E4) : ℝ :=
  ∑ i, polynomialValue (MvPolynomial.pderiv i P) x * v i

/-- The second coordinate-chain-rule expression of a polynomial. -/
def polynomialCurveSecond (P : Polynomial4) (x v a : E4) : ℝ :=
  ∑ i, ((∑ j, polynomialValue (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) x *
      v j) * v i + polynomialValue (MvPolynomial.pderiv i P) x * a i)

/-- The two derivatives of a polynomial on a trigonometric curve. -/
theorem polynomialValue_trig_derivatives (P : Polynomial4) (a b c : E4) (t : ℝ) :
    deriv (fun s => polynomialValue P (a + Real.cos s • b + Real.sin s • c)) t =
      polynomialCurveFirst P (a + Real.cos t • b + Real.sin t • c)
        ((-Real.sin t) • b + Real.cos t • c) ∧
    deriv (deriv (fun s => polynomialValue P (a + Real.cos s • b + Real.sin s • c))) t =
      polynomialCurveSecond P (a + Real.cos t • b + Real.sin t • c)
        ((-Real.sin t) • b + Real.cos t • c) ((-Real.cos t) • b + (-Real.sin t) • c) := by
  let x (s : ℝ) := a + Real.cos s • b + Real.sin s • c
  let v (s : ℝ) := (-Real.sin s) • b + Real.cos s • c
  let w (s : ℝ) := (-Real.cos s) • b + (-Real.sin s) • c
  have hx (s : ℝ) (i : Fin 4) : HasDerivAt (fun u => x u i) (v s i) s := by
    change HasDerivAt (fun u => a i + Real.cos u * b i + Real.sin u * c i)
      (-Real.sin s * b i + Real.cos s * c i) s
    exact (((Real.hasDerivAt_cos s).mul_const (b i)).const_add (a i)).add
      ((Real.hasDerivAt_sin s).mul_const (c i))
  have hv (s : ℝ) (i : Fin 4) : HasDerivAt (fun u => v u i) (w s i) s := by
    change HasDerivAt (fun u => -Real.sin u * b i + Real.cos u * c i)
      (-Real.cos s * b i + -Real.sin s * c i) s
    exact ((Real.hasDerivAt_sin s).neg.mul_const (b i)).add
      ((Real.hasDerivAt_cos s).mul_const (c i))
  exact ⟨(polynomialValue_hasDerivAt_curve P x (fun i => v t i) t (hx t)).deriv,
    polynomialValue_deriv_deriv_curve P x (fun s i => v s i) (fun s i => w s i) hx hv t⟩

/-- Integration commutes with both explicit derivatives of the polynomial curve. -/
theorem sphere2TrigIntegral_derivatives (P : Polynomial4) (a b c : C(Sphere2, E4))
    (t : ℝ) :
    deriv (sphere2TrigIntegral P a b c) t =
      (∫ ζ, polynomialCurveFirst P (a ζ + Real.cos t • b ζ + Real.sin t • c ζ)
        ((-Real.sin t) • b ζ + Real.cos t • c ζ) ∂sphere2Measure) ∧
    deriv (deriv (sphere2TrigIntegral P a b c)) t =
      ∫ ζ, polynomialCurveSecond P (a ζ + Real.cos t • b ζ + Real.sin t • c ζ)
        ((-Real.sin t) • b ζ + Real.cos t • c ζ)
        ((-Real.cos t) • b ζ + (-Real.sin t) • c ζ) ∂sphere2Measure := by
  let F := sphere2TrigPolynomial P a b c
  have hF : ContDiff ℝ 2 F := sphere2TrigPolynomial_contDiff P a b c
  have he : (fun s => ∫ ζ, F s ζ ∂sphere2Measure) = sphere2TrigIntegral P a b c := by
    funext s
    apply integral_congr_ae
    filter_upwards [] with ζ
    exact sphere2TrigPolynomial_apply P a b c s ζ
  have hpoint (ζ : Sphere2) : (fun s => F s ζ) =
      fun s => polynomialValue P (a ζ + Real.cos s • b ζ + Real.sin s • c ζ) :=
    funext fun s => sphere2TrigPolynomial_apply P a b c s ζ
  rw [← he]
  constructor
  · rw [sphere2_integral_deriv F (hF.differentiable (by norm_num)) t]
    apply integral_congr_ae
    filter_upwards [] with ζ
    rw [hpoint ζ]
    exact (polynomialValue_trig_derivatives P (a ζ) (b ζ) (c ζ) t).1
  · rw [sphere2_integral_deriv_deriv F hF t]
    apply integral_congr_ae
    filter_upwards [] with ζ
    rw [hpoint ζ]
    exact (polynomialValue_trig_derivatives P (a ζ) (b ζ) (c ζ) t).2

/-- Polynomial evaluation is continuous in the ambient Euclidean space. -/
theorem polynomialValue_continuous (P : Polynomial4) : Continuous (polynomialValue P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      change Continuous (fun x : E4 => MvPolynomial.eval (fun i => x i) (MvPolynomial.C a))
      simp only [MvPolynomial.eval_C]
      exact continuous_const
  | add R S hR hS =>
      change Continuous (fun x : E4 => MvPolynomial.eval (fun i => x i) (R + S))
      simp only [map_add]
      exact hR.add hS
  | mul_X R i hR =>
      change Continuous (fun x : E4 => MvPolynomial.eval (fun j => x j)
        (R * MvPolynomial.X i))
      simp only [map_mul, MvPolynomial.eval_X]
      exact hR.mul (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous

/-- The first polynomial chain-rule expression is continuous in its vector arguments. -/
theorem polynomialCurveFirst_continuous {X : Type*} [TopologicalSpace X]
    (P : Polynomial4) (x v : X → E4) (hx : Continuous x) (hv : Continuous v) :
    Continuous (fun z => polynomialCurveFirst P (x z) (v z)) := by
  unfold polynomialCurveFirst
  exact continuous_finsetSum _ fun i _ =>
    ((polynomialValue_continuous _).comp hx).mul
      ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp hv)

/-- The second polynomial chain-rule expression is continuous in its vector arguments. -/
theorem polynomialCurveSecond_continuous {X : Type*} [TopologicalSpace X]
    (P : Polynomial4) (x v a : X → E4) (hx : Continuous x)
    (hv : Continuous v) (ha : Continuous a) :
    Continuous (fun z => polynomialCurveSecond P (x z) (v z) (a z)) := by
  unfold polynomialCurveSecond
  apply continuous_finsetSum
  intro i _
  exact ((continuous_finsetSum _ fun j _ =>
      ((polynomialValue_continuous _).comp hx).mul
        ((EuclideanSpace.proj j : E4 →L[ℝ] ℝ).continuous.comp hv)).mul
      ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp hv)).add
    (((polynomialValue_continuous _).comp hx).mul
      ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp ha))

/-- The coordinate transfer sending one coordinate to a prescribed coordinate axis. -/
def sphere2CoordinateTransfer (i j : Fin 3) : E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight (coordinateVector3 j)

/-- Coordinate transfer acts by scaling the target coordinate vector. -/
theorem sphere2CoordinateTransfer_apply (i j : Fin 3) (z : E3) :
    sphere2CoordinateTransfer i j z = z i • coordinateVector3 j := rfl

/-- Infinitesimal rotation in the plane orthogonal to the specified coordinate axis. -/
def sphere2AxisVelocity (k : Fin 3) : E3 →L[ℝ] E3 :=
  if k = 0 then sphere2CoordinateTransfer 1 2 - sphere2CoordinateTransfer 2 1
  else if k = 1 then sphere2CoordinateTransfer 0 2 - sphere2CoordinateTransfer 2 0
  else sphere2CoordinateTransfer 0 1 - sphere2CoordinateTransfer 1 0

/-- The first coordinate-axis rotation generator. -/
theorem sphere2AxisVelocity_zero (z : E3) :
    sphere2AxisVelocity 0 z = z 1 • coordinateVector3 2 - z 2 • coordinateVector3 1 := by
  simp [sphere2AxisVelocity, sphere2CoordinateTransfer_apply]

/-- The second coordinate-axis rotation generator. -/
theorem sphere2AxisVelocity_one (z : E3) :
    sphere2AxisVelocity 1 z = z 0 • coordinateVector3 2 - z 2 • coordinateVector3 0 := by
  simp [sphere2AxisVelocity, sphere2CoordinateTransfer_apply]

/-- The third coordinate-axis rotation generator. -/
theorem sphere2AxisVelocity_two (z : E3) :
    sphere2AxisVelocity 2 z = z 0 • coordinateVector3 1 - z 1 • coordinateVector3 0 := by
  simp [sphere2AxisVelocity, sphere2CoordinateTransfer_apply]

/-- Rotation about a coordinate axis is a Euclidean linear isometry. -/
def sphere2PlaneRotation (k : Fin 3) (t : ℝ) : E3 ≃ₗᵢ[ℝ] E3 := by
  let T := sphere2CoordinateTransfer k k
  let L : E3 →L[ℝ] E3 :=
    T + Real.cos t • (ContinuousLinearMap.id ℝ E3 - T) +
      Real.sin t • sphere2AxisVelocity k
  have hL (z : E3) : L z =
      T z + Real.cos t • (z - T z) + Real.sin t • sphere2AxisVelocity k z := rfl
  have hn (z : E3) : ‖L z‖ = ‖z‖ := by
    have hsq : ‖L z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [hL]
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_zero,
        add_zero]
      fin_cases k <;>
        simp (disch := decide) [T, sphere2CoordinateTransfer_apply,
          sphere2AxisVelocity_zero, sphere2AxisVelocity_one, sphere2AxisVelocity_two,
          coordinateVector3_eq_single, PiLp.smul_apply, smul_eq_mul]
      · linear_combination (z 1 ^ 2 + z 2 ^ 2) * Real.sin_sq_add_cos_sq t
      · linear_combination (z 0 ^ 2 + z 2 ^ 2) * Real.sin_sq_add_cos_sq t
      · linear_combination (z 0 ^ 2 + z 1 ^ 2) * Real.sin_sq_add_cos_sq t
    calc
      ‖L z‖ = Real.sqrt (‖L z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = ‖z‖ := by rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  let A : E3 →ₗᵢ[ℝ] E3 := { L.toLinearMap with norm_map' := hn }
  have hsurj : Function.Surjective A :=
    LinearMap.injective_iff_surjective.mp A.injective
  exact LinearIsometryEquiv.ofSurjective A hsurj

/-- The explicit action of a coordinate-plane rotation. -/
theorem sphere2PlaneRotation_apply (k : Fin 3) (t : ℝ) (z : E3) :
    sphere2PlaneRotation k t z =
      sphere2CoordinateTransfer k k z +
        Real.cos t • (z - sphere2CoordinateTransfer k k z) +
          Real.sin t • sphere2AxisVelocity k z := rfl

/-- Points of the two-sphere have unit norm. -/
theorem sphere2_norm (ζ : Sphere2) : ‖(ζ : E3)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using ζ.property

/-- A Euclidean isometry restricts to an isometry of the two-sphere. -/
def sphere2IsometryPoint (A : E3 ≃ₗᵢ[ℝ] E3) (ζ : Sphere2) : Sphere2 :=
  ⟨A (ζ : E3), by rw [Metric.mem_sphere, dist_zero_right, A.norm_map, sphere2_norm]⟩

/-- The induced measurable equivalence of the two-sphere. -/
def sphere2Isometry (A : E3 ≃ₗᵢ[ℝ] E3) : Sphere2 ≃ᵐ Sphere2 where
  toFun := sphere2IsometryPoint A
  invFun := sphere2IsometryPoint A.symm
  left_inv := by
    intro ζ
    apply Subtype.ext
    exact A.symm_apply_apply (ζ : E3)
  right_inv := by
    intro ζ
    apply Subtype.ext
    exact A.apply_symm_apply (ζ : E3)
  measurable_toFun :=
    (A.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun :=
    (A.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

/-- Orthogonal transformations preserve the surface measure of the two-sphere. -/
theorem sphere2Isometry_measurePreserving (A : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (sphere2Isometry A) sphere2Measure sphere2Measure := by
  let F := sphere2Isometry A
  refine ⟨F.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply F.measurable hs]
  unfold sphere2Measure
  rw [Measure.toSphere_apply' _ (F.measurable hs), Measure.toSphere_apply' _ hs]
  let C : Set E3 := Set.Ioo (0 : ℝ) 1 • ((↑) '' s)
  have he : Set.Ioo (0 : ℝ) 1 • ((↑) '' (F ⁻¹' s)) = A ⁻¹' C := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨ζ, hζ, rfl⟩, rfl⟩
      change A (r • (ζ : E3)) ∈ C
      rw [map_smul]
      exact ⟨r, hr, (F ζ : E3), ⟨F ζ, hζ, rfl⟩, rfl⟩
    · intro hx
      change A x ∈ C at hx
      rcases hx with ⟨r, hr, _, ⟨ζ, hζ, rfl⟩, hx⟩
      let ν := F.symm ζ
      have hν : F ν = ζ := F.apply_symm_apply ζ
      refine ⟨r, hr, (ν : E3), ⟨ν, ?_, rfl⟩, ?_⟩
      · change F ν ∈ s
        rwa [hν]
      · apply A.injective
        rw [map_smul]
        change r • A (A.symm (ζ : E3)) = A x
        rw [A.apply_symm_apply]
        exact hx
  have hv : (volume : Measure E3) (A ⁻¹' C) = volume C := by
    change (volume : Measure E3) (A.toHomeomorph ⁻¹' C) = volume C
    rw [← A.toHomeomorph.measurableEmbedding.map_apply volume C]
    exact congrArg (fun μ : Measure E3 => μ C) A.measurePreserving.map_eq
  rw [he, hv]

/-- An ambient linear isometry is determined by the pole and tangent frame. -/
theorem latitudeFrame_isometry (ω : Sphere3) (J : E3 →ₗᵢ[ℝ] E4)
    (hJ : ∀ z : E3, inner ℝ (ω : E4) (J z) = 0) :
    ∃ A : E4 ≃ₗᵢ[ℝ] E4, ∀ x : E4,
      A x = J (stereographicHorizontal x) + x 3 • (ω : E4) := by
  let L : E4 →ₗ[ℝ] E4 := J.toLinearMap.comp stereographicHorizontal.toLinearMap +
    (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).toLinearMap.smulRight (ω : E4)
  have hL (x : E4) : L x = J (stereographicHorizontal x) + x 3 • (ω : E4) := rfl
  have hn (x : E4) : ‖L x‖ = ‖x‖ := by
    have hh : ‖stereographicHorizontal x‖ ^ 2 + (x 3) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq x, Fin.sum_univ_castSucc,
        EuclideanSpace.real_norm_sq_eq (stereographicHorizontal x)]
      rfl
    have hs : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hL, norm_add_sq_real, real_inner_smul_right,
        real_inner_comm (ω : E4) (J (stereographicHorizontal x)), hJ,
        J.norm_map, norm_smul, Real.norm_eq_abs, criticalCore_sphere_norm, mul_one, sq_abs]
      linarith only [hh]
    calc
      ‖L x‖ = Real.sqrt (‖L x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = ‖x‖ := by rw [hs, Real.sqrt_sq (norm_nonneg _)]
  let B : E4 →ₗᵢ[ℝ] E4 := { L with norm_map' := hn }
  have hsurj : Function.Surjective B :=
    LinearMap.injective_iff_surjective.mp B.injective
  exact ⟨LinearIsometryEquiv.ofSurjective B hsurj, fun x => hL x⟩

/-- The pole and the three tangent basis vectors resolve the ambient Euclidean metric. -/
theorem latitudeFrame_trace (ω : Sphere3) (J : E3 →ₗᵢ[ℝ] E4)
    (hJ : ∀ z : E3, inner ℝ (ω : E4) (J z) = 0) (i j : Fin 4) :
    (ω : E4) i * (ω : E4) j +
      (∑ k : Fin 3, J (coordinateVector3 k) i * J (coordinateVector3 k) j) =
      if i = j then 1 else 0 := by
  obtain ⟨A, hA⟩ := latitudeFrame_isometry ω J hJ
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).map A
  have hb (k : Fin 3) : b k.castSucc = J (coordinateVector3 k) := by
    rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, hA]
    have hh : stereographicHorizontal (EuclideanSpace.single k.castSucc (1 : ℝ)) =
        coordinateVector3 k := by
      apply PiLp.ext
      intro m
      rw [coordinateVector3_eq_single]
      change EuclideanSpace.single k.castSucc (1 : ℝ) m.castSucc =
        EuclideanSpace.single k (1 : ℝ) m
      simp [PiLp.single_apply]
    have hz : EuclideanSpace.single k.castSucc (1 : ℝ) (3 : Fin 4) = 0 := by
      fin_cases k <;> simp (disch := decide)
    rw [hh, hz, zero_smul, add_zero]
  have hb3 : b (Fin.last 3) = (ω : E4) := by
    rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, hA]
    have hh : stereographicHorizontal (EuclideanSpace.single (Fin.last 3) (1 : ℝ)) =
        0 := by
      apply PiLp.ext
      intro m
      change EuclideanSpace.single (Fin.last 3) (1 : ℝ) m.castSucc = 0
      fin_cases m <;> simp (disch := decide)
    rw [hh, map_zero, zero_add]
    simp
  have ht : (∑ k : Fin 4, b k i * b k j) = if i = j then 1 else 0 := by
    have h := b.sum_inner_mul_inner (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, eq_comm] using h
  rw [Fin.sum_univ_castSucc, hb3] at ht
  simp only [hb] at ht
  simpa only [add_comm] using ht

/-- Tangential coordinate expansion in the transported orthonormal basis. -/
theorem tangent_coordinate_sum (J : E3 →ₗᵢ[ℝ] E4) (z : E3) (i : Fin 4) :
    J z i = ∑ k : Fin 3, z k * J (coordinateVector3 k) i := by
  have hz : (∑ k : Fin 3, z k • coordinateVector3 k) = z := by
    simpa only [coordinateVector3_eq_single, ← EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z
  calc
    J z i = J (∑ k : Fin 3, z k • coordinateVector3 k) i :=
      congrArg (fun u : E3 => J u i) hz.symm
    _ = _ := by
      change (EuclideanSpace.proj i : E4 →L[ℝ] ℝ)
        (J (∑ k : Fin 3, z k • coordinateVector3 k)) = _
      simp only [map_sum, map_smul, smul_eq_mul]; rfl

/-- Rotation velocities resolve the tangent metric at a point of the two-sphere. -/
theorem tangent_rotation_trace (J : E3 →ₗᵢ[ℝ] E4) (z : E3) (hz : ‖z‖ = 1)
    (i j : Fin 4) :
    (∑ k : Fin 3, J (sphere2AxisVelocity k z) i * J (sphere2AxisVelocity k z) j) +
        J z i * J z j =
      ∑ k : Fin 3, J (coordinateVector3 k) i * J (coordinateVector3 k) j := by
  have hn := EuclideanSpace.real_norm_sq_eq z
  rw [hz] at hn
  simp only [one_pow, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hn
  change 1 = z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2) at hn
  have hfin₁ : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
  have hfin₂ : Fin.succ (Fin.succ (0 : Fin 1)) = (2 : Fin 3) := rfl
  rw [tangent_coordinate_sum J z i, tangent_coordinate_sum J z j]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hfin₁, hfin₂,
    sphere2AxisVelocity_zero, sphere2AxisVelocity_one, sphere2AxisVelocity_two,
    map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination -((J (coordinateVector3 0) i * J (coordinateVector3 0) j) +
    (J (coordinateVector3 1) i * J (coordinateVector3 1) j) +
      J (coordinateVector3 2) i * J (coordinateVector3 2) j) * hn

/-- The three rotation accelerations sum to minus twice the radial vector. -/
theorem tangent_rotation_projection_sum (J : E3 →ₗᵢ[ℝ] E4) (z : E3) (i : Fin 4) :
    (∑ k : Fin 3, J (z - sphere2CoordinateTransfer k k z) i) = 2 * J z i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, sphere2CoordinateTransfer_apply,
    map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have h := tangent_coordinate_sum J z i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  linarith only [h]

/-- Euler's identity in the coordinate-chain-rule notation. -/
theorem polynomialCurveFirst_radial (l : ℕ) (P : Polynomial4)
    (hP : IsHomogeneousDegree l P) (x : E4) :
    polynomialCurveFirst P x x = (l : ℝ) * polynomialValue P x := by
  have h := congrArg (fun Q : Polynomial4 => polynomialValue Q x) (homogeneous_euler l P hP)
  simp only [polynomialValue, polynomialEuler, map_sum, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C] at h
  simpa only [polynomialCurveFirst, polynomialValue, mul_comm] using h

/-- Differentiating Euler's identity gives the radial contribution in dimension four. -/
theorem polynomialCurve_radial (l : ℕ) (P : Polynomial4)
    (hP : IsHomogeneousDegree l P) (x : E4) :
    polynomialCurveSecond P x x 0 + 3 * polynomialCurveFirst P x x =
      (l : ℝ) * ((l : ℝ) + 2) * polynomialValue P x := by
  have hx (i : Fin 4) : HasDerivAt (fun s : ℝ => (s • x) i) (x i) 1 := by
    change HasDerivAt (fun s : ℝ => s * x i) (x i) 1
    simpa only [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const (x i)
  have hd (i : Fin 4) := (polynomialValue_hasDerivAt_curve (MvPolynomial.pderiv i P)
    (fun s => s • x) (fun j => x j) 1 hx).fun_mul (hx i)
  have hL := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).deriv
  simp only [one_smul] at hL
  change deriv (fun s : ℝ => polynomialCurveFirst P (s • x) (s • x)) 1 =
    ∑ i : Fin 4, ((∑ j, polynomialValue (MvPolynomial.pderiv j (MvPolynomial.pderiv i P))
      x * x j) * x i + polynomialValue (MvPolynomial.pderiv i P) x * x i) at hL
  have he : (fun s : ℝ => polynomialCurveFirst P (s • x) (s • x)) =
      fun s => (l : ℝ) * polynomialValue P (s • x) :=
    funext fun s => polynomialCurveFirst_radial l P hP (s • x)
  rw [he] at hL
  have hR := ((polynomialValue_hasDerivAt_curve P (fun s => s • x)
    (fun i => x i) 1 hx).const_mul (l : ℝ)).deriv
  simp only [one_smul] at hR
  rw [hR] at hL
  have hE : polynomialCurveSecond P x x 0 + polynomialCurveFirst P x x =
      (l : ℝ) * polynomialCurveFirst P x x := by
    rw [polynomialCurveSecond, polynomialCurveFirst]
    simp only [PiLp.zero_apply, mul_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    exact hL.symm
  calc
    _ = (l : ℝ) * polynomialCurveFirst P x x + 2 * polynomialCurveFirst P x x := by
      linarith only [hE]
    _ = _ := by rw [polynomialCurveFirst_radial l P hP x]; ring

/-- The scaled metric and drift cancellation give a weighted polynomial Laplacian. -/
theorem polynomialCurve_weighted_trace (P : Polynomial4) (x : E4) (c : ℝ)
    (w d : Fin 5 → ℝ) (V A : Fin 5 → E4)
    (hV : ∀ i j : Fin 4, (∑ k : Fin 5, w k * V k i * V k j) =
      if i = j then c else 0)
    (hA : ∀ i : Fin 4, (∑ k : Fin 5, (w k * A k i + d k * V k i)) = 0) :
    (∑ k : Fin 5, (w k * polynomialCurveSecond P x (V k) (A k) +
      d k * polynomialCurveFirst P x (V k))) =
      c * polynomialValue (polynomialLaplacian P) x := by
  let D (i : Fin 4) := polynomialValue (MvPolynomial.pderiv i P) x
  let H (i j : Fin 4) := polynomialValue (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) x
  calc
    _ = ∑ k : Fin 5, ∑ i : Fin 4,
        ((∑ j : Fin 4, H i j * (w k * V k j * V k i)) +
          D i * (w k * A k i + d k * V k i)) := by
      apply Finset.sum_congr rfl
      intro k _
      change w k * (∑ i : Fin 4, ((∑ j : Fin 4, H i j * V k j) *
        V k i + D i * A k i)) + d k * (∑ i : Fin 4, D i * V k i) = _
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      ring
    _ = ∑ i : Fin 4, ∑ k : Fin 5,
        ((∑ j : Fin 4, H i j * (w k * V k j * V k i)) +
          D i * (w k * A k i + d k * V k i)) := Finset.sum_comm
    _ = ∑ i : Fin 4, ((∑ j : Fin 4, H i j * (∑ k : Fin 5, w k * V k j * V k i)) +
        D i * (∑ k : Fin 5, (w k * A k i + d k * V k i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ = ∑ i : Fin 4, H i i * c := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hA, mul_zero, add_zero, hV]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp
    _ = _ := by
      simp only [H, polynomialValue, polynomialLaplacian, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The pointwise polar identity with the three angular rotation derivatives. -/
theorem latitudePolynomial_identity (l : ℕ) (P : Polynomial4) (hP : IsHarmonicDegree l P)
    (ω : Sphere3) (J : E3 →ₗᵢ[ℝ] E4)
    (hJ : ∀ z : E3, inner ℝ (ω : E4) (J z) = 0)
    (θ : ℝ) (z : E3) (hz : ‖z‖ = 1) :
    let s := Real.sin θ
    let c := Real.cos θ
    let x := c • (ω : E4) + s • J z
    let v := (-s) • (ω : E4) + c • J z
    s ^ 2 * polynomialCurveSecond P x v (-x) +
      (2 * c * s) * polynomialCurveFirst P x v +
      (s ^ 2 * (l : ℝ) * ((l : ℝ) + 2)) * polynomialValue P x +
      (∑ k : Fin 3, polynomialCurveSecond P x (s • J (sphere2AxisVelocity k z))
        (-(s • J (z - sphere2CoordinateTransfer k k z)))) = 0 := by
  let s := Real.sin θ
  let c := Real.cos θ
  let x := c • (ω : E4) + s • J z
  let v := (-s) • (ω : E4) + c • J z
  let B (k : Fin 3) := J (sphere2AxisVelocity k z)
  let C (k : Fin 3) := J (z - sphere2CoordinateTransfer k k z)
  have htrig : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hplane (i j : Fin 4) : x i * x j + v i * v j =
      (ω : E4) i * (ω : E4) j + J z i * J z j := by
    simp only [x, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((ω : E4) i * (ω : E4) j + J z i * J z j) * htrig
  have hmetric (i j : Fin 4) : x i * x j + v i * v j +
      (∑ k : Fin 3, B k i * B k j) = if i = j then 1 else 0 := by
    have h₁ := tangent_rotation_trace J z hz i j
    have h₂ := latitudeFrame_trace ω J hJ i j
    change (∑ k : Fin 3, B k i * B k j) + J z i * J z j = _ at h₁
    linarith only [hplane i j, h₁, h₂]
  have hvec (i : Fin 4) : s * x i + c * v i = J z i := by
    simp only [x, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination J z i * htrig
  let V : Fin 5 → E4 := ![x, v, s • B 0, s • B 1, s • B 2]
  let A : Fin 5 → E4 := ![0, -x, -(s • C 0), -(s • C 1), -(s • C 2)]
  let w : Fin 5 → ℝ := ![s ^ 2, s ^ 2, 1, 1, 1]
  let d : Fin 5 → ℝ := ![3 * s ^ 2, 2 * c * s, 0, 0, 0]
  have hw (i j : Fin 4) : (∑ k : Fin 5, w k * V k i * V k j) =
      if i = j then s ^ 2 else 0 := by
    have hh := hmetric i j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hh
    by_cases hij : i = j <;>
      simp [V, w, Fin.sum_univ_succ, PiLp.smul_apply, smul_eq_mul, hij] at hh ⊢ <;>
      linear_combination s ^ 2 * hh
  have hd (i : Fin 4) : (∑ k : Fin 5, (w k * A k i + d k * V k i)) = 0 := by
    have hh := tangent_rotation_projection_sum J z i
    change (∑ k : Fin 3, C k i) = 2 * J z i at hh
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hh
    change C 0 i + (C 1 i + C 2 i) = 2 * J z i at hh
    simp [w, d, A, V, Fin.sum_univ_succ, PiLp.smul_apply, smul_eq_mul]
    linear_combination 2 * s * hvec i - s * hh
  have ht := polynomialCurve_weighted_trace P x (s ^ 2) w d V A hw hd
  have hzero : polynomialValue (polynomialLaplacian P) x = 0 := by
    rw [hP.2]
    simp [polynomialValue]
  rw [hzero, mul_zero] at ht
  simp [w, d, V, A, Fin.sum_univ_succ] at ht
  have hr := polynomialCurve_radial l P hP.1 x
  change s ^ 2 * polynomialCurveSecond P x v (-x) +
    (2 * c * s) * polynomialCurveFirst P x v +
    (s ^ 2 * (l : ℝ) * ((l : ℝ) + 2)) * polynomialValue P x +
    (∑ k : Fin 3, polynomialCurveSecond P x (s • B k) (-(s • C k))) = 0
  have hfin₁ : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
  have hfin₂ : Fin.succ (Fin.succ (0 : Fin 1)) = (2 : Fin 3) := rfl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hfin₁, hfin₂]
  linear_combination ht - s ^ 2 * hr

/-- The fixed, cosine, and sine parts of the rotation curve at a latitude. -/
def latitudeRotationBase (ω : Sphere3) (J : E3 →ₗᵢ[ℝ] E4) (θ : ℝ) (k : Fin 3) :
    C(Sphere2, E4) :=
  ⟨fun ζ => Real.cos θ • (ω : E4) +
      Real.sin θ • J (sphere2CoordinateTransfer k k (ζ : E3)),
    by
      have h : Continuous (fun ζ : Sphere2 =>
          J (sphere2CoordinateTransfer k k (ζ : E3))) :=
        J.continuous.comp ((sphere2CoordinateTransfer k k).continuous.comp
          continuous_subtype_val)
      exact (continuous_const : Continuous (fun _ : Sphere2 =>
        Real.cos θ • (ω : E4))).add (h.const_smul (Real.sin θ))⟩

/-- The cosine part of the rotation curve at a latitude. -/
def latitudeRotationCos (J : E3 →ₗᵢ[ℝ] E4) (θ : ℝ) (k : Fin 3) : C(Sphere2, E4) :=
  ⟨fun ζ => Real.sin θ • J ((ζ : E3) - sphere2CoordinateTransfer k k (ζ : E3)),
    by
      have h : Continuous (fun ζ : Sphere2 =>
          (ζ : E3) - sphere2CoordinateTransfer k k (ζ : E3)) :=
        continuous_subtype_val.sub ((sphere2CoordinateTransfer k k).continuous.comp
          continuous_subtype_val)
      exact (J.continuous.comp h).const_smul (Real.sin θ)⟩

/-- The sine part of the rotation curve at a latitude. -/
def latitudeRotationSin (J : E3 →ₗᵢ[ℝ] E4) (θ : ℝ) (k : Fin 3) : C(Sphere2, E4) :=
  ⟨fun ζ => Real.sin θ • J (sphere2AxisVelocity k (ζ : E3)),
    by
      have h : Continuous (fun ζ : Sphere2 => J (sphere2AxisVelocity k (ζ : E3))) :=
        J.continuous.comp ((sphere2AxisVelocity k).continuous.comp continuous_subtype_val)
      exact h.const_smul (Real.sin θ)⟩

/-- The rotation curve begins at the latitude point. -/
theorem latitudeRotation_at_zero (ω : Sphere3) (J : E3 →ₗᵢ[ℝ] E4)
    (θ : ℝ) (k : Fin 3) (ζ : Sphere2) :
    latitudeRotationBase ω J θ k ζ + latitudeRotationCos J θ k ζ =
      Real.cos θ • (ω : E4) + Real.sin θ • J (ζ : E3) := by
  change Real.cos θ • (ω : E4) +
      Real.sin θ • J (sphere2CoordinateTransfer k k (ζ : E3)) +
      Real.sin θ • J ((ζ : E3) - sphere2CoordinateTransfer k k (ζ : E3)) = _
  rw [map_sub, smul_sub]
  abel

/-- Every angular rotation leaves the integral at the fixed latitude unchanged. -/
theorem latitudeRotation_integral_const (P : Polynomial4) (ω : Sphere3)
    (J : E3 →ₗᵢ[ℝ] E4) (θ : ℝ) (k : Fin 3) :
    sphere2TrigIntegral P (latitudeRotationBase ω J θ k)
      (latitudeRotationCos J θ k) (latitudeRotationSin J θ k) =
      fun _ => ∫ ζ, polynomialValue P
        (Real.cos θ • (ω : E4) + Real.sin θ • J (ζ : E3)) ∂sphere2Measure := by
  funext t
  let R := sphere2PlaneRotation k t
  let e := sphere2Isometry R
  let f : Sphere2 → ℝ := fun ζ => polynomialValue P
    (Real.cos θ • (ω : E4) + Real.sin θ • J (ζ : E3))
  have he : (fun ζ => polynomialValue P (latitudeRotationBase ω J θ k ζ +
      Real.cos t • latitudeRotationCos J θ k ζ +
      Real.sin t • latitudeRotationSin J θ k ζ)) = fun ζ => f (e ζ) := by
    funext ζ
    apply congrArg (polynomialValue P)
    change Real.cos θ • (ω : E4) +
        Real.sin θ • J (sphere2CoordinateTransfer k k (ζ : E3)) +
        Real.cos t • (Real.sin θ • J ((ζ : E3) - sphere2CoordinateTransfer k k (ζ : E3))) +
        Real.sin t • (Real.sin θ • J (sphere2AxisVelocity k (ζ : E3))) =
      Real.cos θ • (ω : E4) + Real.sin θ • J (sphere2PlaneRotation k t (ζ : E3))
    rw [sphere2PlaneRotation_apply]
    simp only [map_add, map_smul, smul_add, smul_smul,
      mul_comm (Real.cos t) (Real.sin θ), mul_comm (Real.sin t) (Real.sin θ)]
    abel
  unfold sphere2TrigIntegral
  rw [he]
  exact (sphere2Isometry_measurePreserving R).integral_comp e.measurableEmbedding f

/-- The angular second derivative integrates to zero for each coordinate-plane rotation. -/
theorem latitudeRotation_second_integral_zero (P : Polynomial4) (ω : Sphere3)
    (J : E3 →ₗᵢ[ℝ] E4) (θ : ℝ) (k : Fin 3) :
    (∫ ζ, polynomialCurveSecond P
      (Real.cos θ • (ω : E4) + Real.sin θ • J (ζ : E3))
      (latitudeRotationSin J θ k ζ) (-(latitudeRotationCos J θ k ζ)) ∂sphere2Measure) =
      0 := by
  have h := (sphere2TrigIntegral_derivatives P (latitudeRotationBase ω J θ k)
    (latitudeRotationCos J θ k) (latitudeRotationSin J θ k) 0).2
  rw [latitudeRotation_integral_const P ω J θ k] at h
  simp only [deriv_const', deriv_const, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
    add_zero, zero_add, neg_zero, neg_one_smul, latitudeRotation_at_zero] at h
  exact h.symm


/-- The latitude average satisfies the homogeneous harmonic differential equation. -/
theorem latitudeAverage_ode (l : ℕ) (P : Polynomial4)
    (hP : IsHarmonicDegree l P) (ω : Sphere3) (J : E3 →ₗᵢ[ℝ] E4)
    (hJ : ∀ z : E3, inner ℝ (ω : E4) (J z) = 0)
    (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    deriv (deriv (latitudeAverage P ω J)) θ +
      2 * Real.cos θ / Real.sin θ * deriv (latitudeAverage P ω J) θ +
        (l : ℝ) * ((l : ℝ) + 2) * latitudeAverage P ω J θ = 0 := by
  let s := Real.sin θ
  let c := Real.cos θ
  have hs : s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  let a : C(Sphere2, E4) := ContinuousMap.const Sphere2 0
  let b : C(Sphere2, E4) := ContinuousMap.const Sphere2 (ω : E4)
  let q : C(Sphere2, E4) := ⟨fun ζ => J (ζ : E3), J.continuous.comp continuous_subtype_val⟩
  let U := sphere2TrigIntegral P a b q
  have hU : ContDiff ℝ 2 U := sphere2TrigIntegral_contDiff P a b q
  let x (ζ : Sphere2) := c • (ω : E4) + s • J (ζ : E3)
  let v (ζ : Sphere2) := (-s) • (ω : E4) + c • J (ζ : E3)
  have hx : Continuous x := by
    change Continuous (fun ζ : Sphere2 => c • (ω : E4) + s • q ζ)
    exact (continuous_const : Continuous (fun _ : Sphere2 => c • (ω : E4))).add
      (q.continuous.const_smul s)
  have hv : Continuous v := by
    change Continuous (fun ζ : Sphere2 => (-s) • (ω : E4) + c • q ζ)
    exact (continuous_const : Continuous (fun _ : Sphere2 => (-s) • (ω : E4))).add
      (q.continuous.const_smul c)
  let f₀ (ζ : Sphere2) := polynomialValue P (x ζ)
  let f₁ (ζ : Sphere2) := polynomialCurveFirst P (x ζ) (v ζ)
  let f₂ (ζ : Sphere2) := polynomialCurveSecond P (x ζ) (v ζ) (-x ζ)
  let g (k : Fin 3) (ζ : Sphere2) := polynomialCurveSecond P (x ζ)
    (latitudeRotationSin J θ k ζ) (-(latitudeRotationCos J θ k ζ))
  have hpoint (t : ℝ) (ζ : Sphere2) :
      a ζ + Real.cos t • b ζ + Real.sin t • q ζ =
        Real.cos t • (ω : E4) + Real.sin t • J (ζ : E3) := by
    change (0 : E4) + Real.cos t • (ω : E4) + Real.sin t • J (ζ : E3) = _
    rw [zero_add]
  have h₀ : U θ = ∫ ζ, f₀ ζ ∂sphere2Measure := by
    change (∫ ζ, polynomialValue P (a ζ + Real.cos θ • b ζ + Real.sin θ • q ζ)
      ∂sphere2Measure) = _
    apply integral_congr_ae
    filter_upwards [] with ζ
    exact congrArg (polynomialValue P) (hpoint θ ζ)
  have h₁ : deriv U θ = ∫ ζ, f₁ ζ ∂sphere2Measure := by
    change deriv (sphere2TrigIntegral P a b q) θ = _
    rw [(sphere2TrigIntegral_derivatives P a b q θ).1]
    apply integral_congr_ae
    filter_upwards [] with ζ
    exact congrArg (fun y => polynomialCurveFirst P y (v ζ)) (hpoint θ ζ)
  have he (ζ : Sphere2) : (-Real.cos θ) • b ζ + (-Real.sin θ) • q ζ = -x ζ := by
    change (-c) • (ω : E4) + (-s) • J (ζ : E3) = _
    simp only [neg_smul, x]
    abel
  have h₂ : deriv (deriv U) θ = ∫ ζ, f₂ ζ ∂sphere2Measure := by
    change deriv (deriv (sphere2TrigIntegral P a b q)) θ = _
    rw [(sphere2TrigIntegral_derivatives P a b q θ).2]
    apply integral_congr_ae
    filter_upwards [] with ζ
    rw [hpoint, he]
    rfl
  have hg (k : Fin 3) : (∫ ζ, g k ζ ∂sphere2Measure) = 0 :=
    latitudeRotation_second_integral_zero P ω J θ k
  have hi₀ : Integrable f₀ sphere2Measure :=
    sphere2_integrable_continuous _ ((polynomialValue_continuous P).comp hx)
  have hi₁ : Integrable f₁ sphere2Measure :=
    sphere2_integrable_continuous _ (polynomialCurveFirst_continuous P x v hx hv)
  have hi₂ : Integrable f₂ sphere2Measure :=
    sphere2_integrable_continuous _
      (polynomialCurveSecond_continuous P x v (fun ζ => -x ζ) hx hv hx.neg)
  have hig (k : Fin 3) : Integrable (g k) sphere2Measure :=
    sphere2_integrable_continuous _ (polynomialCurveSecond_continuous P x _ _ hx
      (latitudeRotationSin J θ k).continuous (latitudeRotationCos J θ k).continuous.neg)
  let L : ℝ := s ^ 2 * (l : ℝ) * ((l : ℝ) + 2)
  have hp (ζ : Sphere2) :
      s ^ 2 * f₂ ζ + (2 * c * s) * f₁ ζ + L * f₀ ζ + (∑ k : Fin 3, g k ζ) = 0 :=
    latitudePolynomial_identity l P hP ω J hJ θ (ζ : E3) (sphere2_norm ζ)
  have hsum : (∫ ζ, s ^ 2 * f₂ ζ + (2 * c * s) * f₁ ζ + L * f₀ ζ +
      (∑ k : Fin 3, g k ζ) ∂sphere2Measure) = 0 := by
    simp only [hp, integral_zero]
  have hI₂ : Integrable (fun ζ => s ^ 2 * f₂ ζ) sphere2Measure := hi₂.const_mul _
  have hI₁ : Integrable (fun ζ => (2 * c * s) * f₁ ζ) sphere2Measure := hi₁.const_mul _
  have hI₀ : Integrable (fun ζ => L * f₀ ζ) sphere2Measure := hi₀.const_mul _
  have hI₂₁ : Integrable (fun ζ => s ^ 2 * f₂ ζ + (2 * c * s) * f₁ ζ)
      sphere2Measure := hI₂.add hI₁
  have hI₂₁₀ : Integrable (fun ζ => s ^ 2 * f₂ ζ + (2 * c * s) * f₁ ζ + L * f₀ ζ)
      sphere2Measure := hI₂₁.add hI₀
  have hIg : Integrable (fun ζ => ∑ k : Fin 3, g k ζ) sphere2Measure :=
    integrable_finsetSum Finset.univ (fun k _ => hig k)
  have hangular : (∫ ζ, ∑ k : Fin 3, g k ζ ∂sphere2Measure) = 0 := by
    rw [integral_finsetSum (Finset.univ : Finset (Fin 3)) (f := g) (fun k _ => hig k)]
    simp only [hg, Finset.sum_const_zero]
  have hsplit :
      (∫ ζ, s ^ 2 * f₂ ζ + (2 * c * s) * f₁ ζ + L * f₀ ζ +
        (∑ k : Fin 3, g k ζ) ∂sphere2Measure) =
        s ^ 2 * deriv (deriv U) θ + (2 * c * s) * deriv U θ + L * U θ := by
    calc
      _ = (∫ ζ, s ^ 2 * f₂ ζ + (2 * c * s) * f₁ ζ + L * f₀ ζ ∂sphere2Measure) +
          (∫ ζ, ∑ k : Fin 3, g k ζ ∂sphere2Measure) :=
        integral_add hI₂₁₀ hIg
      _ = ∫ ζ, s ^ 2 * f₂ ζ + (2 * c * s) * f₁ ζ + L * f₀ ζ ∂sphere2Measure := by
        rw [hangular, add_zero]
      _ = (∫ ζ, s ^ 2 * f₂ ζ + (2 * c * s) * f₁ ζ ∂sphere2Measure) +
          (∫ ζ, L * f₀ ζ ∂sphere2Measure) :=
        integral_add hI₂₁ hI₀
      _ = (∫ ζ, s ^ 2 * f₂ ζ ∂sphere2Measure) +
          (∫ ζ, (2 * c * s) * f₁ ζ ∂sphere2Measure) +
          (∫ ζ, L * f₀ ζ ∂sphere2Measure) :=
        congrArg (fun t : ℝ => t + ∫ ζ, L * f₀ ζ ∂sphere2Measure) (integral_add hI₂ hI₁)
      _ = _ := by
        rw [integral_const_mul (s ^ 2) f₂, integral_const_mul (2 * c * s) f₁,
          integral_const_mul L f₀, ← h₂, ← h₁, ← h₀]
  rw [hsplit] at hsum
  have hA : latitudeAverage P ω J = fun t => U t / (4 * Real.pi) := by
    funext t
    change (∫ ζ, polynomialValue P (Real.cos t • (ω : E4) +
      Real.sin t • J (ζ : E3)) ∂sphere2Measure) / (4 * Real.pi) =
        (∫ ζ, polynomialValue P (a ζ + Real.cos t • b ζ + Real.sin t • q ζ)
          ∂sphere2Measure) / (4 * Real.pi)
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ζ
    exact congrArg (polynomialValue P) (hpoint t ζ).symm
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hU₂ : ContDiff ℝ (1 + 1) U := hU
  have hU' : ContDiff ℝ 1 (deriv U) := (contDiff_succ_iff_deriv.mp hU₂).2.2
  have hA₁ (t : ℝ) : deriv (latitudeAverage P ω J) t = deriv U t / (4 * Real.pi) := by
    rw [hA]
    exact ((hUd t).hasDerivAt.div_const (4 * Real.pi)).deriv
  have hA₂ : deriv (deriv (latitudeAverage P ω J)) θ =
      deriv (deriv U) θ / (4 * Real.pi) := by
    rw [funext hA₁]
    exact (((hU'.differentiable one_ne_zero) θ).hasDerivAt.div_const (4 * Real.pi)).deriv
  rw [hA₂, hA₁ θ, hA]
  change deriv (deriv U) θ / (4 * Real.pi) +
      2 * c / s * (deriv U θ / (4 * Real.pi)) +
      (l : ℝ) * ((l : ℝ) + 2) * (U θ / (4 * Real.pi)) = 0
  calc
    _ = (s ^ 2 * deriv (deriv U) θ + (2 * c * s) * deriv U θ + L * U θ) /
        (4 * Real.pi * s ^ 2) := by
      dsimp [L]
      field_simp [hs, Real.pi_ne_zero]
    _ = 0 := by rw [hsum, zero_div]

/-- Multiplication by sine removes the first derivative from the latitude equation. -/
def latitudeSine (P : Polynomial4) (ω : Sphere3)
    (J : E3 →ₗᵢ[ℝ] E4) (θ : ℝ) : ℝ :=
  Real.sin θ * latitudeAverage P ω J θ

/-- The sine-weighted latitude average solves a constant-coefficient initial-value problem. -/
theorem latitudeSine_ode (l : ℕ) (P : Polynomial4)
    (hP : IsHarmonicDegree l P) (ω : Sphere3) (J : E3 →ₗᵢ[ℝ] E4)
    (hJ : ∀ z : E3, inner ℝ (ω : E4) (J z) = 0) :
    latitudeSine P ω J 0 = 0 ∧
      deriv (latitudeSine P ω J) 0 = spherePolynomial P ω ∧
        ∀ θ ∈ Set.Ioo 0 Real.pi,
          deriv (deriv (latitudeSine P ω J)) θ +
            ((l : ℝ) + 1) ^ 2 * latitudeSine P ω J θ = 0 := by
  let A := latitudeAverage P ω J
  have hA : ContDiff ℝ 2 A := latitudeAverage_contDiff P ω J
  have hA₂ : ContDiff ℝ (1 + 1) A := hA
  have hAd : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hA' : ContDiff ℝ 1 (deriv A) := (contDiff_succ_iff_deriv.mp hA₂).2.2
  have hAd' : Differentiable ℝ (deriv A) := hA'.differentiable one_ne_zero
  have hA0 : A 0 = spherePolynomial P ω := by
    let : IsFiniteMeasure sphere2Measure := by
      unfold sphere2Measure
      infer_instance
    change (∫ ζ, polynomialValue P
      (Real.cos 0 • (ω : E4) + Real.sin 0 • J (ζ : E3)) ∂sphere2Measure) /
        (4 * Real.pi) = spherePolynomial P ω
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    rw [integral_const, Measure.real, sphere2_area, smul_eq_mul]
    unfold spherePolynomial
    field_simp [Real.pi_ne_zero]
  have hd (t : ℝ) : deriv (latitudeSine P ω J) t =
      Real.cos t * A t + Real.sin t * deriv A t :=
    ((Real.hasDerivAt_sin t).mul (hAd t).hasDerivAt).deriv
  have hdd (t : ℝ) : deriv (deriv (latitudeSine P ω J)) t =
      (-Real.sin t * A t + Real.cos t * deriv A t) +
        (Real.cos t * deriv A t + Real.sin t * deriv (deriv A) t) := by
    rw [funext hd]
    exact (((Real.hasDerivAt_cos t).mul (hAd t).hasDerivAt).add
      ((Real.hasDerivAt_sin t).mul (hAd' t).hasDerivAt)).deriv
  refine ⟨by simp [latitudeSine], ?_, ?_⟩
  · rw [hd, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, hA0]
  · intro θ hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have he : deriv (deriv A) θ + 2 * Real.cos θ / Real.sin θ * deriv A θ +
        (l : ℝ) * ((l : ℝ) + 2) * A θ = 0 :=
      latitudeAverage_ode l P hP ω J hJ θ hθ
    rw [hdd]
    change (-Real.sin θ * A θ + Real.cos θ * deriv A θ) +
      (Real.cos θ * deriv A θ + Real.sin θ * deriv (deriv A) θ) +
      ((l : ℝ) + 1) ^ 2 * (Real.sin θ * A θ) = 0
    calc
      _ = Real.sin θ * (deriv (deriv A) θ + 2 * Real.cos θ / Real.sin θ * deriv A θ +
          (l : ℝ) * ((l : ℝ) + 2) * A θ) := by
        field_simp [hs.ne']; ring
      _ = 0 := by rw [he, mul_zero]

/-- The explicit latitude-average formula for a homogeneous harmonic polynomial. -/
theorem latitudeAverage_formula (l : ℕ) (P : Polynomial4)
    (hP : IsHarmonicDegree l P) (ω : Sphere3) (J : E3 →ₗᵢ[ℝ] E4)
    (hJ : ∀ z : E3, inner ℝ (ω : E4) (J z) = 0)
    (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    latitudeAverage P ω J θ =
      spherePolynomial P ω * Real.sin (((l : ℝ) + 1) * θ) /
        (((l : ℝ) + 1) * Real.sin θ) := by

  let k : ℝ := (l : ℝ) + 1
  let c : ℝ := spherePolynomial P ω
  let u := latitudeSine P ω J
  let v : ℝ → ℝ := fun t => c / k * Real.sin (k * t)
  have hk : 0 < k := by dsimp [k]; positivity
  have hu : ContDiff ℝ 2 u :=
    Real.contDiff_sin.mul (latitudeAverage_contDiff P ω J)
  have hu₂ : ContDiff ℝ (1 + 1) u := hu
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hud' : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu₂).2.2
  have hudd : Differentiable ℝ (deriv u) := hud'.differentiable one_ne_zero
  obtain ⟨hu0, hu'0, hode⟩ := latitudeSine_ode l P hP ω J hJ
  change u 0 = 0 at hu0
  change deriv u 0 = c at hu'0
  have hv (t : ℝ) : HasDerivAt v (c * Real.cos (k * t)) t := by
    have hd := ((Real.hasDerivAt_sin (k * t)).comp t
      ((hasDerivAt_id t).const_mul k)).const_mul (c / k)
    apply hd.congr_deriv
    change c / k * (Real.cos (k * t) * (k * 1)) = c * Real.cos (k * t)
    field_simp [hk.ne']
  have hv' (t : ℝ) :
      HasDerivAt (fun s => c * Real.cos (k * s)) (-(k ^ 2) * v t) t := by
    have hd := ((Real.hasDerivAt_cos (k * t)).comp t
      ((hasDerivAt_id t).const_mul k)).const_mul c
    apply hd.congr_deriv
    change c * (-Real.sin (k * t) * (k * 1)) =
      -(k ^ 2) * (c / k * Real.sin (k * t))
    field_simp [hk.ne']
  let w : ℝ → ℝ := fun t => u t - v t
  let z : ℝ → ℝ := fun t => deriv u t - c * Real.cos (k * t)
  have hw (t : ℝ) : HasDerivAt w (z t) t := (hud t).hasDerivAt.sub (hv t)
  have hz (t : ℝ) (ht : t ∈ Set.Ioo 0 Real.pi) :
      HasDerivAt z (-(k ^ 2) * w t) t := by
    have he := hode t ht
    change deriv (deriv u) t + k ^ 2 * u t = 0 at he
    have hd := (hudd t).hasDerivAt.sub (hv' t)
    apply hd.congr_deriv
    change deriv (deriv u) t - (-(k ^ 2) * v t) = -(k ^ 2) * (u t - v t)
    linarith only [he]
  let E : ℝ → ℝ := fun t => z t ^ 2 + k ^ 2 * w t ^ 2
  have hE : Continuous E := by
    have hvd : Differentiable ℝ v := fun t => (hv t).differentiableAt
    have hwc : Continuous w := hud.continuous.sub hvd.continuous
    have hzc : Continuous z := hud'.continuous.sub (by fun_prop)
    exact (hzc.pow 2).add (continuous_const.mul (hwc.pow 2))
  have hE' (t : ℝ) (ht : t ∈ Set.Ioo 0 θ) : HasDerivAt E 0 t := by
    have hh : t ∈ Set.Ioo 0 Real.pi := ⟨ht.1, ht.2.trans hθ.2⟩
    have hd := ((hz t hh).pow 2).add (((hw t).pow 2).const_mul (k ^ 2))
    exact hd.congr_deriv (by ring)
  have hE0 : E 0 = 0 := by simp [E, z, w, v, hu0, hu'0]
  obtain ⟨t, ht, he⟩ :=
    exists_hasDerivAt_eq_slope E (fun _ => 0) hθ.1 hE.continuousOn hE'
  have hEθ : E θ = 0 := by
    simp only [hE0, sub_zero] at he
    have hh := (div_eq_iff hθ.1.ne').mp he.symm
    simpa only [zero_mul] using hh
  have hmul : k ^ 2 * w θ ^ 2 = 0 := by
    change z θ ^ 2 + k ^ 2 * w θ ^ 2 = 0 at hEθ
    have hn : 0 ≤ k ^ 2 * w θ ^ 2 := by positivity
    linarith only [hEθ, hn, sq_nonneg (z θ)]
  have hw2 := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hk.ne')
  rw [pow_two] at hw2
  have hw0 : w θ = 0 := (mul_eq_zero.mp hw2).elim id id
  have huv : u θ = v θ := sub_eq_zero.mp hw0
  change Real.sin θ * latitudeAverage P ω J θ = c / k * Real.sin (k * θ) at huv
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  change latitudeAverage P ω J θ = c * Real.sin (k * θ) / (k * Real.sin θ)
  apply (eq_div_iff (mul_ne_zero hk.ne' hs.ne')).mpr
  calc
    _ = k * (Real.sin θ * latitudeAverage P ω J θ) := by ring
    _ = _ := by rw [huv]; field_simp [hk.ne']

/-- Polynomial restrictions to the unit sphere are square integrable. -/
theorem spherePolynomial_memLp (P : Polynomial4) :
    MemLp (spherePolynomial P) 2 sphereMeasure := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  have hc : Continuous (spherePolynomial P) := by
    let c : Fin 4 → C(Sphere3, ℝ) := fun i =>
      ⟨fun ω => (ω : E4) i, criticalCore_sphere_coord_continuous i⟩
    let F : Polynomial4 →ₐ[ℝ] C(Sphere3, ℝ) := MvPolynomial.aeval c
    have he : (fun ω : Sphere3 => (F P) ω) = spherePolynomial P := by
      funext ω
      have hh := MvPolynomial.comp_aeval_apply (f := c)
        (ContinuousMap.evalAlgHom ℝ ℝ ω) P
      change (F P) ω = spherePolynomial P ω at hh
      exact hh
    rw [← he]
    exact (F P).continuous
  obtain ⟨C, _, d, hd⟩ := polynomial_growth P
  refine MemLp.of_bound hc.aestronglyMeasurable (C * (2 : ℝ) ^ d) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  simpa only [Real.norm_eq_abs, spherePolynomial, criticalCore_sphere_norm,
    (by norm_num : (1 : ℝ) + 1 = 2)] using hd (ω : E4)

/-- A pole and its tangent isometry give an orthogonal change of ambient coordinates. -/
theorem exists_latitude_isometry (ω : Sphere3) (J : E3 →ₗᵢ[ℝ] E4)
    (hJ : ∀ z : E3, inner ℝ (ω : E4) (J z) = 0) :
    ∃ A : E4 ≃ₗᵢ[ℝ] E4, ∀ x : E4,
      A x = J (stereographicHorizontal x) - x 3 • (ω : E4) := by
  let L : E4 →ₗ[ℝ] E4 := J.toLinearMap.comp stereographicHorizontal.toLinearMap -
    (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).toLinearMap.smulRight (ω : E4)
  have hL (x : E4) : L x = J (stereographicHorizontal x) - x 3 • (ω : E4) := rfl
  have hn (x : E4) : ‖L x‖ = ‖x‖ := by
    have hh : ‖stereographicHorizontal x‖ ^ 2 + (x 3) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq x, Fin.sum_univ_castSucc,
        EuclideanSpace.real_norm_sq_eq (stereographicHorizontal x)]
      rfl
    have hs : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hL, norm_sub_sq_real, real_inner_smul_right,
        real_inner_comm (ω : E4) (J (stereographicHorizontal x)), hJ,
        J.norm_map, norm_smul, Real.norm_eq_abs, criticalCore_sphere_norm, mul_one, sq_abs]
      linarith only [hh]
    calc
      _ = Real.sqrt (‖L x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by rw [hs, Real.sqrt_sq (norm_nonneg _)]
  let B : E4 →ₗᵢ[ℝ] E4 := { L with norm_map' := hn }
  have hsurj : Function.Surjective B :=
    LinearMap.injective_iff_surjective.mp B.injective
  exact ⟨LinearIsometryEquiv.ofSurjective B hsurj, fun x => hL x⟩

/-- Polar integration in three dimensions with an arbitrary integrable density. -/
theorem integral_e3_sphere2_radial (F : E3 → ℝ) (hF : Integrable F) :
    IntegrableOn (fun r : ℝ =>
      r ^ 2 * ∫ ζ : Sphere2, F (r • (ζ : E3)) ∂sphere2Measure) (Set.Ioi 0) ∧
      (∫ x : E3, F x) = ∫ r in Set.Ioi (0 : ℝ),
        r ^ 2 * ∫ ζ : Sphere2, F (r • (ζ : E3)) ∂sphere2Measure := by
  let : IsFiniteMeasure sphere2Measure := by
    unfold sphere2Measure
    infer_instance
  let e := homeomorphUnitSphereProd E3
  let G : Sphere2 × Set.Ioi (0 : ℝ) → ℝ := fun z => F (e.symm z : E3)
  have hp : MeasurePreserving e ((volume : Measure E3).comap Subtype.val)
      (sphere2Measure.prod (Measure.volumeIoiPow 2)) := by
    simpa only [e, sphere2Measure, finrank_euclideanSpace_fin, Nat.reduceSub] using
      (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hsub : Integrable (fun x : ({(0 : E3)}ᶜ : Set E3) => F (x : E3))
      ((volume : Measure E3).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hF.integrableOn
  have he : G ∘ e = fun x : ({(0 : E3)}ᶜ : Set E3) => F (x : E3) := by
    funext x
    change F (e.symm (e x) : E3) = F (x : E3)
    rw [e.symm_apply_apply]
  have hG : Integrable G (sphere2Measure.prod (Measure.volumeIoiPow 2)) := by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding e)).mp
    rw [he]
    exact hsub
  have hGe : G = fun z : Sphere2 × Set.Ioi (0 : ℝ) =>
      F ((z.2 : ℝ) • (z.1 : E3)) := by
    funext z
    change F ((homeomorphUnitSphereProd E3).symm z : E3) = _
    rw [homeomorphUnitSphereProd_symm_apply_coe]
  let H : ℝ → ℝ := fun r => ∫ ζ : Sphere2, F (r • (ζ : E3)) ∂sphere2Measure
  have hH : Integrable (fun r : Set.Ioi (0 : ℝ) => H r) (Measure.volumeIoiPow 2) := by
    have hi := hG.integral_prod_right
    rw [hGe] at hi
    exact hi
  have hm : Measurable (fun r : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal ((r : ℝ) ^ 2)) :=
    (measurable_subtype_coe.pow_const 2).ennreal_ofReal
  have hi : Integrable (fun r : Set.Ioi (0 : ℝ) => (r : ℝ) ^ 2 * H r)
      ((volume : Measure ℝ).comap Subtype.val) := by
    unfold Measure.volumeIoiPow at hH
    have h := (integrable_withDensity_iff_integrable_smul' hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hH
    refine h.congr (Filter.Eventually.of_forall fun r => ?_)
    change (ENNReal.ofReal ((r : ℝ) ^ 2)).toReal • H (r : ℝ) =
      (r : ℝ) ^ 2 * H (r : ℝ)
    rw [ENNReal.toReal_ofReal (sq_nonneg (r : ℝ)), smul_eq_mul]
  refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hi, ?_⟩
  calc
    (∫ x : E3, F x) =
        ∫ x : ({(0 : E3)}ᶜ : Set E3), F (x : E3) ∂(volume.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,
        restrict_compl_singleton]
    _ = ∫ z, G z ∂sphere2Measure.prod (Measure.volumeIoiPow 2) := by
      rw [← hp.integral_comp (Homeomorph.measurableEmbedding e)]
      simp [G]
    _ = ∫ r : Set.Ioi (0 : ℝ), H r ∂Measure.volumeIoiPow 2 := by
      rw [integral_prod_symm G hG, hGe]
    _ = ∫ r : Set.Ioi (0 : ℝ), (r : ℝ) ^ 2 * H r ∂(volume.comap Subtype.val) := by
      unfold Measure.volumeIoiPow
      rw [integral_withDensity_eq_integral_toReal_smul hm
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
        (fun r : Set.Ioi (0 : ℝ) => H (r : ℝ))]
      apply integral_congr_ae
      filter_upwards [] with r
      change (ENNReal.ofReal ((r : ℝ) ^ 2)).toReal • H (r : ℝ) =
        (r : ℝ) ^ 2 * H (r : ℝ)
      rw [ENNReal.toReal_ofReal (sq_nonneg (r : ℝ)), smul_eq_mul]
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r ^ 2 * H r)

/-- The stereographic radial parameter is the tangent of half the latitude angle. -/
theorem latitude_arctan_trig (r : ℝ) :
    Real.cos (2 * Real.arctan r) = (1 - r ^ 2) / (1 + r ^ 2) ∧
      Real.sin (2 * Real.arctan r) = 2 * r / (1 + r ^ 2) := by
  have hD : 0 < 1 + r ^ 2 := by positivity
  constructor
  · rw [Real.cos_two_mul, Real.cos_sq_arctan]
    field_simp [hD.ne']; ring
  · rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc,
      div_mul_div_comm, mul_one, ← pow_two, Real.sq_sqrt hD.le]
    ring

/-- Radial stereographic points become latitude points after the orthogonal coordinate change. -/
theorem stereographic_latitude_point (ω : Sphere3) (J : E3 →ₗᵢ[ℝ] E4)
    (A : E4 ≃ₗᵢ[ℝ] E4)
    (hA : ∀ x : E4, A x = J (stereographicHorizontal x) - x 3 • (ω : E4))
    (r : ℝ) (hr : 0 < r) (ζ : Sphere2) :
    A (stereographicVector (r • (ζ : E3))) =
      Real.cos (2 * Real.arctan r) • (ω : E4) +
        Real.sin (2 * Real.arctan r) • J (ζ : E3) := by
  have hz : ‖(ζ : E3)‖ = 1 := by
    have h := ζ.property
    rwa [Metric.mem_sphere, dist_zero_right] at h
  have hn : ‖r • (ζ : E3)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hz, mul_one]
  have hh : stereographicHorizontal (stereographicVector (r • (ζ : E3))) =
      (2 * r / (1 + r ^ 2)) • (ζ : E3) := by
    apply PiLp.ext
    intro i
    change stereographicVector (r • (ζ : E3)) i.castSucc = _
    rw [criticalCore_stereo_castSucc, hn]
    change 2 * (r * (ζ : E3) i) / (1 + r ^ 2) =
      (2 * r / (1 + r ^ 2)) * (ζ : E3) i
    ring
  obtain ⟨hc, hs⟩ := latitude_arctan_trig r
  rw [hA, hh, map_smul, criticalCore_stereo_last, hn, hc, hs, sub_eq_add_neg, ← neg_smul]
  have he : -((r ^ 2 - 1) / (1 + r ^ 2)) = (1 - r ^ 2) / (1 + r ^ 2) := by ring
  rw [he, add_comm]

/-- The chord length of a latitude point is twice the sine of the half angle. -/
theorem stereographic_latitude_distance (ω : Sphere3) (J : E3 →ₗᵢ[ℝ] E4)
    (hJ : ∀ z : E3, inner ℝ (ω : E4) (J z) = 0)
    (A : E4 ≃ₗᵢ[ℝ] E4)
    (hA : ∀ x : E4, A x = J (stereographicHorizontal x) - x 3 • (ω : E4))
    (r : ℝ) (hr : 0 < r) (ζ : Sphere2) :
    ‖(ω : E4) - A (stereographicVector (r • (ζ : E3)))‖ =
      2 * Real.sin (Real.arctan r) := by
  let ν := A (stereographicVector (r • (ζ : E3)))
  have hn : ‖ν‖ = 1 := by
    change ‖A (stereographicVector (r • (ζ : E3)))‖ = 1
    rw [A.norm_map]
    exact criticalCore_sphere_norm (stereographic _)
  have hi : inner ℝ (ω : E4) ν = Real.cos (2 * Real.arctan r) := by
    change inner ℝ (ω : E4) (A (stereographicVector (r • (ζ : E3)))) = _
    rw [stereographic_latitude_point ω J A hA r hr ζ, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hJ, real_inner_self_eq_norm_sq,
      criticalCore_sphere_norm]
    ring
  have hcos := Real.cos_two_mul (Real.arctan r)
  have htrig := Real.sin_sq_add_cos_sq (Real.arctan r)
  have hsq : ‖(ω : E4) - ν‖ ^ 2 = (2 * Real.sin (Real.arctan r)) ^ 2 := by
    rw [norm_sub_sq_real, hn, criticalCore_sphere_norm, hi, hcos]
    nlinarith only [htrig]
  have hs : 0 ≤ 2 * Real.sin (Real.arctan r) :=
    mul_nonneg (by norm_num) (Real.sin_arctan_nonneg.mpr hr.le)
  calc
    _ = Real.sqrt (‖(ω : E4) - ν‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [hsq, Real.sqrt_sq hs]

/-- The half-angle stereographic change of variables covers the open latitude interval. -/
theorem latitude_arctan_image :
    (fun r : ℝ => 2 * Real.arctan r) '' Set.Ioi 0 = Set.Ioo 0 Real.pi := by
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hp : 0 < Real.arctan r := Real.arctan_pos.mpr hr
    have hq := Real.arctan_lt_pi_div_two r
    exact ⟨by linarith, by linarith⟩
  · intro ht
    have hp : 0 < t / 2 := by linarith [ht.1]
    have hq : t / 2 < Real.pi / 2 := by linarith [ht.2]
    refine ⟨Real.tan (t / 2), Real.tan_pos_of_pos_of_lt_pi_div_two hp hq, ?_⟩
    change 2 * Real.arctan (Real.tan (t / 2)) = t
    rw [Real.arctan_tan (by linarith [Real.pi_pos]) hq]
    ring

/-- Substitution of the half-angle stereographic parameter in a latitude integral. -/
theorem latitude_integral_arctan (G : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..Real.pi, G t) =
      ∫ r in Set.Ioi (0 : ℝ), 2 / (1 + r ^ 2) * G (2 * Real.arctan r) := by
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => 2 * Real.arctan x)
      (2 / (1 + r ^ 2)) r := by
    exact ((Real.hasDerivAt_arctan r).const_mul 2).congr_deriv (by ring)
  have hj : Set.InjOn (fun r : ℝ => 2 * Real.arctan r) (Set.Ioi 0) := by
    intro a _ b _ hab
    apply Real.arctan_injective
    linarith only [hab]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← latitude_arctan_image]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r _ => (hd r).hasDerivWithinAt) hj G]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  change |2 / (1 + r ^ 2)| • G (2 * Real.arctan r) =
    2 / (1 + r ^ 2) * G (2 * Real.arctan r)
  rw [abs_of_pos (by positivity : 0 < 2 / (1 + r ^ 2)), smul_eq_mul]

/-- Latitude integration of the spherical Newton kernel against a polynomial. -/
theorem sphereOperator_latitude (P : Polynomial4) (ω : Sphere3)
    (J : E3 →ₗᵢ[ℝ] E4)
    (hJ : ∀ z : E3, inner ℝ (ω : E4) (J z) = 0) :
    sphereOperator (spherePolynomial P) ω =
      15 / 4 * ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ ^ 2 / (2 * Real.sin (θ / 2)) * latitudeAverage P ω J θ := by
  let f : Sphere3 → ℝ := fun ν => spherePolynomial P ν / ‖(ω : E4) - (ν : E4)‖
  have hf : Integrable f sphereMeasure :=
    sphere_kernel_mul_integrable (spherePolynomial P) (spherePolynomial_memLp P) ω
  obtain ⟨A, hA⟩ := exists_latitude_isometry ω J hJ
  let g : Sphere3 → ℝ := fun ν => f (sphereIsometry A ν)
  have hg : Integrable g sphereMeasure :=
    ((sphereIsometry_measurePreserving A).integrable_comp hf.aestronglyMeasurable).mpr hf
  let F : E3 → ℝ := fun x => 8 / (1 + ‖x‖ ^ 2) ^ 3 * g (stereographic x)
  have hF : Integrable F := (stereographic_integral g hg).1
  have hpolar := integral_e3_sphere2_radial F hF
  let G : ℝ → ℝ := fun t =>
    Real.sin t ^ 2 / (2 * Real.sin (t / 2)) * latitudeAverage P ω J t
  have hr (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) :
      r ^ 2 * (∫ ζ : Sphere2, F (r • (ζ : E3)) ∂sphere2Measure) =
        (4 * Real.pi) * (2 / (1 + r ^ 2) * G (2 * Real.arctan r)) := by
    let D : ℝ := 1 + r ^ 2
    have hD : 0 < D := by dsimp [D]; positivity
    have hs : 0 < Real.sin (Real.arctan r) := Real.sin_arctan_pos.mpr hr
    have he (ζ : Sphere2) : F (r • (ζ : E3)) =
        (8 / D ^ 3 / (2 * Real.sin (Real.arctan r))) *
          polynomialValue P (Real.cos (2 * Real.arctan r) • (ω : E4) +
            Real.sin (2 * Real.arctan r) • J (ζ : E3)) := by
      have hz : ‖(ζ : E3)‖ = 1 := by
        have h := ζ.property
        rwa [Metric.mem_sphere, dist_zero_right] at h
      have hn : ‖r • (ζ : E3)‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hz, mul_one]
      change 8 / (1 + ‖r • (ζ : E3)‖ ^ 2) ^ 3 *
        (polynomialValue P (A (stereographicVector (r • (ζ : E3)))) /
          ‖(ω : E4) - A (stereographicVector (r • (ζ : E3)))‖) = _
      rw [hn, stereographic_latitude_distance ω J hJ A hA r hr ζ,
        stereographic_latitude_point ω J A hA r hr ζ]
      dsimp [D]
      ring
    have hi : (∫ ζ : Sphere2, F (r • (ζ : E3)) ∂sphere2Measure) =
        (8 / D ^ 3 / (2 * Real.sin (Real.arctan r))) *
          (4 * Real.pi * latitudeAverage P ω J (2 * Real.arctan r)) := by
      simp_rw [he]
      rw [integral_const_mul]
      unfold latitudeAverage
      field_simp [Real.pi_ne_zero]
    rw [hi]
    dsimp only [G]
    have hhalf : 2 * Real.arctan r / 2 = Real.arctan r := by ring
    rw [hhalf, (latitude_arctan_trig r).2]
    dsimp only [D]
    field_simp [hD.ne', hs.ne']; ring
  have hrad : IntegrableOn
      (fun r : ℝ => 2 / (1 + r ^ 2) * G (2 * Real.arctan r)) (Set.Ioi 0) := by
    refine (hpolar.1.const_mul (4 * Real.pi)⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr'
    rw [hr r hr']
    field_simp [Real.pi_ne_zero]
  have hchange : (∫ x : E3, F x) = (4 * Real.pi) *
      ∫ t in (0 : ℝ)..Real.pi, G t := by
    rw [hpolar.2, latitude_integral_arctan G, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    exact hr
  have hrot : (∫ ν, g ν ∂sphereMeasure) = ∫ ν, f ν ∂sphereMeasure :=
    (sphereIsometry_measurePreserving A).integral_comp' f
  have hst : (∫ ν, g ν ∂sphereMeasure) = ∫ x : E3, F x :=
    (stereographic_integral g hg).2
  change 15 / (16 * Real.pi) * (∫ ν, f ν ∂sphereMeasure) =
    15 / 4 * ∫ t in (0 : ℝ)..Real.pi, G t
  rw [← hrot, hst, hchange]
  field_simp [Real.pi_ne_zero]; ring

/-- The elementary trigonometric integral determining the spherical eigenvalue. -/
theorem latitude_trigonometric_integral (l : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      Real.cos (θ / 2) * Real.sin (((l : ℝ) + 1) * θ)) =
        ((l : ℝ) + 1) / (((l : ℝ) + 1) ^ 2 - 1 / 4) := by
  let k : ℝ := (l : ℝ) + 1
  let a : ℝ := k + 1 / 2
  let b : ℝ := k - 1 / 2
  have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) l]
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  let F : ℝ → ℝ := fun t => -Real.cos (a * t) / (2 * a) -
    Real.cos (b * t) / (2 * b)
  have hd (t : ℝ) : HasDerivAt F (Real.cos (t / 2) * Real.sin (k * t)) t := by
    have h₁ := ((hasDerivAt_id' t).const_mul a).cos
    have h₂ := ((hasDerivAt_id' t).const_mul b).cos
    have h := (h₁.neg.div_const (2 * a)).sub (h₂.div_const (2 * b))
    apply h.congr_deriv
    have harg₁ : a * t = k * t + t / 2 := by dsimp [a]; ring
    have harg₂ : b * t = k * t - t / 2 := by dsimp [b]; ring
    change -(-Real.sin (a * t) * (a * 1)) / (2 * a) -
      (-Real.sin (b * t) * (b * 1)) / (2 * b) = _
    rw [harg₁, harg₂, Real.sin_add, Real.sin_sub]
    field_simp [ha.ne', hb.ne']; ring
  change (∫ t in (0 : ℝ)..Real.pi, Real.cos (t / 2) * Real.sin (k * t)) =
    k / (k ^ 2 - 1 / 4)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t : ℝ =>
      Real.cos (t / 2) * Real.sin (k * t))).intervalIntegrable _ _)]
  have hs : Real.sin (k * Real.pi) = 0 := by
    have hcast : k = ((l + 1 : ℕ) : ℝ) := by simp [k]
    rw [hcast, Real.sin_nat_mul_pi]
  have hca : Real.cos (a * Real.pi) = 0 := by
    have he : a * Real.pi = k * Real.pi + Real.pi / 2 := by dsimp [a]; ring
    rw [he, Real.cos_add_pi_div_two, hs, neg_zero]
  have hcb : Real.cos (b * Real.pi) = 0 := by
    have he : b * Real.pi = k * Real.pi - Real.pi / 2 := by dsimp [b]; ring
    rw [he, Real.cos_sub_pi_div_two, hs]
  have hab : a * b = k ^ 2 - 1 / 4 := by
    dsimp [a, b]
    ring
  dsimp only [F]
  rw [hca, hcb]
  simp only [neg_zero, zero_div, sub_zero, mul_zero, Real.cos_zero]
  rw [← hab]
  field_simp [ha.ne', hb.ne']
  dsimp [a, b]
  ring

/-- The eigenvalue of the spherical Newton kernel on degree-l harmonic polynomials. -/
def criticalEigenvalue (l : ℕ) : ℝ :=
  15 / ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 3))

/-- Exact action of the spherical Newton operator on a harmonic polynomial. -/
theorem harmonic_sphereOperator (l : ℕ) (P : Polynomial4)
    (hP : IsHarmonicDegree l P) (ω : Sphere3) :
    sphereOperator (spherePolynomial P) ω =
      criticalEigenvalue l * spherePolynomial P ω := by
  obtain ⟨J, hJ⟩ := exists_tangent_isometry ω
  let k : ℝ := (l : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  rw [sphereOperator_latitude P ω J hJ]
  have he : (∫ θ in (0 : ℝ)..Real.pi,
      Real.sin θ ^ 2 / (2 * Real.sin (θ / 2)) * latitudeAverage P ω J θ) =
      ∫ θ in (0 : ℝ)..Real.pi,
        (spherePolynomial P ω / k) * (Real.cos (θ / 2) * Real.sin (k * θ)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
    intro θ hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hhalf : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      calc
        Real.sin θ = Real.sin (2 * (θ / 2)) := congrArg Real.sin (by ring)
        _ = _ := Real.sin_two_mul _
    change Real.sin θ ^ 2 / (2 * Real.sin (θ / 2)) * latitudeAverage P ω J θ =
      (spherePolynomial P ω / k) * (Real.cos (θ / 2) * Real.sin (k * θ))
    rw [latitudeAverage_formula l P hP ω J hJ θ hθ]
    change Real.sin θ ^ 2 / (2 * Real.sin (θ / 2)) *
      (spherePolynomial P ω * Real.sin (k * θ) / (k * Real.sin θ)) = _
    field_simp [hk.ne', hs.ne', hhalf.ne']
    rw [hsin]
    ring
  rw [he, intervalIntegral.integral_const_mul]
  change (15 / 4 : ℝ) * (spherePolynomial P ω / k *
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos (θ / 2) * Real.sin (((l : ℝ) + 1) * θ))) = _
  rw [latitude_trigonometric_integral]
  unfold criticalEigenvalue
  have hden : (2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 3) = 4 * (k ^ 2 - 1 / 4) := by
    dsimp [k]
    ring
  change (15 / 4 : ℝ) * (spherePolynomial P ω / k * (k / (k ^ 2 - 1 / 4))) = _
  rw [div_mul_div_cancel₀ hk.ne', hden]
  calc
    _ = (15 * spherePolynomial P ω / 4) / (k ^ 2 - 1 / 4) := by
      rw [← mul_div_assoc, div_mul_eq_mul_div]
    _ = 15 * spherePolynomial P ω / (4 * (k ^ 2 - 1 / 4)) := by rw [div_div]
    _ = _ := by rw [div_mul_eq_mul_div]

/-- The critical eigenvalues are five, one, and at most three sevenths thereafter. -/
theorem criticalEigenvalue_bounds :
    criticalEigenvalue 0 = 5 ∧ criticalEigenvalue 1 = 1 ∧
      criticalEigenvalue 2 = 3 / 7 ∧
        ∀ l : ℕ, 2 ≤ l → 0 < criticalEigenvalue l ∧ criticalEigenvalue l ≤ 3 / 7 := by
  refine ⟨by norm_num [criticalEigenvalue], by norm_num [criticalEigenvalue],
    by norm_num [criticalEigenvalue], ?_⟩
  intro l hl
  have hl' : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hden : 0 < (2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 3) := by positivity
  unfold criticalEigenvalue
  refine ⟨div_pos (by norm_num) hden, ?_⟩
  apply (div_le_iff₀ hden).mpr
  nlinarith only [hl', sq_nonneg ((l : ℝ) - 2)]

/-- A continuous cutoff removing the north pole. -/
def sphereCutoff (k : ℕ) (ω : Sphere3) : ℝ :=
  min 1 ((k : ℝ) * ‖(ω : E4) - northPoleVector‖)


/-- The north pole is negligible for every spherical integral. -/
theorem sphere_ae_ne_northPole : ∀ᵐ ω ∂sphereMeasure, ω ≠ northPole := by
  rw [ae_iff]
  have he : {ω : Sphere3 | ¬ ω ≠ northPole} = {northPole} := by
    ext ω
    simp
  rw [he, sphereMeasure_northPole]

/-- The cutoff is continuous and lies between zero and one. -/
theorem sphereCutoff_bounds (k : ℕ) (ω : Sphere3) :
    0 ≤ sphereCutoff k ω ∧ sphereCutoff k ω ≤ 1 := by
  unfold sphereCutoff
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- The stereographic inverse is continuous away from its exceptional pole. -/
theorem stereographicInverse_continuousAt (ω : Sphere3) (hω : ω ≠ northPole) :
    ContinuousAt stereographicInverse ω := by
  have hd : 1 - (ω : E4) 3 ≠ 0 :=
    (sub_pos.mpr (criticalCore_last_lt_one ω hω)).ne'
  have h : ContinuousAt (fun ν : Sphere3 => fun i : Fin 3 =>
      (ν : E4) i.castSucc / (1 - (ν : E4) 3)) ω := by
    apply continuousAt_pi.mpr
    intro i
    exact (criticalCore_sphere_coord_continuous i.castSucc).continuousAt.div
      (continuousAt_const.sub (criticalCore_sphere_coord_continuous 3).continuousAt) hd
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.comp h

/-- Cutting off a bounded punctured-sphere function gives a continuous spherical function. -/
theorem sphereCutoff_continuous (q : Core) (k : ℕ) :
    Continuous (fun ω => sphereCutoff k ω * sphereExtension q ω) := by
  have hc : Continuous (sphereCutoff k) := by
    unfold sphereCutoff
    exact continuous_const.min (continuous_const.mul
      (continuous_subtype_val.sub continuous_const).norm)
  apply continuous_iff_continuousAt.mpr
  intro ω
  by_cases hω : ω = northPole
  · subst ω
    have hzero : sphereCutoff k northPole = 0 := by
      simp [sphereCutoff, northPole]
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hd : 0 < ε / (‖q‖ + 1) := by positivity
    have hc₀ : ContinuousAt (sphereCutoff k) northPole := hc.continuousAt
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc₀ (ε / (‖q‖ + 1)) hd
    refine ⟨δ, hδ, fun ν hν => ?_⟩
    have hh := hnear hν
    rw [hzero, Real.dist_eq, sub_zero,
      abs_of_nonneg (sphereCutoff_bounds k ν).1] at hh
    change dist (sphereCutoff k ν * sphereExtension q ν)
      (sphereCutoff k northPole * sphereExtension q northPole) < ε
    rw [Real.dist_eq, hzero, zero_mul, sub_zero, abs_mul,
      abs_of_nonneg (sphereCutoff_bounds k ν).1]
    calc
      _ ≤ sphereCutoff k ν * ‖q‖ :=
        mul_le_mul_of_nonneg_left (sphereExtension_bound q ν) (sphereCutoff_bounds k ν).1
      _ ≤ sphereCutoff k ν * (‖q‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (sphereCutoff_bounds k ν).1
      _ < ε := (lt_div_iff₀ (by positivity : 0 < ‖q‖ + 1)).mp hh
  · exact hc.continuousAt.mul
      (q.continuous.continuousAt.comp (stereographicInverse_continuousAt ω hω))

/-- The spherical cutoffs converge in the square-integral norm. -/
theorem sphereCutoff_L2_limit (q : Core) :
    Filter.Tendsto
      (fun k => sphereL2Norm
        (fun ω => sphereCutoff k ω * sphereExtension q ω - sphereExtension q ω))
      Filter.atTop (𝓝 0) := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  let F : ℕ → Sphere3 → ℝ := fun k ω =>
    (sphereCutoff k ω * sphereExtension q ω - sphereExtension q ω) ^ 2
  have hm (k : ℕ) : AEStronglyMeasurable (F k) sphereMeasure := by
    have h : AEStronglyMeasurable
        (fun ω => sphereCutoff k ω * sphereExtension q ω - sphereExtension q ω)
        sphereMeasure :=
      (sphereCutoff_continuous q k).aestronglyMeasurable.sub (sphereExtension_memLp q).1
    exact h.pow 2
  have hb (k : ℕ) : ∀ᵐ ω ∂sphereMeasure, ‖F k ω‖ ≤ ‖q‖ ^ 2 := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have hc := sphereCutoff_bounds k ω
    have he : |sphereCutoff k ω - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hc.2)]
      linarith
    have h : |sphereCutoff k ω * sphereExtension q ω - sphereExtension q ω| ≤ ‖q‖ := by
      rw [← sub_one_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans
        (by simpa only [one_mul] using sphereExtension_bound q ω)
    change |(sphereCutoff k ω * sphereExtension q ω - sphereExtension q ω) ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (sphereCutoff k ω * sphereExtension q ω -
      sphereExtension q ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hl : ∀ᵐ ω ∂sphereMeasure, Filter.Tendsto (fun k => F k ω)
      Filter.atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [sphere_ae_ne_northPole] with ω hω
    have hd : 0 < ‖(ω : E4) - northPoleVector‖ := by
      apply norm_pos_iff.mpr
      intro h
      exact hω (Subtype.ext (sub_eq_zero.mp h))
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / ‖(ω : E4) - northPoleVector‖)
    apply tendsto_const_nhds.congr'
    apply Filter.eventually_atTop.2
    refine ⟨N, fun n hn => ?_⟩
    have hle : 1 / ‖(ω : E4) - northPoleVector‖ ≤ (n : ℝ) :=
      hN.trans (by exact_mod_cast hn)
    have hmin : sphereCutoff n ω = 1 :=
      min_eq_left ((div_le_iff₀ hd).mp hle)
    simp [F, hmin]
  have hi := tendsto_integral_of_dominated_convergence (μ := sphereMeasure)
    (fun _ : Sphere3 => ‖q‖ ^ 2) hm (integrable_const _) hb hl
  have hi' : Filter.Tendsto (fun k : ℕ => ∫ ω, F k ω ∂sphereMeasure)
      Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using hi
  have hs : ContinuousAt Real.sqrt (0 : ℝ) := Real.continuous_sqrt.continuousAt
  have h := hs.tendsto.comp hi'
  change Filter.Tendsto (fun k : ℕ => Real.sqrt (∫ ω, F k ω ∂sphereMeasure))
    Filter.atTop (𝓝 (Real.sqrt 0)) at h
  rw [Real.sqrt_zero] at h
  change Filter.Tendsto (fun k => Real.sqrt (∫ ω, F k ω ∂sphereMeasure))
    Filter.atTop (𝓝 0)
  exact h

/-- Pairing with a polynomial of degree zero or one vanishes when all five moments vanish. -/
theorem spherePolynomial_low_pairing (f : Sphere3 → ℝ)
    (hf : MemLp f 2 sphereMeasure)
    (h0 : (∫ ω, f ω ∂sphereMeasure) = 0)
    (h1 : ∀ i : Fin 4, (∫ ω : Sphere3, (ω : E4) i * f ω ∂sphereMeasure) = 0)
    (l : ℕ) (P : Polynomial4) (hl : l < 2) (hP : IsHomogeneousDegree l P) :
    (∫ ω, spherePolynomial P ω * f ω ∂sphereMeasure) = 0 := by
  classical
  have hhom := (isHomogeneousDegree_iff l P).mp hP
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
  · have hp := MvPolynomial.homogeneousComponent_eq_self hhom
    rw [MvPolynomial.homogeneousComponent_zero] at hp
    have he : spherePolynomial P = fun _ => P.coeff 0 := by
      funext ω
      calc
        _ = spherePolynomial (MvPolynomial.C (P.coeff 0)) ω :=
          congrArg (fun R => spherePolynomial R ω) hp.symm
        _ = _ := by simp [spherePolynomial, polynomialValue]
    simp only [he]
    rw [integral_const_mul, h0, mul_zero]
  · have hs : P ∈ Submodule.span ℝ
        (Set.range (MvPolynomial.X : Fin 4 → Polynomial4)) := by
      rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      exact (MvPolynomial.mem_homogeneousSubmodule 1 P).mpr hhom
    refine Submodule.span_induction
      (p := fun R _ => (∫ ω, spherePolynomial R ω * f ω ∂sphereMeasure) = 0)
      ?_ ?_ ?_ ?_ hs
    · rintro R ⟨i, rfl⟩
      simpa only [spherePolynomial, polynomialValue, MvPolynomial.eval_X] using h1 i
    · simp [spherePolynomial, polynomialValue]
    · intro R S hR hS hR0 hS0
      have he : (fun ω => spherePolynomial (R + S) ω * f ω) =
          fun ω => spherePolynomial R ω * f ω + spherePolynomial S ω * f ω := by
        funext ω
        simp only [spherePolynomial, polynomialValue, map_add, add_mul]
      have hRi : Integrable (fun ω : Sphere3 => spherePolynomial R ω * f ω)
          sphereMeasure := (spherePolynomial_memLp R).integrable_mul hf
      have hSi : Integrable (fun ω : Sphere3 => spherePolynomial S ω * f ω)
          sphereMeasure := (spherePolynomial_memLp S).integrable_mul hf
      rw [he]
      calc
        _ = (∫ ω, spherePolynomial R ω * f ω ∂sphereMeasure) +
            (∫ ω, spherePolynomial S ω * f ω ∂sphereMeasure) := integral_add hRi hSi
        _ = 0 := by rw [hR0, hS0, add_zero]
    · intro c R hR hR0
      have he : (fun ω => spherePolynomial (c • R) ω * f ω) =
          fun ω => c * (spherePolynomial R ω * f ω) := by
        funext ω
        simp only [spherePolynomial, polynomialValue, MvPolynomial.smul_eq_C_mul,
          map_mul, MvPolynomial.eval_C, mul_assoc]
      rw [he, integral_const_mul, hR0, mul_zero]

/-- Bounded punctured-sphere functions are approximated in square norm by polynomials. -/
theorem sphereExtension_polynomial_approximation (q : Core) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Polynomial4,
      sphereL2Norm (fun ω => spherePolynomial P ω - sphereExtension q ω) < ε := by
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  let f : Sphere3 → ℝ := sphereExtension q
  have hf : MemLp f 2 sphereMeasure := sphereExtension_memLp q
  have hhalf : 0 < ε / 2 := by positivity
  have hk : ∀ᶠ k in Filter.atTop,
      sphereL2Norm (fun ω => sphereCutoff k ω * f ω - f ω) < ε / 2 :=
    (tendsto_order.1 (sphereCutoff_L2_limit q)).2 _ hhalf
  obtain ⟨k, hk⟩ := hk.exists
  let g : Sphere3 → ℝ := fun ω => sphereCutoff k ω * f ω
  have hgcont : Continuous g := sphereCutoff_continuous q k
  have hg : MemLp g 2 sphereMeasure := by
    refine MemLp.of_bound hgcont.aestronglyMeasurable ‖q‖
      (Filter.Eventually.of_forall fun ω => ?_)
    change ‖sphereCutoff k ω * f ω‖ ≤ ‖q‖
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sphereCutoff_bounds k ω).1]
    calc
      _ ≤ sphereCutoff k ω * ‖q‖ :=
        mul_le_mul_of_nonneg_left (sphereExtension_bound q ω) (sphereCutoff_bounds k ω).1
      _ ≤ 1 * ‖q‖ :=
        mul_le_mul_of_nonneg_right (sphereCutoff_bounds k ω).2 (norm_nonneg _)
      _ = _ := one_mul _
  let C : ℝ := Real.sqrt 2 * Real.pi
  have hC : 0 < C := by dsimp [C]; positivity
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨P, hP⟩ := spherePolynomial_dense g hgcont δ hδ
  let a : Sphere3 → ℝ := spherePolynomial P - g
  let b : Sphere3 → ℝ := g - f
  have ha : MemLp a 2 sphereMeasure := (spherePolynomial_memLp P).sub hg
  have hb : MemLp b 2 sphereMeasure := hg.sub hf
  have hna : sphereL2Norm a ≤ ε / 2 := by
    have h := sphereL2Norm_le_of_abs_le a ha δ hδ.le (fun ω => (hP ω).le)
    have he : C * δ = ε / 2 := by
      dsimp only [δ]
      field_simp [hC.ne']
    change sphereL2Norm a ≤ C * δ at h
    rw [he] at h
    exact h
  have hnb : sphereL2Norm b < ε / 2 := hk
  have hsum : (fun ω => spherePolynomial P ω - f ω) = a + b := by
    funext ω
    change spherePolynomial P ω - f ω =
      (spherePolynomial P ω - g ω) + (g ω - f ω)
    ring
  have htri : sphereL2Norm (a + b) ≤ sphereL2Norm a + sphereL2Norm b := by
    rw [sphereL2Norm_eq_norm _ (ha.add hb), sphereL2Norm_eq_norm _ ha,
      sphereL2Norm_eq_norm _ hb, MemLp.toLp_add]
    exact norm_add_le _ _
  refine ⟨P, ?_⟩
  change sphereL2Norm (fun ω => spherePolynomial P ω - f ω) < ε
  rw [hsum]
  linarith only [htri, hna, hnb]

/-- Finite harmonic sums of degree at least two approximate every stable core in square norm. -/
theorem stableCore_harmonic_approximation (q : StableCore) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ H : Fin (N + 1) → Polynomial4,
      (∀ i, IsHarmonicDegree i.val (H i)) ∧
        (∀ i, i.val < 2 → H i = 0) ∧
          sphereL2Norm
            (fun ω => (∑ i, spherePolynomial (H i) ω) - sphereExtension q ω) < ε := by
  classical
  let f : Sphere3 → ℝ := sphereExtension q
  have hf : MemLp f 2 sphereMeasure := sphereExtension_memLp q
  have hmom := (stableCore_iff (q : Core)).mp q.property
  have hden : 2 * Real.pi ^ 2 ≠ 0 := by positivity
  have h0 : (∫ ω, f ω ∂sphereMeasure) = 0 := by
    have h := hmom.1
    change (∫ ω, f ω ∂sphereMeasure) / (2 * Real.pi ^ 2) = 0 at h
    exact (div_eq_zero_iff.mp h).resolve_right hden
  have h1 (i : Fin 4) :
      (∫ ω : Sphere3, (ω : E4) i * f ω ∂sphereMeasure) = 0 := by
    have h := hmom.2 i
    change (∫ ω, f ω * (ω : E4) i ∂sphereMeasure) / (2 * Real.pi ^ 2) = 0 at h
    have hz := (div_eq_zero_iff.mp h).resolve_right hden
    calc
      _ = ∫ ω, f ω * (ω : E4) i ∂sphereMeasure := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => mul_comm _ _
      _ = 0 := hz
  obtain ⟨P, hP⟩ := sphereExtension_polynomial_approximation q ε hε
  obtain ⟨N, H, hH, he⟩ := spherePolynomial_decomposition P
  let U : Fin (N + 1) → Polynomial4 := fun i => if i.val < 2 then 0 else H i
  let V : Fin (N + 1) → Polynomial4 := fun i => if i.val < 2 then H i else 0
  have hU (i : Fin (N + 1)) : IsHarmonicDegree i.val (U i) := by
    by_cases hi : i.val < 2
    · simp only [U, if_pos hi]
      exact isHarmonicDegree_zero _
    · simp only [U, if_neg hi]
      exact hH i
  let u : Sphere3 → ℝ := fun ω => ∑ i, spherePolynomial (U i) ω
  let v : Sphere3 → ℝ := fun ω => ∑ i, spherePolynomial (V i) ω
  have hu : MemLp u 2 sphereMeasure := by
    apply memLp_finsetSum Finset.univ
    intro i _
    exact spherePolynomial_memLp (U i)
  have hv : MemLp v 2 sphereMeasure := by
    apply memLp_finsetSum Finset.univ
    intro i _
    exact spherePolynomial_memLp (V i)
  have hsplit (ω : Sphere3) : spherePolynomial P ω = v ω + u ω := by
    rw [he ω]
    dsimp only [v, u]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < 2
    · simp only [U, V, if_pos hi]
      simp [spherePolynomial, polynomialValue]
    · simp only [U, V, if_neg hi]
      simp [spherePolynomial, polynomialValue]
  have hVU (i j : Fin (N + 1)) :
      (∫ ω, spherePolynomial (V i) ω * spherePolynomial (U j) ω ∂sphereMeasure) =
        0 := by
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · simp only [U, if_pos hj]
        simp [spherePolynomial, polynomialValue]
      · simp only [V, U, if_pos hi, if_neg hj]
        exact harmonic_degrees_orthogonal i.val j.val (H i) (H j)
          (hH i) (hH j) (by omega)
    · simp only [V, if_neg hi]
      simp [spherePolynomial, polynomialValue]
  have hVf (i : Fin (N + 1)) :
      (∫ ω, spherePolynomial (V i) ω * f ω ∂sphereMeasure) = 0 := by
    by_cases hi : i.val < 2
    · simp only [V, if_pos hi]
      exact spherePolynomial_low_pairing f hf h0 h1 i.val (H i) hi (hH i).1
    · simp only [V, if_neg hi]
      simp [spherePolynomial, polynomialValue]
  have hvu : (∫ ω, v ω * u ω ∂sphereMeasure) = 0 := by
    have hi (i j : Fin (N + 1)) :
        Integrable (fun ω => spherePolynomial (V i) ω * spherePolynomial (U j) ω)
          sphereMeasure := (spherePolynomial_memLp (V i)).integrable_mul
            (spherePolynomial_memLp (U j))
    calc
      _ = ∫ ω, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            spherePolynomial (V i) ω * spherePolynomial (U j) ω ∂sphereMeasure := by
        apply integral_congr_ae
        filter_upwards [] with ω
        dsimp only [v, u]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            ∫ ω, spherePolynomial (V i) ω * spherePolynomial (U j) ω
              ∂sphereMeasure := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => hi i j)]
      _ = 0 := by simp only [hVU, Finset.sum_const_zero]
  have hvf : (∫ ω, v ω * f ω ∂sphereMeasure) = 0 := by
    calc
      _ = ∫ ω, ∑ i : Fin (N + 1), spherePolynomial (V i) ω * f ω
            ∂sphereMeasure := by
        apply integral_congr_ae
        filter_upwards [] with ω
        dsimp only [v]
        rw [Finset.sum_mul]
      _ = ∑ i : Fin (N + 1), ∫ ω, spherePolynomial (V i) ω * f ω
            ∂sphereMeasure := integral_finsetSum _
              (fun i _ => (spherePolynomial_memLp (V i)).integrable_mul hf)
      _ = 0 := by simp only [hVf, Finset.sum_const_zero]
  let a : Sphere3 → ℝ := u - f
  have ha : MemLp a 2 sphereMeasure := hu.sub hf
  have hpair : inner ℝ (hv.toLp v) (ha.toLp a) = 0 := by
    rw [sphereL2_inner_eq v a hv ha]
    have hp : (fun ω => v ω * a ω) = fun ω => v ω * u ω - v ω * f ω := by
      funext ω
      change v ω * (u ω - f ω) = _
      ring
    have hvui : Integrable (fun ω : Sphere3 => v ω * u ω) sphereMeasure :=
      hv.integrable_mul hu
    have hvfi : Integrable (fun ω : Sphere3 => v ω * f ω) sphereMeasure :=
      hv.integrable_mul hf
    rw [hp]
    calc
      _ = (∫ ω, v ω * u ω ∂sphereMeasure) - (∫ ω, v ω * f ω ∂sphereMeasure) :=
        integral_sub hvui hvfi
      _ = 0 := by rw [hvu, hvf, sub_zero]
  have hle : sphereL2Norm a ≤ sphereL2Norm (v + a) := by
    rw [sphereL2Norm_eq_norm a ha, sphereL2Norm_eq_norm (v + a) (hv.add ha),
      MemLp.toLp_add hv ha]
    have hs := norm_add_sq_real (hv.toLp v) (ha.toLp a)
    rw [hpair] at hs
    apply (sq_le_sq₀ (norm_nonneg (ha.toLp a))
      (norm_nonneg (hv.toLp v + ha.toLp a))).1
    nlinarith only [hs, sq_nonneg ‖hv.toLp v‖]
  have hsum : (fun ω => spherePolynomial P ω - f ω) = v + a := by
    funext ω
    change spherePolynomial P ω - f ω = v ω + (u ω - f ω)
    rw [hsplit ω]
    ring
  have hnear : sphereL2Norm (v + a) < ε := by
    rw [← hsum]
    exact hP
  refine ⟨N, U, hU, ?_, ?_⟩
  · intro i hi
    simp only [U, if_pos hi]
  · change sphereL2Norm a < ε
    exact hle.trans_lt hnear


/-- The square norm of a function is bounded by that of another and their difference. -/
theorem sphereL2Norm_le_add_sub (f g : Sphere3 → ℝ)
    (hf : MemLp f 2 sphereMeasure) (hg : MemLp g 2 sphereMeasure) :
    sphereL2Norm f ≤ sphereL2Norm g + sphereL2Norm (fun ω => f ω - g ω) := by
  change sphereL2Norm f ≤ sphereL2Norm g + sphereL2Norm (f - g)
  rw [sphereL2Norm_eq_norm f hf, sphereL2Norm_eq_norm g hg,
    sphereL2Norm_eq_norm (f - g) (hf.sub hg), MemLp.toLp_sub hf hg]
  calc
    ‖hf.toLp f‖ = ‖hf.toLp f - hg.toLp g + hg.toLp g‖ := by rw [sub_add_cancel]
    _ ≤ ‖hf.toLp f - hg.toLp g‖ + ‖hg.toLp g‖ := norm_add_le _ _
    _ = _ := add_comm _ _

/-- Reversing the order of a difference leaves its square-integral norm unchanged. -/
theorem sphereL2Norm_sub_rev (f g : Sphere3 → ℝ) :
    sphereL2Norm (fun ω => f ω - g ω) =
      sphereL2Norm (fun ω => g ω - f ω) := by
  unfold sphereL2Norm
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  ring

/-- A weighted sum of distinct harmonic degrees has diagonal square-integral energy. -/
theorem sphereL2Norm_harmonic_sum_sq (N : ℕ) (H : Fin (N + 1) → Polynomial4)
    (hH : ∀ i, IsHarmonicDegree i.val (H i)) (a : Fin (N + 1) → ℝ) :
    sphereL2Norm (fun ω => ∑ i, a i * spherePolynomial (H i) ω) ^ 2 =
      ∑ i, a i ^ 2 * ∫ ω, spherePolynomial (H i) ω ^ 2 ∂sphereMeasure := by
  classical
  let F : Fin (N + 1) → Sphere3 → ℝ := fun i ω => a i * spherePolynomial (H i) ω
  have hm (i : Fin (N + 1)) : MemLp (F i) 2 sphereMeasure :=
    (spherePolynomial_memLp (H i)).const_mul (a i)
  have hi (i j : Fin (N + 1)) :
      Integrable (fun ω => F i ω * F j ω) sphereMeasure :=
    (hm i).integrable_mul (hm j)
  change sphereL2Norm (fun ω => ∑ i, F i ω) ^ 2 = _
  have hn : 0 ≤ ∫ ω, (∑ i, F i ω) ^ 2 ∂sphereMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  rw [sphereL2Norm, Real.sq_sqrt hn]
  calc
    _ = ∫ ω, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), F i ω * F j ω
          ∂sphereMeasure := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        ∫ ω, F i ω * F j ω ∂sphereMeasure := by
      rw [integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hi i j)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · calc
          _ = ∫ ω, a i ^ 2 * spherePolynomial (H i) ω ^ 2 ∂sphereMeasure := by
            apply integral_congr_ae
            filter_upwards [] with ω
            dsimp [F]
            ring
          _ = _ := integral_const_mul _ _
      · intro j _ hji
        have hne : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
        calc
          _ = a i * a j *
              (∫ ω, spherePolynomial (H i) ω * spherePolynomial (H j) ω
                ∂sphereMeasure) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards [] with ω
            dsimp [F]
            ring
          _ = 0 := by
            rw [harmonic_degrees_orthogonal i.val j.val (H i) (H j)
              (hH i) (hH j) hne, mul_zero]
      · simp

/-- The Newton operator acts diagonally on finite sums of homogeneous harmonic polynomials. -/
theorem sphereOperator_harmonic_sum (N : ℕ) (H : Fin (N + 1) → Polynomial4)
    (hH : ∀ i, IsHarmonicDegree i.val (H i)) :
    sphereOperator (fun ω => ∑ i, spherePolynomial (H i) ω) =
      fun ω => ∑ i, criticalEigenvalue i.val * spherePolynomial (H i) ω := by
  funext ω
  have hi (i : Fin (N + 1)) :=
    sphere_kernel_mul_integrable (spherePolynomial (H i)) (spherePolynomial_memLp (H i)) ω
  unfold sphereOperator
  have he : (fun ν : Sphere3 =>
      (∑ i, spherePolynomial (H i) ν) / ‖(ω : E4) - (ν : E4)‖) =
      fun ν => ∑ i, spherePolynomial (H i) ν / ‖(ω : E4) - (ν : E4)‖ := by
    funext ν
    exact Finset.sum_div _ _ _
  rw [he, integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact harmonic_sphereOperator i.val (H i) (hH i) ω

/-- The high-degree finite harmonic sums obey the stable spectral estimate. -/
theorem sphereOperator_harmonic_sum_bound (N : ℕ) (H : Fin (N + 1) → Polynomial4)
    (hH : ∀ i, IsHarmonicDegree i.val (H i))
    (hlow : ∀ i, i.val < 2 → H i = 0) :
    sphereL2Norm (sphereOperator (fun ω => ∑ i, spherePolynomial (H i) ω)) ≤
      3 / 7 * sphereL2Norm (fun ω => ∑ i, spherePolynomial (H i) ω) := by
  have ho := sphereL2Norm_harmonic_sum_sq N H hH (fun _ => 1)
  simp only [one_mul, one_pow] at ho
  have hs : sphereL2Norm (sphereOperator (fun ω => ∑ i, spherePolynomial (H i) ω)) ^ 2 ≤
      (3 / 7 * sphereL2Norm (fun ω => ∑ i, spherePolynomial (H i) ω)) ^ 2 := by
    rw [sphereOperator_harmonic_sum N H hH, sphereL2Norm_harmonic_sum_sq N H hH,
      mul_pow, ho, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : 2 ≤ i.val
    · have hb := criticalEigenvalue_bounds.2.2.2 i.val hi
      have hn : 0 ≤ ∫ ω, spherePolynomial (H i) ω ^ 2 ∂sphereMeasure :=
        integral_nonneg fun _ => sq_nonneg _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1.le hb.2 2) hn
    · rw [hlow i (by omega)]
      simp [spherePolynomial, polynomialValue]
  by_contra! h
  have hn : 0 ≤ 3 / 7 * sphereL2Norm (fun ω => ∑ i, spherePolynomial (H i) ω) := by
    unfold sphereL2Norm
    positivity
  have hp : 0 <
      sphereL2Norm (sphereOperator (fun ω => ∑ i, spherePolynomial (H i) ω)) +
        3 / 7 * sphereL2Norm (fun ω => ∑ i, spherePolynomial (H i) ω) := by
    linarith only [hn, h]
  nlinarith only [hs, mul_pos (sub_pos.mpr h) hp]

/-- The stable spherical operator has square-integral norm at most three sevenths. -/
theorem stableCore_L2_bound (q : StableCore) :
    sphereL2Norm (sphereOperator (sphereExtension q)) ≤
      3 / 7 * sphereL2Norm (sphereExtension q) := by

  let f : Sphere3 → ℝ := sphereExtension q
  have hf : MemLp f 2 sphereMeasure := sphereExtension_memLp q
  let C : ℝ := 15 * Real.pi / 8 + 3 / 7
  have hC : 0 < C := by dsimp [C]; positivity
  change sphereL2Norm (sphereOperator f) ≤ 3 / 7 * sphereL2Norm f
  by_contra! h
  let ε : ℝ := (sphereL2Norm (sphereOperator f) - 3 / 7 * sphereL2Norm f) / (2 * C)
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨N, H, hH, hlow, hnear⟩ := stableCore_harmonic_approximation q ε hε
  let F : Sphere3 → ℝ := fun ω => ∑ i, spherePolynomial (H i) ω
  change sphereL2Norm (fun ω => F ω - f ω) < ε at hnear
  have hF : MemLp F 2 sphereMeasure := by
    apply memLp_finsetSum Finset.univ
    intro i _
    exact spherePolynomial_memLp (H i)
  have hT := sphereL2Norm_le_add_sub (sphereOperator f) (sphereOperator F)
    (sphereOperator_memLp f hf) (sphereOperator_memLp F hF)
  rw [sphereL2Norm_sub_rev (sphereOperator f) (sphereOperator F)] at hT
  have hcont := sphereOperator_L2_continuous F f hF hf
  have hspec := sphereOperator_harmonic_sum_bound N H hH hlow
  change sphereL2Norm (sphereOperator F) ≤ 3 / 7 * sphereL2Norm F at hspec
  have htri := sphereL2Norm_le_add_sub F f hF hf
  have hstrict : sphereL2Norm (sphereOperator f) <
      3 / 7 * sphereL2Norm f + C * ε := by
    calc
      _ ≤ sphereL2Norm (sphereOperator F) +
          sphereL2Norm (fun ω => sphereOperator F ω - sphereOperator f ω) := hT
      _ ≤ 3 / 7 * sphereL2Norm F +
          15 * Real.pi / 8 * sphereL2Norm (fun ω => F ω - f ω) :=
        add_le_add hspec hcont
      _ ≤ 3 / 7 * (sphereL2Norm f + sphereL2Norm (fun ω => F ω - f ω)) +
          15 * Real.pi / 8 * sphereL2Norm (fun ω => F ω - f ω) :=
        add_le_add (mul_le_mul_of_nonneg_left htri
          (by norm_num : (0 : ℝ) ≤ 3 / 7)) le_rfl
      _ = 3 / 7 * sphereL2Norm f + C * sphereL2Norm (fun ω => F ω - f ω) := by
        dsimp [C]
        ring
      _ < _ := by linarith only [mul_lt_mul_of_pos_left hnear hC]
  have he : C * ε =
      (sphereL2Norm (sphereOperator f) - 3 / 7 * sphereL2Norm f) / 2 := by
    dsimp [ε]
    field_simp [hC.ne']
  linarith only [hstrict, he, h]


/-- A coordinate polynomial is harmonic of degree one. -/
theorem coordinatePolynomial_harmonic (i : Fin 4) :
    IsHarmonicDegree 1 (MvPolynomial.X i : Polynomial4) := by
  classical
  constructor
  · intro d hd
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
    subst d
    simp
  · unfold polynomialLaplacian
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : i = j
    · subst j
      simp
    · rw [MvPolynomial.pderiv_X_of_ne h, map_zero]

/-- The four coordinate functions have spherical eigenvalue one. -/
theorem sphereOperator_coordinate (i : Fin 4) (ω : Sphere3) :
    sphereOperator (fun ν => (ν : E4) i) ω = (ω : E4) i := by
  have h := harmonic_sphereOperator 1 (MvPolynomial.X i) (coordinatePolynomial_harmonic i) ω
  have he : spherePolynomial (MvPolynomial.X i) = fun ν : Sphere3 => (ν : E4) i := by
    funext ν
    simp [spherePolynomial, polynomialValue]
  rw [he, criticalEigenvalue_bounds.2.1, one_mul] at h
  exact h

/-- The extension of a stereographic coordinate agrees with the spherical coordinate a.e. -/
theorem sphereExtension_criticalCoordinate (i : Fin 4) :
    sphereExtension (criticalCoordinate i) =ᵐ[sphereMeasure] fun ω => (ω : E4) i := by
  filter_upwards [sphere_ae_ne_northPole] with ω hω
  change stereographicVector (stereographicInverse ω) i = (ω : E4) i
  exact congrArg (fun ν : Sphere3 => (ν : E4) i) (criticalCore_stereo_right ω hω)

/-- The critical operator fixes every coordinate in the core space. -/
theorem criticalOperator_coordinate (i : Fin 4) :
    criticalOperator (criticalCoordinate i) = criticalCoordinate i := by
  apply BoundedContinuousFunction.ext
  intro x
  rw [criticalOperator_conjugation, sphereOperator_congr_ae
    (sphereExtension_criticalCoordinate i), sphereOperator_coordinate]
  rfl

/-- The critical constant function has eigenvalue five. -/
theorem criticalOperator_const_one :
    criticalOperator (1 : Core) = (5 : ℝ) • (1 : Core) := by
  apply BoundedContinuousFunction.ext
  intro x
  rw [criticalOperator_conjugation]
  change sphereOperator (fun _ : Sphere3 => (1 : ℝ)) (stereographic x) = (5 : ℝ) * 1
  rw [sphereOperator_one, mul_one]

/-- The five critical modes are exact eigenvectors. -/
theorem criticalMode_eigen (i : Fin 5) :
    criticalOperator (criticalMode i) =
      (if i = 0 then 5 else 1 : ℝ) • criticalMode i := by
  fin_cases i
  · change criticalOperator (1 : Core) = (5 : ℝ) • (1 : Core)
    exact criticalOperator_const_one
  · change criticalOperator ((-1 / 2 : ℝ) • criticalCoordinate 3) =
      (1 : ℝ) • ((-1 / 2 : ℝ) • criticalCoordinate 3)
    rw [map_smul, criticalOperator_coordinate, one_smul]
  · change criticalOperator ((-1 / 2 : ℝ) • criticalCoordinate 0) =
      (1 : ℝ) • ((-1 / 2 : ℝ) • criticalCoordinate 0)
    rw [map_smul, criticalOperator_coordinate, one_smul]
  · change criticalOperator ((-1 / 2 : ℝ) • criticalCoordinate 1) =
      (1 : ℝ) • ((-1 / 2 : ℝ) • criticalCoordinate 1)
    rw [map_smul, criticalOperator_coordinate, one_smul]
  · change criticalOperator ((-1 / 2 : ℝ) • criticalCoordinate 2) =
      (1 : ℝ) • ((-1 / 2 : ℝ) • criticalCoordinate 2)
    rw [map_smul, criticalOperator_coordinate, one_smul]


/-- An affine spherical function vanishing away from the pole has zero coefficients. -/
theorem sphereAffine_coefficients_eq_zero (c : ℝ) (a : Fin 4 → ℝ)
    (h : ∀ x : E3, sphereAffine c a (stereographic x) = 0) :
    c = 0 ∧ ∀ i, a i = 0 := by
  have hz : sphereAffine c a =ᵐ[sphereMeasure] fun _ => 0 := by
    filter_upwards [sphere_ae_ne_northPole] with ω hω
    rw [← criticalCore_stereo_right ω hω]
    exact h (stereographicInverse ω)
  have hm : sphereMean (sphereAffine c a) = 0 := by
    unfold sphereMean
    rw [integral_congr_ae hz, integral_zero, zero_div]
  rw [sphereMean_affine] at hm
  refine ⟨hm, fun i => ?_⟩
  have hz' : (fun ω => sphereAffine c a ω * (ω : E4) i) =ᵐ[sphereMeasure] fun _ => 0 := by
    filter_upwards [hz] with ω hω
    rw [hω, zero_mul]
  have hi : sphereMean (fun ω => sphereAffine c a ω * (ω : E4) i) = 0 := by
    unfold sphereMean
    rw [integral_congr_ae hz', integral_zero, zero_div]
  rw [sphereMean_affine_coordinate] at hi
  linarith

/-- Synthesis of five mode coefficients is the corresponding affine spherical function. -/
theorem criticalMode_sum_apply (a : Fin 5 → ℝ) (x : E3) :
    (∑ i, a i • criticalMode i) x =
      sphereAffine (a 0) ![-a 2 / 2, -a 3 / 2, -a 4 / 2, -a 1 / 2] (stereographic x) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change a 0 * 1 + (a 1 * ((-1 / 2) * stereographicVector x 3) +
      (a 2 * ((-1 / 2) * stereographicVector x 0) +
        (a 3 * ((-1 / 2) * stereographicVector x 1) +
          a 4 * ((-1 / 2) * stereographicVector x 2)))) = _
  unfold sphereAffine
  simp [stereographic, Fin.sum_univ_succ]; ring

/-- The five critical modes are linearly independent. -/
theorem criticalMode_linearIndependent : LinearIndependent ℝ criticalMode := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let b : Fin 4 → ℝ := ![-a 2 / 2, -a 3 / 2, -a 4 / 2, -a 1 / 2]
  have h (x : E3) : sphereAffine (a 0) b (stereographic x) = 0 := by
    rw [← criticalMode_sum_apply a x]
    rw [ha]
    rfl
  obtain ⟨h₀, hb⟩ := sphereAffine_coefficients_eq_zero (a 0) b h
  fin_cases i
  · exact h₀
  · have hi := hb 3
    change -a 1 / 2 = 0 at hi
    change a 1 = 0
    linarith only [hi]
  · have hi := hb 0
    change -a 2 / 2 = 0 at hi
    change a 2 = 0
    linarith only [hi]
  · have hi := hb 1
    change -a 3 / 2 = 0 at hi
    change a 3 = 0
    linarith only [hi]
  · have hi := hb 2
    change -a 4 / 2 = 0 at hi
    change a 4 = 0
    linarith only [hi]


/-- The low projection fixes an affine spherical function. -/
theorem sphereLowProjection_affine (c : ℝ) (a : Fin 4 → ℝ) :
    sphereLowProjection (sphereAffine c a) = sphereAffine c a := by
  rw [sphereLowProjection_eq_affine, sphereMean_affine]
  congr 1
  funext i
  rw [sphereMean_affine_coordinate]
  ring

/-- The spherical extension of an affine synthesis agrees with that affine function a.e. -/
theorem criticalMode_sum_extension (a : Fin 5 → ℝ) :
    sphereExtension (∑ i, a i • criticalMode i) =ᵐ[sphereMeasure]
      sphereAffine (a 0) ![-a 2 / 2, -a 3 / 2, -a 4 / 2, -a 1 / 2] := by
  filter_upwards [sphere_ae_ne_northPole] with ω hω
  rw [sphereExtension, criticalMode_sum_apply, criticalCore_stereo_right ω hω]

/-- The low projection has exactly the span of the five critical modes as its range. -/
theorem coreLowProjection_range :
    LinearMap.range coreLowProjection.toLinearMap =
      Submodule.span ℝ (Set.range criticalMode) := by
  classical
  apply le_antisymm
  · rintro q ⟨r, rfl⟩
    let φ := sphereExtension r
    let b : Fin 4 → ℝ := fun i => 4 * sphereMean (fun ω => φ ω * (ω : E4) i)
    let a : Fin 5 → ℝ := ![sphereMean φ, -2 * b 3, -2 * b 0, -2 * b 1, -2 * b 2]
    have he : coreLowProjection r = ∑ i, a i • criticalMode i := by
      apply BoundedContinuousFunction.ext
      intro x
      change sphereLowProjection φ (stereographic x) = _
      rw [sphereLowProjection_eq_affine, criticalMode_sum_apply]
      have h₀ : a 0 = sphereMean φ := rfl
      have hb : ![-a 2 / 2, -a 3 / 2, -a 4 / 2, -a 1 / 2] = b := by
        funext i
        fin_cases i <;> dsimp [a] <;> ring
      rw [h₀, hb]
    change coreLowProjection r ∈ _
    rw [he]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro q ⟨i, rfl⟩
    let a : Fin 5 → ℝ := Pi.single i 1
    have he : (∑ j, a j • criticalMode j) = criticalMode i := by
      rw [Finset.sum_eq_single i]
      · simp [a]
      · intro j _ hj
        simp [a, hj]
      · simp
    refine ⟨criticalMode i, ?_⟩
    change coreLowProjection (criticalMode i) = criticalMode i
    rw [← he]
    apply BoundedContinuousFunction.ext
    intro x
    change sphereLowProjection (sphereExtension (∑ j, a j • criticalMode j))
      (stereographic x) = _
    rw [sphereLowProjection_congr_ae (criticalMode_sum_extension a),
      sphereLowProjection_affine, criticalMode_sum_apply]

/-- The critical operator preserves the stable kernel. -/
theorem criticalOperator_preserves_stable (q : Core)
    (hq : q ∈ coreLowProjection.ker) :
    criticalOperator q ∈ coreLowProjection.ker := by
  obtain ⟨h₀, h₁⟩ := (stableCore_iff q).mp hq
  apply (stableCore_iff (criticalOperator q)).mpr
  let φ := sphereExtension q
  have hφ : MemLp φ 2 sphereMeasure := sphereExtension_memLp q
  have he := criticalOperator_extension q
  let : IsFiniteMeasure sphereMeasure := criticalCore_sphere_finite
  have hconst : MemLp (fun _ : Sphere3 => (1 : ℝ)) 2 sphereMeasure := memLp_const 1
  constructor
  · unfold sphereMean at h₀ ⊢
    rw [integral_congr_ae he]
    have hs := sphereOperator_symmetric φ (fun _ => 1) hφ hconst
    simp only [mul_one, sphereOperator_one] at hs
    have hm : (∫ ω, φ ω ∂sphereMeasure) = 0 := by
      exact (div_eq_zero_iff.mp h₀).resolve_right (by positivity)
    have hz : (∫ ω, sphereOperator φ ω ∂sphereMeasure) = 0 := by
      rw [hs, integral_mul_const, hm, zero_mul]
    rw [hz, zero_div]
  · intro i
    have hm := h₁ i
    unfold sphereMean at hm ⊢
    have he' : (fun ω => sphereExtension (criticalOperator q) ω * (ω : E4) i)
        =ᵐ[sphereMeasure] fun ω => sphereOperator φ ω * (ω : E4) i := by
      filter_upwards [he] with ω hω
      rw [hω]
    rw [integral_congr_ae he']
    have hs := sphereOperator_symmetric φ (fun ω => (ω : E4) i) hφ
      (criticalCore_sphere_coord_memLp i)
    simp_rw [sphereOperator_coordinate] at hs
    rw [hs]
    exact hm


/-- Almost everywhere equality preserves the square-integral norm. -/
theorem sphereL2Norm_congr_ae {φ ψ : Sphere3 → ℝ}
    (h : φ =ᵐ[sphereMeasure] ψ) : sphereL2Norm φ = sphereL2Norm ψ := by
  unfold sphereL2Norm
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  rw [hω]

/-- Every critical iterate of a stable vector is stable. -/
theorem criticalOperator_pow_mem_stable (q : StableCore) (n : ℕ) :
    (criticalOperator ^ n) (q : Core) ∈ coreLowProjection.ker := by
  induction n with
  | zero =>
    simpa only [pow_zero, one_apply_eq_self] using q.property
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact criticalOperator_preserves_stable _ ih

/-- Iteration on the stable subspace contracts the spherical square-integral norm. -/
theorem criticalOperator_pow_L2_le (q : StableCore) (n : ℕ) :
    sphereL2Norm (sphereExtension ((criticalOperator ^ n) (q : Core))) ≤
      (3 / 7 : ℝ) ^ n * sphereL2Norm (sphereExtension q) := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self, one_mul, le_refl]
  | succ n ih =>
    let r : StableCore :=
      ⟨(criticalOperator ^ n) (q : Core), criticalOperator_pow_mem_stable q n⟩
    rw [pow_succ' criticalOperator, mul_apply_eq_comp]
    change sphereL2Norm (sphereExtension (criticalOperator (r : Core))) ≤ _
    rw [sphereL2Norm_congr_ae (criticalOperator_extension r)]
    calc
      _ ≤ 3 / 7 * sphereL2Norm (sphereExtension r) := stableCore_L2_bound r
      _ ≤ 3 / 7 * ((3 / 7 : ℝ) ^ n * sphereL2Norm (sphereExtension q)) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ']; ring

/-- The critical stable power bound in the original supremum norm. -/
theorem critical_stable_power (q : StableCore) (m : ℕ) (hm : 1 ≤ m) :
    ‖(criticalOperator ^ m) (q : Core)‖ ≤
      15 * Real.pi / 8 * (3 / 7 : ℝ) ^ (m - 1) * ‖q‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hC : 0 ≤ 15 * Real.pi / 8 * (3 / 7 : ℝ) ^ n * ‖q‖ := by positivity
  rw [Nat.succ_sub_one]
  apply (BoundedContinuousFunction.norm_le hC).mpr
  intro x
  rw [pow_succ' criticalOperator, mul_apply_eq_comp, criticalOperator_conjugation]
  let r : Core := (criticalOperator ^ n) (q : Core)
  change |sphereOperator (sphereExtension r) (stereographic x)| ≤ _
  calc
    _ ≤ 15 * Real.sqrt 2 / 16 * sphereL2Norm (sphereExtension r) :=
      sphereOperator_L2_bound _ (sphereExtension_memLp r) _
    _ ≤ 15 * Real.sqrt 2 / 16 *
        ((3 / 7 : ℝ) ^ n * sphereL2Norm (sphereExtension q)) :=
      mul_le_mul_of_nonneg_left (criticalOperator_pow_L2_le q n) (by positivity)
    _ ≤ 15 * Real.sqrt 2 / 16 *
        ((3 / 7 : ℝ) ^ n * (Real.sqrt 2 * Real.pi * ‖(q : Core)‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sphereExtension_L2_bound q) (by positivity))
        (by positivity)
    _ = _ := by
      change _ = 15 * Real.pi / 8 * (3 / 7 : ℝ) ^ n * ‖(q : Core)‖
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [congrArg (fun t : ℝ =>
        15 * Real.pi * (3 / 7 : ℝ) ^ n * ‖(q : Core)‖ * t / 16) hs]

/-- The critical operator restricted to the stable core as a map. -/
def criticalStableValue (q : StableCore) : StableCore :=
  ⟨criticalOperator (q : Core), criticalOperator_preserves_stable q q.property⟩

/-- The equivalent stable norm obtained by geometrically weighting all iterates. -/
def stablePowerNorm (q : StableCore) : ℝ :=
  sSup (Set.range (fun m : ℕ => (2 : ℝ) ^ m * ‖(criticalOperator ^ m) (q : Core)‖))

/-- All weighted stable iterates have a common upper bound. -/
theorem criticalCore_stable_term_bound (q : StableCore) (m : ℕ) :
    (2 : ℝ) ^ m * ‖(criticalOperator ^ m) (q : Core)‖ ≤
      15 * Real.pi / 4 * ‖q‖ := by
  cases m with
  | zero =>
      simp only [pow_zero, one_mul, one_apply_eq_self]
      have hc : 1 ≤ 15 * Real.pi / 4 := by linarith [Real.pi_gt_three]
      change ‖q‖ ≤ _
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (norm_nonneg q)]
  | succ n =>
      have h := critical_stable_power q (n + 1) (by omega)
      have hp : (2 * (3 / 7 : ℝ)) ^ n ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hn : (n + 1 - 1 : ℕ) = n := by omega
      rw [hn] at h
      calc
        _ ≤ (2 : ℝ) ^ (n + 1) *
            (15 * Real.pi / 8 * (3 / 7 : ℝ) ^ n * ‖q‖) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = (15 * Real.pi / 4 * ‖q‖) * (2 * (3 / 7 : ℝ)) ^ n := by
          rw [pow_succ, mul_pow]
          ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hp

/-- The set of all weighted stable iterates is bounded above. -/
theorem criticalCore_stable_bdd (q : StableCore) :
    BddAbove (Set.range (fun m : ℕ =>
      (2 : ℝ) ^ m * ‖(criticalOperator ^ m) (q : Core)‖)) := by
  refine ⟨15 * Real.pi / 4 * ‖q‖, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact criticalCore_stable_term_bound q m

/-- Each individual weighted iterate is bounded by the stable power norm. -/
theorem criticalCore_stable_term_le (q : StableCore) (m : ℕ) :
    (2 : ℝ) ^ m * ‖(criticalOperator ^ m) (q : Core)‖ ≤ stablePowerNorm q :=
  le_csSup (criticalCore_stable_bdd q) ⟨m, rfl⟩

/-- An upper bound on all individual terms bounds the stable power norm. -/
theorem criticalCore_stable_le (q : StableCore) (C : ℝ)
    (h : ∀ m : ℕ, (2 : ℝ) ^ m * ‖(criticalOperator ^ m) (q : Core)‖ ≤ C) :
    stablePowerNorm q ≤ C := by
  unfold stablePowerNorm
  refine csSup_le ?_ ?_
  · exact ⟨_, ⟨0, rfl⟩⟩
  · rintro _ ⟨m, rfl⟩
    exact h m

/-- A scalar factors out of each weighted iterate. -/
theorem criticalCore_stable_term_smul (c : ℝ) (q : StableCore) (m : ℕ) :
    (2 : ℝ) ^ m * ‖(criticalOperator ^ m) ((c • q : StableCore) : Core)‖ =
      |c| * ((2 : ℝ) ^ m * ‖(criticalOperator ^ m) (q : Core)‖) := by
  change (2 : ℝ) ^ m * ‖(criticalOperator ^ m) (c • (q : Core))‖ = _
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  ring

/-- The stable power norm is equivalent to the inherited supremum norm. -/
theorem stablePowerNorm_bounds (q : StableCore) :
    ‖q‖ ≤ stablePowerNorm q ∧ stablePowerNorm q ≤ 15 * Real.pi / 4 * ‖q‖ := by
  constructor
  · have h := criticalCore_stable_term_le q 0
    simp only [pow_zero, one_apply_eq_self, one_mul] at h
    change ‖(q : Core)‖ ≤ stablePowerNorm q
    exact h
  · exact criticalCore_stable_le q _ (criticalCore_stable_term_bound q)

/-- The stable power norm is definite. -/
theorem stablePowerNorm_eq_zero (q : StableCore) : stablePowerNorm q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hn := (stablePowerNorm_bounds q).1
    rw [h] at hn
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg q))
  · rintro rfl
    exact le_antisymm (by simpa using (stablePowerNorm_bounds (0 : StableCore)).2)
      (by simpa using (stablePowerNorm_bounds (0 : StableCore)).1)

/-- The stable power norm is homogeneous. -/
theorem stablePowerNorm_smul (c : ℝ) (q : StableCore) :
    stablePowerNorm (c • q) = |c| * stablePowerNorm q := by
  apply le_antisymm
  · apply criticalCore_stable_le
    intro m
    rw [criticalCore_stable_term_smul]
    exact mul_le_mul_of_nonneg_left (criticalCore_stable_term_le q m) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst c
      rw [zero_smul, (stablePowerNorm_eq_zero _).mpr rfl, abs_zero, zero_mul]
    · have ha : 0 < |c| := abs_pos.mpr hc
      have h : stablePowerNorm q ≤ stablePowerNorm (c • q) / |c| := by
        apply criticalCore_stable_le
        intro m
        apply (le_div_iff₀ ha).mpr
        rw [mul_comm, ← criticalCore_stable_term_smul]
        exact criticalCore_stable_term_le (c • q) m
      simpa only [mul_comm] using (le_div_iff₀ ha).mp h

/-- The stable power norm satisfies the triangle inequality. -/
theorem stablePowerNorm_add (q r : StableCore) :
    stablePowerNorm (q + r) ≤ stablePowerNorm q + stablePowerNorm r := by
  apply criticalCore_stable_le
  intro m
  change (2 : ℝ) ^ m * ‖(criticalOperator ^ m) ((q : Core) + (r : Core))‖ ≤ _
  rw [map_add]
  calc
    _ ≤ (2 : ℝ) ^ m * (‖(criticalOperator ^ m) (q : Core)‖ +
        ‖(criticalOperator ^ m) (r : Core)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (criticalCore_stable_term_le q m) (criticalCore_stable_term_le r m)

/-- The critical stable operator contracts the equivalent norm by one half. -/
theorem stablePowerNorm_contraction (q : StableCore) :
    stablePowerNorm (criticalStableValue q) ≤ 1 / 2 * stablePowerNorm q := by
  apply criticalCore_stable_le
  intro m
  change (2 : ℝ) ^ m * ‖(criticalOperator ^ m) (criticalOperator (q : Core))‖ ≤ _
  have h := criticalCore_stable_term_le q (m + 1)
  rw [pow_succ criticalOperator, mul_apply_eq_comp, pow_succ (2 : ℝ)] at h
  linarith only [h]

/-- Cauchy sequences for the equivalent stable norm converge in that norm. -/
theorem stablePowerNorm_complete (q : ℕ → StableCore)
    (hq : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      stablePowerNorm (q m - q n) < ε) :
    ∃ v : StableCore, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      stablePowerNorm (q n - v) < ε := by
  have hc : CauchySeq q := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hq ε hε
    refine ⟨N, ?_⟩
    intro m hm n hn
    rw [dist_eq_norm]
    exact (stablePowerNorm_bounds (q m - q n)).1.trans_lt (hN m hm n hn)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, ?_⟩
  intro ε hε
  have hC : 0 < 15 * Real.pi / 4 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (ε / (15 * Real.pi / 4))
    (div_pos hε hC)
  refine ⟨N, ?_⟩
  intro n hn
  have hb := (stablePowerNorm_bounds (q n - v)).2
  have hdist := hN n hn
  rw [dist_eq_norm] at hdist
  have hh := (lt_div_iff₀ hC).mp hdist
  exact hb.trans_lt (by nlinarith only [hh])

end QED.E109
end

end


