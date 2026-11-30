-- Prove2me | Definitions.hex_fd.hex_82.Def_NullConeGravity_cutoffClockForm
-- name    : NullConeGravity_cutoffClockForm
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-27T20:34:36.493423+00:00
-- url     : https://prove2.me/theorems/fd8237cd-d442-415b-b429-e1ba77aba06e
-- title:
--   The focusing-cutoff gravitational clock on a fixed-area sector
-- statement:
--   On a complex Hilbert space at fixed positive corner area $A$, let $\rho_y$ be positive angular density operators, given by the squares of possibly unbounded self-adjoint roots. Each vector belongs to their domains for almost every angle. Their first moment specifies $a=\int\rho_y\,d\mu$ in quadratic-form sense, and their second moment satisfies $\int\|\rho_y x\|^2d\mu=A\|x\|^2$. Write the nonnegative focusing observable in its bounded heat representation $T_y(v)=e^{-\Xi_y(v)}$, a positive contraction. For cutoff $c\ge0$ use the continuous spectral weight $w_c(t)=1/\max(t,e^{-c})$.
--
--   For $\psi$ in the range of $a^{1/2}$ and $\phi=a^{-1/2}\psi$, the cutoff clock is the integral of $\|w_c(T_y(v))^{1/2}\rho_y\phi\|^2$ against angular measure and Lebesgue measure on $(\epsilon,1]$. This keeps the operator ordering in Eq. (4.27). The representation supplies joint measurability. Integrability and the two bounds are consequences of Eq. (C.11) in the accompanying theorem.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §4.3, Eqs. (4.24)–(4.27), and Appendix C.2, p. 65, Eq. (C.11). https://arxiv.org/html/2611.34924v1#A3.E11

import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Module.Projective

/-! The fixed-area cutoff clock in Chandrasekaran, arXiv:2611.34924v1,
Eqs. (4.24)–(4.27) and (C.11). -/

namespace NullConeGravity
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section

variable {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On the spectrum of the positive contraction exp(-Ξ), this is the cutoff
weight exp(min(Ξ, c)). Its value at zero is exp(c), including for unbounded Ξ. -/
def cutoffClockSymbol (c t : ℝ) : ℝ := (max t (Real.exp (-c)))⁻¹

/-- The squared norm of the cutoff half-weight on a boundary vector, as in (4.27). -/
def cutoffFocusingEnergy (c : ℝ) (T : H →L[ℂ] H) (z : H) : ℝ :=
  ‖(CFC.sqrt (cfc (cutoffClockSymbol c) T)) z‖ ^ 2

/-- A representative for integration of a partially defined angular operator.
The sector requires membership in the square domain almost everywhere for each vector. -/
def angularRootAction (R : H →ₗ.[ℂ] H) (x : H) : H := by
  classical
  exact if h : x ∈ R.domain then R ⟨x, h⟩ else 0

/-- The angular area density ρ acts as the square of its positive root. -/
def angularDensityAction (R : H →ₗ.[ℂ] H) (x : H) : H :=
  angularRootAction R (angularRootAction R x)

/-- Fixed-area representation data. The first moment specifies the angular
integral a of the positive density ρ, as an equality of quadratic forms.
The second moment is exactly (4.25). The focusing operator is supplied through
its bounded heat transform T = exp(-Ξ). Only joint measurability of the
cutoff energy is supplied. Its integrability follows in (C.11). -/
structure FixedAreaClockSector (μ : Measure Y) (ε : ℝ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  area : ℝ
  area_pos : 0 < area
  angularRoot : Y → H →ₗ.[ℂ] H
  root_selfAdjoint : ∀ y, IsSelfAdjoint (angularRoot y)
  root_nonneg : ∀ y (x : (angularRoot y).domain), 0 ≤ (inner ℂ (x : H) (angularRoot y x)).re
  squareDomain : ∀ x : H, ∀ᵐ y ∂μ, x ∈ (angularRoot y).domain ∧
    angularRootAction (angularRoot y) x ∈ (angularRoot y).domain
  totalDensity : H →L[ℂ] H
  totalDensity_nonneg : 0 ≤ totalDensity
  firstMoment : ∀ x : H,
    Integrable (fun y => ‖angularRootAction (angularRoot y) x‖ ^ 2) μ ∧
    (∫ y, ‖angularRootAction (angularRoot y) x‖ ^ 2 ∂μ) = ‖(CFC.sqrt totalDensity) x‖ ^ 2
  fixedArea : ∀ x : H,
    Integrable (fun y => ‖angularDensityAction (angularRoot y) x‖ ^ 2) μ ∧
    (∫ y, ‖angularDensityAction (angularRoot y) x‖ ^ 2 ∂μ) = area * ‖x‖ ^ 2
  heat : Y → ℝ → H →L[ℂ] H
  heat_bounds : ∀ y v, v ∈ Ioc ε 1 → 0 ≤ heat y v ∧ heat y v ≤ 1
  measurable_energy : ∀ c : ℝ, 0 ≤ c → ∀ x : H,
    AEStronglyMeasurable
      (fun p : Y × ℝ => cutoffFocusingEnergy c (heat p.1 p.2) (angularDensityAction (angularRoot p.1) x))
      (μ.prod (volume.restrict (Ioc ε 1)))

variable {μ : Measure Y} {ε : ℝ}

/-- The chosen measurable-field representative of ρ applied to a vector. -/
abbrev FixedAreaClockSector.density (D : FixedAreaClockSector μ ε H) (y : Y) (x : H) : H :=
  angularDensityAction (D.angularRoot y) x

/-- The form domain is exactly the range of the positive square root of a. -/
abbrev FixedAreaClockSector.formDomain (D : FixedAreaClockSector μ ε H) : Submodule ℂ H :=
  (CFC.sqrt D.totalDensity).toLinearMap.range

/-- The inverse square root of a on its natural domain. This linear right
inverse is unique because the fixed-area identities imply a trivial kernel. -/
def FixedAreaClockSector.inverseDensityRoot (D : FixedAreaClockSector μ ε H) :
    D.formDomain →ₗ[ℂ] H :=
  let R := (CFC.sqrt D.totalDensity).toLinearMap
  (R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict).choose

/-- The real diagonal of the cutoff clock form on the fixed-area sector.
The density acts on a⁻¹ᐟ²ψ before the spectral weight acts, as in (4.27).
The affine measure is Lebesgue measure on the indicated interval. -/
def cutoffClockForm (D : FixedAreaClockSector μ ε H) (c : ℝ) (ψ : D.formDomain) : ℝ :=
  ∫ p : Y × ℝ, cutoffFocusingEnergy c (D.heat p.1 p.2)
    (D.density p.1 (D.inverseDensityRoot ψ)) ∂μ.prod (volume.restrict (Ioc ε 1))

end
end NullConeGravity


