-- Prove2me | Definitions.hex_24.hex_b0.Def_NullConeJTDilatonVariation
-- name    : NullConeJTDilatonVariation
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T05:35:43.4239+00:00
-- url     : https://prove2.me/theorems/24b00811-966f-56c3-b17f-204dab0f6b0f
-- title:
--   JT gravity §2.1 — Interior null variations of the JT action
-- statement:
--   The definitions use the conformal AdS₂ coframe and the first-order action in Eq. (2.2). They specify the right-going coordinate derivative and the test perturbation along the covector dτ−dσ. The regularity and stationarity data require separate compactly supported tests for the multipliers, the indicated component of the spin connection, and the same shear of both coframe legs. The supplied boundary contribution stays fixed during these tests.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eqs. (2.2) and (2.5). https://arxiv.org/html/2611.34924v1#S2.E5

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open Function MeasureTheory Set
open scoped ContDiff Topology

namespace NullConeJT

/-- Coordinate derivative along the right incoming null direction, prior to affine normalization. -/
noncomputable def rightDerivative (f : Point → ℝ) (p : Point) : ℝ :=
  fderiv ℝ f p (1, 1)

noncomputable def adsScale (L : ℝ) (p : Point) : ℝ := L / Real.cos p.2

noncomputable def adsTimeForm (L : ℝ) : OneForm := fun p => (adsScale L p, 0)

noncomputable def adsSpaceForm (L : ℝ) : OneForm := fun p => (0, adsScale L p)

def nullAuxiliary (m : Fin 3 → Point → ℝ) (p : Point) : ℝ := m 0 p + m 1 p

/-- Add (t\chi(\mathrm d\tau-\mathrm d\sigma)) to a one-form in chart coordinates. -/
def nullShift (form : OneForm) (test : Point → ℝ) (t : ℝ) : OneForm :=
  fun p => ((form p).1 + t * test p, (form p).2 - t * test p)

/-- An interior first variation vanishes for every smooth test supported inside the domain. -/
def stationaryInterior (D : Set Point) (variation : (Point → ℝ) → ℝ → ℝ) : Prop :=
  ∀ test, ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ D →
    HasDerivAt (variation test) 0 0

/-- The regular chart data and the three types of tests used to derive Eq. (2.5). -/
structure JTAdsNullStationary (D : Set Point) (L : ℝ) (spin : OneForm)
    (m : Fin 3 → Point → ℝ) (φ : Point → ℝ) (boundary : ℝ) : Prop where
  radius : 0 < L
  openD : IsOpen D
  strip : ∀ p ∈ D, |p.2| < Real.pi / 2
  spinRegular : DifferentiableOn ℝ spin D
  auxiliaryRegular : ContDiff ℝ 1 (nullAuxiliary m)
  dilatonRegular : ContDiff ℝ 2 (m 2)
  matterRegular : ContDiff ℝ 1 φ
  continuousConstraints :
    ∀ i, ContinuousOn (fun p => constraints (adsTimeForm L) (adsSpaceForm L) spin L p i) D
  integrableDensity : IntegrableOn (density (adsTimeForm L) (adsSpaceForm L) spin L m φ) D
  multiplier :
    ∀ i, stationaryInterior D fun test t =>
      action D (adsTimeForm L) (adsSpaceForm L) spin L
        (Function.update m i (fun p => m i p + t * test p)) φ boundary
  spinVariation :
    stationaryInterior D fun test t =>
      action D (adsTimeForm L) (adsSpaceForm L) (nullShift spin test t) L m φ boundary
  shearVariation :
    stationaryInterior D fun test t =>
      action D (nullShift (adsTimeForm L) test t) (nullShift (adsSpaceForm L) test t)
        spin L m φ boundary

end NullConeJT


