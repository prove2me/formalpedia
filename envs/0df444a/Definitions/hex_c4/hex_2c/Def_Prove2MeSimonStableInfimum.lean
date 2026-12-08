-- Prove2me | Definitions.hex_c4.hex_2c.Def_Prove2MeSimonStableInfimum
-- name    : Prove2MeSimonStableInfimum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:19:33.126212+00:00
-- url     : https://prove2.me/theorems/c42cb6d4-fd7c-5af6-87fd-6a0dab2b395c
-- title:
--   Convex ordering of Simon’s normalized stable infima — definitions
-- statement:
--   A stable law is a positive probability measure with Laplace transform exp(−t^α). The other factor has the stated positive-real density for α>1/2 and equals one at α=1/2. The normalized law is the pushforward of the independent product under multiplication by the gamma factor and stable variable to power −α.
-- source:
--   Thomas Simon, Comparing Fréchet and positive stable laws, Remark 6, journal DOI 10.1214/EJP.v19-3058, https://arxiv.org/abs/1310.1888v2

import Mathlib

namespace Prove2MeSimonStableInfimum

open MeasureTheory

def Stable (α : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Ioi 0)=1 ∧
    ∀ t : ℝ, 0 ≤ t → (∫ z : ℝ, Real.exp (-t*z) ∂μ)=Real.exp (-(t^α))

noncomputable def factorDensity (α x : ℝ) : ℝ :=
  if 0 < x then
    -Real.sin (Real.pi/α)/Real.pi *
      (x^(1/α-2)*(1+x))/(x^(2/α)-2*x^(1/α)*Real.cos (Real.pi/α)+1)
  else 0

noncomputable def factor (α : ℝ) : Measure ℝ :=
  if α=1/2 then Measure.dirac 1
  else volume.withDensity (fun x : ℝ => ENNReal.ofReal (factorDensity α x))

noncomputable def normalized (α : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod (factor α)).map (fun p : ℝ×ℝ => Real.Gamma (1+α)*p.1^(-α)*p.2)

def ConvexOrder (μ ν : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Ioi 0) f → Integrable f μ → Integrable f ν →
    (∫ x : ℝ, f x ∂μ) ≤ ∫ x : ℝ, f x ∂ν

end Prove2MeSimonStableInfimum


