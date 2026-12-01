-- Prove2me | Definitions.hex_c3.hex_38.Def_KLP2012_Model
-- name    : KLP2012_Model
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-30T18:35:59.268161+00:00
-- url     : https://prove2.me/theorems/c3386956-4672-5445-99ed-098c46383ba4
-- title:
--   Absolutely continuous dividend controls and refracted scale-function values
-- source:
--   A. E. Kyprianou, R. Loeffen and J.-L. Pérez (2012), Optimal control with absolutely continuous strategies for spectrally negative Lévy processes, Journal of Applied Probability 49(1), 150–166, DOI:10.1239/jap/1331216839. Published paper: https://people.bath.ac.uk/ak257/KLP12.pdf. TeX preprint v1 (13 August 2010): https://arxiv.org/abs/1008.2363. Sections 1–3 and Appendix A. The refracted SDE well-posedness is a dependency from Kyprianou and Loeffen (2010).

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section

namespace KLP2012

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

def Standing (X : SpectrallyNegativeLevy P 𝓕) (δ : ℝ) : Prop :=
  0 < δ ∧ (X.BoundedVariation → δ < X.drift)

def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ f (Ioi 0) ∧
    ∀ n : ℕ, ∀ x > (0 : ℝ), 0 ≤ (-1 : ℝ)^n * iteratedDeriv n f x

def LevyDensity (X : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) : Prop :=
  Measurable (fun y : ℝ => if y < 0 then f (-y) else 0) ∧
    (∀ x > (0 : ℝ), 0 ≤ f x) ∧
    X.ν = volume.withDensity (fun y : ℝ =>
      if y < 0 then ENNReal.ofReal (f (-y)) else 0)

def CompletelyMonotoneDensity (X : SpectrallyNegativeLevy P 𝓕) : Prop :=
  ∃ f : ℝ → ℝ, LevyDensity X f ∧ CompletelyMonotone f

def IsScale (ψ : ℝ → ℝ) (q : ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ y < 0, W y = 0) ∧ (∀ y ≥ 0, 0 ≤ W y) ∧
    ContinuousOn W (Ici 0) ∧ MonotoneOn W (Ici 0) ∧
    ∀ θ : ℝ, 0 ≤ θ → q < ψ θ →
      IntegrableOn (fun y => Real.exp (-θ*y)*W y) (Ioi 0) ∧
        ∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W y = (ψ θ-q)⁻¹

def IsRoot (ψ : ℝ → ℝ) (q p : ℝ) : Prop :=
  IsGreatest {θ : ℝ | 0 ≤ θ ∧ ψ θ = q} p

def scaleDerivative (W : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  if x = 0 then
    Filter.liminf (fun y : ℝ => ENNReal.ofReal (deriv W y)) (𝓝[>] (0 : ℝ))
  else ENNReal.ofReal (deriv W x)

def aMinimizers (W : ℝ → ℝ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∀ x ≥ (0 : ℝ), scaleDerivative W a ≤ scaleDerivative W x}

def aStar (W : ℝ → ℝ) : ℝ := sSup (aMinimizers W)

def hFunction (Wtilde W : ℝ → ℝ) (q δ φ b : ℝ) : ℝ :=
  φ * Real.exp (φ*b) *
    ∫ y in Ioi b, Real.exp (-φ*y) * deriv W y

def bMinimizers (Wtilde W : ℝ → ℝ) (q δ φ : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∀ x ≥ (0 : ℝ),
    hFunction Wtilde W q δ φ b ≤ hFunction Wtilde W q δ φ x}

def bStar (Wtilde W : ℝ → ℝ) (q δ φ : ℝ) : ℝ :=
  sSup (bMinimizers Wtilde W q δ φ)

def refractionValue (Wtilde W : ℝ → ℝ) (q δ φ b x : ℝ) : ℝ :=
  -δ * (∫ y in (0 : ℝ)..(x-b), Wtilde y) +
    (W x + δ * ∫ y in b..x, Wtilde (x-y) * deriv W y) /
      hFunction Wtilde W q δ φ b

def SufficientlySmooth (X : SpectrallyNegativeLevy P 𝓕) (v : ℝ → ℝ) : Prop :=
  (X.BoundedVariation → ContDiffOn ℝ 1 v (Ioi 0)) ∧
  (¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0))

def cumulative (ell : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), ell s.toNNReal ω

def riskProcess (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (ell : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + X.X t ω - cumulative ell t ω

def ruinTime (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (ell : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ riskProcess X x ell t ω < 0), (t : ℝ≥0∞)

def AdmissibleRate (X : SpectrallyNegativeLevy P 𝓕) (x δ : ℝ)
    (ell : ℝ≥0 → Ω → ℝ) : Prop :=
  Measurable (Function.uncurry ell) ∧
    (∀ t ω, 0 ≤ ell t ω ∧ ell t ω ≤ δ) ∧
    Adapted 𝓕 (cumulative ell)

def strategyValue (X : SpectrallyNegativeLevy P 𝓕) (q x δ : ℝ)
    (ell : ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ ω, ∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ruinTime X x ell ω},
    Real.exp (-q*t) * ell t.toNNReal ω ∂volume ∂P

def RefractionSolution (X : SpectrallyNegativeLevy P 𝓕) (δ b x : ℝ)
    (U : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted 𝓕 U ∧
    Measurable (Function.uncurry U) ∧
    (∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      U t ω = x + X.X t ω -
        δ * ∫ s in (0 : ℝ)..(t : ℝ),
          if b < U s.toNNReal ω then (1 : ℝ) else 0

def refractionRate (b δ : ℝ) (U : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => if b < U t ω then δ else 0

def AdmissibleRateFamily (X : SpectrallyNegativeLevy P 𝓕) (δ : ℝ)
    (ell : ℝ → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ x ≥ (0 : ℝ), AdmissibleRate X x δ (ell x)

def RefractionFamily (X : SpectrallyNegativeLevy P 𝓕) (δ b : ℝ)
    (U : ℝ → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ x ≥ (0 : ℝ),
    RefractionSolution X δ b x (U x) ∧
      AdmissibleRate X x δ (refractionRate b δ (U x))

def refractionFamilyRate (δ b : ℝ) (U : ℝ → ℝ≥0 → Ω → ℝ) :
    ℝ → ℝ≥0 → Ω → ℝ :=
  fun x => refractionRate b δ (U x)

def optimalValue (X : SpectrallyNegativeLevy P 𝓕) (q δ x : ℝ) : ℝ :=
  ⨆ (ell : ℝ → ℝ≥0 → Ω → ℝ) (_ : AdmissibleRateFamily X δ ell),
    strategyValue X q x δ (ell x)

def RefractionOptimal (X : SpectrallyNegativeLevy P 𝓕)
    (q δ b : ℝ) (U : ℝ → ℝ≥0 → Ω → ℝ) : Prop :=
  RefractionFamily X δ b U ∧
    ∀ x ≥ (0 : ℝ),
      strategyValue X q x δ (refractionRate b δ (U x)) =
        optimalValue X q δ x

def generatorHJB (X : SpectrallyNegativeLevy P 𝓕) (q δ : ℝ)
    (v : ℝ → ℝ) : Prop :=
  ∀ x > (0 : ℝ), ∀ r, 0 ≤ r → r ≤ δ →
    X.generator v x - q*v x - r*deriv v x + r ≤ 0

def generatorIdentities (X : SpectrallyNegativeLevy P 𝓕)
    (q δ b : ℝ) (v : ℝ → ℝ) : Prop :=
  (∀ x, 0 < x → x ≤ b → X.generator v x - q*v x = 0) ∧
  (∀ x, b < x → X.generator v x - q*v x - δ*deriv v x + δ = 0)

def derivativeCondition (b : ℝ) (v : ℝ → ℝ) : Prop :=
  (∀ x, 0 < x → x ≤ b → 1 ≤ deriv v x) ∧
  (∀ x, b < x → deriv v x ≤ 1)

end KLP2012


