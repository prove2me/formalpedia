-- Prove2me | Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
-- name    : LoeffenRenaud2010_Model
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-30T07:05:04.003437+00:00
-- url     : https://prove2.me/theorems/8a115479-3c4d-51f3-a19b-fe968f477408
-- title:
--   Affine ruin penalty, renewal powers, candidate barriers and signed control values
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF Sections 1–5. Initial-payment and liquidation conventions are stated in the mission description.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace LoeffenRenaud2010

def LogConvex (f : ℝ → ℝ) : Prop :=
  (∀ x > (0 : ℝ), f x = 0) ∨
    ((∀ x > (0 : ℝ), 0 < f x) ∧ ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))

def LogConvexSeq (f : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ n ≥ k, 0 ≤ f n ∧ (f (n+1))^2 ≤ f n * f (n+2)

def renewalPower (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => if 0 ≤ x then 1 else 0
  | n+1 => fun x => if 0 ≤ x then ∫ y in (0 : ℝ)..x, renewalPower f n (x-y) * f y else 0

def finiteMean (ν : Measure ℝ) : Prop :=
  (∫⁻ y in Iic (-1 : ℝ), ENNReal.ofReal (-y) ∂ν) < ⊤

def jumpTail (ν : Measure ℝ) (x : ℝ) : ℝ := (ν (Iio (-x))).toReal

def integratedScale (W : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, W y

def A (W : ℝ → ℝ) (q m S K x : ℝ) : ℝ :=
  K * (1 - m * W x + q * integratedScale W x) + S*q*W x

def base (W : ℝ → ℝ) (q m S K x : ℝ) : ℝ :=
  if x < 0 then S + K*x else S + ∫ y in (0 : ℝ)..x, A W q m S K y

def F (W : ℝ → ℝ) (q m S K x : ℝ) : ℝ :=
  divE (1 - A W q m S K x) (scaleDeriv W x)

def maximisers (W : ℝ → ℝ) (q m S K : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∀ x ≥ (0 : ℝ), F W q m S K x ≤ F W q m S K b}

def bStar (W : ℝ → ℝ) (q m S K : ℝ) : ℝ := sSup (maximisers W q m S K)

def barrierValue (W : ℝ → ℝ) (q m S K b x : ℝ) : ℝ :=
  if x < 0 then S+K*x
  else if x ≤ b then base W q m S K x + F W q m S K b * W x
  else x-b + base W q m S K b + F W q m S K b * W b

def LocallyLipschitzDerivative (v : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C ≥ (0 : ℝ),
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |deriv v x - deriv v y| ≤ C * |x-y|

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

def meanRate (X : SpectrallyNegativeLevy P 𝓕) : ℝ :=
  X.c + ∫ y in Iic (-1 : ℝ), y ∂X.ν

def admissible (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) : Prop :=
  IsAdmissible X x D ∧
    ∀ ω (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) = ruinTime X x D ω →
      rightLimit D t ω = D t ω

def terminalSurplus (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  let t := (ruinTime X x D ω).toNNReal
  x + X.X t ω - rightLimit D t ω

def discountedTerminal (X : SpectrallyNegativeLevy P 𝓕) (q x S K : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  let τ := ruinTime X x D ω
  if τ = ⊤ then 0
  else Real.exp (-q*τ.toReal) * (S + K * terminalSurplus X x D ω)

def strategyValue (X : SpectrallyNegativeLevy P 𝓕) (q x S K : ℝ)
    (D : ℝ≥0 → Ω → ℝ) : EReal :=
  if x < 0 then ↑(S+K*x) else
  let z := discountedTerminal X q x S K D
  let neg := ∫⁻ ω, ENNReal.ofReal (-z ω) ∂P
  if neg = ⊤ then ⊥
  else (dividendValue X q x D : EReal) +
    ((∫⁻ ω, ENNReal.ofReal (z ω) ∂P) : EReal) - (neg : EReal)

def valueFunction (X : SpectrallyNegativeLevy P 𝓕) (q x S K : ℝ) : EReal :=
  if x < 0 then ↑(S+K*x)
  else max (↑(x+S) : EReal)
    (⨆ (D : ℝ≥0 → Ω → ℝ) (_ : admissible X x D), strategyValue X q x S K D)

def barrierOptimal (X : SpectrallyNegativeLevy P 𝓕) (q S K b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ x ≥ (0 : ℝ),
    admissible X x (barrierStrategy X x b) ∧
    strategyValue X q x S K (barrierStrategy X x b) = valueFunction X q x S K

def runOptimal (X : SpectrallyNegativeLevy P 𝓕) (q S K : ℝ) : Prop :=
  ∀ x ≥ (0 : ℝ), valueFunction X q x S K = ↑(x+S)

def generator (X : SpectrallyNegativeLevy P 𝓕) (v : ℝ → ℝ) (x : ℝ) : EReal :=
  let h := SpectrallyNegativeLevy.generatorIntegrand v x
  let pos := ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (h y) ∂X.ν
  let neg := ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (-h y) ∂X.ν
  ((X.σ^2/2 * iteratedDeriv 2 v x + X.c * deriv v x : ℝ) : EReal) +
    (pos : EReal) - (neg : EReal)

def generatorPositiveFinite (X : SpectrallyNegativeLevy P 𝓕) (v : ℝ → ℝ) (x : ℝ) : Prop :=
  (∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (SpectrallyNegativeLevy.generatorIntegrand v x y) ∂X.ν) < ⊤

end LoeffenRenaud2010


