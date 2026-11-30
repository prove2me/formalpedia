-- Prove2me | Definitions.hex_b6.hex_df.Def_KRS2010_Model
-- name    : KRS2010_Model
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-29T22:30:58.002296+00:00
-- url     : https://prove2.me/theorems/b6df9807-7e2c-5325-87ac-997ca66fdca1
-- title:
--   Log-convex densities, ladder kernels, scale minimisers and closed-ruin dividend control
-- source:
--   Kyprianou, Rivero and Song (2010), J. Theor. Probab. 23, 547–564, DOI:10.1007/s10959-009-0220-z. https://rsong.web.illinois.edu/pages/scale.pdf pp. 548–553 and 556–557; admissibility at or before ruin follows arXiv:0801.1951v3, with the zero-initial cumulative dividend convention. Log-convexity includes the identically zero case.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace KRS2010

def LogConvexPositive (f : ℝ → ℝ) : Prop :=
  (∀ x > (0 : ℝ), f x = 0) ∨
    ((∀ x > (0 : ℝ), 0 < f x) ∧
      ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))

def LevyDensity (ν : Measure ℝ) (π : ℝ → ℝ) : Prop :=
  Measurable (fun z : ℝ => if 0 < z then π z else 0) ∧ (∀ x > (0 : ℝ), 0 ≤ π x) ∧
    ν = volume.withDensity (fun z : ℝ =>
      if z < 0 then ENNReal.ofReal (π (-z)) else 0)

def PositiveDensity (ν : Measure ℝ) (p : ℝ → ℝ) : Prop :=
  Measurable (fun z : ℝ => if 0 < z then p z else 0) ∧ (∀ x > (0 : ℝ), 0 ≤ p x) ∧
    ν = volume.withDensity (fun z : ℝ =>
      if 0 < z then ENNReal.ofReal (p z) else 0)

def tail (p : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi x, p y

def ladderDensity (p : ℝ → ℝ) (b x : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-b * s) * p (x+s)

def root (ψ : ℝ → ℝ) (q b : ℝ) : Prop :=
  IsGreatest {r : ℝ | 0 ≤ r ∧ ψ r = q} b

def minimisers (W : ℝ → ℝ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x →
    AvramDividend.Classical.scaleDeriv W a ≤ AvramDividend.Classical.scaleDeriv W x}

def aStar (W : ℝ → ℝ) : ℝ := sSup (minimisers W)

def tilted (W : ℝ → ℝ) (b x : ℝ) : ℝ := Real.exp (-b*x) * W x

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

open AvramDividend.Classical in
def admissible (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) : Prop :=
  IsDividendStrategy 𝓕 D ∧
    ∀ ω (t : ℝ≥0), (t : ℝ≥0∞) ≤ ruinTime X x D ω →
      rightLimit D t ω - D t ω ≤ max (riskProcess X x D t ω) 0

open AvramDividend.Classical in
def dividendValue (X : SpectrallyNegativeLevy P 𝓕) (q x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ ruinTime X x D ω},
    ENNReal.ofReal (Real.exp (-q*t)) ∂(dividendMeasure D ω) ∂P

open AvramDividend.Classical in
def valueFunction (X : SpectrallyNegativeLevy P 𝓕) (q x : ℝ) : ℝ≥0∞ :=
  ⨆ (D : ℝ≥0 → Ω → ℝ) (_ : admissible X x D), dividendValue X q x D

end KRS2010


