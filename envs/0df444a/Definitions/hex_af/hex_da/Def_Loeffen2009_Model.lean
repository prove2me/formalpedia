-- Prove2me | Definitions.hex_af.hex_da.Def_Loeffen2009_Model
-- name    : Loeffen2009_Model
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-29T22:54:26.684935+00:00
-- url     : https://prove2.me/theorems/afda9c65-6142-503f-9956-3702bf5c3667
-- title:
--   Pure-jump dividend controls, signed net rewards, two-threshold policies and optimisation
-- source:
--   R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf Sections 1, 3 and 4. Closed ruin endpoint and explicit initial payout are documented model corrections.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Loeffen2009

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

open AvramDividend.Classical

def jump (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  rightLimit D t ω - D t ω

def admissible (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) : Prop :=
  IsDividendStrategy 𝓕 D ∧
    (∀ ω t, ENNReal.ofReal (D t ω) =
      ∑' s : ℝ≥0, if s < t then ENNReal.ofReal (jump D s ω) else 0) ∧
    ∀ ω (t : ℝ≥0), (t : ℝ≥0∞) ≤ ruinTime X x D ω →
      jump D t ω ≤ max (riskProcess X x D t ω) 0

def netPayment (β : ℝ) (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if 0 < jump D t ω then jump D t ω - β else 0

def discountedPart (X : SpectrallyNegativeLevy P 𝓕) (q x β : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (positive : Bool) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' t : ℝ≥0, if (t : ℝ≥0∞) ≤ ruinTime X x D ω then
    ENNReal.ofReal (Real.exp (-q * (t : ℝ)) *
      (if positive then netPayment β D t ω else -netPayment β D t ω)) else 0 ∂P

def dividendValue (X : SpectrallyNegativeLevy P 𝓕) (q x β : ℝ)
    (D : ℝ≥0 → Ω → ℝ) : EReal :=
  if x < 0 then 0 else
    (discountedPart X q x β D true : EReal) -
      (discountedPart X q x β D false : EReal)

def valueFunction (X : SpectrallyNegativeLevy P 𝓕) (q x β : ℝ) : EReal :=
  if x < 0 then 0 else
    ⨆ (D : ℝ≥0 → Ω → ℝ) (_ : admissible X x D), dividendValue X q x β D

def interventionTime (X : SpectrallyNegativeLevy P 𝓕) (x a b : ℝ)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if n = 0 ∧ b ≤ x then 0 else
    ⨅ (t : ℝ≥0) (_ : max x b + (n : ℝ) * (b-a) < x + X.X t ω),
      (t : ℝ≥0∞)

def strategy (X : SpectrallyNegativeLevy P 𝓕) (x a b : ℝ) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω => ∑' n : ℕ, if interventionTime X x a b n ω < (t : ℝ≥0∞)
    then (if n = 0 then max x b - a else b-a) else 0

def ratio (W : ℝ → ℝ) (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  (W p.2 - W p.1) / (p.2 - p.1 - β)

def domain (β : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 + β < p.2}

def minimisers (W : ℝ → ℝ) (β : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ domain β ∧ ∀ r ∈ domain β, ratio W β p ≤ ratio W β r}

def analyticValue (W : ℝ → ℝ) (β a b x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ b then W x / ratio W β (a,b)
    else x-a-β + W a / ratio W β (a,b)

def scaleMinimisers (W : ℝ → ℝ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}

def aStar (W : ℝ → ℝ) : ℝ := sSup (scaleMinimisers W)

def logConvexDensity (X : SpectrallyNegativeLevy P 𝓕) (p : ℝ → ℝ) : Prop :=
  Measurable (fun x : ℝ => if 0 < x then p x else 0) ∧
    X.ν = volume.withDensity (fun z : ℝ => if z < 0 then ENNReal.ofReal (p (-z)) else 0) ∧
    ((∀ x > (0 : ℝ), p x = 0) ∨
      ((∀ x > (0 : ℝ), 0 < p x) ∧
        ConvexOn ℝ (Ioi 0) (fun x => Real.log (p x))))

def sufficientlySmooth (X : SpectrallyNegativeLevy P 𝓕) (W : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 W (Ioi 0) ∧
    (¬ X.BoundedVariation → ∀ l r : ℝ, 0 < l → l ≤ r →
      ∃ K : ℝ≥0, LipschitzOnWith K (deriv W) (Icc l r))

def optimal (X : SpectrallyNegativeLevy P 𝓕) (q β : ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x →
    admissible X x (strategy X x p.1 p.2) ∧
    dividendValue X q x β (strategy X x p.1 p.2) = valueFunction X q x β

def derivativeShape (W : ℝ → ℝ) (a : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ aStar W ∧ StrictAntiOn (deriv W) (Ioo 0 a) ∧
    (∀ x ∈ Ioo 0 (aStar W), a ≤ x → scaleDeriv W x = scaleDeriv W (aStar W)) ∧
    StrictMonoOn (deriv W) (Ioi (aStar W)) ∧
    StrictConvexOn ℝ (Ioi (aStar W)) (deriv W)

def criticalCost (W : ℝ → ℝ) (a : ℝ) (B : EReal) : Prop :=
  (a = 0 ∧ B = 0) ∨
    (0 < a ∧ ((scaleDeriv W 0 = ⊤ ∧ B = ⊤) ∨
      ∃ z : ℝ, aStar W < z ∧ scaleDeriv W z = scaleDeriv W 0 ∧
        B = ((z - (W z - W 0) / (scaleDeriv W 0).toReal : ℝ) : EReal)))

end Loeffen2009


