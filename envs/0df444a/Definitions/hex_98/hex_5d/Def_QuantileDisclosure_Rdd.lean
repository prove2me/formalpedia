-- Prove2me | Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd
-- name    : QuantileDisclosure_Rdd
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:05.217474+00:00
-- url     : https://prove2.me/theorems/985d4338-2e92-5e5d-b71e-b7514d1c6cb8
-- title:
--   Posted-price revenue and the robust disclosure-design relaxation
-- statement:
--   Defines $h_{v,D}$, the function classes $\mathcal H$, $\mathcal H_1$, and $\mathcal H_{sand}$, direct and posterior-mean expectations, $\Gamma(\Phi\mid\mathcal H)$, Rdd, the hinge functions, the max-over-bins expression, and the Appendix B lower-bound expression.
-- source:
--   Agrawal, Feng, Tang, arXiv:2602.01066v1, Definitions 4.1-4.2, p. 15; Appendix B, p. 38

import Definitions.hex_6e.hex_2a.Def_QuantileDisclosure_Model

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Interval

namespace QuantileDisclosure

/-- Convexity of a real function on the quality interval, written without extending its domain. -/
def ConvexQuality (h : Quality → ℝ) : Prop :=
  ∀ x y z : Quality, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (z : ℝ) = t * (x : ℝ) + (1 - t) * (y : ℝ) →
      h z ≤ t * h x + (1 - t) * h y

/-- The class `H` of Theorem 4.2. -/
def IsH (h : Quality → ℝ) : Prop :=
  (∀ x, 0 ≤ h x) ∧ Monotone h ∧ ConvexQuality h ∧
    ∀ x : Quality, (x : ℝ) * h qOne ≤ h x

def H : Set (Quality → ℝ) := {h | IsH h}

/-- The normalized class `H₁`. -/
def H1 : Set (Quality → ℝ) := {h | IsH h ∧ h qOne = 1}

/-- The hinge `x ↦ max{c,x}`. -/
def hinge (c : Quality) (x : Quality) : ℝ := max (c : ℝ) (x : ℝ)

/-- Appendix B's sandwich class, with the ambiguous printed "for all c" read as "for some c". -/
def Hsand : Set (Quality → ℝ) :=
  {h | ∃ c : Quality, (∀ x, 0 ≤ h x) ∧ Monotone h ∧ ConvexQuality h ∧
    ∀ x, hinge c x ≤ h x ∧ h x ≤ (x : ℝ) + (c : ℝ)}

/-- `E_F[h]`, as a nonnegative Lebesgue integral. -/
def directExpectation (F : ProbabilityMeasure Quality) (h : Quality → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (h x) ∂(F : Measure Quality)

/-- Posterior mean quality after a signal.  The clamp is inert for probability posteriors on
`[0,1]` and makes the codomain explicit. -/
def posteriorMean {F : ProbabilityMeasure Quality} (S : SignalingScheme F) (s : ℝ) : Quality :=
  clampQuality ((∫⁻ ω, ENNReal.ofReal (ω : ℝ) ∂(S.posterior s : Measure Quality)).toReal)

/-- Expected indirect utility under the posterior-mean distribution induced by a scheme. -/
def indirectExpectation {F : ProbabilityMeasure Quality} (S : SignalingScheme F)
    (h : Quality → ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (h (posteriorMean S s)) ∂(S.signalLaw : Measure ℝ)

/-- `Γ(Φ | ℋ)`. -/
def gamma (Φ : DisclosurePolicy) (ℋ : Set (Quality → ℝ)) : ℝ≥0∞ :=
  ⨆ h : Quality → ℝ, ⨆ _hh : h ∈ ℋ, ⨆ F : ProbabilityMeasure Quality,
    directExpectation F h / indirectExpectation (Φ F) h

/-- `Rdd[X,ℋ]`. -/
def rdd (X : Set DisclosurePolicy) (ℋ : Set (Quality → ℝ)) : ℝ≥0∞ :=
  ⨅ Φ : X, gamma Φ.1 ℋ

/-- Definition 4.2, kept extended-nonnegative while taking the price supremum. -/
def postedPriceRevenue (v : Valuation) (D : ProbabilityMeasure Quality) (x : Quality) : ℝ≥0∞ :=
  ⨆ p : ℝ≥0, (p : ℝ≥0∞) * (D : Measure Quality) {θ | p ≤ v θ x}

/-- The finite real presentation of `h_{v,D}` used in the paper's convexity statements. -/
def postedPriceRevenueReal (v : Valuation) (D : ProbabilityMeasure Quality) (x : Quality) : ℝ :=
  (postedPriceRevenue v D x).toReal

/-- The valuation `θ(1-ω)+ω` of Example 4.3. -/
def hingeValuation : Valuation :=
  fun θ ω => Real.toNNReal ((θ : ℝ) * (1 - (ω : ℝ)) + (ω : ℝ))

/-- A Bernoulli law on `{0,1}` with mean `c`. -/
def IsBernoulli01 (c : Quality) (D : ProbabilityMeasure Quality) : Prop :=
  (D : Measure Quality) {qOne} = ENNReal.ofReal (c : ℝ) ∧
    (D : Measure Quality) {qZero} = ENNReal.ofReal (1 - (c : ℝ)) ∧
    (D : Measure Quality) ({qZero, qOne} : Set Quality) = 1

/-- The additive valuation `θ+ω` of Appendix B. -/
def additiveValuation : Valuation :=
  fun θ ω => Real.toNNReal ((θ : ℝ) + (ω : ℝ))

/-- Constant extension of a function on `[0,1]`, for one-sided derivatives and absolute
continuity statements. -/
def qualityExtension (h : Quality → ℝ) (x : ℝ) : ℝ := h (clampQuality x)

/-- Right derivative on `[0,1)`. -/
def rightDeriv (h : Quality → ℝ) (x : ℝ) : ℝ :=
  derivWithin (qualityExtension h) (Set.Ici x) x

/-- An extreme point of the convex set `A`, spelling out the paper's notion. -/
def IsExtremeIn (A : Set (Quality → ℝ)) (h : Quality → ℝ) : Prop :=
  h ∈ A ∧ ∀ f ∈ A, ∀ g ∈ A, ∀ t : ℝ, 0 < t → t < 1 →
    h = (fun x => t * f x + (1 - t) * g x) → f = h ∧ g = h

/-- The expression contributed by paper bin `r+1`. -/
def binRatio {K : ℕ} (Q : Fin (K + 1) → ℝ) (r : Fin K) : ℝ :=
  1 +
    (Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ -
      Q ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self K)⟩) /
      (1 + Real.sqrt (1 - Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)) ^ 2

/-- The finite, nonempty (when `K>0`) maximum over bins. -/
def maxBinRatio (K : ℕ) (Q : Fin (K + 1) → ℝ) : ℝ :=
  sSup (Set.range (binRatio Q : Fin K → ℝ))

/-- `Q_{r+1}` in Proposition B.2, with the declared convention `Q_{K+1}=1`. -/
def followingThreshold {K : ℕ} (Q : Fin (K + 1) → ℝ) (r : Fin K) : ℝ :=
  if h : r.1 + 2 < K + 1 then Q ⟨r.1 + 2, h⟩ else 1

/-- The displayed fraction of Proposition B.2 for a bin and `c`. -/
def sandExpression {K : ℕ} (Q : Fin (K + 1) → ℝ) (r : Fin K) (c : Quality) : ℝ :=
  let qPrev := Q ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self K)⟩
  let q := Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
  let qNext := followingThreshold Q r
  ((c : ℝ) * qPrev + ((c : ℝ) * (1 - c) + c) * (q - qPrev) +
      (1 + (c : ℝ)) * (1 - q)) /
    ((c : ℝ) * q + (qNext - q) + (1 + (c : ℝ)) * (1 - qNext))

/-- `max_r sup_c` in Proposition B.2. -/
def sandLowerBound (K : ℕ) (Q : Fin (K + 1) → ℝ) : ℝ :=
  sSup (Set.range (fun p : Fin K × Quality => sandExpression Q p.1 p.2))

end QuantileDisclosure


