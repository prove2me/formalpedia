-- Prove2me | Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges
-- name    : ExPostPrivacy_Bridges
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-12T03:53:38.770425+00:00
-- url     : https://prove2.me/theorems/3482c73c-f2cd-51da-9964-10ed48426b20
-- title:
--   Pinned paths and information at a stopping time
-- statement:
--   Define Brownian bridges with random initial vectors, segment laws, covariance and Gaussian characterization. Use the natural filtration, the stopped events and rescaled residual and continuation paths on the unit interval.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Appendix B, Lemmas B.2–B.3 and Corollary B.4

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

namespace ExPostPrivacy
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

def interpolate (u : ℝ) (a b : Vec d) := (1-u) • a + u • b

def pinned (T : ℝ≥0) (A : Ω → Vec d) (b : Vec d) (B : ℝ≥0 → Ω → Vec d)
    (t : ℝ≥0) (w : Ω) : Vec d :=
  interpolate ((t : ℝ) / T) (A w) b + B t w - ((t : ℝ) / T) • B T w

def segmentLaw (μ : Measure Ω) (T : ℝ≥0) (X : ℝ≥0 → Ω → Vec d) :=
  μ.map (fun w (t : Set.Iic T) => X t.val w)

def bridgeCov (μ : Measure Ω) (X : ℝ≥0 → Ω → Vec d)
    (s t : ℝ≥0) (i j : Fin d) :=
  covariance (fun w => X s w i) (fun w => X t w j) μ

def determinedGaussian (μ : Measure Ω) (T : ℝ≥0) (X : ℝ≥0 → Ω → Vec d) : Prop :=
  IsGaussianProcess (fun t : Set.Iic T => X t.val) μ ∧
  (∀ᵐ w ∂μ, ContinuousOn (fun t => X t w) (Set.Iic T)) ∧
  ∀ {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) (Y : ℝ≥0 → Ξ → Vec d),
    IsGaussianProcess (fun t : Set.Iic T => Y t.val) ν →
    (∀ t ≤ T, Measurable (Y t)) →
    (∀ t ≤ T, (∫ w, X t w ∂μ) = ∫ v, Y t v ∂ν) →
    (∀ s ≤ T, ∀ t ≤ T, ∀ i j, bridgeCov μ X s t i j = bridgeCov ν Y s t i j) →
    segmentLaw μ T X = segmentLaw ν T Y

@[instance_reducible] def bridgeField (X : ℝ≥0 → Ω → Vec d) (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun w (s : Set.Iic t) => X s.val w) inferInstance

def stoppedEvent (X : ℝ≥0 → Ω → Vec d) (τ : Ω → ℝ≥0) (E : Set Ω) : Prop :=
  MeasurableSet E ∧ ∀ t ≤ (1 : ℝ≥0), MeasurableSet[bridgeField X t] (E ∩ {w | τ w ≤ t})

def bridgeStop (X : ℝ≥0 → Ω → Vec d) (τ : Ω → ℝ≥0) : Prop :=
  Measurable τ ∧ (∀ w, τ w ≤ 1) ∧ stoppedEvent X τ Set.univ

abbrev UnitArc (d : ℕ) := Set.Iic (1 : ℝ≥0) → Vec d

def tailArc (X : ℝ≥0 → Ω → Vec d) (τ : Ω → ℝ≥0) (w : Ω) : UnitArc d :=
  fun u => X (τ w + (1-τ w)*u.val) w

def residualArc (X : ℝ≥0 → Ω → Vec d) (τ : Ω → ℝ≥0) (b : Vec d) (w : Ω) : UnitArc d :=
  fun u => (Real.sqrt (1 - (τ w : ℝ)))⁻¹ •
    (tailArc X τ w u - interpolate u.val (X (τ w) w) b)

def restartArc (B : ℝ≥0 → Ω → Vec d) (t : ℝ≥0) (a b : Vec d) (v : Ω) : UnitArc d :=
  fun u => interpolate u.val a b + Real.sqrt (1 - (t : ℝ)) •
    pinned 1 (fun _ => 0) 0 B u.val v

end
end ExPostPrivacy


