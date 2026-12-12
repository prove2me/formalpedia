-- Prove2me | Definitions.hex_d3.hex_f0.Def_ExPostPrivacy_Certificate
-- name    : ExPostPrivacy_Certificate
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-12T03:49:42.207928+00:00
-- url     : https://prove2.me/theorems/d3f0ad59-aa0f-50f4-862f-9582bdcef830
-- title:
--   Privacy loss at the observed output
-- statement:
--   For each ordered neighboring pair, bound the probability of $dQ/dP<\exp(-e)$ under $P$. Define simultaneous prefix control by testing all clipped paths on one draw.
-- source:
--   Ligett et al. https://arxiv.org/pdf/1705.10829 §2.1, Definitions 2.2–2.3, Whitehouse et al. https://arxiv.org/pdf/2206.07234 §2, Rogers et al. https://arxiv.org/pdf/2306.13824 Definition 4.1

import Definitions.hex_8b.hex_ca.Def_ContinualCounting_IsApproxDP

namespace ExPostPrivacy
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

variable {X Y : Type} [MeasurableSpace Y]

def fails (P Q : Measure Y) (e : Y → ℝ) (y : Y) : Prop :=
  Q.rnDeriv P y < ENNReal.ofReal (Real.exp (-e y))

def Certified (adj : X → X → Prop) (M : X → Measure Y) (e : Y → ℝ) (δ : ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (M x)) ∧ Measurable e ∧ (∀ y, 0 ≤ e y) ∧ 0 ≤ δ ∧
  ∀ x x', adj x x' → M x {y | fails (M x) (M x') e y} ≤ ENNReal.ofReal δ

def clip (n : ℕ) (w : ℕ → Y) : ℕ → Y := fun i => w (min i n)

def prefixLaw (M : X → Measure (ℕ → Y)) (n : ℕ) (x : X) := (M x).map (clip n)

def PrefixBound (adj : X → X → Prop) (M : X → Measure (ℕ → Y))
    (e : ℕ → ℝ) (δ : ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (M x)) ∧ (∀ n, 0 ≤ e n) ∧ 0 ≤ δ ∧
  ∀ x x', adj x x' →
    M x {w | ∃ n, fails (prefixLaw M n x) (prefixLaw M n x') (fun _ => e n) (clip n w)}
      ≤ ENNReal.ofReal δ

end
end ExPostPrivacy


