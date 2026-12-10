-- Prove2me | Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature
-- name    : SharedBregman20261210_Curvature
-- status  : Definition
-- author  : @Somehow
-- created : 2026-12-10T10:32:53.780724+00:00
-- url     : https://prove2.me/theorems/a02dd201-e972-5c2b-997f-73444e6aec5f
-- title:
--   Shared Bregman curvature, entropy mixtures, and one-scale designs
-- statement:
--   For extreme loss curvatures $A_-\le A_+$ and common penalty curvature $B$, define the
--   shared error of a positive effective curvature $v$ by the larger of the two absolute signed
--   errors $(v-A_\pm)/(v+B)$. The common rate is at most $R$ when both errors are bounded by $R$
--   at every state. Use the midpoint $M=(A_-+A_+)/2$ and relative spread
--   $r=(A_+-A_-)/(2(M+B))$.
--
--   For entropy data, write $u=t^2\in[0,1)$ and $B(u)=\lambda/(1-u)$. A finite positive mixture
--   has curvature $\sum_j m_j/(1-a_j u)$ with $m_j>0$ and $0<a_j<1$. In the original mixture of
--   losses the coefficient is $m_j=w_j a_j$. A single-scale design is $p/(1-cu)$ with $p>0$
--   and $0\le c\le1$. The definitions also give the two fixed loss-scale envelopes and the four
--   paths between Euclidean and entropy curvature used in the paper.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026), Introduction and Contributions 1–3; author proof notes dated 10 December 2026, Sections 1–3.

import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

noncomputable section

namespace SharedBregman20261210

def domain : Set ℝ := Set.Ico 0 1

def midpoint (lower upper : ℝ → ℝ) (u : ℝ) : ℝ := (lower u + upper u) / 2

def spread (lower upper B : ℝ → ℝ) (u : ℝ) : ℝ :=
  (upper u - lower u) / (upper u + lower u + 2 * B u)

def commonRateAtMost (S : Set ℝ) (lower upper B v : ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ u ∈ S, |v u - lower u| / (v u + B u) ≤ R ∧ |v u - upper u| / (v u + B u) ≤ R

structure Mixture where
  terms : ℕ
  scale : Fin terms → ℝ
  mass : Fin terms → ℝ
  nonempty : 0 < terms
  scale_pos : ∀ j, 0 < scale j
  scale_lt_one : ∀ j, scale j < 1
  mass_pos : ∀ j, 0 < mass j

noncomputable def Mixture.curvature (A : Mixture) (u : ℝ) : ℝ :=
  ∑ j, A.mass j / (1 - A.scale j * u)

noncomputable def Mixture.slope (A : Mixture) (u : ℝ) : ℝ :=
  ∑ j, A.mass j * A.scale j / (1 - A.scale j * u)^2

def entropyPenalty (penalty u : ℝ) : ℝ := penalty / (1 - u)

def harmonic (p c u : ℝ) : ℝ := p / (1 - c * u)

noncomputable def mixtureSpread (lower upper : Mixture) (penalty : ℝ) : ℝ → ℝ :=
  spread lower.curvature upper.curvature (entropyPenalty penalty)

def envelopesOrdered (lower upper : Mixture) : Prop :=
  ∀ u ∈ domain, lower.curvature u ≤ upper.curvature u

def worstInterior (r : ℝ → ℝ) (u : ℝ) : Prop :=
  u ∈ Set.Ioo 0 1 ∧ ∀ s ∈ domain, r s ≤ r u

def tangentScale (M M' u : ℝ) : ℝ := M' / (M + u * M')

def tangentHeight (M M' u : ℝ) : ℝ := M^2 / (M + u * M')

noncomputable def tangentParameters (lower upper : Mixture) (u : ℝ) : ℝ × ℝ :=
  let M := midpoint lower.curvature upper.curvature u
  let M' := midpoint lower.slope upper.slope u
  (tangentHeight M M' u, tangentScale M M' u)

noncomputable def centerResidual (lower upper : Mixture) (penalty R p : ℝ) : ℝ :=
  (1 + R) * p + R * penalty - upper.curvature 0

def validSingleScale (lower upper B : ℝ → ℝ) (R p c : ℝ) : Prop :=
  0 < p ∧ 0 ≤ c ∧ c ≤ 1 ∧ commonRateAtMost domain lower upper B (harmonic p c) R

def oneScaleAt (lower upper B : ℝ → ℝ) (R : ℝ) : Prop :=
  ∃ p c : ℝ, validSingleScale lower upper B R p c

def kernel (a u : ℝ) : ℝ := a / (1 - a * u)

def twoScaleCenter (a b u : ℝ) : ℝ := (kernel a u + kernel b u) / 2

def twoScaleLow (a b δ u : ℝ) : ℝ := twoScaleCenter a b u - δ * (kernel b u - kernel a u)

def twoScaleHigh (a b δ u : ℝ) : ℝ := twoScaleCenter a b u + δ * (kernel b u - kernel a u)

def twoScaleSpread (a b penalty u : ℝ) : ℝ :=
  (kernel b u - kernel a u) / (twoScaleCenter a b u + entropyPenalty penalty u)

def widthThreshold (a b : ℝ) : ℝ := (b - a) / (2 * (2 - a - b))

def InteriorCriterion : Prop :=
  ∀ (lower upper : Mixture) (penalty u : ℝ), 0 < penalty → envelopesOrdered lower upper →
    worstInterior (mixtureSpread lower upper penalty) u →
      let R := mixtureSpread lower upper penalty u
      let pc := tangentParameters lower upper u
      (oneScaleAt lower.curvature upper.curvature (entropyPenalty penalty) R ↔
        0 ≤ centerResidual lower upper penalty R pc.1) ∧
      (∀ p c : ℝ, validSingleScale lower.curvature upper.curvature (entropyPenalty penalty) R p c →
        (p, c) = pc)

def TwoScaleThreshold : Prop :=
  ∀ a b penalty δ u : ℝ, 0 < a → a < b → b < 1 → 0 < penalty → 0 ≤ δ → δ ≤ 1/2 →
    worstInterior (twoScaleSpread a b penalty) u →
      let R := δ * twoScaleSpread a b penalty u
      let lower := twoScaleLow a b δ
      let upper := twoScaleHigh a b δ
      let B := entropyPenalty penalty
      (oneScaleAt lower upper B R ↔ widthThreshold a b ≤ δ) ∧
      commonRateAtMost domain lower upper B (twoScaleCenter a b) R

inductive Path
  | arithmetic | power | geometric | harmonic

noncomputable def pathCurvature (path : Path) (c u : ℝ) : ℝ :=
  match path with
  | .arithmetic => 1 - c + c / (1 - u)
  | .power => ((1 + Real.sqrt u)^(-c) + (1 - Real.sqrt u)^(-c)) / 2
  | .geometric => (1 - u)^(-c)
  | .harmonic => 1 / (1 - c * u)

noncomputable def pathRate (A B : ℝ → ℝ) (path : Path) (c p : ℝ) : ℝ :=
  sSup ((fun u => |p * pathCurvature path c u - A u| /
    (p * pathCurvature path c u + B u)) '' domain)

noncomputable def optimalPathRate (A B : ℝ → ℝ) (path : Path) : ℝ :=
  sInf {R | ∃ c p : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ 0 < p ∧ R = pathRate A B path c p}

def fixedTwoScaleLoss (w u : ℝ) : ℝ :=
  (1 - w) * kernel (1/20) u + w * kernel (999/1000) u

end SharedBregman20261210


