-- Prove2me | Definitions.hex_4e.hex_26.Def_Prove2MeMeylenderThalmaierTruncatedSquare
-- name    : Prove2MeMeylenderThalmaierTruncatedSquare
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:59.752167+00:00
-- url     : https://prove2.me/theorems/4e261af5-671c-5f89-831a-d4803ca3817c
-- title:
--   A parallelogram beats the proposed truncated-square optimum — definitions
-- statement:
--   The cut square is defined by the literal two leg lengths and affine line. Coverage means containing some translate of each scaled unit horizontal segment, unit vertical segment, normal triangle, and its reflection. The source identifies the supremum common scale with capacity for this class. Area is planar Lebesgue measure. The trapezoid expression uses the source’s alpha, beta, and gamma parameters.
-- source:
--   Balitskiy–Mitrofanov–Polyanskii, §6.2 Conjecture 6.1 and Theorem 3.3, https://arxiv.org/pdf/2603.12495v2#page=25

import Mathlib

namespace Prove2MeMeylenderThalmaierTruncatedSquare

abbrev Plane := ℝ × ℝ

def cutoff (a b : ℝ) : ℝ := a+b-a*b

def cutSquare (a b : ℝ) : Set Plane :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ b*p.1+a*p.2 ≤ cutoff a b}

noncomputable def normalTriangle (a b : ℝ) : Set Plane :=
  convexHull ℝ ({(0,0),(b/cutoff a b,0),(0,-a/cutoff a b)} : Set Plane)

def horizontal : Set Plane := {p | p.1 ∈ Set.Icc 0 1 ∧ p.2=0}
def vertical : Set Plane := {p | p.1=0 ∧ p.2 ∈ Set.Icc 0 1}

def Fits (K T : Set Plane) (s : ℝ) : Prop :=
  ∃ t : Plane, ∀ p ∈ T, t+s • p ∈ K

noncomputable def coverScale (a b : ℝ) (K : Set Plane) : ℝ :=
  sSup {s | 0 ≤ s ∧ Fits K horizontal s ∧ Fits K vertical s ∧
    Fits K (normalTriangle a b) s ∧ Fits K ((fun p => -p) '' normalTriangle a b) s}

noncomputable def area (K : Set Plane) : ℝ := (MeasureTheory.volume K).toReal

noncomputable def inverseRatio (a b : ℝ) (K : Set Plane) : ℝ :=
  2*area K*area (cutSquare a b)/(coverScale a b K)^2

def parallelogram (a : ℝ) : Set Plane :=
  {p | |p.1-p.2| ≤ 1/2 ∧ |-p.2+(a-1)*p.1| ≤ 1/2}

noncomputable def trapezoidInverse (a b : ℝ) : ℝ :=
  let α := 1-b/cutoff a b
  let β := 1-a/cutoff a b
  let γ := 1-α-β
  1+(α^2+β^2)*γ^2/(1-α^2-β^2-γ^2)

end Prove2MeMeylenderThalmaierTruncatedSquare


