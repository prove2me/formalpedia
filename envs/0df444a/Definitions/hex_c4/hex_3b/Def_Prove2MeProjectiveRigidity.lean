-- Prove2me | Definitions.hex_c4.hex_3b.Def_Prove2MeProjectiveRigidity
-- name    : Prove2MeProjectiveRigidity
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:49:26.440675+00:00
-- url     : https://prove2.me/theorems/c43be83d-c890-5e0c-b6a7-8a97bf0b152a
-- title:
--   Projective rigidity of planar order-type laws — definitions
-- statement:
--   Use real coordinate pairs. Line-null measures give mass zero to each nondegenerate affine line and their support consists of points whose every open ball has positive mass. A labeled orientation array records the sign of each triple determinant, with iid sampling represented by a finite product measure. A projective map multiplies homogeneous coordinates by a real matrix and divides by its last coordinate.
-- source:
--   Goaoc, Hubard, de Joannis de Verclos, Sereni and Volec, Limits of Order Types, Conjecture 5; de Joannis de Verclos thesis, Conjecture 1.38, https://arxiv.org/html/1811.02236v1#Thmtheorem5

import Mathlib

namespace Prove2MeProjectiveRigidity

abbrev Point := Fin 2 → ℝ

def LineNull (μ : MeasureTheory.Measure Point) : Prop :=
  ∀ (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) → μ {p | a*p 0 + b*p 1 = c} = 0

def support (μ : MeasureTheory.Measure Point) : Set Point :=
  {p | ∀ r : ℝ, 0 < r → μ (Metric.ball p r) ≠ 0}

def liftPoint (p : Point) : Fin 3 → ℝ := ![p 0, p 1, 1]

noncomputable def orientation (a b c : Point) : ℤ :=
  let d := (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)
  if 0 < d then 1 else if d < 0 then -1 else 0

noncomputable def orientationLaw (μ : MeasureTheory.Measure Point) (n : ℕ) :
    MeasureTheory.Measure (Fin n × Fin n × Fin n → ℤ) :=
  MeasureTheory.Measure.map (fun p : Fin n → Point => fun (i,j,k) =>
    orientation (p i) (p j) (p k)) (MeasureTheory.Measure.pi (fun _ : Fin n => μ))

noncomputable def project (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Point) : Point :=
  let v := A.mulVec (liftPoint p)
  ![v 0 / v 2, v 1 / v 2]

end Prove2MeProjectiveRigidity


