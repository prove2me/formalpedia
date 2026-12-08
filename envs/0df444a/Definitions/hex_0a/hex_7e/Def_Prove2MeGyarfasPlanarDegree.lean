-- Prove2me | Definitions.hex_0a.hex_7e.Def_Prove2MeGyarfasPlanarDegree
-- name    : Prove2MeGyarfasPlanarDegree
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:13:56.898472+00:00
-- url     : https://prove2.me/theorems/0a7e5fb0-cfde-5833-9a0d-bea66794aa06
-- title:
--   Optimal point-degree multiplicities in planar point arrangements — definitions
-- statement:
--   Two distinct rational points determine the affine line given by the vanishing determinant. For point p, each other point determines a line through p, and the degree counts the distinct sets obtained. The corresponding distinct real affine lines are in bijection with these rational lines.
-- source:
--   András Gyárfás, Erdős problems on irregularities of line sizes and point degrees, §4, Problem 4, https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf

import Mathlib

namespace Prove2MeGyarfasPlanarDegree

abbrev Point := ℚ×ℚ

def det (p q r : Point) : ℚ :=
  (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

def line (p q : Point) : Set Point :=
  {r | det p q r=0}

def Noncollinear (S : Finset Point) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, det p q r ≠ 0

noncomputable def degree (S : Finset Point) (p : Point) : ℕ :=
  ((line p) '' {q : Point | q ∈ S ∧ q ≠ p}).ncard

noncomputable def multiplicity (S : Finset Point) (d : ℕ) : ℕ := by
  classical
  exact (S.filter (fun p => degree S p=d)).card

end Prove2MeGyarfasPlanarDegree


