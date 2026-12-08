-- Prove2me | Definitions.hex_23.hex_e3.Def_Prove2MeFerroniHigashitaniInteriorEhrhart
-- name    : Prove2MeFerroniHigashitaniInteriorEhrhart
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:36:55.816064+00:00
-- url     : https://prove2.me/theorems/23e3ef59-cff3-59a2-8bf6-bcd41d4f2ccb
-- title:
--   Failure of log-concavity at the first three interior Ehrhart counts — definitions
-- statement:
--   A lattice polytope is the real convex hull of finitely many integer coordinate vectors. Integer decomposition means that every lattice point in a positive integral dilate is a sum of exactly that many lattice points of the original hull. The count is over integer vectors in the topological interior of each dilate.
-- source:
--   Ferroni and Higashitani, Question 5.12(a), or 5.11(a) in arXiv v3, https://arxiv.org/html/2307.10852v4#S5.SS2

import Mathlib

namespace Prove2MeFerroniHigashitaniInteriorEhrhart

open scoped BigOperators

def castPoint {d : ℕ} (x : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (x i : ℝ)

noncomputable def polytope {d : ℕ} (V : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  convexHull ℝ (castPoint '' (V : Set (Fin d → ℤ)))

def dilate {d : ℕ} (P : Set (Fin d → ℝ)) (k : ℕ) : Set (Fin d → ℝ) :=
  (fun x : Fin d → ℝ => (k : ℝ) • x) '' P

def IDP {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  ∀ (k : ℕ) (x : Fin d → ℤ), 0<k → castPoint x ∈ dilate P k →
    ∃ z : Fin k → Fin d → ℤ, (∀ i, castPoint (z i) ∈ P) ∧ ∑ i, z i=x

noncomputable def interiorCount {d : ℕ} (P : Set (Fin d → ℝ)) (k : ℕ) : ℕ :=
  {x : Fin d → ℤ | castPoint x ∈ interior (dilate P k)}.ncard

end Prove2MeFerroniHigashitaniInteriorEhrhart


