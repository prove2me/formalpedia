-- Prove2me | Definitions.hex_d8.hex_51.Def_Esgk_CircularJTangentConjugation
-- name    : Esgk_CircularJTangentConjugation
-- status  : Definition
-- author  : @mysticflounder
-- created : 2026-10-16T04:57:45.659988+00:00
-- url     : https://prove2.me/theorems/d85177cc-0396-4748-9082-1e541f809db9
-- title:
--   Polynomial at the complex circular tangent direction
-- statement:
--   This defines the one-variable complex polynomial obtained by evaluating a complexified plane polynomial on the circular J-tangent chart.

-- Extracted dependency interfaces and their necessary proofs.
import Definitions.hex_3f.hex_d9.Def_Esgk_DistanceNewtonITangentHomogeneousForm
import Definitions.hex_e7.hex_f2.Def_Esgk_PlaneCircularLocalChart
import Definitions.hex_a3.hex_4f.Def_Esgk_PlaneCircularLocalOrderDegree
import Definitions.hex_40.hex_5e.Def_Esgk_PlaneProjectiveHomogenization
import Definitions.hex_1e.hex_30.Def_LeanFormalizations_PachDeZeeuw_AlgebraicPrelim
import Mathlib

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/


noncomputable section

namespace MvPolynomial


end MvPolynomial

namespace Esgk

open PachDeZeeuw.Algebraic Polynomial

variable {n : ℕ}


def circularJTangentPolynomial (G : PlanePoly) : Polynomial ℂ :=
  circularChartDehomogenization
    (MvPolynomial.homogeneousComponent (planeCircularLocalOrderJ G)
      (projectiveCircularChartJ (planeHomogenization G.totalDegree G)))


end Esgk


