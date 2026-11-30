-- Prove2me | Definitions.hex_8d.hex_ae.Def_Esgk_PlaneCurveSafeComponents
-- name    : Esgk_PlaneCurveSafeComponents
-- status  : Definition
-- author  : @mysticflounder
-- created : 2026-10-16T04:52:39.661244+00:00
-- url     : https://prove2.me/theorems/8daecfb8-8c50-4c89-9541-4f975f97bed8
-- title:
--   Curve regions defined by gradient and radial conditions
-- statement:
--   This defines the regular curve region where the squared gradient exceeds a given level and the radial-critical polynomial is nonzero. It also defines the possible boundary locus where the gradient reaches the level or the radial-critical polynomial vanishes.

-- Extracted dependency interfaces and their necessary proofs.
import Definitions.hex_22.hex_69.Def_Esgk_FiniteBoundaryCurveComponents
import Definitions.hex_c2.hex_5a.Def_Esgk_PlaneCurveGradientCutoff
import Definitions.hex_6a.hex_8c.Def_Esgk_PlaneCurveRadialCritical
import Definitions.hex_8a.hex_dd.Def_Esgk_PlaneCurveRegularChart
import Definitions.hex_1e.hex_30.Def_LeanFormalizations_PachDeZeeuw_AlgebraicPrelim
import Definitions.hex_1f.hex_80.Def_LeanFormalizations_PachDeZeeuw_CurveInterface
import Mathlib

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/


noncomputable section

open Set Topology MvPolynomial
open PachDeZeeuw.Algebraic hiding Point2

namespace Esgk

 
def planeCurveSafeSet (G : PlanePoly) (ε : ℝ) (a : Point2) :
    Set (planeCurveRegularLocus G) :=
  {p | ε < MvPolynomial.eval (fun i ↦ (p : Point2) i) (planeGradientSquare G) ∧
    (p : Point2) ∉ PlaneCurveZeroSet (planeRadialCritical G a)}

 
def planeCurveSafeBoundary (G : PlanePoly) (ε : ℝ) (a : Point2) :
    Set (planeCurveRegularLocus G) :=
  {p | MvPolynomial.eval (fun i ↦ (p : Point2) i) (planeGradientSquare G) = ε ∨
    (p : Point2) ∈ PlaneCurveZeroSet (planeRadialCritical G a)}


end Esgk


