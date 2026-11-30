-- Prove2me | Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
-- name    : SoberonConvexBody_BallLocal
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:50:25.17613+00:00
-- url     : https://prove2.me/theorems/65d2607f-8ed7-41e0-88ca-d2c004337b34
-- title:
--   Ball Local
-- statement:
--   Definitions and structural lemmas for Ball Local, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.BallLocal
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity Ellipsoid
def ballMeasure : Measure E4 := volume.restrict (Metric.closedBall (0 : E4) 1)
def remainderConstant : Real := 1000000 * (sphereVolume.real Set.univ+1)
end SoberonConvexBody.BallLocal


