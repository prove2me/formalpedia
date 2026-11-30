-- Prove2me | Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
-- name    : SoberonConvexBody_BallLocalization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:58:52.354973+00:00
-- url     : https://prove2.me/theorems/32051230-0e1d-539d-ad56-794fe8c82cd7
-- title:
--   Ball Localization
-- statement:
--   Definitions and structural lemmas for Ball Localization, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocalization.lean

import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.BallLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal BallCompactness
def momentMinimum : Real :=
  (Finset.univ : Finset Walsh4.Index).inf' Finset.univ_nonempty coordinateMoment
end SoberonConvexBody.BallLocalization


