-- Prove2me | Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
-- name    : SoberonConvexBody_Geometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:02:01.736942+00:00
-- url     : https://prove2.me/theorems/88ba355b-0449-51e9-8faf-08e591dd4178
-- title:
--   Geometry
-- statement:
--   Definitions and structural lemmas for Geometry, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
end SoberonConvexBody


