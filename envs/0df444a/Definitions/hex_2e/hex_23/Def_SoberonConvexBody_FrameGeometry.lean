-- Prove2me | Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
-- name    : SoberonConvexBody_FrameGeometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:06:53.312755+00:00
-- url     : https://prove2.me/theorems/2e23908f-87f4-5210-821f-9557a269e20a
-- title:
--   Frame Geometry
-- statement:
--   Definitions and structural lemmas for Frame Geometry, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
namespace Cells
end Cells
namespace SphereGeometry
end SphereGeometry
end SoberonConvexBody


