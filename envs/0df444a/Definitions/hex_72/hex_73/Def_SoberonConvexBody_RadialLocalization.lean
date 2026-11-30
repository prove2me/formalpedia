-- Prove2me | Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
-- name    : SoberonConvexBody_RadialLocalization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:01:32.537727+00:00
-- url     : https://prove2.me/theorems/727329d5-9962-42ba-b281-efa92b276432
-- title:
--   Radial Localization
-- statement:
--   Definitions and structural lemmas for Radial Localization, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialLocalization.lean

import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.RadialLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry ShellBounds BallLocal
end SoberonConvexBody.RadialLocalization


