-- Prove2me | Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
-- name    : SoberonConvexBody_QuantitativeFrame
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:08:14.113449+00:00
-- url     : https://prove2.me/theorems/c8fee89a-c8b4-5856-b428-eb0d8e188a90
-- title:
--   Quantitative Frame
-- statement:
--   Definitions and structural lemmas for Quantitative Frame, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/QuantitativeFrame.lean

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.Tensors
open scoped BigOperators
namespace QuantitativeFrame
def normalize (v : E4) : E4 := (norm v)⁻¹ • v
end QuantitativeFrame
end SoberonConvexBody.Tensors


