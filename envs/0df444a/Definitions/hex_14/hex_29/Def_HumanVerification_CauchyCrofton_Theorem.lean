-- Prove2me | Definitions.hex_14.hex_29.Def_HumanVerification_CauchyCrofton_Theorem
-- name    : HumanVerification_CauchyCrofton_Theorem
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:40:22.142048+00:00
-- url     : https://prove2.me/theorems/14299a82-141a-5ae8-9ee0-68bd49db6e44
-- title:
--   Theorem
-- statement:
--   Definitions and structural lemmas for Theorem, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Theorem.lean

import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
import Definitions.hex_4f.hex_03.Def_HumanVerification_CauchyCroftonStatement
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace HumanVerification.CauchyCrofton
end HumanVerification.CauchyCrofton


