-- Prove2me | Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
-- name    : HumanVerification_CauchyCrofton_PolygonCauchy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:33:04.304178+00:00
-- url     : https://prove2.me/theorems/0fccd169-89b9-52fa-b372-2de3619aac03
-- title:
--   Polygon Cauchy
-- statement:
--   Definitions and structural lemmas for Polygon Cauchy, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
end HumanVerification.CauchyCrofton


