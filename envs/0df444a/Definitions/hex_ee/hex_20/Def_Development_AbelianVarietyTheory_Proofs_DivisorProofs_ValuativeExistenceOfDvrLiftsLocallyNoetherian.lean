-- Prove2me | Definitions.hex_ee.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuativeExistenceOfDvrLiftsLocallyNoetherian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuativeExistenceOfDvrLiftsLocallyNoetherian
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T13:31:07.614861+00:00
-- url     : https://prove2.me/theorems/ee2093ec-33ac-50aa-ad22-2c427b8e7277
-- title:
--   Valuative Existence Of Dvr Lifts Locally Noetherian
-- statement:
--   Definitions and structural lemmas for Valuative Existence Of Dvr Lifts Locally Noetherian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuativeExistenceOfDvrLiftsLocallyNoetherian.lean

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_2c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperOfCompleteDVRLiftGenericPoint
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.DvrCriterion
open Scheme.IdealSheafData TopologicalSpace
end GlobalTheory.DvrCriterion


