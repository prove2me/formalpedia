-- Prove2me | Definitions.hex_93.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsIntegralDerivativeCurveHomGoodReduction
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsIntegralDerivativeCurveHomGoodReduction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:48:33.154662+00:00
-- url     : https://prove2.me/theorems/93a5d45c-d8de-490b-8fab-5f8c503702fb
-- title:
--   Is Integral Derivative Curve Hom Good Reduction
-- statement:
--   Definitions and structural lemmas for Is Integral Derivative Curve Hom Good Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/IsIntegralDerivativeCurveHomGoodReduction.lean

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
namespace GlobalTheory
namespace HomIntegral
end HomIntegral
end GlobalTheory


