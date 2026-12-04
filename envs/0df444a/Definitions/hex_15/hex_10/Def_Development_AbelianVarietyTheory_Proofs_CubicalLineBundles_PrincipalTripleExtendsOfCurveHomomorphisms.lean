-- Prove2me | Definitions.hex_15.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalTripleExtendsOfCurveHomomorphisms
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalTripleExtendsOfCurveHomomorphisms
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:03:40.508214+00:00
-- url     : https://prove2.me/theorems/151025f5-e9b7-5757-843e-ddb39af34c95
-- title:
--   Principal Triple Extends Of Curve Homomorphisms
-- statement:
--   Definitions and structural lemmas for Principal Triple Extends Of Curve Homomorphisms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalTripleExtendsOfCurveHomomorphisms.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Definitions.hex_0c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeSurjectiveOfOntoComplexPointsStatement
import Definitions.hex_fd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPrincipalTripleModelOfIsogenyDedekindStatement
import Definitions.hex_df.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemePowerStatement
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
namespace GlobalTheory.CM.CurveFamily
variable {S : Scheme.{0}}
end GlobalTheory.CM.CurveFamily
end


