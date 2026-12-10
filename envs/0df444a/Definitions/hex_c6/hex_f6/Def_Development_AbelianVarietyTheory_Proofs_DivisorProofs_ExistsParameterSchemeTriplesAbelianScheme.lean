-- Prove2me | Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsParameterSchemeTriplesAbelianScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsParameterSchemeTriplesAbelianScheme
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T12:05:06.596931+00:00
-- url     : https://prove2.me/theorems/c6f65d49-1b6d-5759-b5d7-63e570120093
-- title:
--   Exists Parameter Scheme Triples Abelian Scheme
-- statement:
--   Definitions and structural lemmas for Exists Parameter Scheme Triples Abelian Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsParameterSchemeTriplesAbelianScheme.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyIntegralOfIsOpenImmersionCompSurjecStatement
import Definitions.hex_54.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesSurjectiveFibrewiseDenseOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.EndOnTorsion
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ParamTriple
end GlobalTheory.ParamTriple


