-- Prove2me | Definitions.hex_c4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinchingSquareGlueLineBundleOfLocalGenerators
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinchingSquareGlueLineBundleOfLocalGenerators
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T12:23:23.617271+00:00
-- url     : https://prove2.me/theorems/c4c17c91-80f1-50e7-ab0a-fbc18befc029
-- title:
--   Pinching Square Glue Line Bundle Of Local Generators
-- statement:
--   Definitions and structural lemmas for Pinching Square Glue Line Bundle Of Local Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PinchingSquareGlueLineBundleOfLocalGenerators.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Glues
import Definitions.hex_04.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Matched
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqOfGermsPinchingSquareStatement
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfPinchingSquareGluedUnitsStatement
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatioUnitOfLineBundleGeneratorsOnOpensStatement
import Definitions.hex_f3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullbackOfLocalUnitGeneratorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PinchLift
end GlobalTheory.PinchLift


