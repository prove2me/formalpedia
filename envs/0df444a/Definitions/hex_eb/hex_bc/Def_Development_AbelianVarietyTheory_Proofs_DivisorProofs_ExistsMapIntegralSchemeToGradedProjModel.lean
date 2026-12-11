-- Prove2me | Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapIntegralSchemeToGradedProjModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapIntegralSchemeToGradedProjModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:16:47.722283+00:00
-- url     : https://prove2.me/theorems/ebbc265f-8910-5b2a-8642-a24f191d10fa
-- title:
--   Exists Map Integral Scheme To Graded Proj Model
-- statement:
--   Definitions and structural lemmas for Exists Map Integral Scheme To Graded Proj Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMapIntegralSchemeToGradedProjModel.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_6c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueMorphismsIntegralAgreeAtGenericPointStatement
import Definitions.hex_fa.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularAndUnitPreservedByFunctionFieldCompatibleStatement
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointCompStructureEqSpecMapConstantsStatement
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomToAffineOpenOfFunctionFieldMapRegularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
namespace GlobalTheory.Desc.ToModel
end GlobalTheory.Desc.ToModel


