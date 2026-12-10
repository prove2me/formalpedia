-- Prove2me | Definitions.hex_34.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivityDefectGeneratorInvariantSameImage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivityDefectGeneratorInvariantSameImage
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T05:50:02.833497+00:00
-- url     : https://prove2.me/theorems/3426993e-e094-528b-b90b-d01cb4ea6dbf
-- title:
--   Additivity Defect Generator Invariant Same Image
-- statement:
--   Definitions and structural lemmas for Additivity Defect Generator Invariant Same Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditivityDefectGeneratorInvariantSameImage.lean

import Mathlib
import Definitions.hex_b8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMapPairTimesIdentitySnd
import Definitions.hex_74.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelActionIsPullbackProdMapTorsor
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
open GlobalTheory.CharKer
namespace GlobalTheory.CharKer
end GlobalTheory.CharKer


