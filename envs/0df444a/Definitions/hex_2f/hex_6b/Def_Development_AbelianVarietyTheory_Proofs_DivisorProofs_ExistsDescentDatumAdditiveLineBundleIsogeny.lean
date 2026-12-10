-- Prove2me | Definitions.hex_2f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumAdditiveLineBundleIsogeny
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumAdditiveLineBundleIsogeny
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T09:51:17.340859+00:00
-- url     : https://prove2.me/theorems/2f6b9128-856e-5fc7-bbf7-1971f3fdf92c
-- title:
--   Exists Descent Datum Additive Line Bundle Isogeny
-- statement:
--   Definitions and structural lemmas for Exists Descent Datum Additive Line Bundle Isogeny, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentDatumAdditiveLineBundleIsogeny.lean

import Mathlib
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZbLeftWhiskerRight
import Definitions.hex_d8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumCompatibleOfLineBundleIsoStatement
import Definitions.hex_55.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullbackFstSndOfAdditiveTrivialKernStatement
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentCocycleDefectOfCompatibleStatement
import Definitions.hex_8d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalUnitTripleFibreProductInvariantSetGroupCooStatement
import Definitions.hex_61.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalUnitTwistNormaliseDescentFamilyStatement
import Definitions.hex_9d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentCocycleDefectNormalisedEqOneStatement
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
open GlobalTheory.LBDescent GlobalTheory.DescNorm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.DescNorm
end GlobalTheory.DescNorm


