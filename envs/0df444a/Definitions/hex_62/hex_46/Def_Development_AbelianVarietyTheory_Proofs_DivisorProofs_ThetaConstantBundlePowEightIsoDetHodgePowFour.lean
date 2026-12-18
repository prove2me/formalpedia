-- Prove2me | Definitions.hex_62.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantBundlePowEightIsoDetHodgePowFour
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantBundlePowEightIsoDetHodgePowFour
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:24:56.523945+00:00
-- url     : https://prove2.me/theorems/624696e2-da85-5cf5-ba34-c6ad1ea22b95
-- title:
--   Theta Constant Bundle Pow Eight Iso Det Hodge Pow Four
-- statement:
--   Definitions and structural lemmas for Theta Constant Bundle Pow Eight Iso Det Hodge Pow Four, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantBundlePowEightIsoDetHodgePowFour.lean

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_62.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaEvenDegenerationGlobalStatement
import Definitions.hex_c3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateDividesOnNonzeroLocusSectionStatement
import Definitions.hex_c1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedThetaSectionNonzeroEveryFibreStatement
import Definitions.hex_c2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianExtensionAbelianLocusNonemptyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.KeyZh
end GlobalTheory.KeyZh


