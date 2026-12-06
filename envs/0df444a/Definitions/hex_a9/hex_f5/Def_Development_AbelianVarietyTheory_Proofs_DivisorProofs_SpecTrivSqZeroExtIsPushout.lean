-- Prove2me | Definitions.hex_a9.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecTrivSqZeroExtIsPushout
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecTrivSqZeroExtIsPushout
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:56.904553+00:00
-- url     : https://prove2.me/theorems/a9f525e7-3e10-5c42-935f-00e745aca1fd
-- title:
--   Spec Triv Sq Zero Ext Is Pushout
-- statement:
--   Definitions and structural lemmas for Spec Triv Sq Zero Ext Is Pushout, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecTrivSqZeroExtIsPushout.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_cc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFstSurjective
import Definitions.hex_02.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivSqZeroExtPinchBasicOpenMorphismUniqueStatement
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivSqZeroExtPinchExistsExtendBasicOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh GlobalTheory.AbTan
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Pinch
end GlobalTheory.Pinch


