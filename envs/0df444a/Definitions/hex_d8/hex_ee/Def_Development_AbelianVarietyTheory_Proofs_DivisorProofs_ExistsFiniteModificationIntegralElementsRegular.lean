-- Prove2me | Definitions.hex_d8.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteModificationIntegralElementsRegular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteModificationIntegralElementsRegular
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:15:52.463784+00:00
-- url     : https://prove2.me/theorems/d8ee5c00-9dec-55d7-b1ab-1ef31ed2b4a2
-- title:
--   Exists Finite Modification Integral Elements Regular
-- statement:
--   Definitions and structural lemmas for Exists Finite Modification Integral Elements Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteModificationIntegralElementsRegular.lean

import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinSubRange
import Definitions.hex_59.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalizationIntegralSectionsStatement
import Definitions.hex_cd.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGeneratedSubringLocalisedBasicOpenStatement
import Definitions.hex_4a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGenerationIntegralFamilySectionsStatement
import Definitions.hex_bc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubringClosureOfIsIntegralElemAffineOpenLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum


