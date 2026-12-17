-- Prove2me | Definitions.hex_cd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoSectionTranslateRefinement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoSectionTranslateRefinement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:05:23.960423+00:00
-- url     : https://prove2.me/theorems/cd05d976-05b1-5b12-9630-afcf5b9dbc9d
-- title:
--   Exists Order Two Section Translate Refinement
-- statement:
--   Definitions and structural lemmas for Exists Order Two Section Translate Refinement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderTwoSectionTranslateRefinement.lean

import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_cf.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegId
import Definitions.hex_22.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegCompOfInjective
import Definitions.hex_11.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoTorsionSectionLiftTorusExtensionStatement
import Definitions.hex_e3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoPointRefinementsCompareUnifStatement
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
namespace GlobalTheory.TwistSec
end GlobalTheory.TwistSec


