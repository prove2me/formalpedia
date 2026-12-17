-- Prove2me | Definitions.hex_66.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBundleExtensionTranslateOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBundleExtensionTranslateOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:27:22.178822+00:00
-- url     : https://prove2.me/theorems/6671d93d-3391-5344-b9fa-b7ba57509c5e
-- title:
--   Exists Bundle Extension Translate Open
-- statement:
--   Definitions and structural lemmas for Exists Bundle Extension Translate Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBundleExtensionTranslateOpen.lean

import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_66.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyOfTrivialModEpsilon
import Definitions.hex_b6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundlePullbackGrpPullback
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
open GlobalTheory.CechPic
end GlobalTheory.Mum


