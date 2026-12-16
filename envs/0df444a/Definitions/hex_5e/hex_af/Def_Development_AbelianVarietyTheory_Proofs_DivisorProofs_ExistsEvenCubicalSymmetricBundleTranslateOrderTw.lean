-- Prove2me | Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalSymmetricBundleTranslateOrderTw
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalSymmetricBundleTranslateOrderTw
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:09:53.749965+00:00
-- url     : https://prove2.me/theorems/5eafd3cc-da15-561d-b348-fe3952de6243
-- title:
--   Exists Even Cubical Symmetric Bundle Translate Order Tw
-- statement:
--   Definitions and structural lemmas for Exists Even Cubical Symmetric Bundle Translate Order Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicalSymmetricBundleTranslateOrderTw.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveCubeBaseChange
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_2f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorLineBundlePullbackSpecLocalRingStatement
import Definitions.hex_5a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslateCubicalSymmetricLineBundleTwoTorsStatement
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatedUniformisationBundleEvenClosedFibreTorStatement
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
namespace GlobalTheory.MumTwistCP
end GlobalTheory.MumTwistCP


