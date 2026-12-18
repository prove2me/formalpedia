-- Prove2me | Definitions.hex_30.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionExtensionToUniformisedSemiAbelia
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionExtensionToUniformisedSemiAbelia
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T03:53:55.539485+00:00
-- url     : https://prove2.me/theorems/305e7b23-da27-5e97-a432-75257baabc44
-- title:
--   Exists Ring Action Extension To Uniformised Semi Abelia
-- statement:
--   Definitions and structural lemmas for Exists Ring Action Extension To Uniformised Semi Abelia, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingActionExtensionToUniformisedSemiAbelia.lean

import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericEndomorphismMumfordRingActionStatement
import Definitions.hex_d1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianGenericEndomorphismExtendsStatement
import Definitions.hex_51.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupEndomorphismUniqueOfThickeningAcStatement
import Definitions.hex_ca.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointGenericFibreOfActsStarStatement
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


