-- Prove2me | Definitions.hex_33.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFixedUnramifiedCompleteTrait
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFixedUnramifiedCompleteTrait
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:01:05.319411+00:00
-- url     : https://prove2.me/theorems/332cda84-0b92-5020-9a1e-9cb9f727c030
-- title:
--   Torsion Fixed Unramified Complete Trait
-- statement:
--   Definitions and structural lemmas for Torsion Fixed Unramified Complete Trait, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFixedUnramifiedCompleteTrait.lean

import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramSub
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFixedOfQuotientClassesFixedStatement
import Definitions.hex_57.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientPointsFirstCoordinateUnramifiedSubringStatement
import Definitions.hex_8b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairsFixedOverUnramifiedExtensionStatement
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
namespace GlobalTheory.UnramTorsPull
end GlobalTheory.UnramTorsPull


