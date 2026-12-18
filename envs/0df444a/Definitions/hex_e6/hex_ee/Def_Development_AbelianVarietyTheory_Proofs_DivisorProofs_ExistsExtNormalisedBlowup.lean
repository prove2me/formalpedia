-- Prove2me | Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtNormalisedBlowup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtNormalisedBlowup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T02:16:41.406468+00:00
-- url     : https://prove2.me/theorems/e6eee085-f0ec-5c5c-a4d4-2574f10c632e
-- title:
--   Exists Ext Normalised Blowup
-- statement:
--   Definitions and structural lemmas for Exists Ext Normalised Blowup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtNormalisedBlowup.lean

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_74.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongEqSpanMonomial
import Definitions.hex_35.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffCartierComapOfIdlAlong
import Definitions.hex_5a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XMemNonZeroDivisors
import Definitions.hex_51.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingAndIsRelParam
import Definitions.hex_f7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtOfMinAt5
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TChart
end GlobalTheory.TChart


