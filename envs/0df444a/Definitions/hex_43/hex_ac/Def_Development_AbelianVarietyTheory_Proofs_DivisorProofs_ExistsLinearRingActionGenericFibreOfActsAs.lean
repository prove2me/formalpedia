-- Prove2me | Definitions.hex_43.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearRingActionGenericFibreOfActsAs
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearRingActionGenericFibreOfActsAs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:06:30.208278+00:00
-- url     : https://prove2.me/theorems/43ac91e2-3270-589c-bbd6-4a1f9c2d86d8
-- title:
--   Exists Linear Ring Action Generic Fibre Of Acts As
-- statement:
--   Definitions and structural lemmas for Exists Linear Ring Action Generic Fibre Of Acts As, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearRingActionGenericFibreOfActsAs.lean

import Mathlib
import Definitions.hex_28.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullData
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFactorUniformisedGroupsBaseChange
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointGenericFibreOfActsStar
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


