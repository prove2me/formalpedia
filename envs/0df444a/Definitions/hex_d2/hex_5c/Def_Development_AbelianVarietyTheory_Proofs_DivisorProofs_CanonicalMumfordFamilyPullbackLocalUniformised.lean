-- Prove2me | Definitions.hex_d2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalMumfordFamilyPullbackLocalUniformised
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalMumfordFamilyPullbackLocalUniformised
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T05:01:03.085909+00:00
-- url     : https://prove2.me/theorems/d25c4b57-f5a4-50d6-9a64-1fed600b5883
-- title:
--   Canonical Mumford Family Pullback Local Uniformised
-- statement:
--   Definitions and structural lemmas for Canonical Mumford Family Pullback Local Uniformised, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalMumfordFamilyPullbackLocalUniformised.lean

import Mathlib
import Definitions.hex_28.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullData
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedFactorAlgebraicPartPullbackStatement
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedIdempotentFactorPairingPeriodsPullbackStatement
import Definitions.hex_79.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordPairingRetractBaseChangeStatement
import Definitions.hex_2b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearUniformisationPullbackLocalHomStatement
import Definitions.hex_0e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageUniformisedByFactorDataStatement
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFactorUniformisedGroupsBaseChange
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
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
namespace GlobalTheory.Mum.CanonPull
end GlobalTheory.Mum.CanonPull


