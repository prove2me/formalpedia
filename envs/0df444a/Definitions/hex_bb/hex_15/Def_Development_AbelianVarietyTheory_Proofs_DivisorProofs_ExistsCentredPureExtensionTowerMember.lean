-- Prove2me | Definitions.hex_bb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentredPureExtensionTowerMember
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentredPureExtensionTowerMember
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T01:07:28.660615+00:00
-- url     : https://prove2.me/theorems/bb154799-bb25-5202-9fca-d860d75e2d46
-- title:
--   Exists Centred Pure Extension Tower Member
-- statement:
--   Definitions and structural lemmas for Exists Centred Pure Extension Tower Member, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCentredPureExtensionTowerMember.lean

import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_23.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureGaloisFiniteAutGroupInvariants
import Definitions.hex_94.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelStalkNormalNoetherianFractionRing
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionDegreeDvdCardInvariants
import Definitions.hex_3a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteNormalIntegralClosureUnitDegree
import Definitions.hex_b4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedLiftInvariantExtensionLocalisation
import Definitions.hex_27.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkHomStalkMapEqFunctionFieldExtension
import Definitions.hex_2d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteStalkGermQuotientIntegralUnitDenominator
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.GSep
end GlobalTheory.GSep


