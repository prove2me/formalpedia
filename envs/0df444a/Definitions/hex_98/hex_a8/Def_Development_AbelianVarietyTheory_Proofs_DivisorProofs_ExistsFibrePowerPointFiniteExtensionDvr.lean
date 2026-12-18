-- Prove2me | Definitions.hex_98.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibrePowerPointFiniteExtensionDvr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibrePowerPointFiniteExtensionDvr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:33:02.820833+00:00
-- url     : https://prove2.me/theorems/98a8c857-88a6-56b2-997a-f9c4ef5e5f8d
-- title:
--   Exists Fibre Power Point Finite Extension Dvr
-- statement:
--   Definitions and structural lemmas for Exists Fibre Power Point Finite Extension Dvr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFibrePowerPointFiniteExtensionDvr.lean

import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_41.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelLevelAfterFiniteExtensionDVRStatement
import Definitions.hex_8b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelFamilyPointOfPrincipalObjectStatement
import Definitions.hex_d8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectFibrePowerAtSectionsStatement
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackDivisionPointsPushEqStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.LowChart
end GlobalTheory.LowChart


