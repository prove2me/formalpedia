-- Prove2me | Definitions.hex_e3.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelLevelAfterFiniteExtensionDVR
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelLevelAfterFiniteExtensionDVR
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:17:11.244635+00:00
-- url     : https://prove2.me/theorems/e30a0703-16f2-5e7f-8010-c2530d033b53
-- title:
--   Exists Siegel Level After Finite Extension DVR
-- statement:
--   Definitions and structural lemmas for Exists Siegel Level After Finite Extension DVR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelLevelAfterFiniteExtensionDVR.lean

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_9c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelRootsFiniteExtCharZeroStatement
import Definitions.hex_2c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueExtendPointAbelianSchemeDVRStatement
import Definitions.hex_29.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingEqOfFractionFieldDomainStatement
import Definitions.hex_01.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectOfSymplecticLevelPointsStatement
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
namespace GlobalTheory.LevelAfterExt
end GlobalTheory.LevelAfterExt


