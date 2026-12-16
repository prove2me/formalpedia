-- Prove2me | Definitions.hex_01.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectOfSymplecticLevelPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectOfSymplecticLevelPointsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:43:13.216483+00:00
-- url     : https://prove2.me/theorems/013d4aeb-951d-593c-9132-7a66fde24212
-- title:
--   Exists Siegel Object Of Symplectic Level Points Statement
-- statement:
--   Definitions and structural lemmas for Exists Siegel Object Of Symplectic Level Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelObjectOfSymplecticLevelPointsStatement.lean

import Mathlib
import Definitions.hex_b3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectOfSymplecticLevelPoints
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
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


