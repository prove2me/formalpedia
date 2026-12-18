-- Prove2me | Definitions.hex_5b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerBaseOfTraitAbelianPart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerBaseOfTraitAbelianPart
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:05:48.442768+00:00
-- url     : https://prove2.me/theorems/5bd35e07-15d7-567e-a2ec-e95118e22794
-- title:
--   Exists Lower Base Of Trait Abelian Part
-- statement:
--   Definitions and structural lemmas for Exists Lower Base Of Trait Abelian Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerBaseOfTraitAbelianPart.lean

import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_5f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibrePowerPointFiniteExtensionDvrStatement
import Definitions.hex_b3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFibrePowerPointLiftsToLowerBaseStatement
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
namespace GlobalTheory.TChart
end GlobalTheory.TChart


