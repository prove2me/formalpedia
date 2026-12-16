-- Prove2me | Definitions.hex_c1.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectRigidityIdentificationsEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectRigidityIdentificationsEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:54:38.289094+00:00
-- url     : https://prove2.me/theorems/c1b8a451-d2b0-535b-981c-8f27f255ead4
-- title:
--   Siegel Object Rigidity Identifications Eq
-- statement:
--   Definitions and structural lemmas for Siegel Object Rigidity Identifications Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelObjectRigidityIdentificationsEq.lean

import Mathlib
import Definitions.hex_e2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToSiegAmple
import Definitions.hex_aa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelObjectOddLevelRigid
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
namespace GlobalTheory.SiegRigidCyc
open GlobalTheory.CechPic GlobalTheory.AmpleRigid GlobalTheory.SiegRigid
end GlobalTheory.SiegRigidCyc


