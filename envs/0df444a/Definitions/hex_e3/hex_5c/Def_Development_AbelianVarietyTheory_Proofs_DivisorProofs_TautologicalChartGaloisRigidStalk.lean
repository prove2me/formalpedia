-- Prove2me | Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartGaloisRigidStalk
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartGaloisRigidStalk
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T04:04:45.085936+00:00
-- url     : https://prove2.me/theorems/e35c126c-1549-59a1-88fa-f529bfbd07c8
-- title:
--   Tautological Chart Galois Rigid Stalk
-- statement:
--   Definitions and structural lemmas for Tautological Chart Galois Rigid Stalk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalChartGaloisRigidStalk.lean

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_77.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffPow
import Definitions.hex_a6.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemPowOfMemMaximalIdeal
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartEqOfSameGenericPointStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.Poinc GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TChart.Inj
end GlobalTheory.TChart.Inj


