-- Prove2me | Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataTautologicalChartOfTrait
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataTautologicalChartOfTrait
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:44:14.434077+00:00
-- url     : https://prove2.me/theorems/08a8158a-04cd-52dc-9efd-cd032de9eebc
-- title:
--   Exists Degeneration Data Tautological Chart Of Trait
-- statement:
--   Definitions and structural lemmas for Exists Degeneration Data Tautological Chart Of Trait, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDegenerationDataTautologicalChartOfTrait.lean

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_4e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerBaseOfTraitAbelianPartStatement
import Definitions.hex_db.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootsOfPeriods
import Definitions.hex_94.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimAddRank
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnifAlongPullTo
import Definitions.hex_dd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPulledBackPeriodsBasePeriodsConstFormStatement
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
namespace GlobalTheory.TChart
end GlobalTheory.TChart


