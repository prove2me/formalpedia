-- Prove2me | Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnifAlongPullTo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnifAlongPullTo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:23:38.284288+00:00
-- url     : https://prove2.me/theorems/4f418520-7188-560c-8ed4-ec8e669551d8
-- title:
--   Exists Unif Along Pull To
-- statement:
--   Definitions and structural lemmas for Exists Unif Along Pull To, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnifAlongPullTo.lean

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitPeriodFormValuationSumRefinedChart
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_8b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnifAlongFinite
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
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.UT GlobalTheory.ArcPull GlobalTheory.PullLinear
noncomputable section
namespace GlobalTheory.TraitExt
end GlobalTheory.TraitExt


