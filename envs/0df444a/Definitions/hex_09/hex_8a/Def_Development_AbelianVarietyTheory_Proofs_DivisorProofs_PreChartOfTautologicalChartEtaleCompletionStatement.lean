-- Prove2me | Definitions.hex_09.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreChartOfTautologicalChartEtaleCompletionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreChartOfTautologicalChartEtaleCompletionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:41:33.14306+00:00
-- url     : https://prove2.me/theorems/098a1791-ecb6-513f-9323-166bde7c2e42
-- title:
--   Pre Chart Of Tautological Chart Etale Completion Statement
-- statement:
--   Definitions and structural lemmas for Pre Chart Of Tautological Chart Etale Completion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreChartOfTautologicalChartEtaleCompletionStatement.lean

import Mathlib
import Definitions.hex_d4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreChartOfTautologicalChartEtaleCompletion
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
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


