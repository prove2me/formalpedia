-- Prove2me | Definitions.hex_0f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGloballyGeneratedAmplePowerToroidalPullbac
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGloballyGeneratedAmplePowerToroidalPullbac
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:56:52.502483+00:00
-- url     : https://prove2.me/theorems/0f928df2-5b58-5e02-98d1-0d799b792275
-- title:
--   Exists Globally Generated Ample Power Toroidal Pullbac
-- statement:
--   Definitions and structural lemmas for Exists Globally Generated Ample Power Toroidal Pullbac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGloballyGeneratedAmplePowerToroidalPullbac.lean

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PullPowGen
end GlobalTheory.PullPowGen


