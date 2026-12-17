-- Prove2me | Definitions.hex_54.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupPrimePowerLevelRegularChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupPrimePowerLevelRegularChartStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:55:51.421194+00:00
-- url     : https://prove2.me/theorems/54bd9c56-626f-5c34-b38a-4363dcf9e18c
-- title:
--   Exists Theta Setup Prime Power Level Regular Chart Statement
-- statement:
--   Definitions and structural lemmas for Exists Theta Setup Prime Power Level Regular Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSetupPrimePowerLevelRegularChartStatement.lean

import Mathlib
import Definitions.hex_07.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupPrimePowerLevelRegularChart
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory


