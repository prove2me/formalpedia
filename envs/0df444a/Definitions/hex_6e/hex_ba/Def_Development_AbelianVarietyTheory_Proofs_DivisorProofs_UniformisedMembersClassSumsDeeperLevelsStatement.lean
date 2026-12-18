-- Prove2me | Definitions.hex_6e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMembersClassSumsDeeperLevelsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMembersClassSumsDeeperLevelsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T03:55:30.509107+00:00
-- url     : https://prove2.me/theorems/6ebab74b-9f24-5492-9429-869909f5d144
-- title:
--   Uniformised Members Class Sums Deeper Levels Statement
-- statement:
--   Definitions and structural lemmas for Uniformised Members Class Sums Deeper Levels Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedMembersClassSumsDeeperLevelsStatement.lean

import Mathlib
import Definitions.hex_ae.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMembersClassSumsDeeperLevels
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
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
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR


