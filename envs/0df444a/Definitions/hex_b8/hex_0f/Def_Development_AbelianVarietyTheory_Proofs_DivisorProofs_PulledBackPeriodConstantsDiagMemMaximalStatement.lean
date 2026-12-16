-- Prove2me | Definitions.hex_b8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackPeriodConstantsDiagMemMaximalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackPeriodConstantsDiagMemMaximalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:21:11.213485+00:00
-- url     : https://prove2.me/theorems/b80fee7e-34c9-5303-ba2a-8a4b67b92f1d
-- title:
--   Pulled Back Period Constants Diag Mem Maximal Statement
-- statement:
--   Definitions and structural lemmas for Pulled Back Period Constants Diag Mem Maximal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PulledBackPeriodConstantsDiagMemMaximalStatement.lean

import Mathlib
import Definitions.hex_47.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackPeriodConstantsDiagMemMaximal
import Mathlib
import Definitions.hex_69.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRel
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


