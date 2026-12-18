-- Prove2me | Definitions.hex_b5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChartSiegelNormalizedBlowupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChartSiegelNormalizedBlowupStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T05:41:20.303152+00:00
-- url     : https://prove2.me/theorems/b52af9e1-fa2b-558a-b083-170f91d258a3
-- title:
--   Exists Pre Chart Siegel Normalized Blowup Statement
-- statement:
--   Definitions and structural lemmas for Exists Pre Chart Siegel Normalized Blowup Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreChartSiegelNormalizedBlowupStatement.lean

import Mathlib
import Definitions.hex_bc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChartSiegelNormalizedBlowup
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin


