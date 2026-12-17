-- Prove2me | Definitions.hex_3e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSpanTopAndFinrankFromCechPeriodsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSpanTopAndFinrankFromCechPeriodsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:55:16.14698+00:00
-- url     : https://prove2.me/theorems/3e526712-c3b5-5219-a3a5-1e23b03e8081
-- title:
--   Period Map Span Top And Finrank From Cech Periods Statement
-- statement:
--   Definitions and structural lemmas for Period Map Span Top And Finrank From Cech Periods Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapSpanTopAndFinrankFromCechPeriodsStatement.lean

import Mathlib
import Definitions.hex_09.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSpanTopAndFinrankFromCechPeriods
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory


