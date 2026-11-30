-- Prove2me | Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAtlasMeasureEtalePullbackLebesgueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAtlasMeasureEtalePullbackLebesgueStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:12:53.554629+00:00
-- url     : https://prove2.me/theorems/96a6519f-b495-5cc4-9d32-73f3152991f6
-- title:
--   Lintegral Atlas Measure Etale Pullback Lebesgue Statement
-- statement:
--   Definitions and structural lemmas for Lintegral Atlas Measure Etale Pullback Lebesgue Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralAtlasMeasureEtalePullbackLebesgueStatement.lean

import Mathlib
import Definitions.hex_97.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAtlasMeasureEtalePullbackLebesgue
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff


