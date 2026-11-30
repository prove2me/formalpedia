-- Prove2me | Definitions.hex_7d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseNonvanishingSetOfNeZeroOnComponentsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseNonvanishingSetOfNeZeroOnComponentsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:44:27.768288+00:00
-- url     : https://prove2.me/theorems/7de6be4b-8152-512b-8e37-8056748263e2
-- title:
--   Dense Nonvanishing Set Of Ne Zero On Components Statement
-- statement:
--   Definitions and structural lemmas for Dense Nonvanishing Set Of Ne Zero On Components Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseNonvanishingSetOfNeZeroOnComponentsStatement.lean

import Mathlib
import Definitions.hex_58.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseNonvanishingSetOfNeZeroOnComponents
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


