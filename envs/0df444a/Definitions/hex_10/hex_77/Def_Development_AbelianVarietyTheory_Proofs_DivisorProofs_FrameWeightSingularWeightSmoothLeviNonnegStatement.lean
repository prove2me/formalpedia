-- Prove2me | Definitions.hex_10.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameWeightSingularWeightSmoothLeviNonnegStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameWeightSingularWeightSmoothLeviNonnegStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:08:48.499571+00:00
-- url     : https://prove2.me/theorems/10773b78-b2c6-54da-9b8a-819dffab730c
-- title:
--   Frame Weight Singular Weight Smooth Levi Nonneg Statement
-- statement:
--   Definitions and structural lemmas for Frame Weight Singular Weight Smooth Levi Nonneg Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameWeightSingularWeightSmoothLeviNonnegStatement.lean

import Mathlib
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameWeightSingularWeightSmoothLeviNonneg
import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_8c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroOnSubsetApplyCoe
import Definitions.hex_c6.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothEtaleOfSmoothInChartsStatement
import Definitions.hex_f5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLeviNonnegOfChartPlurisubharmonicStatement
import Definitions.hex_a4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDetIsFrameOnCanonicalWeightStatement
import Definitions.hex_04.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameWeightLeviStatement
import Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtPsiOfNotMemZeroSetStatement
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


