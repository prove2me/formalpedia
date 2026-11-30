-- Prove2me | Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicValueDerivativeL2Ball
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicValueDerivativeL2Ball
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:44:36.821465+00:00
-- url     : https://prove2.me/theorems/bec75204-87c8-5c5e-8c19-8536d4d2b10f
-- title:
--   Holomorphic Value Derivative L2 Ball
-- statement:
--   Definitions and structural lemmas for Holomorphic Value Derivative L2 Ball, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicValueDerivativeL2Ball.lean

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_3d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFderivLeOfBoundedGen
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
namespace GlobalTheory
noncomputable section
end
end GlobalTheory


