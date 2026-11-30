-- Prove2me | Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConcaveTwistEtaInequalities
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConcaveTwistEtaInequalities
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:30:33.048056+00:00
-- url     : https://prove2.me/theorems/74953e49-2dc2-55ac-a871-51389999e16f
-- title:
--   Exists Concave Twist Eta Inequalities
-- statement:
--   Definitions and structural lemmas for Exists Concave Twist Eta Inequalities, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConcaveTwistEtaInequalities.lean

import Mathlib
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
namespace GlobalTheory.ConcaveTwist
noncomputable def twShift (T : ℝ) : ℝ := Real.log (1 + Real.exp (-T))
noncomputable def twV (T y : ℝ) : ℝ := y + twShift T - Real.log (1 + Real.exp (y - T))
noncomputable def twP (T y : ℝ) : ℝ := (1 + Real.exp (y - T))⁻¹
noncomputable def twEta (T y : ℝ) : ℝ := 2 + twV T y + Real.log (1 + twV T y)
noncomputable def twEta1 (T y : ℝ) : ℝ := twP T y * (1 + (1 + twV T y)⁻¹)
noncomputable def twEta2 (T y : ℝ) : ℝ :=
  -(twP T y * (1 - twP T y)) * (1 + (1 + twV T y)⁻¹) - twP T y * (twP T y * ((1 + twV T y) ^ 2)⁻¹)
end GlobalTheory.ConcaveTwist
namespace GlobalTheory.ConcaveTwist
end GlobalTheory.ConcaveTwist


