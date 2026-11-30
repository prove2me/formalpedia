-- Prove2me | Definitions.hex_dc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallExistsEtaleSteinExhaustion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallExistsEtaleSteinExhaustion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:29:33.794377+00:00
-- url     : https://prove2.me/theorems/dc7e8591-78bd-5b07-96f4-7bb5a884a53d
-- title:
--   Ball Exists Etale Stein Exhaustion
-- statement:
--   Definitions and structural lemmas for Ball Exists Etale Stein Exhaustion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BallExistsEtaleSteinExhaustion.lean

import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_b0.hex_bc.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_OfRealNormSqSumMul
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
namespace GlobalTheory.BallStein
variable {n : ℕ}
noncomputable def sqd (c : V n) (y : V n) : ℝ := ‖y - c‖ ^ 2
end GlobalTheory.BallStein
namespace GlobalTheory.BallStein
variable {n : ℕ}
noncomputable def exh (c : V n) (r : ℝ) (y : V n) : ℝ := (r ^ 2 - sqd c y)⁻¹
end GlobalTheory.BallStein


