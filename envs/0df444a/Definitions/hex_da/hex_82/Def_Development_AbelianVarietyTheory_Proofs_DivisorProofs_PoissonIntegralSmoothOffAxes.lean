-- Prove2me | Definitions.hex_da.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoissonIntegralSmoothOffAxes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoissonIntegralSmoothOffAxes
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:20:01.620842+00:00
-- url     : https://prove2.me/theorems/da82a9c9-470b-4dd6-9189-9bae579d60fd
-- title:
--   Poisson Integral Smooth Off Axes
-- statement:
--   Definitions and structural lemmas for Poisson Integral Smooth Off Axes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoissonIntegralSmoothOffAxes.lean

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff Convolution
noncomputable section
namespace GlobalTheory.CirclePoissonParam
open Real
end GlobalTheory.CirclePoissonParam


