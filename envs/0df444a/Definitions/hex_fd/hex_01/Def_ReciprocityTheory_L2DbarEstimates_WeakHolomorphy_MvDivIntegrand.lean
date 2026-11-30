-- Prove2me | Definitions.hex_fd.hex_01.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MvDivIntegrand
-- name    : ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MvDivIntegrand
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T10:13:07.534263+00:00
-- url     : https://prove2.me/theorems/fd018cbb-fed2-4465-affe-9fe42b872f9f
-- title:
--   Mv Div Integrand
-- statement:
--   Definitions and structural lemmas for Mv Div Integrand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/MvDivIntegrand.lean

import Definitions.hex_cc.hex_e6.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_HoloWeakStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal
noncomputable def mvDivIntegrand (n : ℕ) (δ : ℝ) (z : V n) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖z‖ ^ 2 + δ) ^ (-(n : ℝ)))
end ReciprocityTheory.L2DbarEstimates.C


