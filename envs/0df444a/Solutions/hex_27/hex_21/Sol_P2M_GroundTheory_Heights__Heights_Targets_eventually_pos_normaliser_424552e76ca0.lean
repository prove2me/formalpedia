-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_eventually_pos_normaliser_424552e76ca0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:44:41.839331+00:00
-- url     : https://prove2.me/submissions/e670f9c7-69bb-4f2d-95db-9396a302e383

import Mathlib
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_5c.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountLower
import Definitions.hex_20.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountUpper
import Definitions.hex_5e.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MoriwakiHS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
theorem _root_.solution (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity
end GroundTheory.Heights₂.Heights.Targets
