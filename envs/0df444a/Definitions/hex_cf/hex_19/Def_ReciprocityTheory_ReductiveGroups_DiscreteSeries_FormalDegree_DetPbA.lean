-- Prove2me | Definitions.hex_cf.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:37.31269+00:00
-- url     : https://prove2.me/theorems/cf19eda0-42ed-43dd-bb92-3b5b335e30ed
-- title:
--   Det Pb A
-- statement:
--   Definitions and structural lemmas for Det Pb A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPbA.lean

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.DS
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
end ReciprocityTheory.ChartRestriction.DS


