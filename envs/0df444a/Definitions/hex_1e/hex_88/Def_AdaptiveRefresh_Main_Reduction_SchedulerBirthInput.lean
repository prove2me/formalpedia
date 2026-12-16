-- Prove2me | Definitions.hex_1e.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerBirthInput
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerBirthInput
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T09:09:47.935053+00:00
-- url     : https://prove2.me/theorems/1e880389-e2aa-5be7-93b8-e05532992795
-- title:
--   The scheduler birth payload and the child input buffer
-- statement:
--   Describe the parked parent labels and edge fields and the reserved child input arrays.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
import Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure SchedulerBirthPayload (s : ArithmeticState) (parents : List ℕ) (G : Graph) : Prop where
  countParents : s.nr 10 = parents.length
  countEdges : s.nr 11 = G.length
  room : s.nr 58+childInputCells parents.length G.length ≤ s.nr 56
  source : s.nr 56 ≤ s.nr 28
  unweighted : UnweightedInput G
  parentFields : ∀ i : Fin parents.length, s.nm (s.nr 28+(3*s.nr 12)*i.val) = parents[i]
  edgeFields : ∀ i : Fin G.length,
    let addr := s.nr 28+(3*s.nr 12)*parents.length
    s.nm (addr+s.nr 12*(3*i.val)) = G[i].id ∧
      s.nm (addr+s.nr 12*(3*i.val+1)) = G[i].u ∧
      s.nm (addr+s.nr 12*(3*i.val+2)) = G[i].v

set_option maxHeartbeats 1600000 in
structure SchedulerBirthInputBlock (base endAt labels : ℕ) (s : ArithmeticState) : Prop where
  arrays : ∀ j, 17 ≤ j → j ≤ 20 → base ≤ s.nr j ∧ s.nr j+s.nr (j+4) ≤ endAt
  beforeUpdate : s.nr 17+s.nr 21 ≤ s.nr 19
  labelEnd : s.nr 19+4+labels ≤ endAt

end AdaptiveRefresh.Main.Reduction


