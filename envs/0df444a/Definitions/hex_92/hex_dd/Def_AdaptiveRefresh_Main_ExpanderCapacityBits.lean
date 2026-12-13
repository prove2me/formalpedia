-- Prove2me | Definitions.hex_92.hex_dd.Def_AdaptiveRefresh_Main_ExpanderCapacityBits
-- name    : AdaptiveRefresh_Main_ExpanderCapacityBits
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-12T23:37:35.354083+00:00
-- url     : https://prove2.me/theorems/92dd10c6-3777-5216-9723-26da1a4027ca
-- title:
--   Capacity bit count for the expander coordinator
-- statement:
--   The bit count is zero at capacity zero and one plus the base-two floor logarithm at positive capacities. An arithmetic machine block computes this count by doubling a natural register up to the capacity.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_76.hex_56.Def_VehicleRoutingSurvey_Routing_ArithmeticMachine

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def capacityBits (capacity : ℕ) : ℕ :=
  if capacity = 0 then 0 else capacity.log2 + 1

def capacityBitsCode : List ArithmeticInstruction :=
  [.natConst 1 1, .natConst 2 0, .natConst 3 1, .realConst 1 1, .realConst 2 0,
   .natBranch 1 0 6 10, .natAdd 1 1 1, .natAdd 2 2 3, .realAdd 2 2 1, .jump 5]

end AdaptiveRefresh.Main.Reduction


