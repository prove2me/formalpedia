-- Prove2me | Definitions.hex_0b.hex_43.Def_D1Bound5_SmallPairPureClosureData21DestinationsChunk08_Definitions
-- name    : D1Bound5_SmallPairPureClosureData21DestinationsChunk08_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-23T22:28:22.861252+00:00
-- url     : https://prove2.me/theorems/0b43a64b-6bca-4d1f-b4cf-876bd29edc37
-- title:
--   Small Pair Pure Closure Data21Destinations Chunk08
-- statement:
--   Exact destination-index lists used to verify both signed mutations in the coordinate closure certificates. The named objects in this bundle include `PairLightClosurePrepared21.destinationsChunk08`.
-- source:
--   D1Bound5/SmallPairPureClosureData21DestinationsChunk08.lean, lines 8-34, SHA-256 fcc33ac1f0e4720f5ca4141d34e8d9e389dcaf0d827a7773a588903f5ee474e0. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init

section
namespace D1Bound5.PairLightClosurePrepared21
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def destinationsChunk08 : List (Option Nat × Option Nat) := [
  (some 1025, some 26),
  (some 1024, some 24),
  (some 1027, some 23),
  (some 1028, some 1026),
  (some 1027, some 20),
  (some 1030, some 21),
  (some 1029, some 1031),
  (some 1030, some 18),
  (some 1033, some 19),
  (some 1035, some 1032),
  (some 1036, some 17),
  (some 1033, some 16),
  (some 1037, some 1034),
  (some 1036, some 13),
  (some 1040, some 14),
  (some 1041, some 12),
  (some 1038, some 11),
  (some 1042, some 1039),
  (some 1041, some 8),
  (some 1044, some 9),
  (some 1043, some 5),
  (some 1046, some 6),
  (some 1045, some 3),
  (some 1048, some 2),
  (some 1047, none)
]

end D1Bound5.PairLightClosurePrepared21
end


