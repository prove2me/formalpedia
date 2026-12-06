-- Prove2me | Definitions.hex_3a.hex_a0.Def_SscPrecisionPath
-- name    : SscPrecisionPath
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:20.236195+00:00
-- url     : https://prove2.me/theorems/3aa0effb-fc30-5e09-a0e4-f9554c48836a
-- title:
--   Precision along a contraction path
-- statement:
--   Iterate the actual node-dependent precision increments from a root input to an arbitrary contraction call.

import Definitions.hex_d8.hex_0b.Def_SscParameters
import Definitions.hex_92.hex_ea.Def_SscResidues

namespace Ssc.D1

/-- The packet exponent at the parent, including the root convention a₋₁=0. -/
def previousPacketLog (L d : ℕ) : ℕ := 2*(Finset.range d).sum (phaseWidth L)

/-- The exact precision passed along a path of chosen interpolation grid nodes. -/
def pathPrecision (L initial : ℕ) (edges : ℕ → ℕ) (node : ∀ d, Grid (packetLogSize L d)) : ℕ → ℕ
  | 0 => initial
  | d+1 => nodePrecision (phaseWidth L d) (edges d) (pathPrecision L initial edges node d) (node d)

end Ssc.D1


