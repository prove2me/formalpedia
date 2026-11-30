-- Prove2me | Definitions.hex_15.hex_d4.Def_LX_FiniteCutLoad
-- name    : LX_FiniteCutLoad
-- status  : Definition
-- author  : @chaos-ghost
-- created : 2026-11-02T18:07:26.323267+00:00
-- url     : https://prove2.me/theorems/15d4344e-ecb9-4ba4-b22a-b9f698a1d9a5
-- title:
--   Signed displacement in a finite interval
-- statement:
--   For a permutation $p$ of $b$ ordered positions, define displacement at $i$ as the integer difference between the ordinary representatives of $p(i)$ and $i$. This is a signed linear displacement, with no modular reduction. The definition applies also to the empty set of positions. It supplies the finite displacement data used in cut loads and mass calculations.
-- source:
--   https://github.com/snow-ghost/glushkov-lx-lean/blob/8cddcd222b591673dc63475d9d45b9ed5c6eb92c/LX/FiniteCutLoad.lean#L14-L14

/-
Adapted from https://github.com/snow-ghost/glushkov-lx-lean at 8cddcd222b591673dc63475d9d45b9ed5c6eb92c.
MIT License

Copyright (c) 2026 S. Uskov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
import Mathlib
import Definitions.hex_49.hex_5d.Def_LX_AffineCrossings
import Definitions.hex_13.hex_79.Def_LX_AffineLift
import Definitions.hex_22.hex_3f.Def_LX_Graph
import Definitions.hex_15.hex_0e.Def_LX_LiftedModel
import Definitions.hex_13.hex_b3.Def_LX_PhysicalModel
import Definitions.hex_a8.hex_b9.Def_LX_RecenteredLift

namespace Int
end Int
namespace LX
end LX
namespace LX.Core
end LX.Core
namespace LX.Core.AffineLift
end LX.Core.AffineLift
namespace LX.Core.FiniteCuts
end LX.Core.FiniteCuts
namespace LX.Core.LiftedModel
end LX.Core.LiftedModel
namespace LX.Core.PeriodicBuffer
end LX.Core.PeriodicBuffer
namespace LX.Core.PhysicalModel
end LX.Core.PhysicalModel
namespace LX.Core.RotationWords
end LX.Core.RotationWords
namespace List
end List

/-! Displacements of finite permutations define balanced affine lifts.
The canonical finite lift has phase zero. -/
namespace LX.Core.FiniteCuts
open scoped BigOperators
variable {b : ℕ}

def displacement (p : State b) (i : Fin b) : ℤ := (p i : ℤ)-(i : ℤ)




end LX.Core.FiniteCuts


