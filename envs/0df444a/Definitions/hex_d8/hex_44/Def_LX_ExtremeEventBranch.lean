-- Prove2me | Definitions.hex_d8.hex_44.Def_LX_ExtremeEventBranch
-- name    : LX_ExtremeEventBranch
-- status  : Definition
-- author  : @chaos-ghost
-- created : 2026-11-02T18:16:54.331885+00:00
-- url     : https://prove2.me/theorems/d844a307-6077-4484-a521-923a514748ae
-- title:
--   Extreme positions relative to a finite set
-- statement:
--   For a finite set $S$ of positions and a position $r$ on a positive cycle, call $r$ extreme relative to $S$ if $r\le i$ for every $i\in S$, or $i\le r$ for every $i\in S$. Comparisons use the ordinary representatives from $0$ to $n-1$. Membership $r\in S$ is not required, and the predicate holds for every $r$ when $S$ is empty. This formulation records the order condition needed when distinguishing extreme event branches.
-- source:
--   https://github.com/snow-ghost/glushkov-lx-lean/blob/8cddcd222b591673dc63475d9d45b9ed5c6eb92c/LX/ExtremeEventBranch.lean#L7-L8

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
import Definitions.hex_a7.hex_c5.Def_LX_PortRoute
import Definitions.hex_b6.hex_d0.Def_LX_ShallowNeighborSplice
import Definitions.hex_1c.hex_70.Def_LX_ZeroGapComponentCounting
import Definitions.hex_fe.hex_37.Def_LX_ZeroGapComponentSize
import Definitions.hex_a3.hex_74.Def_LX_ZeroGapEventGeometry
import Definitions.hex_84.hex_76.Def_LX_ZeroGapEventGraph
import Definitions.hex_5c.hex_28.Def_LX_ZeroGapExchange
import Definitions.hex_c7.hex_53.Def_LX_ZeroGapPair

namespace Int
end Int
namespace LX
end LX
namespace LX.Core
end LX.Core
namespace LX.Core.AffineLift
end LX.Core.AffineLift
namespace LX.Core.LiftedModel
end LX.Core.LiftedModel
namespace LX.Core.PhysicalModel
end LX.Core.PhysicalModel
namespace LX.Core.RotationWords
end LX.Core.RotationWords
namespace LX.Core.ZeroGap
end LX.Core.ZeroGap
namespace List
end List

namespace LX.Core.ZeroGap
variable {n : ℕ} [NeZero n]

def IsExtreme (S : Finset (Fin n)) (r : Fin n) : Prop :=
  (∀ i ∈ S, r.val ≤ i.val) ∨ (∀ i ∈ S, i.val ≤ r.val)






end LX.Core.ZeroGap


