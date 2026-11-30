-- Prove2me | Definitions.hex_81.hex_2c.Def_LX_ForwardPrefixContraction
-- name    : LX_ForwardPrefixContraction
-- status  : Definition
-- author  : @chaos-ghost
-- created : 2026-11-02T18:21:32.427395+00:00
-- url     : https://prove2.me/theorems/812c8371-946c-4056-a77f-5b2bac14d9b4
-- title:
--   Forward prefixes with fixed interior positions
-- statement:
--   For a permutation $p$ on a positive cycle and a natural threshold $r$, the forward prefix condition requires each position $i<r$ to satisfy $i\le p(i)$. It further requires every position strictly between $i$ and $p(i)$ in the ordinary finite order to be fixed by $p$. The threshold may exceed the number of positions, and zero gives a vacuous condition. This predicate describes the ordered structure of the initial positions used in prefix contraction arguments.
-- source:
--   https://github.com/snow-ghost/glushkov-lx-lean/blob/8cddcd222b591673dc63475d9d45b9ed5c6eb92c/LX/ForwardPrefixContraction.lean#L9-L11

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
import Definitions.hex_cc.hex_8b.Def_LX_AffineDeletion
import Definitions.hex_13.hex_79.Def_LX_AffineLift
import Definitions.hex_5a.hex_69.Def_LX_BufferProgram
import Definitions.hex_10.hex_e7.Def_LX_EventTrace
import Definitions.hex_94.hex_a3.Def_LX_FiniteChainMerge
import Definitions.hex_15.hex_d4.Def_LX_FiniteCutLoad
import Definitions.hex_ef.hex_95.Def_LX_FiniteDescentRank
import Definitions.hex_93.hex_91.Def_LX_FiniteDropBudget
import Definitions.hex_c6.hex_1e.Def_LX_FiniteInversionDecomposition
import Definitions.hex_7f.hex_1a.Def_LX_FiniteWindow
import Definitions.hex_4b.hex_9c.Def_LX_FiniteWindowInversions
import Definitions.hex_8e.hex_2f.Def_LX_FiniteWindowRestriction
import Definitions.hex_22.hex_3f.Def_LX_Graph
import Definitions.hex_97.hex_38.Def_LX_InversionIndices
import Definitions.hex_68.hex_5b.Def_LX_InversionSet
import Definitions.hex_15.hex_0e.Def_LX_LiftedModel
import Definitions.hex_95.hex_f6.Def_LX_LiftedPair
import Definitions.hex_5a.hex_80.Def_LX_LiftedRename
import Definitions.hex_5e.hex_06.Def_LX_PairEvents
import Definitions.hex_2f.hex_8d.Def_LX_PairOrder
import Definitions.hex_13.hex_b3.Def_LX_PhysicalModel
import Definitions.hex_a7.hex_c5.Def_LX_PortRoute
import Definitions.hex_a8.hex_b9.Def_LX_RecenteredLift
import Definitions.hex_fe.hex_37.Def_LX_ZeroGapComponentSize
import Definitions.hex_a0.hex_86.Def_LX_ZeroGapCycleRoots
import Definitions.hex_a3.hex_74.Def_LX_ZeroGapEventGeometry
import Definitions.hex_84.hex_76.Def_LX_ZeroGapEventGraph
import Definitions.hex_80.hex_4d.Def_LX_ZeroGapEventTravel
import Definitions.hex_5c.hex_28.Def_LX_ZeroGapExchange
import Definitions.hex_54.hex_6c.Def_LX_ZeroGapInversionSum
import Definitions.hex_5b.hex_41.Def_LX_ZeroGapInversionTerms
import Definitions.hex_c7.hex_53.Def_LX_ZeroGapPair
import Definitions.hex_bd.hex_5b.Def_LX_ZeroGapRootCoverCount
import Definitions.hex_ce.hex_f6.Def_LX_ZeroGapSorting

namespace Int
end Int
namespace LX
end LX
namespace LX.Core
end LX.Core
namespace LX.Core.AffineLift
end LX.Core.AffineLift
namespace LX.Core.BufferProgram
end LX.Core.BufferProgram
namespace LX.Core.FiniteCuts
end LX.Core.FiniteCuts
namespace LX.Core.FiniteGaps
end LX.Core.FiniteGaps
namespace LX.Core.FiniteWindow
end LX.Core.FiniteWindow
namespace LX.Core.LiftedModel
end LX.Core.LiftedModel
namespace LX.Core.PeriodicBuffer
end LX.Core.PeriodicBuffer
namespace LX.Core.PhysicalModel
end LX.Core.PhysicalModel
namespace LX.Core.RotationWords
end LX.Core.RotationWords
namespace LX.Core.ZeroGap
end LX.Core.ZeroGap
namespace LX.FiniteDropBudget
end LX.FiniteDropBudget
namespace List
end List

namespace LX.FiniteDropBudget
open scoped BigOperators
open LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]

def ForwardPrefix (p : LX.Core.State n) (r : ℕ) : Prop :=
  ∀ i : Fin n,i.val < r → i.val ≤ (p i).val ∧
    ∀ j : Fin n,i.val < j.val → j.val < (p i).val → p j=j







end LX.FiniteDropBudget


