-- Prove2me | Definitions.hex_65.hex_f8.Def_LX_OddMiddleInversions
-- name    : LX_OddMiddleInversions
-- status  : Definition
-- author  : @chaos-ghost
-- created : 2026-11-02T18:17:59.343638+00:00
-- url     : https://prove2.me/theorems/65f8fe23-e543-46f9-80f6-b5018e8204be
-- title:
--   Integer winding numbers for centered boards
-- statement:
--   For positive $n$, natural $h$, integer phase $C$, and permutation $\rho$, define the winding value at $i$ by
--
--   $$-\left\lfloor\frac{C-\rho(i)-i+h}{n}\right\rfloor.$$
--
--   The permutation values and indices are read as ordinary integer representatives, and the quotient uses integer floor division. For $n=2m+1$ with $m\ge2$, the odd base winding specializes to $h=m$, $C=c+1$, and the odd rank permutation. These integer values record the full turns removed when taking centered representatives; the definition does not itself impose a range bound on winding.
-- source:
--   https://github.com/snow-ghost/glushkov-lx-lean/blob/8cddcd222b591673dc63475d9d45b9ed5c6eb92c/LX/OddMiddleInversions.lean#L9-L26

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
import Definitions.hex_af.hex_a9.Def_LX_AffineScan
import Definitions.hex_f3.hex_82.Def_LX_AntipodeCandidates
import Definitions.hex_5a.hex_69.Def_LX_BufferProgram
import Definitions.hex_b4.hex_92.Def_LX_CenteredLiftSelection
import Definitions.hex_9c.hex_93.Def_LX_ColoredReflectionLower
import Definitions.hex_f1.hex_cd.Def_LX_Connected
import Definitions.hex_8a.hex_e4.Def_LX_DirectedTokenLower
import Definitions.hex_10.hex_e7.Def_LX_EventTrace
import Definitions.hex_15.hex_d4.Def_LX_FiniteCutLoad
import Definitions.hex_7f.hex_1a.Def_LX_FiniteWindow
import Definitions.hex_4b.hex_9c.Def_LX_FiniteWindowInversions
import Definitions.hex_22.hex_3f.Def_LX_Graph
import Definitions.hex_3f.hex_85.Def_LX_GreedyScan
import Definitions.hex_97.hex_38.Def_LX_InversionIndices
import Definitions.hex_68.hex_5b.Def_LX_InversionSet
import Definitions.hex_15.hex_0e.Def_LX_LiftedModel
import Definitions.hex_95.hex_f6.Def_LX_LiftedPair
import Definitions.hex_5a.hex_80.Def_LX_LiftedRename
import Definitions.hex_66.hex_00.Def_LX_LiftedScanBridge
import Definitions.hex_44.hex_6f.Def_LX_OddCenteredMass
import Definitions.hex_10.hex_93.Def_LX_OddSingleRaise
import Definitions.hex_5e.hex_06.Def_LX_PairEvents
import Definitions.hex_2f.hex_8d.Def_LX_PairOrder
import Definitions.hex_13.hex_b3.Def_LX_PhysicalModel
import Definitions.hex_a8.hex_b9.Def_LX_RecenteredLift
import Definitions.hex_bf.hex_2c.Def_LX_ScanInversions
import Definitions.hex_ed.hex_38.Def_LX_SymmetricWordMetric
import Definitions.hex_8a.hex_4b.Def_LX_TwoColorPairs
import Definitions.hex_0f.hex_d9.Def_LX_WordMetric
import Definitions.hex_d3.hex_fd.Def_LX_WordReflection
import Definitions.hex_5b.hex_41.Def_LX_ZeroGapInversionTerms

namespace Int
end Int
namespace LX
end LX
namespace LX.AffineScan
end LX.AffineScan
namespace LX.Antipode
end LX.Antipode
namespace LX.CenteredLift
end LX.CenteredLift
namespace LX.Core
end LX.Core
namespace LX.Core.AffineLift
end LX.Core.AffineLift
namespace LX.Core.BufferProgram
end LX.Core.BufferProgram
namespace LX.Core.FiniteCuts
end LX.Core.FiniteCuts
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
namespace LX.Core.WordReflection
end LX.Core.WordReflection
namespace LX.Core.ZeroGap
end LX.Core.ZeroGap
namespace LX.DirectedTokenLower
end LX.DirectedTokenLower
namespace LX.LiftedScan
end LX.LiftedScan
namespace List
end List

namespace LX.CenteredLift
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
variable {n : ℕ} [NeZero n]

def winding (h : ℕ) (C : ℤ) (ρ : State n) (i : Fin n) : ℤ :=
  -((C-(ρ i : ℤ)-(i : ℤ)+h)/(n : ℤ))



end LX.CenteredLift

namespace LX.Antipode
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.CenteredLift
variable {n : ℕ} [NeZero n]

def oddBaseWinding (m : ℕ) (hm : 2 ≤ m) (hn : n=2*m+1) (c : Fin n) : Fin n → ℤ :=
  winding m ((c : ℤ)+1) (oddRank m hm hn)










end LX.Antipode


