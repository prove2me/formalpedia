-- Prove2me | Definitions.hex_42.hex_91.Def_LX_OddWideCutCount
-- name    : LX_OddWideCutCount
-- status  : Definition
-- author  : @chaos-ghost
-- created : 2026-11-02T18:38:47.422715+00:00
-- url     : https://prove2.me/theorems/42913a9a-abee-49d1-86a9-e51ac0930758
-- title:
--   Terminal head and aligned anchor conditions
-- statement:
--   For a positive cycle, permutation $p$, and natural height parameter $h$, three predicates specify terminal configurations. The head predecessor condition requires height $h$ at anchor zero and $0<(1-p(0))≤h+3$. The smaller higher aligned condition requires a higher aligned terminal anchor $b$ and another anchor $c$ of height $h+1$ with $0<c-p(c)<b-p(b)$. The relevant terminal head condition allows either height $h$ at zero, or height $h+1$ there with $0<-p(0)≤h+3$. Differences in these inequalities are cyclic residues read as ordinary representatives. These predicates package the separate terminal alternatives without asserting that any alternative occurs.
-- source:
--   https://github.com/snow-ghost/glushkov-lx-lean/blob/8cddcd222b591673dc63475d9d45b9ed5c6eb92c/LX/OddWideCutCount.lean#L42-L50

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
import Definitions.hex_50.hex_e7.Def_LX_AnchorPhasePrice
import Definitions.hex_d3.hex_5f.Def_LX_AnchorReserveRigidity
import Definitions.hex_f4.hex_61.Def_LX_AnchoredPhases
import Definitions.hex_af.hex_12.Def_LX_BackwardDepth
import Definitions.hex_5a.hex_69.Def_LX_BufferProgram
import Definitions.hex_27.hex_28.Def_LX_ClockwiseLiftCount
import Definitions.hex_7a.hex_aa.Def_LX_CompleteMapping
import Definitions.hex_f1.hex_cd.Def_LX_Connected
import Definitions.hex_d4.hex_dd.Def_LX_DeadlinePrice
import Definitions.hex_34.hex_47.Def_LX_DepthCrowding
import Definitions.hex_49.hex_7e.Def_LX_DepthReturn
import Definitions.hex_6d.hex_ab.Def_LX_EvenUnitStructure
import Definitions.hex_10.hex_e7.Def_LX_EventTrace
import Definitions.hex_94.hex_a3.Def_LX_FiniteChainMerge
import Definitions.hex_6d.hex_11.Def_LX_FiniteCrossPairCount
import Definitions.hex_15.hex_d4.Def_LX_FiniteCutLoad
import Definitions.hex_ef.hex_95.Def_LX_FiniteDescentRank
import Definitions.hex_93.hex_91.Def_LX_FiniteDropBudget
import Definitions.hex_51.hex_4d.Def_LX_FiniteEnergyRotation
import Definitions.hex_aa.hex_b9.Def_LX_FiniteInversionBalance
import Definitions.hex_c6.hex_1e.Def_LX_FiniteInversionDecomposition
import Definitions.hex_7f.hex_1a.Def_LX_FiniteWindow
import Definitions.hex_4b.hex_9c.Def_LX_FiniteWindowInversions
import Definitions.hex_8e.hex_2f.Def_LX_FiniteWindowRestriction
import Definitions.hex_8f.hex_60.Def_LX_FirstLapFormula
import Definitions.hex_b6.hex_b9.Def_LX_FixedCountReflection
import Definitions.hex_3b.hex_69.Def_LX_ForwardCarrier
import Definitions.hex_81.hex_2c.Def_LX_ForwardPrefixContraction
import Definitions.hex_22.hex_3f.Def_LX_Graph
import Definitions.hex_3f.hex_85.Def_LX_GreedyScan
import Definitions.hex_97.hex_38.Def_LX_InversionIndices
import Definitions.hex_68.hex_5b.Def_LX_InversionSet
import Definitions.hex_15.hex_0e.Def_LX_LiftedModel
import Definitions.hex_95.hex_f6.Def_LX_LiftedPair
import Definitions.hex_5a.hex_80.Def_LX_LiftedRename
import Definitions.hex_30.hex_36.Def_LX_LinearMatchingGeometry
import Definitions.hex_28.hex_a9.Def_LX_LowOffsetDropBudget
import Definitions.hex_86.hex_5c.Def_LX_MinimumEnergyPhases
import Definitions.hex_74.hex_55.Def_LX_MinimumHeightMultiplicity
import Definitions.hex_31.hex_13.Def_LX_MinimumHeightRanks
import Definitions.hex_b0.hex_07.Def_LX_MinimumOffsetCount
import Definitions.hex_2b.hex_03.Def_LX_NestedMatchingGeometry
import Definitions.hex_0f.hex_da.Def_LX_OddPairedHigherPayment
import Definitions.hex_b5.hex_c7.Def_LX_PairCorePorts
import Definitions.hex_5e.hex_06.Def_LX_PairEvents
import Definitions.hex_2f.hex_8d.Def_LX_PairOrder
import Definitions.hex_13.hex_b3.Def_LX_PhysicalModel
import Definitions.hex_a7.hex_c5.Def_LX_PortRoute
import Definitions.hex_e0.hex_eb.Def_LX_RankPeakCount
import Definitions.hex_a8.hex_b9.Def_LX_RecenteredLift
import Definitions.hex_bf.hex_2c.Def_LX_ScanInversions
import Definitions.hex_15.hex_67.Def_LX_SecondExcess
import Definitions.hex_6b.hex_1c.Def_LX_StrictBandInversionCapacity
import Definitions.hex_3e.hex_b0.Def_LX_SweepCarrier
import Definitions.hex_ed.hex_38.Def_LX_SymmetricWordMetric
import Definitions.hex_0d.hex_d4.Def_LX_TwoWindowCycleDefect
import Definitions.hex_0f.hex_d9.Def_LX_WordMetric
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
namespace LX.AffineScan
end LX.AffineScan
namespace LX.AnchoredPhases
end LX.AnchoredPhases
namespace LX.Core
end LX.Core
namespace LX.Core.AffineLift
end LX.Core.AffineLift
namespace LX.Core.BufferProgram
end LX.Core.BufferProgram
namespace LX.Core.FiniteCoordinates
end LX.Core.FiniteCoordinates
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
namespace LX.Core.PrunedLift
end LX.Core.PrunedLift
namespace LX.Core.RotationWords
end LX.Core.RotationWords
namespace LX.Core.ZeroGap
end LX.Core.ZeroGap
namespace LX.FiniteDropBudget
end LX.FiniteDropBudget
namespace LX.ForwardCarrier
end LX.ForwardCarrier
namespace LX.PairCore
end LX.PairCore
namespace List
end List

namespace LX.AnchoredPhases
open Classical
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]





def HeadPredecessorTerminal (p : State n) (h : ℕ) : Prop :=
  height p 0=h ∧ 0 < (1-p 0).val ∧ (1-p 0).val ≤ h+3

def SmallerHigherAlignedTerminal (p : State n) (h : ℕ) : Prop :=
  ∃ b c : Fin n,HigherAlignedTerminal p h b ∧ height p c=h+1 ∧
    0 < (c-p c).val ∧ (c-p c).val < (b-p b).val

def RelevantTerminalHead (p : State n) (h : ℕ) : Prop :=
  height p 0=h ∨ (height p 0=h+1 ∧ 0 < (-p 0).val ∧ (-p 0).val ≤ h+3)













end LX.AnchoredPhases


