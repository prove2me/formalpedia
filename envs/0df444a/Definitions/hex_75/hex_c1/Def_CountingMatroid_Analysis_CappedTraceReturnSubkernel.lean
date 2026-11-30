-- Prove2me | Definitions.hex_75.hex_c1.Def_CountingMatroid_Analysis_CappedTraceReturnSubkernel
-- name    : CountingMatroid_Analysis_CappedTraceReturnSubkernel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-10-24T14:08:56.441488+00:00
-- url     : https://prove2.me/theorems/75c1566e-78fd-42e8-a7f4-7ca4a16f4d08
-- title:
--   Capped positive-time return scan to the transversal class
-- statement:
--   Fix a ground size $n$, rank parameter $r$, independence oracles, Boolean tape, schedule $s$, rational chain parameter $q$, and multiplier table $w$. A restart cursor $c=(S,p,a)$ stores a paired state, bit cursor, and attempt count. The return scan has a natural horizon $k$ and returns an optional restart cursor. At horizon zero it fails. At horizon $k+1$, it also fails if $a\geq A$, where $A=s.\mathrm{restartCap}$. Otherwise it performs one chain step with rejection-trial cap $s.\mathrm{drawTrials}$. If this succeeds with $(S',p')$, put $c'=(S',p',a+1)$; then
--   $$\operatorname{returnScan}(k+1,c)=
--   \begin{cases}
--   \mathrm{some}(c')&S'\text{ is transversal},\\
--   \operatorname{returnScan}(k,c')&S'\text{ is not transversal}.
--   \end{cases}$$
--   A failed chain step gives failure immediately. Even when the initial state is transversal, a successful return requires a positive-time step. No positivity, oracle-exactness, or successful-return assumption is imposed by the recursion.
-- source:
--   https://github.com/meelgroup/counting-matroid/blob/dd16a4628fdb095c58fe0f3dfd8e353c6e97443c/CountingMatroid/Analysis/CappedTraceReturnSubkernel.lean#L15-L28

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_64.hex_e9.Def_CountingMatroidSupport_Computation_Cost_Extension1
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_c9.hex_4f.Def_CountingMatroidSupport_Computation_Machine_Extension1
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_c9.hex_80.Def_CountingMatroidSupport_MarkovChains_Techniques_Dirichlet
import Definitions.hex_a2.hex_52.Def_CountingMatroidSupport_MarkovChains_Techniques_HittingTime
import Definitions.hex_21.hex_46.Def_CountingMatroidSupport_MarkovChains_Techniques_PotentialDecay
import Definitions.hex_15.hex_52.Def_CountingMatroidSupport_MarkovChains_Techniques_SpectralGap
import Definitions.hex_89.hex_55.Def_CountingMatroidSupport_Probability_Bilinear
import Definitions.hex_72.hex_4d.Def_CountingMatroidSupport_Probability_FinDist
import Definitions.hex_97.hex_b0.Def_CountingMatroidSupport_Probability_FinDistFunctional
import Definitions.hex_00.hex_ef.Def_CountingMatroid_Analysis_BoundedUniformReplay
import Definitions.hex_17.hex_cf.Def_CountingMatroid_Analysis_ChainStepIntervalReplay
import Definitions.hex_2c.hex_78.Def_CountingMatroid_Analysis_FiniteStoppedFiberMass
import Definitions.hex_47.hex_61.Def_CountingMatroid_Analysis_PositiveTimeTraceKernel
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Order.MonotoneConvergence

namespace Arlib.MarkovChains
end Arlib.MarkovChains
namespace Arlib.MarkovChains.FinChain
end Arlib.MarkovChains.FinChain
namespace Arlib.MarkovChains.FinKernel
end Arlib.MarkovChains.FinKernel
namespace Arlib
end Arlib
namespace Arlib.Probability
end Arlib.Probability
namespace Arlib.Probability.FinDist
end Arlib.Probability.FinDist
namespace Arlib.Probability.FinKernel
end Arlib.Probability.FinKernel
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace CountingMatroid.Analysis.ChainStepNoninvalid
end CountingMatroid.Analysis.ChainStepNoninvalid
section


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The successful finite-tape sublaw of an operational positive-time return.
The recursive scan keeps the global attempt counter and aborts explicitly. -/
namespace CountingMatroid.Analysis.CappedTraceReturnSubkernel
open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.FiniteStoppedFiberMass
open CountingMatroid.Analysis.PositiveTimeTraceKernel

/-- INTERNAL: Value recursion of a capped positive-time return scan.
TEXLINE: main.tex:1163-1176 -/
noncomputable def returnScan {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (tape : ℕ → Bool) (s : AnnealingSchedule) (q : ℚ) (w : Multipliers n) :
    ℕ → RestartCursor n → Option (RestartCursor n)
  | 0, _ => none
  | k + 1, current =>
      if current.attempts < s.restartCap then
        ((chainStep r o₁ o₂ tape s.drawTrials q w current.state current.bitCursor).val).bind
          (fun step =>
            let next : RestartCursor n := ⟨step.1, step.2, current.attempts + 1⟩
            if (classifyState step.1).val = .transversal then some next
            else returnScan r o₁ o₂ tape s q w k next)
      else none













end CountingMatroid.Analysis.CappedTraceReturnSubkernel

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* 2026-10-09 · proved · recursive globally capped return scan equals traceReturn; induction on its horizon composes the covered one-step comparison with finite stopped-prefix bounds.
-/

end


