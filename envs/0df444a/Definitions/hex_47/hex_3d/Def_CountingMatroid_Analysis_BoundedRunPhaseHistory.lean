-- Prove2me | Definitions.hex_47.hex_3d.Def_CountingMatroid_Analysis_BoundedRunPhaseHistory
-- name    : CountingMatroid_Analysis_BoundedRunPhaseHistory
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-10-24T14:07:02.249243+00:00
-- url     : https://prove2.me/theorems/473dc9a6-2674-4bb0-964d-b75e619938b8
-- title:
--   Actual phase histories and first ratio failure
-- statement:
--   For a ground size $n$ and schedule $s$, the initial annealing cursor uses the actual initial-weight and learned-table allocations, accumulated product one, and bit cursor zero. Given natural rank parameter $r$, Boolean subset oracles, and a Boolean tape, the phase history after $j$ steps is the optional value of $j$ successive bounded phase operations from that initial cursor. Failure remains present as an absent cursor.
--
--   For input parameters $p$, let $s=\operatorname{setup}(n,p)$ and let $C_j$ be the transversal partition sum at activity $s.\rho^j$. A good phase-ratio step at $j$ requires an actually reached cursor $u$, a successful next phase cursor $v$, positive products $u.\mathrm{product}$ and $v.\mathrm{product}$, and
--   $$
--   \frac{1-s.\eta}{1+s.\eta}
--   \le
--   \frac{v.\mathrm{product}/u.\mathrm{product}}{C_{j+1}/C_j}
--   \le
--   \frac{1+s.\eta}{1-s.\eta}.
--   $$
--   The predicate imposes these explicit inequalities; rational division remains totalized, and no extra partition-positivity hypothesis is inserted.
--
--   The first phase-ratio failure predicate is
--   $$
--   \exists j<s.L:\quad
--   \bigl(\forall i<j,\ \operatorname{PhaseRatioStep}(i)\bigr)
--   \ \land\ \neg\operatorname{PhaseRatioStep}(j).
--   $$
--   It covers failure of the actual transition or of any other requirement of the ratio-step predicate. It includes no separate nonzero-output guard.
-- source:
--   https://github.com/meelgroup/counting-matroid/blob/dd16a4628fdb095c58fe0f3dfd8e353c6e97443c/CountingMatroid/Analysis/BoundedRunPhaseHistory.lean#L18-L23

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
import Definitions.hex_30.hex_e3.Def_CountingMatroid_Analysis_BoundedRunPhase
import Definitions.hex_7f.hex_eb.Def_CountingMatroid_Analysis_ScheduleConfidence
import Definitions.hex_b3.hex_3d.Def_CountingMatroid_Analysis_TransversalPartition
import Definitions.hex_80.hex_b6.Def_CountingMatroid_Analysis_TransversalProjection
import Definitions.hex_b8.hex_6f.Def_CountingMatroid_Interface_Pseudocode
import Definitions.hex_a5.hex_3f.Def_CountingMatroid_Interface_Pseudocode_Extension1
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_a8.hex_2c.Def_CountingMatroid_Model_Run
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF

namespace CountingMatroid.Interface
end CountingMatroid.Interface
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
namespace CountingMatroid.Analysis.TransversalRankBridge
end CountingMatroid.Analysis.TransversalRankBridge
namespace CountingMatroid.Analysis.GreedyRankCorrect
end CountingMatroid.Analysis.GreedyRankCorrect
section


set_option autoImplicit false

/-!
The phase history below is the value of each prefix of the actual bounded-run
fold, including its absorbing aborted state. Successful local ratio steps
give the product witness used by the lower-tail proof. This is a
deterministic operational representation, not a phase probability estimate.
-/

namespace CountingMatroid.Analysis.BoundedRunPhaseHistory

open CountingMatroid.Model CountingMatroid.Model.Operations
open CountingMatroid.Program CountingMatroid.Analysis.BoundedRunPhase

/-- INTERNAL: The initial cursor is the value of the actual allocations in
`boundedRun`; no independently chosen learned tables are supplied.
TEXLINE: main.tex:1152-1160 -/
noncomputable def initialCursor (n : ℕ) (s : AnnealingSchedule) : AnnealingCursor n :=
  let weights := (initialWeights n).val
  ⟨(allocateLearnedWeights n s.L weights).val, weights, 1, 0⟩

/-- INTERNAL: Prefix states of the actual charged phase fold. `none` retains
all abort branches, rather than conditioning on a completed run.
TEXLINE: main.tex:1160-1205 -/
noncomputable def phaseHistory {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (tape : ℕ → Bool) (s : AnnealingSchedule) (j : ℕ) :
    Option (AnnealingCursor n) :=
  (Arlib.Computation.Charged.repeatFor
    (boundedRunPhase r o₁ o₂ tape s) j (some (initialCursor n s))).val







/-- INTERNAL: A local good phase requires a successful transition from the
actually reached cursor, positive accumulated products, and the relative
ratio bounds. The quotient of consecutive products recovers the executed
ratio, so a separate independently chosen ratio sequence is unnecessary.
TEXLINE: main.tex:1273-1296 -/
def PhaseRatioStep {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (p : InputParams) (tape : ℕ → Bool) (j : ℕ) : Prop :=
  let s := CountingMatroid.Interface.Pseudocode.setup n p
  let C := fun k => TransversalPartition.partitionSum r o₁ o₂ (s.ρ ^ k)
  ∃ current next : AnnealingCursor n,
    phaseHistory r o₁ o₂ tape s j = some current ∧
    (boundedRunPhase r o₁ o₂ tape s j (some current)).val = some next ∧
    0 < current.product ∧ 0 < next.product ∧
    (1 - s.η) / (1 + s.η) ≤
      (next.product / current.product) / (C (j + 1) / C j) ∧
    (next.product / current.product) / (C (j + 1) / C j) ≤
      (1 + s.η) / (1 - s.η)



/-- INTERNAL: Partition unsuccessful histories by the first phase whose
actual transition aborts or whose accumulated-product ratio is inaccurate.
This predicate imposes no nonzero-output guard.
TEXLINE: main.tex:1273-1287 -/
def FirstPhaseRatioFailure {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (p : InputParams) (tape : ℕ → Bool) : Prop :=
  ∃ j < (CountingMatroid.Interface.Pseudocode.setup n p).L,
    (∀ i < j, PhaseRatioStep r o₁ o₂ p tape i) ∧
    ¬ PhaseRatioStep r o₁ o₂ p tape j



end CountingMatroid.Analysis.BoundedRunPhaseHistory

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r18 · proved · represented actual phase-fold prefixes; proved their successor relation and final-output equality, reconstructed an accurate-ratio witness from successful local steps, and covered witness failure by the first failed phase. No probability estimate or unproved declaration introduced.
-/

end


