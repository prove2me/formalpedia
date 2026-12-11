-- Prove2me | Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
-- name    : StableMatchingBounds_Reveal_PriorityMeasure
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:11:21.993393+00:00
-- url     : https://prove2.me/theorems/e237b318-726b-5182-92af-7c39e44571c4
-- title:
--   Product and fixed-coordinate reveal-priority measures
-- statement:
--   Defines revealPriorityMeasure using one uniform unit-interval factor per man. revealPriorityMeasureWithFixed replaces the specified coordinate by a point mass while retaining the independent uniform laws on other coordinates. The associated probability-measure proofs include the shared unitInterval_isProbabilityMeasure helper.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal/PriorityMeasure.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal/PriorityMeasure.lean#L14-L17, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal/PriorityMeasure.lean#L19-L24, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal/PriorityMeasure.lean#L26-L31, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal/PriorityMeasure.lean#L34-L39
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

/-- 各男性の優先度を独立に `[0, 1]` 上で一様に選ぶ分布。 -/
noncomputable def revealPriorityMeasure {n : ℕ} (smp : SMP n) :
    Measure (RevealPriority smp) :=
  Measure.pi (fun _ : smp.Man => (volume : Measure ℝ).restrict (Set.Icc 0 1))

/-- 単位区間へのルベーグ測度の制限は総質量が 1 である。 -/
 theorem unitInterval_isProbabilityMeasure :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-- 独立一様優先度の積測度は確率測度である。 -/
instance isProbabilityMeasure_revealPriorityMeasure {n : ℕ} (smp : SMP n) :
    IsProbabilityMeasure (revealPriorityMeasure smp) := by
  letI := unitInterval_isProbabilityMeasure
  unfold revealPriorityMeasure
  infer_instance

/-- 男性 `m` の優先度を `x` に固定し、他の優先度を独立一様に選ぶ分布。 -/
noncomputable def revealPriorityMeasureWithFixed {n : ℕ} {smp : SMP n}
    (m : smp.Man) (x : ℝ) : Measure (RevealPriority smp) := by
  classical
  exact Measure.pi fun v : smp.Man =>
    if v = m then Measure.dirac x else (volume : Measure ℝ).restrict (Set.Icc 0 1)

/-- 1つの優先度を固定した積測度も確率測度である。 -/
instance isProbabilityMeasure_revealPriorityMeasureWithFixed
    {n : ℕ} {smp : SMP n} (m : smp.Man) (x : ℝ) :
    IsProbabilityMeasure (revealPriorityMeasureWithFixed m x) := by
  classical
  letI (v : smp.Man) :
      IsProbabilityMeasure (if v = m then Measure.dirac x
        else (volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
    split
    · infer_instance
    · exact unitInterval_isProbabilityMeasure
  unfold revealPriorityMeasureWithFixed
  infer_instance

end StableMatchingBounds


