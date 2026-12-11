-- Prove2me | Definitions.hex_54.hex_fa.Def_StableMatchingBounds_Reveal_Distribution
-- name    : StableMatchingBounds_Reveal_Distribution
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:10:26.246207+00:00
-- url     : https://prove2.me/theorems/54faf739-34e8-5cd6-b081-a2a4a92eed99
-- title:
--   Conditional distributions of the revealed boundary
-- statement:
--   Defines conditionalBoundaryDistribution as the image of a uniform distribution on the finite reveal-history fiber under the current boundary coordinate. Its support is the candidate set. The bundle also provides conditionalBoundaryEntropy and the uniform downset average used in the entropy chain calculation.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal/Distribution.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal/Distribution.lean#L10-L18, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal/Distribution.lean#L21-L26, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal/Distribution.lean#L29-L34, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Reveal/Distribution.lean#L48-L51
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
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

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

/-- 公開履歴で条件づけたときの男性 `m` の境界値の分布。 -/
noncomputable def conditionalBoundaryDistribution {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    PMF ℕ := by
  letI : Nonempty (LowerSet (Rotation smp)) := ⟨D⟩
  let p := PMF.uniformOfFintype (LowerSet (Rotation smp))
  exact (p.filter {E | revealHistory E U m = revealHistory D U m}
      ⟨D, rfl, PMF.mem_support_uniformOfFintype D⟩).map
        (fun E => boundaryVector E m)

/-- 条件付き分布の台は、公開履歴と整合する候補値の集合に等しい。 -/
theorem support_conditionalBoundaryDistribution {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    (conditionalBoundaryDistribution D U m).support = candidateBoundaries D U m := by
  rw [candidateBoundaries_eq_image_of_revealHistory]
  simp [conditionalBoundaryDistribution, PMF.support_map, PMF.support_filter]

/-- 観測された公開履歴の下での男性 `m` の境界値のエントロピー。 -/
noncomputable def conditionalBoundaryEntropy {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) : ℝ :=
  finiteEntropy (conditionalBoundaryDistribution D U m) (by
    rw [support_conditionalBoundaryDistribution]
    exact Set.finite_of_ncard_pos (candidateCount_pos D U m))

/-- 下方閉集合を一様に選んだときの `f` の平均。 -/
noncomputable def averageOverDownsets {n : ℕ} {smp : SMP n}
    (f : LowerSet (Rotation smp) → ℝ) : ℝ :=
  (∑ D, f D) / (Fintype.card (LowerSet (Rotation smp)) : ℝ)

end StableMatchingBounds


