-- Prove2me | solution 1 for StableMatchingBounds.sum_basicCredit
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:19:49.034801+00:00
-- url     : https://prove2.me/submissions/db3dcbfb-bdcc-4bf1-b0b2-f0ccac7c2f97

import Mathlib
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_64.hex_0a.Def_StableMatchingBounds_AdditiveSavings_SupportSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_37.hex_19.Def_StableMatchingBounds_BasicSavings_BasicCredit
import Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_a7.hex_03.Def_StableMatchingBounds_Cone_PartnerChanges
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_54.hex_fa.Def_StableMatchingBounds_Reveal_Distribution
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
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

variable {n : ℕ} {smp : SMP n}

/-- クラス B と C は互いに素である。 -/
private theorem disjoint_classB_classC
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    Disjoint (classB D dir) (classC D dir) := by
  apply Set.disjoint_left.mpr
  intro m hB hC
  have h : 4 ≤ Cone.kthSupportSize D dir m 2 := hB.2
  rw [hC.2] at h
  norm_num at h

end StableMatchingBounds

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- クラス I とクラス C の人数は等しい。 -/
private theorem classI_ncard_eq_classC
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    (classI D dir).ncard = (classC D dir).ncard := by
  simpa only [classI, Nat.card_coe_set_eq] using
    (Nat.card_congr (Equiv.ofInjective (imageOfC D dir) (imageOfC_injective D dir))).symm

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- 定数を集合の上でだけ足すと、集合の人数とその定数の積になる。 -/
private theorem sum_ite_mem_mul_ncard {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] (c : ℝ) :
    (∑ x : α, if x ∈ S then c else 0) = (S.ncard : ℝ) * c := by
  have hFilter : (Finset.univ.filter fun x => x ∈ S) = (Set.toFinite S).toFinset := by
    ext x
    simp
  rw [← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card S (Set.toFinite S)]

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

open StableMatchingBounds

variable {n : ℕ} {smp : SMP n}


theorem solution
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    (∑ m : smp.Man, basicCredit D dir m) =
      (n : ℝ) * savingDelta 1 -
        (savingDelta 1 - savingDelta 2) *
          ((classB D dir).ncard + (classC D dir).ncard : ℝ) := by
  classical
  let S : Set smp.Man := {m | IsSimple D dir m}
  have hSimple : S = classB D dir ∪ classC D dir :=
    Set.ext fun m => isSimple_iff_mem_classB_or_classC D dir m
  have hBI : Disjoint (classB D dir) (classI D dir) := by
    apply (disjoint_classI_simple D dir).symm.mono_left
    intro m hm
    exact hm.1
  have hCardSimple : S.ncard = (classB D dir).ncard + (classC D dir).ncard := by
    rw [hSimple, Set.ncard_union_eq (disjoint_classB_classC D dir)]
  have hCardCreditTwo :
      (classB D dir ∪ classI D dir).ncard = (classB D dir).ncard + (classC D dir).ncard := by
    rw [Set.ncard_union_eq hBI, classI_ncard_eq_classC D dir]
  have hCompl : S.ncard + Sᶜ.ncard = n := by
    rw [Set.ncard_add_ncard_compl S, Nat.card_eq_fintype_card, SMP.card_man]
  have hComplReal : (S.ncard : ℝ) + (Sᶜ.ncard : ℝ) = n := by exact_mod_cast hCompl
  have hExpand (m : smp.Man) : basicCredit D dir m =
      (if m ∈ Sᶜ then savingDelta 1 else 0) +
        (if m ∈ classB D dir ∪ classI D dir then savingDelta 2 else 0) := by
    simp only [basicCredit, Set.mem_compl_iff, S, Set.mem_setOf_eq, ite_not]
  simp only [hExpand, Finset.sum_add_distrib, sum_ite_mem_mul_ncard, hCardCreditTwo, Nat.cast_add]
  rw [show (Sᶜ.ncard : ℝ) = n - (S.ncard : ℝ) by linarith, hCardSimple, Nat.cast_add]
  ring
