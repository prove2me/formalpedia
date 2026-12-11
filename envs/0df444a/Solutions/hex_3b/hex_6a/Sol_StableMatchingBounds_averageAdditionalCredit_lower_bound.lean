-- Prove2me | solution 1 for StableMatchingBounds.averageAdditionalCredit_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:42:06.853271+00:00
-- url     : https://prove2.me/submissions/112a8b75-4892-4e02-9db0-7496bc886ad2

import Mathlib
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
import Mathlib.Order.Minimal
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
import Definitions.hex_17.hex_52.Def_StableMatchingBounds_BasicSavings_PointedMatching
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_d9.hex_d9.Def_StableMatchingBounds_BasicSavings_SimpleFrequency
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_a7.hex_03.Def_StableMatchingBounds_Cone_PartnerChanges
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
import Definitions.hex_d7.hex_c9.Def_StableMatchingBounds_LocalCharging_Assignment
import Definitions.hex_34.hex_df.Def_StableMatchingBounds_LocalCharging_Average
import Definitions.hex_18.hex_57.Def_StableMatchingBounds_LocalCharging_Credit
import Definitions.hex_c7.hex_a0.Def_StableMatchingBounds_LocalCharging_FourPerson_Image
import Definitions.hex_8b.hex_89.Def_StableMatchingBounds_LocalCharging_FourPerson_Minimal
import Definitions.hex_d5.hex_0c.Def_StableMatchingBounds_LocalCharging_FourPerson_Structure
import Definitions.hex_7a.hex_da.Def_StableMatchingBounds_LocalCharging_Recipients
import Definitions.hex_a3.hex_29.Def_StableMatchingBounds_Numerics_CreditBudgets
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
import Theorems.hex_a3.hex_85.Thm_StableMatchingBounds_sum_additionalCredit_ge_requiredCredits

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

open StableMatching StableMatching.SMP

open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- 有限平均で事象の頻度を表すための実数値指示関数。 -/
private noncomputable def eventIndicator {α : Type*} (S : Set α) (x : α) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

/-- 指示関数の一様平均は、その事象を満たす元の割合である。 -/
private theorem expect_eventIndicator {α : Type*} [Fintype α] (S : Set α) :
    (𝔼 x : α, eventIndicator S x) = (Nat.card S : ℝ) / Fintype.card α := by
  classical
  have hFilter : (Finset.univ.filter fun x => x ∈ S) = (Set.toFinite S).toFinset := by
    ext x
    simp
  simp only [Fintype.expect_eq_sum_div_card, eventIndicator, ← Finset.sum_filter]
  rw [hFilter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card S (Set.toFinite S)]

/-- クラスに属する印付きマッチングを、下方閉集合ごとのファイバーに分ける。 -/
private def pointedClassEquivSigma
    (F : LowerSet (Rotation smp) → Set smp.Man) :
    {p : PointedMatching smp // p.2 ∈ F p.1} ≃ (Σ D, F D) where
  toFun p := ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
  invFun p := ⟨(p.1, p.2.val), p.2.property⟩
  left_inv := by rintro ⟨⟨D, m⟩, h⟩; rfl
  right_inv := by rintro ⟨D, ⟨m, h⟩⟩; rfl

/-- どちらの方向でも、クラス C と両方向 simple の頻度は等しい。 -/
private theorem expect_classC_eq_expect_simpleBoth (smp : SMP n) (dir : OutwardDirection) :
    (𝔼 p : PointedMatching smp, eventIndicator {p | p.2 ∈ classC p.1 dir} p) =
      𝔼 p : PointedMatching smp, eventIndicator {p | p.IsSimpleBoth} p := by
  have hCount : Nat.card {p : PointedMatching smp // p.2 ∈ classC p.1 dir} =
      Nat.card {p : PointedMatching smp // p.IsSimpleBoth} :=
    Nat.card_congr (pointedSimpleBothEquivC smp dir).symm
  rw [expect_eventIndicator, expect_eventIndicator]
  exact congrArg (fun k : ℕ => (k : ℝ) / Fintype.card (PointedMatching smp)) hCount

/-- 各下方閉集合での人数の一致から、クラス I と C の頻度は等しい。 -/
private theorem expect_classI_eq_expect_classC (smp : SMP n) (dir : OutwardDirection) :
    (𝔼 p : PointedMatching smp, eventIndicator {p | p.2 ∈ classI p.1 dir} p) =
      𝔼 p : PointedMatching smp, eventIndicator {p | p.2 ∈ classC p.1 dir} p := by
  have hCount : Nat.card {p : PointedMatching smp // p.2 ∈ classI p.1 dir} =
      Nat.card {p : PointedMatching smp // p.2 ∈ classC p.1 dir} := by
    calc
      _ = Nat.card (Σ D : LowerSet (Rotation smp), classI D dir) :=
        Nat.card_congr (pointedClassEquivSigma fun D => classI D dir)
      _ = Nat.card (Σ D : LowerSet (Rotation smp), classC D dir) := by
        simp only [Nat.card_sigma, Nat.card_coe_set_eq, classI_ncard_eq_classC]
      _ = _ := Nat.card_congr (pointedClassEquivSigma fun D => classC D dir).symm
  rw [expect_eventIndicator, expect_eventIndicator]
  exact congrArg (fun k : ℕ => (k : ℝ) / Fintype.card (PointedMatching smp)) hCount

/-- 各方向の image の頻度は、後退方向のクラス C の頻度に等しい。 -/
private theorem expect_mem_classI_eq_backwardCProbability
    (smp : SMP n) (dir : OutwardDirection) :
    letI := Classical.propDecidable
    (𝔼 p : PointedMatching smp,
      (if p.2 ∈ classI p.1 dir then (1 : ℝ) else 0)) =
        backwardCProbability smp :=
  (expect_classI_eq_expect_classC smp dir).trans
    ((expect_classC_eq_expect_simpleBoth smp dir).trans
      (expect_classC_eq_expect_simpleBoth smp .backward).symm)

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory

open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ}

/-- 指示関数の一様平均を、集合の濃度と全体の濃度の比で表す。 -/
private theorem expect_indicator_eq_ncard_div_card {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] :
    (𝔼 x : α, (if x ∈ S then (1 : ℝ) else 0)) = (S.ncard : ℝ) / Fintype.card α := by
  have hFilter : (Finset.univ.filter fun x => x ∈ S) = (Set.toFinite S).toFinset := by
    ext x
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨And.right, fun hx => ⟨Finset.mem_univ _, hx⟩⟩
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, hFilter, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card S (Set.toFinite S)]

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory

open scoped BigOperators

open StableMatchingBounds

variable {n : ℕ}


theorem solution (smp : SMP n) :
    creditUnit * expectedSimpleDirections smp +
      8 * creditUnit * backwardCProbability smp ≤ averageAdditionalCredit smp := by
  classical
  let simple (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) : ℝ :=
    if IsSimple D dir m then 1 else 0
  let image (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) : ℝ :=
    if m ∈ classI D dir then 1 else 0
  have hSimple (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
      (𝔼 m, simple D dir m) =
        ((classB D dir).ncard + (classC D dir).ncard : ℝ) / n := by
    let S : Set smp.Man := {m | IsSimple D dir m}
    have hSet : S = classB D dir ∪ classC D dir :=
      Set.ext fun m => isSimple_iff_mem_classB_or_classC D dir m
    change (𝔼 m : smp.Man, (if m ∈ S then (1 : ℝ) else 0)) = _
    rw [expect_indicator_eq_ncard_div_card S, hSet, Set.ncard_union_eq (disjoint_classB_classC D dir),
      Nat.cast_add, SMP.card_man]
  have hImage (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
      (𝔼 m, image D dir m) = ((classI D dir).ncard : ℝ) / n := by
    change (𝔼 m : smp.Man, (if m ∈ classI D dir then (1 : ℝ) else 0)) = _
    rw [expect_indicator_eq_ncard_div_card, SMP.card_man]
  have hDirection (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
      creditUnit * (𝔼 m, simple D dir m) + 4 * creditUnit * (𝔼 m, image D dir m) ≤
        𝔼 m : smp.Man, additionalCredit D dir m := by
    rw [hSimple, hImage, Fintype.expect_eq_sum_div_card, SMP.card_man, ← mul_div_assoc,
      ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (sum_additionalCredit_ge_requiredCredits D dir) (Nat.cast_nonneg n)
  have hSimpleBoth :
      (𝔼 D, 𝔼 m, (simple D .forward m + simple D .backward m)) =
        expectedSimpleDirections smp := by
    unfold expectedSimpleDirections
    rw [← Finset.univ_product_univ, Finset.expect_product]
  have hImageOne (dir : OutwardDirection) :
      (𝔼 D, 𝔼 m, image D dir m) = backwardCProbability smp := by
    have h := expect_mem_classI_eq_backwardCProbability smp dir
    change (𝔼 p : PointedMatching smp, image p.1 dir p.2) = _ at h
    rw [← Finset.univ_product_univ, Finset.expect_product] at h
    exact h
  have hImageBoth :
      (𝔼 D, 𝔼 m, (image D .forward m + image D .backward m)) =
        backwardCProbability smp + backwardCProbability smp := by
    simp only [Finset.expect_add_distrib, hImageOne]
  have hAverage :
      (𝔼 D, (creditUnit * (𝔼 m, (simple D .forward m + simple D .backward m)) +
        4 * creditUnit * (𝔼 m, (image D .forward m + image D .backward m)))) ≤
        averageAdditionalCredit smp := by
    unfold averageAdditionalCredit
    apply Finset.expect_le_expect
    intro D _
    simp only [Finset.expect_add_distrib, mul_add]
    linarith only [hDirection D .forward, hDirection D .backward]
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
    hSimpleBoth, hImageBoth] at hAverage
  convert hAverage using 1
  ring
