-- Prove2me | solution 1 for StableMatchingBounds.expectedSimpleDirections_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:59:24.632733+00:00
-- url     : https://prove2.me/submissions/2f0e4801-a382-47f5-9a55-a1ad00fdc1c1

import Mathlib
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_17.hex_52.Def_StableMatchingBounds_BasicSavings_PointedMatching
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_d9.hex_d9.Def_StableMatchingBounds_BasicSavings_SimpleFrequency
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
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

/-- 有限集合上の一様平均は点ごとの不等式を保つ。 -/
private theorem expect_le_of_pointwise {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : (𝔼 x, f x) ≤ 𝔼 x, g x := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- 定数1の有限平均は1以下である。空の型では平均は0になる。 -/
private theorem expect_one_le_one (α : Type*) [Fintype α] : (𝔼 _ : α, (1 : ℝ)) ≤ 1 := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  exact div_self_le_one _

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

end StableMatchingBounds

open StableMatching StableMatching.SMP

open scoped BigOperators

open StableMatchingBounds

variable {n : ℕ} {smp : SMP n}


theorem solution (smp : SMP n) :
    expectedSimpleDirections smp ≤ 1 + backwardCProbability smp ∧
      expectedSimpleDirections smp ≤ 2 * (1 - backwardCProbability smp) ∧
      expectedSimpleDirections smp ≤ (4 : ℝ) / 3 := by
  classical
  let simple (dir : OutwardDirection) (p : PointedMatching smp) : ℝ :=
    eventIndicator {p | IsSimple p.1 dir p.2} p
  let both (p : PointedMatching smp) : ℝ := eventIndicator {p | p.IsSimpleBoth} p
  let inI (dir : OutwardDirection) (p : PointedMatching smp) : ℝ :=
    eventIndicator {p | p.2 ∈ classI p.1 dir} p
  have hBoth : (𝔼 p, both p) = backwardCProbability smp :=
    (expect_classC_eq_expect_simpleBoth smp .backward).symm
  have hInI (dir : OutwardDirection) : (𝔼 p, inI dir p) = backwardCProbability smp :=
    (expect_classI_eq_expect_classC smp dir).trans
      ((expect_classC_eq_expect_simpleBoth smp dir).trans hBoth)
  have hOne := expect_one_le_one (PointedMatching smp)
  have hFirst : expectedSimpleDirections smp ≤ 1 + backwardCProbability smp := by
    have hComparison : expectedSimpleDirections smp ≤ 𝔼 p, ((1 : ℝ) + both p) := by
      change (𝔼 p, (simple .forward p + simple .backward p)) ≤ 𝔼 p, ((1 : ℝ) + both p)
      apply expect_le_of_pointwise
      intro p
      by_cases hForward : IsSimple p.1 .forward p.2 <;>
        by_cases hBackward : IsSimple p.1 .backward p.2 <;>
        norm_num [simple, both, eventIndicator, PointedMatching.IsSimpleBoth, hForward, hBackward]
    rw [Finset.expect_add_distrib, hBoth] at hComparison
    exact hComparison.trans (add_le_add_left hOne _)
  have hDirection (dir : OutwardDirection) :
      (𝔼 p, simple dir p) ≤ 1 - backwardCProbability smp := by
    have hComparison : (𝔼 p, (simple dir p + inI dir p)) ≤ 𝔼 _ : PointedMatching smp, (1 : ℝ) := by
      apply expect_le_of_pointwise
      intro p
      by_cases hI : p.2 ∈ classI p.1 dir
      · have hSimple : ¬ IsSimple p.1 dir p.2 :=
          Set.disjoint_left.mp (disjoint_classI_simple p.1 dir) hI
        simp [simple, inI, eventIndicator, hI, hSimple]
      · by_cases hSimple : IsSimple p.1 dir p.2 <;>
          norm_num [simple, inI, eventIndicator, hI, hSimple]
    rw [Finset.expect_add_distrib, hInI dir] at hComparison
    exact le_sub_iff_add_le.mpr (hComparison.trans hOne)
  have hSecond : expectedSimpleDirections smp ≤ 2 * (1 - backwardCProbability smp) := by
    change (𝔼 p, (simple .forward p + simple .backward p)) ≤ _
    rw [Finset.expect_add_distrib]
    linarith [hDirection .forward, hDirection .backward]
  exact ⟨hFirst, hSecond, by linarith⟩
