-- Prove2me | Definitions.hex_a7.hex_cb.Def_YuHalf_ChainBundle02
-- name    : YuHalf_ChainBundle02
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T01:30:58.984198+00:00
-- url     : https://prove2.me/theorems/a7cbebcf-8928-5022-8fda-2b67d4c541a3

import Mathlib.Data.Real.Basic

import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Fin.Basic

import Mathlib.Tactic.Ring

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.FinCases

import Mathlib.Tactic.SplitIfs

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

import Mathlib.Data.Fin.Fin2

import Mathlib.Data.Finset.Erase

import Mathlib.Data.Finset.Insert

import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Nat.Cast.Basic

import Mathlib.Data.Nat.Cast.Defs

import Mathlib.Geometry.Manifold.PartitionOfUnity

import Mathlib.Logic.Function.Basic

import Mathlib.MeasureTheory.Measure.MeasureSpace

import Mathlib.Probability.Kernel.Basic

import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Finset.Interval

import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Order.Interval.Finset.Basic

import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.SkewMonoidAlgebra.Single

import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.Algebra.Operations

import Mathlib.Algebra.EuclideanDomain.Defs

import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive

import Mathlib.Data.Int.Cast.Basic

import Mathlib.Data.Nat.Cast.Field

import Mathlib.Data.Nat.Cast.Order.Ring

import Mathlib.Logic.Denumerable

import Mathlib.MeasureTheory.Measure.Sub

import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.SetTheory.Cardinal.Arithmetic

import Mathlib.Computability.Primrec.Basic

import Mathlib.Tactic.GCongr

import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.AlgebraicGeometry.Morphisms.LocalClosure

import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms

import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.IsUniquelyCodimOneFace

import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Algebra.Order.GroupWithZero.Basic

import Mathlib.Algebra.Polynomial.FieldDivision

import Mathlib.Algebra.Ring.Submonoid.Pointwise

import Mathlib.CategoryTheory.Abelian.NonPreadditive

import Mathlib.Data.PFunctor.Multivariate.M

import Mathlib.RingTheory.FormalGroup.Basic

import Mathlib.Tactic.FunProp

import Mathlib.Algebra.Group.Action.Equidecomp

import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Data.Finset.Empty

import Mathlib.Data.Finset.Range

import Mathlib.Data.Multiset.Basic

import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Order.Defs.PartialOrder

import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.NormNum.BigOperators

import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Definitions.hex_2c.hex_0b.Def_YuHalf_ChainBundle01

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.SpecSanity`: Non-Vacuity, Normalization Equivalence, and Boundary Sanity Checks

Standalone verification (importing only `YuHalf.Spec` and `Finset` ring lemmas) confirming that every
definition and headline in `YuHalf/Spec.lean` is non-vacuous, matches Javanmard–Mirrokni's `{0, 1}`
formulation identically, and handles every boundary and degenerate regime (`N = 0`, `ρ = 0`, `|ρ| = 1`,
`ρ < 0`, unbalanced/unbounded counterexamples) as intended.
-/

namespace YuHalf.SpecSanity

open YuHalf.Spec

/-! ## Algebraic Identities and Bounds for `D` -/

/-- On `[-1, 1]`, `D(t) = √((1 + t)/2) + √((1 - t)/2)`. -/
theorem D_eq_add_sqrt {t : ℝ} (ht : |t| ≤ 1) :
    D t = Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2) := by
  have ht' := abs_le.mp ht
  have h1 : 0 ≤ (1 + t) / 2 := by linarith
  have h2 : 0 ≤ (1 - t) / 2 := by linarith
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  unfold D
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  congr 1
  rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc, ← Real.sqrt_mul h1]
  have hmul : (1 + t) / 2 * ((1 - t) / 2) = (1 - t ^ 2) / 4 := by ring
  have hsq4 : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hmul, Real.sqrt_div h1t2, hsq4]
  ring

/-- On `[-1, 1]`, `D(|ρ|) = √((1 - ρ)/2) + √((1 + ρ)/2)`. -/
theorem D_abs_eq_add_sqrt {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    D |ρ| = Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2) := by
  have hDabs : D |ρ| = D ρ := by unfold D; rw [sq_abs]
  rw [hDabs, D_eq_add_sqrt hρ, add_comm]

/-- `D(-t) = D(t)` for all `t`. -/
theorem D_neg (t : ℝ) : D (-t) = D t := by
  unfold D; rw [neg_sq]

/-- `D(t) ≥ 1` for all `t`. -/
theorem one_le_D (t : ℝ) : 1 ≤ D t := by
  unfold D
  calc (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ ≤ Real.sqrt (1 + Real.sqrt (1 - t ^ 2)) :=
        Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg (1 - t ^ 2)])

/-- `D(t) > 1` strictly for `|t| < 1`. -/
theorem D_gt_one {t : ℝ} (ht : |t| < 1) : 1 < D t := by
  have ht' := abs_lt.mp ht
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hpos
  unfold D
  rw [Real.lt_sqrt (by norm_num)]
  linarith

/-- For `|t| ≤ 1`, `D(t) = 1` if and only if `t = 1` or `t = -1`. -/
theorem D_eq_one_iff {t : ℝ} (ht : |t| ≤ 1) : D t = 1 ↔ (t = 1 ∨ t = -1) := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    have hlt : |t| < 1 := lt_of_le_of_ne ht (fun habs => by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | h2
      · exact hne.1 h1
      · exact hne.2 h2)
    exact (D_gt_one hlt).ne' h
  · rintro (rfl | rfl) <;> norm_num [D]

/-- `D(t) ≤ √2` for all `t`, with strict inequality `D(t) < √2` whenever `0 < |t| ≤ 1`. -/
theorem D_le_sqrt_two (t : ℝ) : D t ≤ Real.sqrt 2 := by
  unfold D
  apply Real.sqrt_le_sqrt
  have : Real.sqrt (1 - t ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg t]
  linarith

theorem D_lt_sqrt_two {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| ≤ 1) : D t < Real.sqrt 2 := by
  have ht1' := abs_le.mp ht1
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hsq_pos : 0 < t ^ 2 := sq_pos_iff.mpr (abs_pos.mp ht0)
  have hlt1 : Real.sqrt (1 - t ^ 2) < 1 := by
    calc Real.sqrt (1 - t ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1t2 (by linarith)
      _ = 1 := by norm_num
  unfold D
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-! ## Basic Properties of `noiseKernel` and `noiseOp` -/

/-- For every `x`, `∑_y noiseKernel ρ x y = 1`. -/
theorem sum_noiseKernel {N : ℕ} (ρ : ℝ) (x : Fin N → Bool) :
    ∑ y, noiseKernel ρ x y = 1 := by
  unfold noiseKernel
  rw [← Fintype.prod_sum (fun i b => if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)]
  apply Finset.prod_eq_one
  intro i _
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  cases x i <;> simp <;> ring

/-- `noiseOp ρ` fixes constants. -/
theorem noiseOp_const {N : ℕ} (ρ c : ℝ) (x : Fin N → Bool) :
    noiseOp ρ (fun _ => c) x = c := by
  unfold noiseOp
  simp_rw [mul_comm _ c, ← Finset.mul_sum, sum_noiseKernel, mul_one]

/-- `noiseOp ρ` is linear. -/
theorem noiseOp_affine {N : ℕ} (ρ a b : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ (fun y => a + b * f y) x = a + b * noiseOp ρ f x := by
  unfold noiseOp
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ b, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_noiseKernel, one_mul]

/-- For `|ρ| ≤ 1` and `IsBounded f`, `|noiseOp ρ f x| ≤ 1`. -/
theorem abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (Fin N → Bool) → ℝ}
    (hf : IsBounded f) (x : Fin N → Bool) : |noiseOp ρ f x| ≤ 1 := by
  have hρ' := abs_le.mp hρ
  have hk_nn : ∀ y, 0 ≤ noiseKernel ρ x y := by
    intro y
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> linarith
  unfold noiseOp
  calc |∑ y, noiseKernel ρ x y * f y|
      ≤ ∑ y, |noiseKernel ρ x y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |f y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (hk_nn y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hf y) (hk_nn y)
    _ = 1 := by simp [sum_noiseKernel]

/-! ## Exact Equivalence with Javanmard–Mirrokni's `{0, 1}` Formulation -/

/-- Affine bijection `g = (1 + f)/2`: exact equivalence of `IsBalanced`, `IsBoolean`, `IsBounded`,
and `E[D(T_ρ f)] = E[√(T_ρ g) + √(1 - T_ρ g)]`. -/
theorem g_form_equivalence {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    let g : (Fin N → Bool) → ℝ := fun y => (1 + f y) / 2
    (IsBalanced f ↔ expect g = 1 / 2) ∧
    (IsBoolean f ↔ ∀ x, g x = 1 ∨ g x = 0) ∧
    (IsBounded f ↔ ∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
    (∀ ρ : ℝ, |ρ| ≤ 1 → IsBounded f →
      deficit ρ f =
        expect (fun x => Real.sqrt (noiseOp ρ g x) + Real.sqrt (1 - noiseOp ρ g x)) -
          (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2))) := by
  intro g
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsBalanced expect
    have hsum : ∑ x, g x = (2 ^ N + ∑ x, f x) / 2 := by
      have hg_lin : ∀ y, g y = (1 / 2 : ℝ) + (1 / 2) * f y := fun y => by dsimp [g]; ring
      simp_rw [hg_lin, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hconst : ∑ _x : Fin N → Bool, (1 / 2 : ℝ) = 2 ^ N / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      rw [hconst]
      ring
    rw [hsum]
    have h2N : (0 : ℝ) < 2 ^ N := by positivity
    constructor
    · intro hf; rw [hf, add_zero]; field_simp
    · intro hg
      have : (2 ^ N + ∑ x, f x) / 2 = 2 ^ N / 2 := by
        have hmul := congrArg (· * 2 ^ N) hg
        simp only [div_mul_cancel₀ _ h2N.ne'] at hmul
        linarith
      linarith
  · unfold IsBoolean
    refine ⟨fun h x => ?_, fun h x => ?_⟩
    · rcases h x with hx | hx <;> [left; right] <;> simp [g, hx]
    · rcases h x with hx | hx <;> [left; right] <;> (dsimp [g] at hx; linarith)
  · unfold IsBounded
    refine ⟨fun h x => ?_, fun h x => ?_⟩
    · have hx := abs_le.mp (h x); dsimp [g]; constructor <;> linarith
    · obtain ⟨h0, h1⟩ := h x; dsimp [g] at h0 h1; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro ρ hρ hbd
    unfold deficit
    rw [D_abs_eq_add_sqrt hρ]
    congr 1
    unfold expect
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    have hTg : noiseOp ρ g x = (1 + noiseOp ρ f x) / 2 := by
      have hg_eq : g = fun y => (1 : ℝ) / 2 + (1 / 2) * f y := by funext y; dsimp [g]; ring
      rw [hg_eq, noiseOp_affine]; ring
    rw [hTg, D_eq_add_sqrt (abs_noiseOp_le_one hρ hbd x)]
    congr 2
    ring

/-! ## Sharpness & Necessity of Hypotheses -/

/-- Action of `noiseOp ρ` on a single coordinate `x_i`. -/
theorem noiseOp_coord {N : ℕ} (ρ : ℝ) (i : Fin N) (x : Fin N → Bool) :
    noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x = ρ * (if x i then 1 else -1) := by
  unfold noiseOp noiseKernel
  have hprod : ∀ y : Fin N → Bool,
      (∏ j, if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y i then 1 else -1) =
        ∏ j, ((if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) *
          if j = i then (if y j then 1 else -1) else 1) := by
    intro y
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have h1 : ∏ j ∈ Finset.univ.erase i,
        (if j = i then (if y j then (1 : ℝ) else -1) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [Finset.ne_of_mem_erase hj]
    rw [h1, mul_one]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j b =>
    (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
      if j = i then (if b then 1 else -1) else 1)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : (∑ b : Bool, (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
      if i = i then (if b then 1 else -1) else 1) = ρ * (if x i then 1 else -1) := by
    have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    cases x i <;> simp <;> ring
  have hrest : ∏ j ∈ Finset.univ.erase i,
      (∑ b : Bool, (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
        if j = i then (if b then 1 else -1) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    cases x j <;> simp [hne] <;> ring
  rw [hi, hrest, mul_one]

/-- Every dictator attains `deficit ρ f = 0` for all `|ρ| ≤ 1`. -/
theorem deficit_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsDictator f)
    {ρ : ℝ} (_hρ : |ρ| ≤ 1) : deficit ρ f = 0 := by
  obtain ⟨i, hi | hi⟩ := hf
  · have hfeq : f = fun y => if y i then (1 : ℝ) else -1 := funext hi
    rw [hfeq]
    unfold deficit expect
    have hpt : ∀ x : Fin N → Bool, D (noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x) = D |ρ| := by
      intro x
      rw [noiseOp_coord]
      unfold D
      rw [sq_abs]
      cases x i <;> simp
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    rw [mul_comm, mul_div_cancel_right₀ _ h2N, sub_self]
  · have hfeq : f = fun y => (0 : ℝ) + (-1) * (if y i then (1 : ℝ) else -1) := by
      funext y; rw [hi y]; split_ifs <;> ring
    rw [hfeq]
    unfold deficit expect
    have hpt : ∀ x : Fin N → Bool,
        D (noiseOp ρ (fun y => (0 : ℝ) + (-1) * (if y i then (1 : ℝ) else -1)) x) = D |ρ| := by
      intro x
      rw [noiseOp_affine, noiseOp_coord]
      unfold D
      rw [sq_abs]
      cases x i <;> simp
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    rw [mul_comm, mul_div_cancel_right₀ _ h2N, sub_self]

/-- Without `IsBalanced`, the inequality fails: `f ≡ 1` is bounded and has `deficit ρ f < 0` for `|ρ| < 1`. -/
theorem deficit_const_one_neg (N : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    IsBounded (fun _ : Fin N → Bool => (1 : ℝ)) ∧
    deficit ρ (fun _ : Fin N → Bool => (1 : ℝ)) < 0 := by
  refine ⟨fun _ => by norm_num, ?_⟩
  unfold deficit expect
  simp_rw [noiseOp_const, show D 1 = (1 : ℝ) by norm_num [D], Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  rw [div_self h2N]
  have := D_gt_one (t := |ρ|) (by rwa [abs_abs])
  linarith

/-- Without `IsBounded`, the inequality fails even in the high-correlation regime `[9/10, 1)`:
`f = (10/9) x_0` on `N = 1` is balanced and has `deficit (9/10) f < 0`. -/
theorem deficit_unbounded_neg_high_rho :
    let f : (Fin 1 → Bool) → ℝ := fun x => if x 0 then 10 / 9 else -10 / 9
    IsBalanced f ∧ deficit (9 / 10) f < 0 := by
  intro f
  have hfeq : f = fun y => (0 : ℝ) + (10 / 9) * (if y 0 then (1 : ℝ) else -1) := by
    funext y; dsimp [f]; split_ifs <;> ring
  refine ⟨?_, ?_⟩
  · have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => true, fun _ => false} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases hx : x 0 = true
      · left; funext i; fin_cases i; exact hx
      · right; funext i; fin_cases i; exact Bool.eq_false_iff.mpr hx
    rw [IsBalanced, huniv, Finset.sum_pair]
    · simp [f]; ring
    · intro h; have := congrFun h 0; simp at this
  · rw [hfeq]
    unfold deficit expect
    have hpt : ∀ x : Fin 1 → Bool,
        D (noiseOp (9 / 10) (fun y => (0 : ℝ) + (10 / 9) * (if y 0 then (1 : ℝ) else -1)) x) = 1 := by
      intro x
      rw [noiseOp_affine, noiseOp_coord]
      cases x 0 <;> norm_num [D]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one]
    norm_num
    exact D_gt_one (by norm_num)

/-- At `ρ = 0`, every balanced function has `deficit 0 f = 0` (so `0 < |ρ|` is necessary for uniqueness). -/
theorem deficit_zero_rho {N : ℕ} (f : (Fin N → Bool) → ℝ) (hf : IsBalanced f) :
    deficit 0 f = 0 := by
  have hT0 : ∀ x, noiseOp 0 f x = 0 := by
    intro x
    unfold noiseOp noiseKernel
    have hk : ∀ y : Fin N → Bool,
        (∏ i : Fin N, if x i = y i then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) = (1 / 2) ^ N := by
      intro y
      have : ∀ i : Fin N, (if x i = y i then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) = 1 / 2 := by
        intro i; split_ifs <;> norm_num
      simp_rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [IsBalanced] at hf
    simp_rw [hk, ← Finset.mul_sum, hf, mul_zero]
  unfold deficit expect
  simp_rw [hT0, abs_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  rw [mul_comm, mul_div_cancel_right₀ _ h2N, sub_self]

/-- Complete verification of all `N = 0` claims across `|ρ| ≤ 1`. -/
theorem dim_zero_all_cases (f : (Fin 0 → Bool) → ℝ) (hf : IsBalanced f) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    0 ≤ deficit ρ f ∧
    (deficit ρ f = 0 ↔ ρ = 0) ∧
    (0 < |ρ| → (deficit ρ f = 0 ↔ IsDictator f)) ∧
    (|ρ| = 1 → (deficit ρ f = 0 ↔ IsBoolean f)) := by
  have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
    intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
  have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
    intro x
    have h := hf
    rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
  have hdef : deficit ρ f = Real.sqrt 2 - D |ρ| := by
    unfold deficit expect
    rw [huniv Fin.elim0, Finset.sum_singleton]
    norm_num [noiseOp, h0, D]
  rw [hdef]
  have hle : D |ρ| ≤ Real.sqrt 2 := D_le_sqrt_two |ρ|
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · constructor
    · intro heq
      by_contra hne
      have hlt := D_lt_sqrt_two (t := |ρ|) (by rw [abs_abs]; exact abs_pos.mpr hne) (by rwa [abs_abs])
      linarith
    · rintro rfl; norm_num [D]
  · intro hpos
    have hlt := D_lt_sqrt_two (t := |ρ|) (by rwa [abs_abs]) (by rwa [abs_abs])
    exact ⟨fun heq => absurd heq (by linarith), fun ⟨i, _⟩ => i.elim0⟩
  · intro habs1
    have hlt := D_lt_sqrt_two (t := |ρ|) (by rw [abs_abs, habs1]; norm_num) (by rw [abs_abs, habs1])
    refine ⟨fun heq => absurd heq (by linarith), fun hB => ?_⟩
    rcases hB Fin.elim0 with h | h <;> rw [h0] at h <;> norm_num at h

/-! ## Sign Reflection, Arbitrary-Dimension Endpoint `|ρ| = 1`, and `N = 2` Parity Non-Dictator -/

/-- Antipodal map `-x` on the Boolean cube (`fun i => !x i`). -/
def flipCube {N : ℕ} (x : Fin N → Bool) : Fin N → Bool := fun i => !x i

theorem flipCube_involutive {N : ℕ} : Function.Involutive (@flipCube N) := by
  intro x; funext i; simp [flipCube]

/-- `(T_{-ρ} f)(x) = (T_ρ f)(-x)` for every `f`, `ρ`, and `x`. -/
theorem noiseOp_neg_rho {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ f (flipCube x) := by
  unfold noiseOp noiseKernel flipCube
  congr 1; ext y; congr 1; congr 1; ext i
  cases x i <;> cases y i <;> simp <;> ring

/-- Sign symmetry `deficit (-ρ) f = deficit ρ f` for arbitrary `f` and `ρ`. -/
theorem deficit_neg_rho {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    deficit (-ρ) f = deficit ρ f := by
  unfold deficit expect
  rw [abs_neg]
  congr 1; congr 1
  simp_rw [noiseOp_neg_rho]
  exact Fintype.sum_bijective flipCube flipCube_involutive.bijective _ _ (fun _ => rfl)

/-- Standalone proof of `YuHalfEndpointOne` across all dimensions `N : ℕ`. -/
theorem endpoint_one_all_dims : YuHalfEndpointOne := by
  intro N f ρ _hbal hbd habs1
  have hT1 : ∀ x, noiseOp 1 f x = f x := by
    intro x
    unfold noiseOp
    rw [Finset.sum_eq_single x]
    · have hk1 : noiseKernel 1 x x = 1 := by
        unfold noiseKernel; apply Finset.prod_eq_one; intro i _; simp
      rw [hk1, one_mul]
    · intro y _ hyx
      have hne : ∃ i, x i ≠ y i := by
        by_contra hall
        exact hyx (funext fun i => Classical.not_not.mp fun (hni : y i ≠ x i) => hall ⟨i, hni.symm⟩)
      obtain ⟨i, hi⟩ := hne
      have hk0 : noiseKernel 1 x y = 0 := by
        unfold noiseKernel
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hk0, zero_mul]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hsum_eq : ∑ x, D (noiseOp ρ f x) = ∑ x, D (f x) := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs1 with rfl | rfl
    · simp_rw [hT1]
    · simp_rw [noiseOp_neg_rho (1 : ℝ), hT1]
      exact Fintype.sum_bijective flipCube flipCube_involutive.bijective _ _ (fun _ => rfl)
  have hdef_eq : deficit ρ f = (∑ x, (D (f x) - 1)) / 2 ^ N := by
    unfold deficit expect
    rw [habs1, hsum_eq, show D 1 = (1 : ℝ) by norm_num [D]]
    have hconst : ∑ _x : Fin N → Bool, (1 : ℝ) = 2 ^ N := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_sub_distrib, hconst]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    field_simp
  rw [hdef_eq]
  have hterm_nn : ∀ x, 0 ≤ D (f x) - 1 := fun x => sub_nonneg.mpr (one_le_D (f x))
  have h2N_pos : (0 : ℝ) < 2 ^ N := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => hterm_nn x) h2N_pos.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left h2N_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm_nn x)]
  simp only [Finset.mem_univ, forall_true_left, sub_eq_zero]
  exact ⟨fun h x => (D_eq_one_iff (hbd x)).mp (h x),
    fun h x => (D_eq_one_iff (hbd x)).mpr (h x)⟩

/-- Explicit `N = 2` balanced Boolean non-dictator witness `f(x) = x_0 x_1` (parity on 2 bits). -/
def parity2 (x : Fin 2 → Bool) : ℝ := if x 0 = x 1 then 1 else -1

/-- `parity2` is balanced, Boolean, NOT a dictator, and satisfies `deficit ρ parity2 = D(ρ^2) - D(|ρ|)`,
which is strictly positive on `0 < |ρ| < 1` and zero at `ρ = 0` and `|ρ| = 1`. -/
theorem deficit_parity2 :
    IsBalanced parity2 ∧
    IsBoolean parity2 ∧
    ¬ IsDictator parity2 ∧
    (∀ ρ : ℝ, deficit ρ parity2 = D (ρ ^ 2) - D |ρ|) ∧
    (∀ ρ : ℝ, 0 < |ρ| → |ρ| < 1 → 0 < deficit ρ parity2) ∧
    deficit 0 parity2 = 0 ∧
    deficit 1 parity2 = 0 ∧
    deficit (-1) parity2 = 0 := by
  have huniv2 : (Finset.univ : Finset (Fin 2 → Bool)) =
      {fun _ => true, fun _ => false, fun i => if i = 0 then true else false,
       fun i => if i = 0 then false else true} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hx0 : x 0 <;> rcases hx1 : x 1
    · right; left; funext i; fin_cases i <;> assumption
    · right; right; right; funext i; fin_cases i <;> simp [hx0, hx1]
    · right; right; left; funext i; fin_cases i <;> simp [hx0, hx1]
    · left; funext i; fin_cases i <;> assumption
  have hne01 : (fun _ : Fin 2 => true) ≠ (fun _ => false) := fun h => by have := congrFun h 0; simp at this
  have hne02 : (fun _ : Fin 2 => true) ≠ (fun i => if i = 0 then true else false) :=
    fun h => by have := congrFun h 1; simp at this
  have hne03 : (fun _ : Fin 2 => true) ≠ (fun i => if i = 0 then false else true) :=
    fun h => by have := congrFun h 0; simp at this
  have hne12 : (fun _ : Fin 2 => false) ≠ (fun i => if i = 0 then true else false) :=
    fun h => by have := congrFun h 0; simp at this
  have hne13 : (fun _ : Fin 2 => false) ≠ (fun i => if i = 0 then false else true) :=
    fun h => by have := congrFun h 1; simp at this
  have hne23 : (fun i : Fin 2 => if i = 0 then true else false) ≠ (fun i => if i = 0 then false else true) :=
    fun h => by have := congrFun h 0; simp at this
  have hsum4 : ∀ g : (Fin 2 → Bool) → ℝ,
      ∑ x, g x = g (fun _ => true) + g (fun _ => false) +
        g (fun i => if i = 0 then true else false) + g (fun i => if i = 0 then false else true) := by
    intro g
    rw [huniv2,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02, hne03⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hne23),
      Finset.sum_singleton]
    ring
  have hprod2 : ∀ h : Fin 2 → ℝ, ∏ i, h i = h 0 * h 1 := by
    intro h
    have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [hu, Finset.prod_pair (by decide)]
  have hT_par : ∀ (ρ : ℝ) (x : Fin 2 → Bool), noiseOp ρ parity2 x = ρ ^ 2 * parity2 x := by
    intro ρ x
    unfold noiseOp noiseKernel
    rw [hsum4]
    simp only [hprod2, parity2]
    rcases x 0 <;> rcases x 1 <;> simp <;> ring
  have hdef_par : ∀ ρ : ℝ, deficit ρ parity2 = D (ρ ^ 2) - D |ρ| := by
    intro ρ
    unfold deficit expect
    have hpt : ∀ x, D (noiseOp ρ parity2 x) = D (ρ ^ 2) := by
      intro x
      rw [hT_par]
      unfold parity2 D
      split_ifs <;> simp
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    norm_num
  refine ⟨?_, ?_, ?_, hdef_par, ?_, ?_, ?_, ?_⟩
  · rw [IsBalanced, hsum4]; norm_num [parity2]
  · intro x; unfold parity2; split_ifs <;> [left; right] <;> rfl
  · rintro ⟨i, hi | hi⟩
    · fin_cases i
      · have h1 := hi (fun _ => false); norm_num [parity2] at h1
      · have h1 := hi (fun _ => false); norm_num [parity2] at h1
    · fin_cases i
      · have h1 := hi (fun _ => true); norm_num [parity2] at h1
      · have h1 := hi (fun _ => true); norm_num [parity2] at h1
  · intro ρ hpos hlt1
    rw [hdef_par]
    have hsq_lt : ρ ^ 2 < |ρ| := by
      rw [← sq_abs]
      nlinarith [abs_pos.mp hpos]
    have hsq_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    have h1_r2 : 0 ≤ 1 - |ρ| ^ 2 := by rw [sq_abs]; nlinarith [abs_lt.mp hlt1]
    have h1_r4 : 1 - |ρ| ^ 2 < 1 - (ρ ^ 2) ^ 2 := by
      rw [sq_abs]
      have : (ρ ^ 2) ^ 2 < ρ ^ 2 := by nlinarith [sq_abs ρ]
      linarith
    have hD_lt : D |ρ| < D (ρ ^ 2) := by
      unfold D
      apply Real.sqrt_lt_sqrt
      · positivity
      · linarith [Real.sqrt_lt_sqrt h1_r2 h1_r4]
    linarith
  · rw [hdef_par]; norm_num [D]
  · rw [hdef_par]; norm_num [D]
  · rw [hdef_par]; norm_num [D]

end YuHalf.SpecSanity

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# QStab: internal definitions (not trusted)

Definitions used by the proofs. The trusted statements are in `QStab/Spec.lean`; this file generalises the cube
`Fin N → Bool` of the Spec to `ι → Bool` for a finite type `ι` (so that coordinates can be split off without
reindexing) and introduces the objects of the papers: Walsh characters, Fourier coefficients, sections and
compressions, the functions `φ`, `ω`, the moment majorants `E_k`, `P_k`, and the bulk function `G` of (M) Sec. 7.5.

Owner: lead. Workers must not edit this file (ask the lead to add definitions).
-/

namespace QStab

open Finset

/-! ## The cube over a finite index type -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `±1` value of a Boolean coordinate: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform expectation over the cube `ι → Bool`. -/
noncomputable def E (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ Fintype.card ι

/-- One factor of the noise kernel: `(1 + ρ)/2` if `a = b`, `(1 - ρ)/2` otherwise. -/
noncomputable def kfac (ρ : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The noise operator `T_ρ f (x) = Σ_y ∏_i kfac ρ (x i) (y i) · f y` (same formula as `Spec.noiseOp`). -/
noncomputable def T (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ y, (∏ i, kfac ρ (x i) (y i)) * f y

/-- The Walsh character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chi (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

/-- The Fourier coefficient `f̂(S) = E[f χ_S]`. -/
noncomputable def fc (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  E (fun x => f x * chi S x)

/-- The level-one weight `W_1(f) = Σ_i f̂({i})²`. -/
noncomputable def W1 (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ i, fc f {i} ^ 2

/-- `f` is Boolean (`±1`-valued). -/
def IsBoolean (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- `f` takes values in `[-1, 1]`. -/
def IsBounded (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- `f` is a dictator `±x_i`. -/
def IsDictator (f : (ι → Bool) → ℝ) : Prop :=
  ∃ i : ι, (∀ x, f x = sgn (x i)) ∨ (∀ x, f x = -sgn (x i))

/-- The variance `Var X = E X² - (E X)²`. -/
noncomputable def Var (f : (ι → Bool) → ℝ) : ℝ :=
  E (fun x => f x ^ 2) - E f ^ 2

/-- The section `s_i f = (f|_{x_i = 1} + f|_{x_i = -1}) / 2` (a function on the whole cube, independent of
`x_i`). -/
noncomputable def secS (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f (Function.update x i true) + f (Function.update x i false)) / 2

/-- The section `d_i f = (f|_{x_i = 1} - f|_{x_i = -1}) / 2`. -/
noncomputable def secD (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f (Function.update x i true) - f (Function.update x i false)) / 2

/-- The compression `S_i f = s_i f + x_i |d_i f|` ((M) Sec. 7.2). -/
noncomputable def compress (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  secS i f x + sgn (x i) * |secD i f x|

/-- Reflection of the coordinates in the mask `m`: `x ↦ x xor m`. -/
def reflectMask (m : ι → Bool) (x : ι → Bool) : ι → Bool :=
  fun i => xor (x i) (m i)

end Cube

/-! ## Scalar functions -/

/-- `φ(x) = 1 - D(x)/√2` ((M) Sec. 7.1). -/
noncomputable def phi (x : ℝ) : ℝ :=
  1 - Spec.D x / Real.sqrt 2

/-- `ω(t) = √(1 + √(1 - t))`, so that `D(x) = ω(x²)` ((M) Sec. 7.5). -/
noncomputable def omega (t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sqrt (1 - t))

/-- `ω'(t) = -1 / (4 √(1-t) √(1 + √(1-t)))` for `t < 1`. -/
noncomputable def omegaDeriv (t : ℝ) : ℝ :=
  -1 / (4 * Real.sqrt (1 - t) * Real.sqrt (1 + Real.sqrt (1 - t)))

/-- Series coefficients `c₁ = 1/8`, `c₂ = 5/128`, `c₃ = 21/1024` of `φ` ((M) Lemma 7.1). -/
def c1 : ℚ := 1 / 8
/-- `c₂ = 5/128`. -/
def c2 : ℚ := 5 / 128
/-- `c₃ = 21/1024`. -/
def c3 : ℚ := 21 / 1024

/-- The series tail `τ₃ = 1 - 1/√2 - c₁ - c₂ - c₃` ((M) Sec. 7.5). -/
noncomputable def tau3 : ℝ :=
  1 - 1 / Real.sqrt 2 - c1 - c2 - c3

/-- The rational upper bound `1 - 7071067/10⁷ - c₁ - c₂ - c₃` for `τ₃` used by `small_noise.py`. -/
def tauU : ℚ :=
  1 - 7071067 / 10 ^ 7 - c1 - c2 - c3

/-! ## The low-influence cap ((M) Lemma 7.5) -/

/-- `N_H = 4042912500`. -/
def NH : ℚ := 4042912500

/-- The coefficients `e₀, …, e₆` of (M) Sec. 7.4. -/
def ecoef : Fin 7 → ℚ :=
  ![3487476486, -214438410, 1507452800, 1459014320, -4285317120, -2928765440, 5060755456]

/-- `K_β(t) = e₀ + e₁ t + e₂ t² + β t (e₃ + e₄ t) + (e₅ + e₆ β) t³`. -/
def Kpoly (β t : ℝ) : ℝ :=
  ecoef 0 + ecoef 1 * t + ecoef 2 * t ^ 2 + β * t * (ecoef 3 + ecoef 4 * t) + (ecoef 5 + ecoef 6 * β) * t ^ 3

/-! ## The bulk function of (M) Sec. 7.5, as corrected by (C) Prop. `small` -/

/-- `E₂(a, W) = 3W² - 2a⁴`. -/
def E2 (a W : ℝ) : ℝ := 3 * W ^ 2 - 2 * a ^ 4

/-- `E₃(a, W) = 15W³ - 30Wa⁴ + 16a⁶`. -/
def E3 (a W : ℝ) : ℝ := 15 * W ^ 3 - 30 * W * a ^ 4 + 16 * a ^ 6

/-- The double factorials `(4k-3)!!` for `k = 2, 3`: `5!! = 15`, `9!! = 945`. -/
def dfac (k : ℕ) : ℝ := if k = 2 then 15 else 945

/-- `P_k = E_k + 2kρ²√((4k-3)!! W^{2k-1}(1-W)) + Σ_{j=2}^{2k} C(2k,j) ℓ^{2k-j} r^j` with
`ℓ = E_k^{1/(2k)}` and `r = (2k-1)ρ√(1-W)` ((M) Lemma 7.4; `k ∈ {2, 3}`). -/
noncomputable def Pk (k : ℕ) (Ek ρ W : ℝ) : ℝ :=
  Ek + 2 * k * ρ ^ 2 * Real.sqrt (dfac k * W ^ (2 * k - 1) * (1 - W)) +
    ∑ j ∈ Finset.Icc 2 (2 * k),
      ((2 * k).choose j : ℝ) * (Ek ^ ((1 : ℝ) / (2 * k))) ^ (2 * k - j) *
        ((2 * k - 1) * ρ * Real.sqrt (1 - W)) ^ j

/-- The bulk function `G(a, W)` of (M) Sec. 7.5 at `ρ_* = 1/4`, with the series tail `τ₃` replaced by its
rational upper bound `tauU` (as in `small_noise.py`):
`G = c₁(1-ρ_*²)(1-W) + Σ_{k=2,3} c_k ρ_*^{2k-2} min{0, 1-P_k} - tauU ρ_*⁴ P₃`. -/
noncomputable def Gbulk (a W : ℝ) : ℝ :=
  (c1 : ℝ) * (1 - (1 / 4 : ℝ) ^ 2) * (1 - W) +
    (c2 : ℝ) * (1 / 4 : ℝ) ^ 2 * min 0 (1 - Pk 2 (E2 a W) (1 / 4) W) +
    (c3 : ℝ) * (1 / 4 : ℝ) ^ 4 * min 0 (1 - Pk 3 (E3 a W) (1 / 4) W) -
    (tauU : ℝ) * (1 / 4 : ℝ) ^ 4 * Pk 3 (E3 a W) (1 / 4) W

/-- The feasible domain `𝒟` of (M) Sec. 7.5 as used by `small_noise.py` (with `c' = 1435/10000 < c_⋆` in the
FKN-type constraint and the low-influence cap in the form produced by (M) Lemma 7.5's proof). -/
def Dbulk : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 9 / 10 ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ 1 ∧
    p.2 ≤ 1 - p.1 + p.1 ^ 2 ∧ p.2 ≤ p.1 ^ 2 + Real.sqrt (3 * (1 - p.1) ^ 3) ∧
    (1435 / 10000 : ℝ) * p.2 * (p.2 - p.1 ^ 2) ≤ 1 - p.2 ∧
    (0 < p.2 → 3 * p.1 ^ 2 ≤ p.2 →
      ∃ t ∈ Set.Icc (0 : ℝ) (p.1 ^ 2 / p.2), Real.sqrt p.2 ≤ Kpoly (p.1 ^ 2 / p.2) t / NH)}

end QStab

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Exact rational arithmetic over `Nat`: real-number semantics and soundness (toolkit)

`NQ.val`, `ZP.val` and the `val` lemmas of the operations of `QStab.Cert.NatRatCore`, and the soundness of the
validated upper roots: `x < ru(x, k)^k`, hence `√y ≤ ru(x, 2)` and `y^{1/k} ≤ ru(x, k)` for `0 ≤ y ≤ x`.
-/

set_option autoImplicit false

namespace QStab.Cert

namespace NQ

/-- The real value `n / d`. -/
noncomputable def val (x : NQ) : ℝ := (x.n : ℝ) / (x.d : ℝ)

lemma d_pos (x : NQ) : (0 : ℝ) < x.d := by exact_mod_cast x.hd

lemma d_ne (x : NQ) : (x.d : ℝ) ≠ 0 := (d_pos x).ne'

lemma val_nonneg (x : NQ) : 0 ≤ x.val := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

@[simp] lemma val_ofNat (k : Nat) : (ofNat k).val = k := by simp [val, ofNat]

@[simp] lemma val_mk (a b : Nat) (h : 0 < b) : (⟨a, b, h⟩ : NQ).val = (a : ℝ) / b := rfl

@[simp] lemma val_add (x y : NQ) : (add x y).val = x.val + y.val := by
  have := x.d_ne; have := y.d_ne
  simp only [val, add, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
  field_simp

@[simp] lemma val_mul (x y : NQ) : (mul x y).val = x.val * y.val := by
  simp only [val, mul, Nat.mul_eq, Nat.cast_mul]
  rw [mul_div_mul_comm]

@[simp] lemma val_pow (x : NQ) (k : Nat) : (pow x k).val = x.val ^ k := by
  simp only [val, pow, Nat.pow_eq, Nat.cast_pow, div_pow]

@[simp] lemma val_half (x : NQ) : (half x).val = x.val / 2 := by
  simp only [val, half, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_comm, div_div]

lemma val_tsub (x y : NQ) : (tsub x y).val = Max.max 0 (x.val - y.val) := by
  have hx := x.d_pos; have hy := y.d_pos
  simp only [val, tsub, Nat.sub_eq, Nat.mul_eq]
  rcases le_total (y.n * x.d) (x.n * y.d) with h | h
  · rw [Nat.cast_sub h, max_eq_right]
    · push_cast; field_simp
    · rw [sub_nonneg, div_le_div_iff₀ hy hx]; exact_mod_cast h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_left]
    · simp
    · rw [sub_nonpos, div_le_div_iff₀ hx hy]; exact_mod_cast h

lemma val_tsub_of_le {x y : NQ} (h : y.val ≤ x.val) : (tsub x y).val = x.val - y.val := by
  rw [val_tsub, max_eq_right (sub_nonneg.2 h)]

lemma le_val_tsub (x y : NQ) : x.val - y.val ≤ (tsub x y).val := by
  rw [val_tsub]; exact le_max_right _ _

lemma ble_iff (x y : NQ) : ble x y = true ↔ x.val ≤ y.val := by
  simp only [ble, Nat.ble_eq, Nat.mul_eq, val]
  rw [div_le_div_iff₀ x.d_pos y.d_pos]
  exact_mod_cast Iff.rfl

lemma blt_iff (x y : NQ) : blt x y = true ↔ x.val < y.val := by
  simp only [blt, Nat.blt_eq, Nat.mul_eq, val]
  rw [div_lt_div_iff₀ x.d_pos y.d_pos]
  exact_mod_cast Iff.rfl

@[simp] lemma val_max (x y : NQ) : (max x y).val = Max.max x.val y.val := by
  unfold max
  cases h : ble x y
  · rw [Bool.cond_false, max_eq_left]
    have := (ble_iff x y).not.1 (by simp [h])
    exact (lt_of_not_ge this).le
  · rw [Bool.cond_true, max_eq_right ((ble_iff x y).1 h)]

@[simp] lemma val_min (x y : NQ) : (min x y).val = Min.min x.val y.val := by
  unfold min
  cases h : ble x y
  · rw [Bool.cond_false, min_eq_right]
    have := (ble_iff x y).not.1 (by simp [h])
    exact (lt_of_not_ge this).le
  · rw [Bool.cond_true, min_eq_left ((ble_iff x y).1 h)]

@[simp] lemma val_norm (x : NQ) : (norm x).val = x.val := by
  have hg : 0 < Nat.gcd x.n x.d := Nat.gcd_pos_of_pos_right _ x.hd
  have hg' : ((Nat.gcd x.n x.d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  simp only [val, norm]
  change ((x.n / Nat.gcd x.n x.d : ℕ) : ℝ) / ((x.d / Nat.gcd x.n x.d : ℕ) : ℝ) = _
  rw [Nat.cast_div (Nat.gcd_dvd_left _ _) hg', Nat.cast_div (Nat.gcd_dvd_right _ _) hg']
  have := x.d_ne
  field_simp

end NQ

namespace ZP

/-- The real value `p - n`. -/
noncomputable def val (z : ZP) : ℝ := (z.p : ℝ) - z.n

@[simp] lemma val_mk (a b : Nat) : (⟨a, b⟩ : ZP).val = (a : ℝ) - b := rfl

@[simp] lemma val_add (x y : ZP) : (add x y).val = x.val + y.val := by
  simp only [val, add, Nat.add_eq, Nat.cast_add]; ring

@[simp] lemma val_neg (x : ZP) : (neg x).val = -x.val := by
  simp only [val, neg]; ring

@[simp] lemma val_mulNat (x : ZP) (c : Nat) : (mulNat x c).val = x.val * c := by
  simp only [val, mulNat, Nat.mul_eq, Nat.cast_mul]; ring

lemma leNat_iff (x : ZP) (T : Nat) : leNat x T = true ↔ x.val ≤ T := by
  simp only [leNat, Nat.ble_eq, Nat.add_eq, val]
  constructor
  · intro h
    have : (x.p : ℝ) ≤ T + x.n := by exact_mod_cast h
    linarith
  · intro h
    have : (x.p : ℝ) ≤ T + x.n := by linarith
    exact_mod_cast this

end ZP

lemma ruOfT_spec (k t : Nat) (hk : 0 < k) : t < ruOfT k t ^ k := by
  unfold ruOfT
  simp only [Nat.add_eq, Nat.pow_eq]
  cases h : Nat.blt t ((iroot k t + 1) ^ k)
  · rw [Bool.cond_false]
    calc t < t + 1 := Nat.lt_succ_self t
      _ ≤ (t + 1) ^ k := Nat.le_self_pow hk.ne' _
  · rw [Bool.cond_true]
    simpa using h

lemma ruNum_spec (k : Nat) (hk : 0 < k) (x : NQ) :
    x.n * 2 ^ (40 * k) < ruNum k x ^ k * x.d := by
  have h1 : x.n * 2 ^ (40 * k) / x.d < ruNum k x ^ k := ruOfT_spec k _ hk
  calc x.n * 2 ^ (40 * k) < x.d * (x.n * 2 ^ (40 * k) / x.d + 1) := Nat.lt_mul_div_succ _ x.hd
    _ ≤ x.d * ruNum k x ^ k := Nat.mul_le_mul_left _ h1
    _ = ruNum k x ^ k * x.d := Nat.mul_comm _ _

/-- `x < ru(x, k)^k`. -/
lemma ru_spec (k : Nat) (hk : 0 < k) (x : NQ) : x.val < (ru k x).val ^ k := by
  have h := ruNum_spec k hk x
  have hd := x.d_pos
  simp only [NQ.val, ru, Nat.pow_eq, Nat.cast_pow, Nat.cast_ofNat, div_pow]
  rw [div_lt_div_iff₀ hd (by positivity), ← pow_mul]
  exact_mod_cast h

lemma ru_nonneg (k : Nat) (x : NQ) : 0 ≤ (ru k x).val := NQ.val_nonneg _

/-- `√y ≤ ru(x, 2)` whenever `y ≤ x`. -/
lemma sqrt_le_ru {y : ℝ} (x : NQ) (h : y ≤ x.val) : Real.sqrt y ≤ (ru 2 x).val := by
  have h2 := (ru_spec 2 (by norm_num) x).le
  calc Real.sqrt y ≤ Real.sqrt ((ru 2 x).val ^ 2) := Real.sqrt_le_sqrt (h.trans h2)
    _ = (ru 2 x).val := Real.sqrt_sq (ru_nonneg _ _)

/-- `y^{1/k} ≤ ru(x, k)` whenever `0 ≤ y ≤ x`. -/
lemma rpow_le_ru {y : ℝ} (k : Nat) (hk : 0 < k) (x : NQ) (hy : 0 ≤ y) (h : y ≤ x.val) :
    y ^ ((1 : ℝ) / k) ≤ (ru k x).val := by
  have h2 := (ru_spec k hk x).le
  have hr := ru_nonneg k x
  calc y ^ ((1 : ℝ) / k) ≤ ((ru k x).val ^ k) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow hy (h.trans h2) (by positivity)
    _ = (ru k x).val := by rw [one_div, Real.pow_rpow_inv_natCast hr hk.ne']

end QStab.Cert

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# The bulk certificate: the checker (computable part)

A faithful transcription of `refs/check/programs/small_noise.py` into exact `Nat`-based rational arithmetic
(`QStab.Cert.NQ`), run on the stored bisection tree by `QStab.Cert.BTree.check` (Lean core only, no Mathlib):

* `clip`: `w₀ := max(w₀, a₀²)`, `w₁ := min(w₁, caps(a₀, a₁))` with `caps` the minimum of `1`, the two convex
  caps `max_{a ∈ {a₀,a₁}} (1 - a + a²)`, `max_{a ∈ {a₀,a₁}} (a² + ru(3(1-a)³))`, and the positive root
  `(-(1 - c'a₁²) + ru((1 - c'a₁²)² + 4c'))/(2c')` (`c' = 1435/10000`);
* `splitBox`: bisect the longer side (`a₁ - a₀ ≥ w₁ - w₀` splits `a`);
* `leafOK`: the box is empty (`w₁ < w₀`), or `glow > 0` (`glowOK`), or it is excluded by the low-influence cap
  (`exclOK`: `w₀ > 0`, `3a₁² ≤ w₀`, `w₀ > kup(a₁²/w₀)²`).

`ru(x, k)` is the validated `2^{-40}`-grid upper root `QStab.Cert.ru`. Truncated subtraction `NQ.tsub` stands for
Python's exact subtraction; it agrees with it wherever the Python program does not fail an assertion, and it is
also what the soundness proofs need (`max 0 (x - y) ≥ x - y`).

`kupOK` evaluates the Bernstein coefficients of `K_β(t)` on the 64 intervals `[βj/64, β(j+1)/64]` exactly, as
integers: with `β = p/q` (reduced), `D = 64³q⁴` and `F(x) = D·K_β(βx/64) = k₀ + k₁x + k₂x² + k₃x³`, the scaled
Bernstein coefficients on `[j, j+1]` are `3F(j)`, `3F(j) + F'(j)`, `3F(j+1) - F'(j+1)`, `3F(j+1)` (the same
rational numbers as `kup` computes, times `3D`). The checker compares all of them with a threshold `T` and also
checks the power guard `T² · den(w₀) < (3 D N_H)² · num(w₀)`; when both pass, `w₀ > (max(0, max v)/N_H)²`, i.e.
`kup(β)/N_H < √w₀` on `[0, β]` (`kupTestT_sound`). This is a sufficient exclusion test. `T = kupT …` is an
unchecked candidate (intended: the largest natural number satisfying the power guard, for which the test would
also be necessary), computed by the fuel-limited Newton iteration `iroot 2`, which may overshoot; only the power
guard is validated, and that is all soundness uses.
-/

set_option autoImplicit false

namespace QStab.Cert.Bulk

open QStab.Cert

/-- A box `[a₀, a₁] × [w₀, w₁]`. -/
structure Box where
  /-- lower `a` -/
  a0 : NQ
  /-- upper `a` -/
  a1 : NQ
  /-- lower `W` -/
  w0 : NQ
  /-- upper `W` -/
  w1 : NQ

/-! ## Constants -/

/-- `1`. -/
def one : NQ := NQ.ofNat 1

/-- `c' = 1435/10000`. -/
def cst : NQ := ⟨1435, 10000, by decide⟩

/-- `1/(2c') = 10000/2870`. -/
def inv2c : NQ := ⟨10000, 2870, by decide⟩

/-- `c₁(1 - ρ²) = (1/8)(15/16) = 15/128` (`ρ = 1/4`). -/
def gainC : NQ := ⟨15, 128, by decide⟩

/-- `c₂ρ² = (5/128)(1/16) = 5/2048`. -/
def lossC2 : NQ := ⟨5, 2048, by decide⟩

/-- `c₃ρ⁴ = (21/1024)(1/256) = 21/262144`. -/
def lossC3 : NQ := ⟨21, 262144, by decide⟩

/-- `τρ⁴` with `τ = tauU = 1 - 7071067/10⁷ - c₁ - c₂ - c₃ = 8665839/80000000`. -/
def tauC : NQ := ⟨8665839, 20480000000, by decide⟩

/-! ## Clipping and splitting -/

/-- The convex cap `1 - a + a²`. -/
def cap1Q (a : NQ) : NQ := NQ.tsub (NQ.add one (NQ.mul a a)) a

/-- The convex cap `a² + ru(3(1-a)³)`. -/
def convCap (a : NQ) : NQ :=
  NQ.add (NQ.mul a a) (ru 2 (NQ.mul (NQ.ofNat 3) (NQ.pow (NQ.tsub one a) 3)))

/-- `1 - c'a₁²` (truncated at `0`). -/
def rootB (a1 : NQ) : NQ := NQ.tsub one (NQ.mul cst (NQ.mul a1 a1))

/-- The positive-root cap `(-B + ru(B² + 4c'))/(2c')`, `B = 1 - c'a₁²`. -/
def rootCap (a1 : NQ) : NQ :=
  NQ.mul (NQ.tsub (ru 2 (NQ.add (NQ.mul (rootB a1) (rootB a1)) (NQ.mul (NQ.ofNat 4) cst))) (rootB a1)) inv2c

/-- `caps(a₀, a₁)` of `small_noise.py`. -/
def capsQ (a0 a1 : NQ) : NQ :=
  NQ.min one (NQ.min (NQ.max (cap1Q a0) (cap1Q a1)) (NQ.min (NQ.max (convCap a0) (convCap a1)) (rootCap a1)))

/-- Clip a box: `w₀ := max(w₀, a₀²)`, `w₁ := min(w₁, caps(a₀, a₁))` (reduced fractions). -/
def clip (b : Box) : Box :=
  ⟨b.a0, b.a1, NQ.norm (NQ.max b.w0 (NQ.mul b.a0 b.a0)), NQ.norm (NQ.min b.w1 (capsQ b.a0 b.a1))⟩

/-- Bisect the longer side (`a₁ - a₀ ≥ w₁ - w₀` splits `a`), as `small_noise.py`. -/
def splitBox (b : Box) : Box × Box :=
  cond (NQ.ble (NQ.tsub b.w1 b.w0) (NQ.tsub b.a1 b.a0))
    (let m := NQ.norm (NQ.half (NQ.add b.a0 b.a1))
     (⟨b.a0, m, b.w0, b.w1⟩, ⟨m, b.a1, b.w0, b.w1⟩))
    (let m := NQ.norm (NQ.half (NQ.add b.w0 b.w1))
     (⟨b.a0, b.a1, b.w0, m⟩, ⟨b.a0, b.a1, m, b.w1⟩))

/-! ## The monotone lower bound `glow` -/

/-- `E₂(a₀, w₁) = 3w₁² - 2a₀⁴` (truncated at `0`). -/
def E2Q (a0 w1 : NQ) : NQ :=
  NQ.tsub (NQ.mul (NQ.ofNat 3) (NQ.pow w1 2)) (NQ.mul (NQ.ofNat 2) (NQ.pow a0 4))

/-- `E₃(a₀, w₁) = 15w₁³ - 30w₁a₀⁴ + 16a₀⁶` (truncated at `0`). -/
def E3Q (a0 w1 : NQ) : NQ :=
  NQ.tsub (NQ.add (NQ.mul (NQ.ofNat 15) (NQ.pow w1 3)) (NQ.mul (NQ.ofNat 16) (NQ.pow a0 6)))
    (NQ.mul (NQ.ofNat 30) (NQ.mul w1 (NQ.pow a0 4)))

/-- `ru(1 - w₀)`, an upper bound for `√(1 - W)`. -/
def sQ (w0 : NQ) : NQ := ru 2 (NQ.tsub one w0)

/-- `ru(15 w₁³ (1 - w₀))`, an upper bound for `√(5!! W³ (1 - W))`. -/
def S2Q (w0 w1 : NQ) : NQ := ru 2 (NQ.mul (NQ.mul (NQ.ofNat 15) (NQ.pow w1 3)) (NQ.tsub one w0))

/-- `ru(945 w₁⁵ (1 - w₀))`, an upper bound for `√(9!! W⁵ (1 - W))`. -/
def S3Q (w0 w1 : NQ) : NQ := ru 2 (NQ.mul (NQ.mul (NQ.ofNat 945) (NQ.pow w1 5)) (NQ.tsub one w0))

/-- `Σ_{j=2}^{4} C(4,j) ℓ^{4-j} r^j`. -/
def sum4Q (ell r : NQ) : NQ :=
  NQ.add (NQ.add (NQ.mul (NQ.ofNat 6) (NQ.mul (NQ.pow ell 2) (NQ.pow r 2)))
    (NQ.mul (NQ.ofNat 4) (NQ.mul ell (NQ.pow r 3)))) (NQ.pow r 4)

/-- `Σ_{j=2}^{6} C(6,j) ℓ^{6-j} r^j`. -/
def sum6Q (ell r : NQ) : NQ :=
  NQ.add (NQ.add (NQ.add (NQ.add
    (NQ.mul (NQ.ofNat 15) (NQ.mul (NQ.pow ell 4) (NQ.pow r 2)))
    (NQ.mul (NQ.ofNat 20) (NQ.mul (NQ.pow ell 3) (NQ.pow r 3))))
    (NQ.mul (NQ.ofNat 15) (NQ.mul (NQ.pow ell 2) (NQ.pow r 4))))
    (NQ.mul (NQ.ofNat 6) (NQ.mul ell (NQ.pow r 5)))) (NQ.pow r 6)

/-- The upper bound for `P₂`: `E + 4ρ² ru(15 w₁³ (1-w₀)) + Σ_{j=2}^{4} C(4,j) ℓ^{4-j} r^j` with
`E = E₂(a₀, w₁)`, `ℓ = ru(E, 4)`, `r = 3ρ ru(1-w₀)`. -/
def P2Q (a0 w0 w1 : NQ) : NQ :=
  NQ.add (NQ.add (E2Q a0 w1) (NQ.mul ⟨1, 4, by decide⟩ (S2Q w0 w1)))
    (sum4Q (ru 4 (E2Q a0 w1)) (NQ.mul ⟨3, 4, by decide⟩ (sQ w0)))

/-- The upper bound for `P₃`: `E + 6ρ² ru(945 w₁⁵ (1-w₀)) + Σ_{j=2}^{6} C(6,j) ℓ^{6-j} r^j` with
`E = E₃(a₀, w₁)`, `ℓ = ru(E, 6)`, `r = 5ρ ru(1-w₀)`. -/
def P3Q (a0 w0 w1 : NQ) : NQ :=
  NQ.add (NQ.add (E3Q a0 w1) (NQ.mul ⟨3, 8, by decide⟩ (S3Q w0 w1)))
    (sum6Q (ru 6 (E3Q a0 w1)) (NQ.mul ⟨5, 4, by decide⟩ (sQ w0)))

/-- The gain `c₁(1-ρ²)(1-w₁)`. -/
def gainQ (b : Box) : NQ := NQ.mul gainC (NQ.tsub one b.w1)

/-- The losses `c₂ρ² max(0, P₂-1) + c₃ρ⁴ max(0, P₃-1) + τρ⁴ P₃`. -/
def lossQ (b : Box) : NQ :=
  NQ.add (NQ.add (NQ.mul lossC2 (NQ.tsub (P2Q b.a0 b.w0 b.w1) one))
    (NQ.mul lossC3 (NQ.tsub (P3Q b.a0 b.w0 b.w1) one))) (NQ.mul tauC (P3Q b.a0 b.w0 b.w1))

/-- `glow(a₀, a₁, w₀, w₁) > 0`, i.e. loss < gain. -/
def glowOK (b : Box) : Bool := NQ.blt (lossQ b) (gainQ b)

/-! ## The low-influence exclusion -/

/-- The checks at the grid point `g` (`F` and `F'` by Horner): `3F(g) ≤ T`, `3F(g) + F'(g) ≤ T` if `g ≠ 64`,
`3F(g) - F'(g) ≤ T` if `g ≠ 0`. -/
def kupAt (k0 k1 k2 k3 : ZP) (T g : Nat) : Bool :=
  let F := ZP.add (ZP.mulNat (ZP.add (ZP.mulNat (ZP.add (ZP.mulNat k3 g) k2) g) k1) g) k0
  let F' := ZP.add (ZP.mulNat (ZP.add (ZP.mulNat (ZP.mulNat k3 3) g) (ZP.mulNat k2 2)) g) k1
  let F3 := ZP.mulNat F 3
  ZP.leNat F3 T && (Nat.beq g 64 || ZP.leNat (ZP.add F3 F') T) &&
    (Nat.beq g 0 || ZP.leNat (ZP.add F3 (ZP.neg F')) T)

/-- `kupAt` at `g = G, G-1, …, 0`. -/
def kupLoop (k0 k1 k2 k3 : ZP) (T : Nat) : Nat → Bool
  | 0 => kupAt k0 k1 k2 k3 T 0
  | g + 1 => kupAt k0 k1 k2 k3 T (g + 1) && kupLoop k0 k1 k2 k3 T g

/-- `k₀ = 64³q⁴e₀` of `F(x) = 64³q⁴ K_{p/q}(px/(64q)) = k₀ + k₁x + k₂x² + k₃x³`, with
`e = (e₀, …, e₆)` of (M) Sec. 7.4 (`e₁, e₄, e₅ < 0`). -/
def kupK0 (q : Nat) : ZP := ⟨Nat.mul (Nat.mul 262144 (Nat.pow q 4)) 3487476486, 0⟩

/-- `k₁ = 64²q²p(e₁q + e₃p)`. -/
def kupK1 (p q : Nat) : ZP :=
  ZP.mulNat ⟨Nat.mul 1459014320 p, Nat.mul 214438410 q⟩ (Nat.mul (Nat.mul 4096 (Nat.pow q 2)) p)

/-- `k₂ = 64qp²(e₂q + e₄p)`. -/
def kupK2 (p q : Nat) : ZP :=
  ZP.mulNat ⟨Nat.mul 1507452800 q, Nat.mul 4285317120 p⟩ (Nat.mul (Nat.mul 64 q) (Nat.pow p 2))

/-- `k₃ = p³(e₅q + e₆p)`. -/
def kupK3 (p q : Nat) : ZP :=
  ZP.mulNat ⟨Nat.mul 5060755456 p, Nat.mul 2928765440 q⟩ (Nat.pow p 3)

/-- `X = (3 · 64³q⁴ · N_H)² · num(w₀)`. -/
def kupX (q : Nat) (w0 : NQ) : Nat :=
  Nat.mul (Nat.pow (Nat.mul (Nat.mul 3 (Nat.mul 262144 (Nat.pow q 4))) 4042912500) 2) w0.n

/-- The threshold `T`, intended to be the largest natural number with `T² · d < X`. It is computed with the
unchecked Newton candidate `iroot`, so maximality is not guaranteed; `kupTestT` validates `T² · d < X`, which is
all that soundness (`kupTestT_sound`) uses. -/
def kupT (X d : Nat) : Nat := iroot 2 (Nat.sub (Nat.div (Nat.sub (Nat.add X d) 1) d) 1)

/-- The exclusion test for `β = p/q` with a given threshold `T`. -/
def kupTestT (p q : Nat) (w0 : NQ) (T : Nat) : Bool :=
  Nat.blt (Nat.mul (Nat.mul T T) w0.d) (kupX q w0) &&
    kupLoop (kupK0 q) (kupK1 p q) (kupK2 p q) (kupK3 p q) T 64

/-- The exclusion test for `β = p/q`. -/
def kupTest (p q : Nat) (w0 : NQ) : Bool := kupTestT p q w0 (kupT (kupX q w0) w0.d)

/-- `β = a₁²/w₀ = p/q`, reduced. -/
def kupPQ (a1 w0 : NQ) : Nat × Nat :=
  let p0 := Nat.mul (Nat.mul a1.n a1.n) w0.d
  let q0 := Nat.mul (Nat.mul a1.d a1.d) w0.n
  (Nat.div p0 (Nat.gcd p0 q0), Nat.div q0 (Nat.gcd p0 q0))

/-- `w₀ > kup(a₁²/w₀)²` in integer form (see the module docstring). -/
def kupOK (a1 w0 : NQ) : Bool := kupTest (kupPQ a1 w0).1 (kupPQ a1 w0).2 w0

/-- The exclusion test of `small_noise.py`: `w₀ > 0`, `3a₁² ≤ w₀` and `w₀ > kup(a₁²/w₀)²`. -/
def exclOK (b : Box) : Bool :=
  Nat.blt 0 b.w0.n && NQ.ble (NQ.mul (NQ.ofNat 3) (NQ.mul b.a1 b.a1)) b.w0 && kupOK b.a1 b.w0

/-! ## The leaf test and the root box -/

/-- A (clipped) box is settled if it is empty, `glow > 0` on it, or it is excluded. -/
def leafOK (b : Box) : Bool := NQ.blt b.w1 b.w0 || glowOK b || exclOK b

/-- The initial box `[0, 9/10] × [0, 1]`. -/
def rootBox : Box := ⟨NQ.ofNat 0, ⟨9, 10, by decide⟩, NQ.ofNat 0, NQ.ofNat 1⟩

/-- The checker on a stored tree. -/
def bulkCheck (t : BTree) : Bool := BTree.check clip splitBox leafOK t rootBox

end QStab.Cert.Bulk

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Cert.Jet`: Compositional Univariate Normalized Taylor Jets (Orders 2 and 4)

Pure Lean 4 core (`YuHalf.Cert.Ball96` only — zero Mathlib imports).

A normalized Taylor jet represents `[f(x), f'(x), f''(x)/2!, ..., f^(K)(x)/K!]`:
* `Jet2`: order `K = 2` (`(c0, c1, c2)`), used for `G_jet`, `psi_jet`, and order-1 monotonicity checks.
* `Jet4`: order `K = 4` (`(c0, c1, c2, c3, c4)`), used for `G_taylor(..., order=4)` in Check 2 Region 4a.

All operations (`const`, `var`, `add`, `neg`, `sub`, `scale`, `mul`, `div`, `sqrt`) match `tj_mul`, `tj_div`,
and `tj_sqrt` in `refs/adel_090_1_gm/cert_yu_gm_arb.py` (lines 209–242) verbatim. Their soundness against
`ContDiffAt ℝ K` and `iteratedDeriv k f x / k!` is proved once in `YuHalf/Cert/JetSound.lean`.
-/

namespace YuHalf.Cert

/-! ## Order-2 Normalized Taylor Jets `[f, f', f''/2]` -/

structure Jet2 where
  c0 : B
  c1 : B
  c2 : B
  deriving Repr, DecidableEq

namespace Jet2

def ok (a : Jet2) : Bool :=
  band a.c0.ok (band a.c1.ok a.c2.ok)

def const (c : B) : Jet2 :=
  ⟨c, B.zero, B.zero⟩

/-- Identity variable `t ↦ x + t` at `t = 0`, i.e. `[x, 1, 0]`. -/
def var (x : B) : Jet2 :=
  ⟨x, B.one, B.zero⟩

def add (a b : Jet2) : Jet2 :=
  ⟨B.add a.c0 b.c0, B.add a.c1 b.c1, B.add a.c2 b.c2⟩

def neg (a : Jet2) : Jet2 :=
  ⟨B.neg a.c0, B.neg a.c1, B.neg a.c2⟩

def sub (a b : Jet2) : Jet2 :=
  ⟨B.sub a.c0 b.c0, B.sub a.c1 b.c1, B.sub a.c2 b.c2⟩

def scale (s : B) (a : Jet2) : Jet2 :=
  ⟨B.mul s a.c0, B.mul s a.c1, B.mul s a.c2⟩

def addConst (s : B) (a : Jet2) : Jet2 :=
  ⟨B.add s a.c0, a.c1, a.c2⟩

def mul (a b : Jet2) : Jet2 :=
  ⟨B.mul a.c0 b.c0,
    B.add (B.mul a.c0 b.c1) (B.mul a.c1 b.c0),
    B.add (B.add (B.mul a.c0 b.c2) (B.mul a.c1 b.c1)) (B.mul a.c2 b.c0)⟩

def div (a b : Jet2) : Jet2 :=
  let q0 := B.div a.c0 b.c0
  let q1 := B.div (B.sub a.c1 (B.mul q0 b.c1)) b.c0
  let q2 := B.div (B.sub (B.sub a.c2 (B.mul q0 b.c2)) (B.mul q1 b.c1)) b.c0
  ⟨q0, q1, q2⟩

def sqrt (a : Jet2) : Jet2 :=
  let s0 := B.sqrt a.c0
  let two_s0 := B.mul B.two s0
  let s1 := B.div a.c1 two_s0
  let s2 := B.div (B.sub a.c2 (B.mul s1 s1)) two_s0
  ⟨s0, s1, s2⟩

end Jet2

/-! ## Order-4 Normalized Taylor Jets `[f, f', f''/2!, f'''/3!, f''''/4!]` -/

structure Jet4 where
  c0 : B
  c1 : B
  c2 : B
  c3 : B
  c4 : B
  deriving Repr, DecidableEq

namespace Jet4

def ok (a : Jet4) : Bool :=
  band a.c0.ok (band a.c1.ok (band a.c2.ok (band a.c3.ok a.c4.ok)))

def const (c : B) : Jet4 :=
  ⟨c, B.zero, B.zero, B.zero, B.zero⟩

/-- Identity variable `t ↦ x + t` at `t = 0`, i.e. `[x, 1, 0, 0, 0]`. -/
def var (x : B) : Jet4 :=
  ⟨x, B.one, B.zero, B.zero, B.zero⟩

def add (a b : Jet4) : Jet4 :=
  ⟨B.add a.c0 b.c0, B.add a.c1 b.c1, B.add a.c2 b.c2, B.add a.c3 b.c3, B.add a.c4 b.c4⟩

def neg (a : Jet4) : Jet4 :=
  ⟨B.neg a.c0, B.neg a.c1, B.neg a.c2, B.neg a.c3, B.neg a.c4⟩

def sub (a b : Jet4) : Jet4 :=
  ⟨B.sub a.c0 b.c0, B.sub a.c1 b.c1, B.sub a.c2 b.c2, B.sub a.c3 b.c3, B.sub a.c4 b.c4⟩

def scale (s : B) (a : Jet4) : Jet4 :=
  ⟨B.mul s a.c0, B.mul s a.c1, B.mul s a.c2, B.mul s a.c3, B.mul s a.c4⟩

def addConst (s : B) (a : Jet4) : Jet4 :=
  ⟨B.add s a.c0, a.c1, a.c2, a.c3, a.c4⟩

def mul (a b : Jet4) : Jet4 :=
  let m0 := B.mul a.c0 b.c0
  let m1 := B.add (B.mul a.c0 b.c1) (B.mul a.c1 b.c0)
  let m2 := B.add (B.add (B.mul a.c0 b.c2) (B.mul a.c1 b.c1)) (B.mul a.c2 b.c0)
  let m3 := B.add (B.add (B.add (B.mul a.c0 b.c3) (B.mul a.c1 b.c2)) (B.mul a.c2 b.c1)) (B.mul a.c3 b.c0)
  let m4 := B.add
    (B.add (B.add (B.add (B.mul a.c0 b.c4) (B.mul a.c1 b.c3)) (B.mul a.c2 b.c2)) (B.mul a.c3 b.c1))
    (B.mul a.c4 b.c0)
  ⟨m0, m1, m2, m3, m4⟩

def div (a b : Jet4) : Jet4 :=
  let q0 := B.div a.c0 b.c0
  let q1 := B.div (B.sub a.c1 (B.mul q0 b.c1)) b.c0
  let q2 := B.div (B.sub (B.sub a.c2 (B.mul q0 b.c2)) (B.mul q1 b.c1)) b.c0
  let q3 := B.div
    (B.sub (B.sub (B.sub a.c3 (B.mul q0 b.c3)) (B.mul q1 b.c2)) (B.mul q2 b.c1))
    b.c0
  let q4 := B.div
    (B.sub (B.sub (B.sub (B.sub a.c4 (B.mul q0 b.c4)) (B.mul q1 b.c3)) (B.mul q2 b.c2)) (B.mul q3 b.c1))
    b.c0
  ⟨q0, q1, q2, q3, q4⟩

def sqrt (a : Jet4) : Jet4 :=
  let s0 := B.sqrt a.c0
  let two_s0 := B.mul B.two s0
  let s1 := B.div a.c1 two_s0
  let s2 := B.div (B.sub a.c2 (B.mul s1 s1)) two_s0
  let s3 := B.div (B.sub (B.sub a.c3 (B.mul s1 s2)) (B.mul s2 s1)) two_s0
  let s4 := B.div
    (B.sub (B.sub (B.sub a.c4 (B.mul s1 s3)) (B.mul s2 s2)) (B.mul s3 s1))
    two_s0
  ⟨s0, s1, s2, s3, s4⟩

end Jet4

end YuHalf.Cert

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Cert.Ball96Sound`: Real Semantics & Soundness of 96-Bit Fixed-Point Ball Arithmetic

Connects the pure-core `YuHalf.Cert.B` arithmetic (`Init` only) to `ℝ`, `Real.sqrt`, and `Real.pi`.

* Midpoint `B.mid a = (a.M - 2^192) / 2^96`, radius `B.rad a = a.R / 2^96`,
  endpoints `B.lbOf a = a.mid - a.rad` and `B.ubOf a = a.mid + a.rad`.
* Raw membership `Bin a x :↔ |x - a.mid| ≤ a.rad` (`↔ a.lbOf ≤ x ∧ x ≤ a.ubOf`).
* Checked membership `Bmem a x :↔ (a.ok = true → Bin a x)`.
-/

namespace YuHalf.Cert

/-! ## Real Semantics -/

/-- Midpoint `m = (M - 2^192) / 2^96`. -/
noncomputable def B.mid (a : B) : ℝ := ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96

/-- Radius `r = R / 2^96`. -/
noncomputable def B.rad (a : B) : ℝ := (a.R : ℝ) / 2 ^ 96

/-- Lower endpoint `m - r`. -/
noncomputable def B.lbOf (a : B) : ℝ := a.mid - a.rad

/-- Upper endpoint `m + r`. -/
noncomputable def B.ubOf (a : B) : ℝ := a.mid + a.rad

/-- Raw membership (without inspecting `a.ok`). -/
def Bin (a : B) (x : ℝ) : Prop := |x - a.mid| ≤ a.rad

/-- Conditional membership (`a.ok = false` imposes no constraint). -/
def Bmem (a : B) (x : ℝ) : Prop := a.ok = true → Bin a x

/-! ## Elementary Bool & Interval Equivalences -/

theorem band_eq_true_iff {x y : Bool} : band x y = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> simp [band]

theorem bor_eq_true_iff {x y : Bool} : bor x y = true ↔ x = true ∨ y = true := by
  cases x <;> cases y <;> simp [bor]

theorem bsel_true {α : Type} (t e : α) : bsel true t e = t := rfl

theorem bsel_false {α : Type} (t e : α) : bsel false t e = e := rfl

theorem Bin_iff_Icc (a : B) (x : ℝ) : Bin a x ↔ a.lbOf ≤ x ∧ x ≤ a.ubOf := by
  unfold Bin B.lbOf B.ubOf
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem Bmem_iff_Icc (a : B) (x : ℝ) :
    Bmem a x ↔ (a.ok = true → a.lbOf ≤ x ∧ x ≤ a.ubOf) := by
  simp only [Bmem, Bin_iff_Icc]

theorem Bmem_of_Bin {a : B} {x : ℝ} (h : Bin a x) : Bmem a x := fun _ => h

theorem Bin_iff_scaled (a : B) (x : ℝ) :
    Bin a x ↔ |x * 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192)| ≤ (a.R : ℝ) := by
  unfold Bin B.mid B.rad
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have e : x * 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192) =
      (x - ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96) * 2 ^ 96 := by field_simp
  rw [e, abs_mul, abs_of_pos hS, le_div_iff₀ hS]

/-! ## Exact & Rational Constants -/

theorem B.zero_exact : B.zero.ok = true ∧ B.zero.lbOf = 0 ∧ B.zero.ubOf = 0 := by
  unfold B.zero B.lbOf B.ubOf B.mid B.rad B.cO
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

theorem Bin_zero : Bin B.zero 0 := by
  rw [Bin_iff_Icc, B.zero_exact.2.1, B.zero_exact.2.2]; exact ⟨le_rfl, le_rfl⟩

theorem Bmem_zero : Bmem B.zero 0 := Bmem_of_Bin Bin_zero

theorem B.one_exact : B.one.ok = true ∧ B.one.lbOf = 1 ∧ B.one.ubOf = 1 := by
  unfold B.one B.lbOf B.ubOf B.mid B.rad B.cO B.cS
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

theorem Bmem_one : Bmem B.one 1 := by
  rw [Bmem_iff_Icc, B.one_exact.2.1, B.one_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.two_exact : B.two.ok = true ∧ B.two.lbOf = 2 ∧ B.two.ubOf = 2 := by
  have hM : B.two.M = 2 ^ 192 + 2 * 2 ^ 96 := rfl
  have hR : B.two.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad
  rw [hM, hR]
  refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> norm_num

theorem Bmem_two : Bmem B.two 2 := by
  rw [Bmem_iff_Icc, B.two_exact.2.1, B.two_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.three_exact : B.three.ok = true ∧ B.three.lbOf = 3 ∧ B.three.ubOf = 3 := by
  unfold B.three B.lbOf B.ubOf B.mid B.rad B.cO B.cS
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

theorem Bmem_three : Bmem B.three 3 := by
  rw [Bmem_iff_Icc, B.three_exact.2.1, B.three_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.four_exact : B.four.ok = true ∧ B.four.lbOf = 4 ∧ B.four.ubOf = 4 := by
  have hM : B.four.M = 2 ^ 192 + 4 * 2 ^ 96 := rfl
  have hR : B.four.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad
  rw [hM, hR]
  refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> norm_num

theorem Bmem_four : Bmem B.four 4 := by
  rw [Bmem_iff_Icc, B.four_exact.2.1, B.four_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.five_exact : B.five.ok = true ∧ B.five.lbOf = 5 ∧ B.five.ubOf = 5 := by
  unfold B.five B.lbOf B.ubOf B.mid B.rad B.cO B.cS
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

theorem Bmem_five : Bmem B.five 5 := by
  rw [Bmem_iff_Icc, B.five_exact.2.1, B.five_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.six_exact : B.six.ok = true ∧ B.six.lbOf = 6 ∧ B.six.ubOf = 6 := by
  unfold B.six B.lbOf B.ubOf B.mid B.rad B.cO B.cS
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

theorem Bmem_six : Bmem B.six 6 := by
  rw [Bmem_iff_Icc, B.six_exact.2.1, B.six_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.eight_exact : B.eight.ok = true ∧ B.eight.lbOf = 8 ∧ B.eight.ubOf = 8 := by
  have hM : B.eight.M = 2 ^ 192 + 8 * 2 ^ 96 := rfl
  have hR : B.eight.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad
  rw [hM, hR]
  refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> norm_num

theorem Bmem_eight : Bmem B.eight 8 := by
  rw [Bmem_iff_Icc, B.eight_exact.2.1, B.eight_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.half_exact : B.half.ok = true ∧ B.half.lbOf = 1 / 2 ∧ B.half.ubOf = 1 / 2 := by
  have hM : B.half.M = 2 ^ 192 + 2 ^ 95 := rfl
  have hR : B.half.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad
  rw [hM, hR]
  refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> norm_num

theorem Bmem_half : Bmem B.half (1 / 2) := by
  rw [Bmem_iff_Icc, B.half_exact.2.1, B.half_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.ofRat_ok (n : Int) (d : Nat) : (B.ofRat n d).ok = true := by
  cases n <;> rfl

private theorem natsub_cast96 (p q : ℕ) :
    ((p - q : ℕ) : ℝ) = (p : ℝ) - q + ((q - p : ℕ) : ℝ) := by
  rcases le_total p q with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring

private theorem cS_cast96 : ((B.cS : ℕ) : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num

private theorem cO_cast96 : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num

private theorem cO2_cast96 : ((B.cO2 : ℕ) : ℝ) = 2 * 2 ^ 192 := by unfold B.cO2; norm_num

private theorem cC_cast96 : ((B.cC : ℕ) : ℝ) = 2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96 := by
  unfold B.cC; norm_num

private theorem shl_cast96 (x n : ℕ) : ((Nat.shiftLeft x n : ℕ) : ℝ) = (x : ℝ) * 2 ^ n := by
  rw [show Nat.shiftLeft x n = x * 2 ^ n from Nat.shiftLeft_eq x n]
  push_cast; ring

private theorem shr_bounds96 (x n : ℕ) :
    ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧
      (x : ℝ) < ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n := by
  rw [show Nat.shiftRight x n = x / 2 ^ n from Nat.shiftRight_eq_div_pow x n]
  have h1 := Nat.div_mul_le_self x (2 ^ n)
  have h2 := Nat.lt_div_mul_add (a := x) (b := 2 ^ n) (by positivity)
  constructor
  · have : (((x / 2 ^ n) * 2 ^ n : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
    push_cast at this; exact this
  · have : (x : ℝ) < (((x / 2 ^ n) * 2 ^ n + 2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith

private theorem div_bounds96 (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) * d ≤ x ∧ (x : ℝ) < ((x / d : ℕ) + 1) * d := by
  have h1 := Nat.div_mul_le_self x d
  have h2 := Nat.lt_div_mul_add (a := x) (b := d) hd
  constructor
  · exact_mod_cast h1
  · have : (x : ℝ) < (((x / d) * d + d : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith

private theorem am_cast96 (a : B) : (B.am a : ℝ) = |(a.M : ℝ) - 2 ^ 192| := by
  unfold B.am
  change ((a.M - B.cO + (B.cO - a.M) : ℕ) : ℝ) = _
  rcases le_total a.M B.cO with h | h
  · have h' : (a.M : ℝ) ≤ 2 ^ 192 := by rw [← cO_cast96]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonpos (by linarith), cO_cast96]
    push_cast; ring
  · have h' : (2 : ℝ) ^ 192 ≤ a.M := by rw [← cO_cast96]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonneg (by linarith), cO_cast96]
    push_cast; ring

private theorem natMin_eq_min (x y : ℕ) : B.natMin x y = min x y := by
  unfold B.natMin
  cases h : Nat.blt x y
  · have hle : y ≤ x := Nat.le_of_not_lt fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h
    exact (min_eq_right hle).symm
  · have hlt : x < y := Eq.mp Nat.blt_eq h
    exact (min_eq_left hlt.le).symm

private theorem natMax_eq_max (x y : ℕ) : B.natMax x y = max x y := by
  unfold B.natMax
  cases h : Nat.blt x y
  · have hle : y ≤ x := Nat.le_of_not_lt fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h
    exact (max_eq_left hle).symm
  · have hlt : x < y := Eq.mp Nat.blt_eq h
    exact (max_eq_right hlt.le).symm

private theorem frac_le_bsel96 {x d q r : ℕ} (hd : 0 < d) (hdm : d * q + r = x) (hr : r < d) :
    |(x : ℝ) / d - q| ≤ ((bsel (Nat.beq r 0) 0 1 : ℕ) : ℝ) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm' : (d : ℝ) * q + r = x := by exact_mod_cast hdm
  have hr' : (r : ℝ) < d := by exact_mod_cast hr
  have e : (x : ℝ) / d - q = (r : ℝ) / d := by
    rw [← hdm']; field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]
  cases hb : Nat.beq r 0
  · rw [show bsel false (0 : ℕ) 1 = 1 from rfl, div_le_iff₀ hdr]; push_cast; linarith
  · have h0 : r = 0 := Nat.eq_of_beq_eq_true hb
    rw [h0]; simp

private theorem Bin_of_M_eq_cO {a : B} (hM : a.M = B.cO) : Bin a 0 := by
  unfold Bin B.mid B.rad
  rw [hM, cO_cast96]
  simp only [sub_self, zero_div, abs_zero]
  positivity

private theorem Bin_ofRat_nat96 (k d : ℕ) : Bin (B.ofRat (Int.ofNat k) d) ((k : ℝ) / d) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : Nat.div (Nat.shiftLeft k 96) 0 = 0 := Nat.div_zero _
    have hM : (B.ofRat (Int.ofNat k) 0).M = B.cO := by
      show Nat.add B.cO (Nat.div (Nat.shiftLeft k 96) 0) = B.cO
      rw [h0]; rfl
    have hv : (k : ℝ) / ((0 : ℕ) : ℝ) = 0 := by rw [Nat.cast_zero, div_zero]
    rw [hv]; exact Bin_of_M_eq_cO hM
  rw [Bin_iff_scaled]
  simp only [B.ofRat]
  have hk : ((Nat.shiftLeft k 96 : ℕ) : ℝ) = (k : ℝ) * 2 ^ 96 := shl_cast96 k 96
  have hdm : d * Nat.div (Nat.shiftLeft k 96) d + Nat.mod (Nat.shiftLeft k 96) d =
      Nat.shiftLeft k 96 := Nat.div_add_mod _ _
  have hmod : Nat.mod (Nat.shiftLeft k 96) d < d := Nat.mod_lt _ hd
  generalize Nat.div (Nat.shiftLeft k 96) d = q at *
  generalize Nat.mod (Nat.shiftLeft k 96) d = r at *
  generalize Nat.shiftLeft k 96 = x at *
  have h := frac_le_bsel96 hd hdm hmod
  simp only [Nat.add_eq]
  push_cast
  rw [cO_cast96]
  have e : (k : ℝ) / d * 2 ^ 96 - (2 ^ 192 + (q : ℝ) - 2 ^ 192) = (x : ℝ) / d - q := by
    rw [hk]; ring
  rw [e]; exact h

private theorem Bin_ofRat_neg96 (k d : ℕ) :
    Bin (B.ofRat (Int.negSucc k) d) (-((k : ℝ) + 1) / d) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : Nat.div (Nat.shiftLeft (Nat.add k 1) 96) 0 = 0 := Nat.div_zero _
    have hM : (B.ofRat (Int.negSucc k) 0).M = B.cO := by
      show Nat.sub B.cO (Nat.div (Nat.shiftLeft (Nat.add k 1) 96) 0) = B.cO
      rw [h0]; rfl
    have hv : -((k : ℝ) + 1) / ((0 : ℕ) : ℝ) = 0 := by rw [Nat.cast_zero, div_zero]
    rw [hv]; exact Bin_of_M_eq_cO hM
  rw [Bin_iff_scaled]
  simp only [B.ofRat]
  have hk : ((Nat.shiftLeft (Nat.add k 1) 96 : ℕ) : ℝ) = ((k : ℝ) + 1) * 2 ^ 96 := by
    rw [shl_cast96]; push_cast; ring
  have hdm : d * Nat.div (Nat.shiftLeft (Nat.add k 1) 96) d +
      Nat.mod (Nat.shiftLeft (Nat.add k 1) 96) d =
      Nat.shiftLeft (Nat.add k 1) 96 := Nat.div_add_mod _ _
  have hmod : Nat.mod (Nat.shiftLeft (Nat.add k 1) 96) d < d := Nat.mod_lt _ hd
  generalize Nat.div (Nat.shiftLeft (Nat.add k 1) 96) d = q at *
  generalize Nat.mod (Nat.shiftLeft (Nat.add k 1) 96) d = r at *
  generalize Nat.shiftLeft (Nat.add k 1) 96 = x at *
  have h := frac_le_bsel96 hd hdm hmod
  simp only [Nat.sub_eq, Nat.add_eq]
  rw [natsub_cast96, cO_cast96]
  push_cast
  have hres : (0 : ℝ) ≤ ((q - B.cO : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : -((k : ℝ) + 1) / d * 2 ^ 96 - (2 ^ 192 - q + ((q - B.cO : ℕ) : ℝ) - 2 ^ 192) =
      -((x : ℝ) / d - q) - ((q - B.cO : ℕ) : ℝ) := by
    rw [hk]; ring
  rw [e]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem Bmem_ofRat (n : Int) (d : Nat) : Bmem (B.ofRat n d) ((n : ℝ) / (d : ℝ)) := by
  intro _
  rcases n with k | k
  · have h := Bin_ofRat_nat96 k d
    have e : ((Int.ofNat k : ℤ) : ℝ) = (k : ℝ) := by simp
    rw [e]; exact h
  · have h := Bin_ofRat_neg96 k d
    have e : ((Int.negSucc k : ℤ) : ℝ) = -((k : ℝ) + 1) := by simp [Int.cast_negSucc]
    rw [e]; exact h

theorem Bmem_ofInt (n : Int) : Bmem (B.ofInt n) (n : ℝ) := by
  simpa [B.ofInt] using Bmem_ofRat n 1

theorem Bmem_ofDyadic (n : Int) (e : Nat) : Bmem (B.ofDyadic n e) ((n : ℝ) / 2 ^ e) := by
  unfold B.ofDyadic
  have hd : ((Nat.shiftLeft 1 e : ℕ) : ℝ) = 2 ^ e := by
    rw [shl_cast96]; ring
  rw [← hd]
  exact Bmem_ofRat n (Nat.shiftLeft 1 e)

/-! ## Interval & Endpoint Constructors (`fromShifted`, `fromNonnegBounds`, `hull`, `midPt`, ...) -/

private theorem Bin_iff_shifted (a : B) (x : ℝ) :
    Bin a x ↔ (a.M : ℝ) - a.R ≤ x * 2 ^ 96 + 2 ^ 192 ∧ x * 2 ^ 96 + 2 ^ 192 ≤ (a.M : ℝ) + a.R := by
  rw [Bin_iff_scaled, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem lbOf_shifted (a : B) : a.lbOf * 2 ^ 96 + 2 ^ 192 = (a.M : ℝ) - a.R := by
  unfold B.lbOf B.mid B.rad; field_simp; ring

private theorem ubOf_shifted (a : B) : a.ubOf * 2 ^ 96 + 2 ^ 192 = (a.M : ℝ) + a.R := by
  unfold B.ubOf B.mid B.rad; field_simp; ring

theorem Bin_fromShifted {loShift hiExact shift : Nat} {x : ℝ} (k : Bool)
    (hlo : (loShift : ℝ) - shift ≤ x * 2 ^ 96 + 2 ^ 192)
    (hhi : x * 2 ^ 96 + 2 ^ 192 ≤ hiExact) :
    Bin (B.fromShifted loShift hiExact shift k) x := by
  rw [Bin_iff_scaled]
  unfold B.fromShifted
  simp only [Nat.add_eq, Nat.sub_eq]
  obtain ⟨m1, m2⟩ := shr_bounds96 (loShift + hiExact - shift) 1
  obtain ⟨r1, r2⟩ := shr_bounds96 (hiExact + shift - loShift) 1
  have hs1 := natsub_cast96 (loShift + hiExact) shift
  have hs2 := natsub_cast96 (hiExact + shift) loShift
  generalize Nat.shiftRight (loShift + hiExact - shift) 1 = M' at m1 m2 ⊢
  generalize Nat.shiftRight (hiExact + shift - loShift) 1 = R' at r1 r2 ⊢
  generalize shift - (loShift + hiExact) = v1 at hs1 ⊢
  generalize loShift - (hiExact + shift) = v2 at hs2 ⊢
  push_cast at hs1 hs2 m1 m2 r1 r2 ⊢
  have hv1 : (0 : ℝ) ≤ v1 := Nat.cast_nonneg _
  have hv2 : (0 : ℝ) ≤ v2 := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

theorem Bin_fromNonnegBounds {lo hi : Nat} {x : ℝ} (k : Bool)
    (hlo : (lo : ℝ) / 2 ^ 96 ≤ x) (hhi : x ≤ (hi : ℝ) / 2 ^ 96) :
    Bin (B.fromNonnegBounds lo hi k) x := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hlo' : (lo : ℝ) ≤ x * 2 ^ 96 := (div_le_iff₀ hS).mp hlo
  have hhi' : x * 2 ^ 96 ≤ (hi : ℝ) := (le_div_iff₀ hS).mp hhi
  rw [Bin_iff_scaled]
  unfold B.fromNonnegBounds
  simp only [Nat.add_eq, Nat.sub_eq, natMax_eq_max]
  generalize Nat.shiftRight (lo + hi + 1) 1 = mid
  have h1 : mid ≤ lo + max (mid - lo) (hi - mid) := by omega
  have h2 : hi ≤ mid + max (mid - lo) (hi - mid) := by omega
  generalize max (mid - lo) (hi - mid) = rad at h1 h2 ⊢
  have h1' : (mid : ℝ) ≤ lo + rad := by exact_mod_cast h1
  have h2' : (hi : ℝ) ≤ mid + rad := by exact_mod_cast h2
  push_cast
  rw [cO_cast96, abs_le]
  constructor <;> linarith

theorem Bmem_hull {a b : B} {x y z : ℝ} (ha : Bmem a x) (hb : Bmem b y)
    (hz : min x y ≤ z ∧ z ≤ max x y) :
    Bmem (B.hull a b) z := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  have hxa := (Bin_iff_shifted a x).mp (ha ha_ok)
  have hyb := (Bin_iff_shifted b y).mp (hb hb_ok)
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.hull B.hullR
  apply Bin_fromShifted
  · simp only [Nat.add_eq, natMin_eq_min, Nat.cast_min, Nat.cast_add]
    rcases le_total (a.M + b.R) (b.M + a.R) with hmin | hmin
    · have hm : min ((a.M : ℝ) + b.R) ((b.M : ℝ) + a.R) = (a.M : ℝ) + b.R :=
        min_eq_left (by exact_mod_cast hmin)
      rw [hm]
      rcases le_total x y with hxy | hxy
      · have hxz : x ≤ z := by have h := hz.1; rwa [min_eq_left hxy] at h
        have : x * 2 ^ 96 ≤ z * 2 ^ 96 := mul_le_mul_of_nonneg_right hxz hS.le
        linarith
      · have hyz : y ≤ z := by have h := hz.1; rwa [min_eq_right hxy] at h
        have : y * 2 ^ 96 ≤ z * 2 ^ 96 := mul_le_mul_of_nonneg_right hyz hS.le
        have hmin' : (a.M : ℝ) + b.R ≤ b.M + a.R := by exact_mod_cast hmin
        linarith
    · have hm : min ((a.M : ℝ) + b.R) ((b.M : ℝ) + a.R) = (b.M : ℝ) + a.R :=
        min_eq_right (by exact_mod_cast hmin)
      rw [hm]
      rcases le_total x y with hxy | hxy
      · have hxz : x ≤ z := by have h := hz.1; rwa [min_eq_left hxy] at h
        have : x * 2 ^ 96 ≤ z * 2 ^ 96 := mul_le_mul_of_nonneg_right hxz hS.le
        have hmin' : (b.M : ℝ) + a.R ≤ a.M + b.R := by exact_mod_cast hmin
        linarith
      · have hyz : y ≤ z := by have h := hz.1; rwa [min_eq_right hxy] at h
        have : y * 2 ^ 96 ≤ z * 2 ^ 96 := mul_le_mul_of_nonneg_right hyz hS.le
        linarith
  · simp only [Nat.add_eq, natMax_eq_max, Nat.cast_max, Nat.cast_add]
    rcases le_total x y with hxy | hxy
    · have hzy : z ≤ y := by have h := hz.2; rwa [max_eq_right hxy] at h
      have : z * 2 ^ 96 ≤ y * 2 ^ 96 := mul_le_mul_of_nonneg_right hzy hS.le
      have hmb : (b.M : ℝ) + b.R ≤ max ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) := le_max_right _ _
      linarith
    · have hzx : z ≤ x := by have h := hz.2; rwa [max_eq_left hxy] at h
      have : z * 2 ^ 96 ≤ x * 2 ^ 96 := mul_le_mul_of_nonneg_right hzx hS.le
      have hma : (a.M : ℝ) + a.R ≤ max ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) := le_max_left _ _
      linarith

theorem Bmem_hull_left {a b : B} {x : ℝ} (ha : Bmem a x) (hb_ok : b.ok = true → ∃ y, Bin b y) :
    Bmem (B.hull a b) x := by
  intro hok
  obtain ⟨_, hbok⟩ := band_eq_true_iff.mp hok
  obtain ⟨y, hy⟩ := hb_ok hbok
  exact Bmem_hull ha (Bmem_of_Bin hy) ⟨min_le_left x y, le_max_left x y⟩ hok

theorem Bmem_hull_Icc {a b : B} {z : ℝ} (hz1 : a.lbOf ≤ z) (hz2 : z ≤ b.ubOf) :
    Bmem (B.hull a b) z := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have h1 : (a.M : ℝ) - a.R ≤ z * 2 ^ 96 + 2 ^ 192 := by
    have := mul_le_mul_of_nonneg_right hz1 hS.le
    linarith [lbOf_shifted a]
  have h2 : z * 2 ^ 96 + 2 ^ 192 ≤ (b.M : ℝ) + b.R := by
    have := mul_le_mul_of_nonneg_right hz2 hS.le
    linarith [ubOf_shifted b]
  refine Bmem_of_Bin ?_
  unfold B.hull B.hullR
  apply Bin_fromShifted
  · simp only [Nat.add_eq, natMin_eq_min, Nat.cast_min, Nat.cast_add]
    have hm : min ((a.M : ℝ) + b.R) ((b.M : ℝ) + a.R) ≤ (a.M : ℝ) + b.R := min_le_left _ _
    linarith
  · simp only [Nat.add_eq, natMax_eq_max, Nat.cast_max, Nat.cast_add]
    have hm : (b.M : ℝ) + b.R ≤ max ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) := le_max_right _ _
    linarith

theorem Bmem_max {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.max a b) (max x y) := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  have hxa := (Bin_iff_shifted a x).mp (ha ha_ok)
  have hyb := (Bin_iff_shifted b y).mp (hb hb_ok)
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.max B.maxR
  apply Bin_fromShifted
  · simp only [Nat.add_eq, natMax_eq_max, Nat.cast_max, Nat.cast_add]
    have hx_le : x * 2 ^ 96 ≤ max x y * 2 ^ 96 :=
      mul_le_mul_of_nonneg_right (le_max_left x y) hS.le
    have hy_le : y * 2 ^ 96 ≤ max x y * 2 ^ 96 :=
      mul_le_mul_of_nonneg_right (le_max_right x y) hS.le
    rcases le_total (a.M + b.R) (b.M + a.R) with hm | hm
    · rw [max_eq_right (by exact_mod_cast hm)]; linarith
    · rw [max_eq_left (by exact_mod_cast hm)]; linarith
  · simp only [Nat.add_eq, natMax_eq_max, Nat.cast_max, Nat.cast_add]
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]
      have hm : (b.M : ℝ) + b.R ≤ max ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) := le_max_right _ _
      linarith
    · rw [max_eq_left hxy]
      have hm : (a.M : ℝ) + a.R ≤ max ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) := le_max_left _ _
      linarith

theorem Bmem_min {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.min a b) (min x y) := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  have hxa := (Bin_iff_shifted a x).mp (ha ha_ok)
  have hyb := (Bin_iff_shifted b y).mp (hb hb_ok)
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.min B.minR
  apply Bin_fromShifted
  · simp only [Nat.add_eq, natMin_eq_min, Nat.cast_min, Nat.cast_add]
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy]
      have hm : min ((a.M : ℝ) + b.R) ((b.M : ℝ) + a.R) ≤ (a.M : ℝ) + b.R := min_le_left _ _
      linarith
    · rw [min_eq_right hxy]
      have hm : min ((a.M : ℝ) + b.R) ((b.M : ℝ) + a.R) ≤ (b.M : ℝ) + a.R := min_le_right _ _
      linarith
  · simp only [Nat.add_eq, natMin_eq_min, Nat.cast_min, Nat.cast_add]
    have hx_ge : min x y * 2 ^ 96 ≤ x * 2 ^ 96 :=
      mul_le_mul_of_nonneg_right (min_le_left x y) hS.le
    have hy_ge : min x y * 2 ^ 96 ≤ y * 2 ^ 96 :=
      mul_le_mul_of_nonneg_right (min_le_right x y) hS.le
    rcases le_total (a.M + a.R) (b.M + b.R) with hm | hm
    · have hm' : min ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) = (a.M : ℝ) + a.R :=
        min_eq_left (by exact_mod_cast hm)
      rw [hm']; linarith
    · have hm' : min ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) = (b.M : ℝ) + b.R :=
        min_eq_right (by exact_mod_cast hm)
      rw [hm']; linarith

private theorem Bin_interR {a b : B} {x : ℝ} (k : Bool) (ha : Bin a x) (hb : Bin b x) :
    Bin (B.interR a b k) x := by
  have hxa := (Bin_iff_shifted a x).mp ha
  have hxb := (Bin_iff_shifted b x).mp hb
  unfold B.interR
  apply Bin_fromShifted
  · simp only [Nat.add_eq, natMax_eq_max, Nat.cast_max, Nat.cast_add]
    rcases le_total (a.M + b.R) (b.M + a.R) with hm | hm
    · rw [max_eq_right (by exact_mod_cast hm)]; linarith
    · rw [max_eq_left (by exact_mod_cast hm)]; linarith
  · simp only [Nat.add_eq, natMin_eq_min, Nat.cast_min, Nat.cast_add]
    rcases le_total (a.M + a.R) (b.M + b.R) with hm | hm
    · rw [min_eq_left (by exact_mod_cast hm)]; linarith
    · rw [min_eq_right (by exact_mod_cast hm)]; linarith

theorem Bmem_inter {a b : B} {x : ℝ} (ha : Bmem a x) (hb : Bmem b x) :
    Bmem (B.inter a b) x := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  exact Bin_interR _ (ha ha_ok) (hb hb_ok)

theorem Bmem_interOpt {a b : B} {x : ℝ} (ha : Bmem a x) (hb : Bmem b x) :
    Bmem (B.interOpt a b) x := by
  unfold B.interOpt
  cases hb_ok : b.ok
  · exact ha
  · intro ha_ok
    exact Bin_interR _ (ha ha_ok) (hb hb_ok)

theorem B.upperBall_spec (a : B) :
    (a.upperBall).ok = a.ok ∧ (a.upperBall).lbOf = a.ubOf ∧ (a.upperBall).ubOf = a.ubOf := by
  unfold B.upperBall B.lbOf B.ubOf B.mid B.rad
  refine ⟨rfl, ?_, ?_⟩ <;> (simp only [Nat.add_eq]; push_cast; ring)

theorem Bmem_upperBall_ubOf (a : B) : Bmem a.upperBall a.ubOf := by
  rw [Bmem_iff_Icc, (B.upperBall_spec a).2.1, (B.upperBall_spec a).2.2]
  exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.lowerBall_spec (a : B) :
    (a.lowerBall).ok = a.ok ∧ (a.lowerBall).lbOf = a.lbOf ∧ Bin a.lowerBall a.lbOf := by
  have hlb : (a.lowerBall).lbOf = a.lbOf := by
    unfold B.lowerBall B.lbOf B.mid B.rad
    simp only [Nat.sub_eq]
    rw [natsub_cast96 a.M a.R]
    ring
  refine ⟨rfl, hlb, ?_⟩
  rw [Bin_iff_Icc, hlb]
  refine ⟨le_rfl, ?_⟩
  rw [← hlb]
  unfold B.lbOf B.ubOf B.rad
  have hrad : (0 : ℝ) ≤ ((a.lowerBall).R : ℝ) / 2 ^ 96 := by positivity
  linarith

theorem Bmem_lowerBall_lbOf (a : B) : Bmem a.lowerBall a.lbOf :=
  Bmem_of_Bin (B.lowerBall_spec a).2.2

private theorem mk_ok (m r : ℕ) (k : Bool) : (B.mk m r k).ok = k := rfl

private theorem mk_mid (m r : ℕ) (k : Bool) :
    (B.mk m r k).mid = ((m : ℝ) - 2 ^ 192) / 2 ^ 96 := rfl

private theorem mk_rad (m r : ℕ) (k : Bool) :
    (B.mk m r k).rad = (r : ℝ) / 2 ^ 96 := rfl

private theorem mk_rad_zero (m : ℕ) (k : Bool) : (B.mk m 0 k).rad = 0 := by
  rw [mk_rad, Nat.cast_zero, zero_div]

private theorem absMax_eq (a : B) :
    a.absMax = B.mk (Nat.add B.cO (Nat.add (B.am a) a.R)) 0 a.ok := rfl

private theorem absMax_mid_aux (X R : ℕ) (k : Bool) :
    (B.mk (Nat.add B.cO (Nat.add X R)) 0 k).mid = ((X : ℝ) + (R : ℝ)) / 2 ^ 96 := by
  rw [mk_mid]
  simp only [Nat.add_eq]
  push_cast
  rw [cO_cast96]
  ring

theorem B.absMax_spec {a : B} {x : ℝ} (hx : Bin a x) :
    (a.absMax).ok = a.ok ∧ (a.absMax).rad = 0 ∧ 0 ≤ (a.absMax).mid ∧ |x| ≤ (a.absMax).mid := by
  have hmid : (a.absMax).mid = (|(a.M : ℝ) - 2 ^ 192| + (a.R : ℝ)) / 2 ^ 96 := by
    rw [(congrArg B.mid (absMax_eq a)).trans (absMax_mid_aux (B.am a) a.R a.ok), am_cast96]
  refine ⟨(congrArg B.ok (absMax_eq a)).trans (mk_ok _ _ _),
    (congrArg B.rad (absMax_eq a)).trans (mk_rad_zero _ _), ?_, ?_⟩
  · rw [hmid]; positivity
  · rw [hmid]
    have hS : (0 : ℝ) < 2 ^ 96 := by positivity
    rw [le_div_iff₀ hS]
    have hxa := (Bin_iff_scaled a x).mp hx
    have h1 : |x * 2 ^ 96| ≤ |(a.M : ℝ) - 2 ^ 192| + (a.R : ℝ) := by
      have htri := abs_sub_abs_le_abs_sub (x * 2 ^ 96) ((a.M : ℝ) - 2 ^ 192)
      linarith only [hxa, htri]
    rwa [abs_mul, abs_of_pos hS] at h1

private theorem lower01_eq (a : B) :
    a.lower01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.loNat a))) 0 a.ok := rfl

private theorem upper01_eq (a : B) :
    a.upper01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.hiNat a))) 0 a.ok := rfl

private theorem clamp01_mid (X : ℕ) (k : Bool) :
    (B.mk (Nat.add B.cO (B.natMin B.cS X)) 0 k).mid =
      Min.min ((2 : ℝ) ^ 96) (X : ℝ) / 2 ^ 96 := by
  rw [mk_mid]
  simp only [Nat.add_eq, natMin_eq_min]
  push_cast
  rw [cO_cast96, cS_cast96]
  ring

theorem B.lower01_upper01_spec {a : B} {x : ℝ} (hx : Bin a x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (a.lower01).ok = a.ok ∧ (a.upper01).ok = a.ok ∧
    (a.lower01).rad = 0 ∧ (a.upper01).rad = 0 ∧
    0 ≤ (a.lower01).mid ∧ (a.lower01).mid ≤ x ∧
    x ≤ (a.upper01).mid ∧ (a.upper01).mid ≤ 1 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hlo_mid : (a.lower01).mid = Min.min ((2 : ℝ) ^ 96) (B.loNat a : ℝ) / 2 ^ 96 :=
    (congrArg B.mid (lower01_eq a)).trans (clamp01_mid (B.loNat a) a.ok)
  have hhi_mid : (a.upper01).mid = Min.min ((2 : ℝ) ^ 96) (B.hiNat a : ℝ) / 2 ^ 96 :=
    (congrArg B.mid (upper01_eq a)).trans (clamp01_mid (B.hiNat a) a.ok)
  have hxa := (Bin_iff_scaled a x).mp hx
  have hxa1 := (abs_le.mp hxa).1
  have hxa2 := (abs_le.mp hxa).2
  refine ⟨(congrArg B.ok (lower01_eq a)).trans (mk_ok _ _ _),
    (congrArg B.ok (upper01_eq a)).trans (mk_ok _ _ _),
    (congrArg B.rad (lower01_eq a)).trans (mk_rad_zero _ _),
    (congrArg B.rad (upper01_eq a)).trans (mk_rad_zero _ _),
    ?_, ?_, ?_, ?_⟩
  · rw [hlo_mid]; exact div_nonneg (le_min hS.le (Nat.cast_nonneg _)) hS.le
  · rw [hlo_mid, div_le_iff₀ hS]
    have hlo_le : (B.loNat a : ℝ) ≤ x * 2 ^ 96 := by
      unfold B.loNat
      simp only [Nat.sub_eq, Nat.add_eq]
      rcases le_total a.M (B.cO + a.R) with hle | hle
      · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; positivity
      · rw [Nat.cast_sub hle]; push_cast; rw [cO_cast96]; linarith only [hxa1]
    exact le_trans (min_le_right _ _) hlo_le
  · rw [hhi_mid, le_div_iff₀ hS]
    have hhi_ge : x * 2 ^ 96 ≤ (B.hiNat a : ℝ) := by
      unfold B.hiNat
      simp only [Nat.sub_eq, Nat.add_eq]
      rw [natsub_cast96 (a.M + a.R) B.cO, cO_cast96]
      push_cast
      have hnn : (0 : ℝ) ≤ ((B.cO - (a.M + a.R) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith only [hxa2, hnn]
    exact le_min (by linarith only [hx1, hS]) hhi_ge
  · rw [hhi_mid, div_le_one hS]
    exact min_le_left _ _

/-- Exact midpoint split: `(B.midPt a b)` has radius `0`, so `lbOf = ubOf = mid`, partitioning
any `[a.lbOf, b.ubOf]` cleanly into `[a.lbOf, m.ubOf] ∪ [m.lbOf, b.ubOf]` without gaps. -/
theorem B.midPt_spec (a b : B) :
    (B.midPt a b).ok = band a.ok b.ok ∧
    (B.midPt a b).rad = 0 ∧
    (B.midPt a b).lbOf = (B.midPt a b).mid ∧
    (B.midPt a b).ubOf = (B.midPt a b).mid := by
  unfold B.midPt B.lbOf B.ubOf B.rad
  refine ⟨rfl, by norm_num, ?_, ?_⟩ <;> simp

theorem B.midPt_split {a b : B} {x : ℝ} (hlo : a.lbOf ≤ x) (hhi : x ≤ b.ubOf) :
    (a.lbOf ≤ x ∧ x ≤ (B.midPt a b).ubOf) ∨ ((B.midPt a b).lbOf ≤ x ∧ x ≤ b.ubOf) := by
  rw [(B.midPt_spec a b).2.2.1, (B.midPt_spec a b).2.2.2]
  rcases le_total x (B.midPt a b).mid with h | h
  · exact Or.inl ⟨hlo, h⟩
  · exact Or.inr ⟨h, hhi⟩

/-! ## Checked Field & Square-Root Operations -/

private theorem mul_err96 {x y a b r s : ℝ} (hx : |x - a| ≤ r) (hy : |y - b| ≤ s) :
    |x * y - a * b| ≤ |a| * s + (|b| + s) * r := by
  have hy' : |y| ≤ |b| + s := by
    have := abs_sub_abs_le_abs_sub y b
    linarith
  have e : x * y - a * b = a * (y - b) + (x - a) * y := by ring
  rw [e]
  calc |a * (y - b) + (x - a) * y| ≤ |a * (y - b)| + |(x - a) * y| := abs_add_le _ _
    _ = |a| * |y - b| + |x - a| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * s + r * (|b| + s) := by
        gcongr
        exact (abs_nonneg _).trans hx
    _ = |a| * s + (|b| + s) * r := by ring

private theorem Bin_addR96 {a b : B} {x y : ℝ} (k : Bool) (ha : Bin a x) (hb : Bin b y) :
    Bin (B.addR a b k) (x + y) := by
  rw [Bin_iff_scaled] at *
  change |(x + y) * 2 ^ 96 - (((a.M + b.M - B.cO : ℕ) : ℝ) - 2 ^ 192)| ≤
    ((a.R + b.R + (B.cO - (a.M + b.M)) : ℕ) : ℝ)
  rw [natsub_cast96, cO_cast96]
  push_cast
  have hr : (0 : ℝ) ≤ ((B.cO - (a.M + b.M) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private theorem Bin_negR96 {a : B} {x : ℝ} (k : Bool) (ha : Bin a x) : Bin (B.negR a k) (-x) := by
  rw [Bin_iff_scaled] at *
  change |(-x) * 2 ^ 96 - (((B.cO2 - a.M : ℕ) : ℝ) - 2 ^ 192)| ≤ ((a.R + (a.M - B.cO2) : ℕ) : ℝ)
  rw [natsub_cast96, cO2_cast96]
  push_cast
  have hr : (0 : ℝ) ≤ ((a.M - B.cO2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2]

private theorem Bin_mulR96 {a b : B} {x y : ℝ} (k : Bool) (ha : Bin a x) (hb : Bin b y) :
    Bin (B.mulR a b k) (x * y) := by
  rw [Bin_iff_scaled] at *
  have hm := mul_err96 ha hb
  rw [← am_cast96, ← am_cast96] at hm
  change |x * y * 2 ^ 96 - (((Nat.shiftRight (a.M * b.M + B.cC - Nat.shiftLeft (a.M + b.M) 192) 96 : ℕ) :
      ℝ) - 2 ^ 192)| ≤ (((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 96 + 3 +
        Nat.shiftRight (Nat.shiftLeft (a.M + b.M) 192 - (a.M * b.M + B.cC)) 96 : ℕ) : ℝ))
  have hQ := shl_cast96 (a.M + b.M) 192
  push_cast at hQ
  generalize hPd : a.M * b.M + B.cC = P at *
  generalize hQd : Nat.shiftLeft (a.M + b.M) 192 = Q at *
  have hP : (P : ℝ) = (a.M : ℝ) * b.M + (2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96) := by
    rw [← hPd]; push_cast; rw [cC_cast96]
  generalize hTd : B.am a * b.R + (B.am b + b.R) * a.R = T at *
  have hT : (T : ℝ) = (B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R := by
    rw [← hTd]; push_cast; ring
  obtain ⟨f1, f2⟩ := shr_bounds96 (P - Q) 96
  obtain ⟨f3, f4⟩ := shr_bounds96 (Q - P) 96
  obtain ⟨f5, f6⟩ := shr_bounds96 T 96
  have hPQ := natsub_cast96 P Q
  generalize Nat.shiftRight (P - Q) 96 = M' at *
  generalize Nat.shiftRight (Q - P) 96 = V' at *
  generalize Nat.shiftRight T 96 = T' at *
  push_cast
  set A := (a.M : ℝ) - 2 ^ 192
  set Bb := (b.M : ℝ) - 2 ^ 192
  have hAB : A * Bb = (P : ℝ) - Q - 2 ^ 192 * 2 ^ 96 := by
    rw [hP, hQ]; simp only [A, Bb]; ring
  have key : x * y * 2 ^ 96 = (x * 2 ^ 96) * (y * 2 ^ 96) / 2 ^ 96 := by field_simp
  rw [key]
  have hm' : |(x * 2 ^ 96) * (y * 2 ^ 96) - A * Bb| ≤ (T : ℝ) := by rw [hT]; exact hm
  rw [abs_le] at hm' ⊢
  have hV : (0 : ℝ) ≤ ((Q - P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hV' : (0 : ℝ) ≤ (V' : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith [hm'.1, hm'.2]

private theorem isNonnegRaw_bounds {a : B} {x : ℝ} (hnn : B.isNonnegRaw a = true) (ha : Bin a x) :
    0 ≤ (B.loNat a : ℝ) ∧ (B.loNat a : ℝ) ≤ x * 2 ^ 96 ∧ x * 2 ^ 96 ≤ (B.hiNat a : ℝ) := by
  have hge : B.cO + a.R ≤ a.M := by
    unfold B.isNonnegRaw at hnn
    cases hblt : Nat.blt a.M (Nat.add B.cO a.R)
    · exact Nat.le_of_not_lt fun hlt => by
        change Nat.blt a.M (B.cO + a.R) = false at hblt
        rw [Nat.blt_eq.mpr hlt] at hblt; cases hblt
    · rw [hblt] at hnn; cases hnn
  have hlo : (B.loNat a : ℝ) = (a.M : ℝ) - 2 ^ 192 - a.R := by
    unfold B.loNat
    simp only [Nat.sub_eq, Nat.add_eq]
    rw [Nat.cast_sub hge, Nat.cast_add, cO_cast96]; ring
  have hhi : (B.hiNat a : ℝ) = (a.M : ℝ) + a.R - 2 ^ 192 := by
    unfold B.hiNat
    simp only [Nat.sub_eq, Nat.add_eq]
    rw [Nat.cast_sub (by omega), Nat.cast_add, cO_cast96]
  have hxa := abs_le.mp ((Bin_iff_scaled a x).mp ha)
  exact ⟨ Nat.cast_nonneg _, by linarith [hxa.1], by linarith [hxa.2] ⟩

private theorem Bin_mulNonnegR96 {a b : B} {x y : ℝ} (k : Bool)
    (hnnA : B.isNonnegRaw a = true) (hnnB : B.isNonnegRaw b = true)
    (ha : Bin a x) (hb : Bin b y) :
    Bin (B.mulNonnegR a b k) (x * y) := by
  obtain ⟨hA0, hA1, hA2⟩ := isNonnegRaw_bounds hnnA ha
  obtain ⟨hB0, hB1, hB2⟩ := isNonnegRaw_bounds hnnB hb
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.mulNonnegR
  dsimp only []
  cases hbor : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
  · rw [bsel_false]
    apply Bin_fromNonnegBounds
    · rw [div_le_iff₀ hS]
      have hm1 : (B.loNat a : ℝ) * B.loNat b ≤ (x * 2 ^ 96) * (y * 2 ^ 96) :=
        mul_le_mul hA1 hB1 hB0 (by linarith)
      obtain ⟨s1, _⟩ := shr_bounds96 (Nat.mul (B.loNat a) (B.loNat b)) 96
      simp only [Nat.mul_eq, Nat.cast_mul] at s1
      have hm2 : ((Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96 : ℕ) : ℝ) * 2 ^ 96 ≤
          (x * y * 2 ^ 96) * 2 ^ 96 := by
        simp only [Nat.mul_eq]
        calc ((Nat.shiftRight (B.loNat a * B.loNat b) 96 : ℕ) : ℝ) * 2 ^ 96
            ≤ (B.loNat a : ℝ) * B.loNat b := s1
          _ ≤ (x * 2 ^ 96) * (y * 2 ^ 96) := hm1
          _ = (x * y * 2 ^ 96) * 2 ^ 96 := by ring
      exact le_of_mul_le_mul_right hm2 hS
    · rw [le_div_iff₀ hS]
      have hm1 : (x * 2 ^ 96) * (y * 2 ^ 96) ≤ (B.hiNat a : ℝ) * B.hiNat b :=
        mul_le_mul hA2 hB2 (by linarith) (by linarith)
      obtain ⟨_, s2⟩ := shr_bounds96 (Nat.mul (B.hiNat a) (B.hiNat b)) 96
      simp only [Nat.mul_eq, Nat.cast_mul] at s2
      have hm2 : (x * y * 2 ^ 96) * 2 ^ 96 ≤
          ((Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1 : ℕ) : ℝ) * 2 ^ 96 := by
        simp only [Nat.add_eq, Nat.mul_eq]
        push_cast
        calc (x * y * 2 ^ 96) * 2 ^ 96 = (x * 2 ^ 96) * (y * 2 ^ 96) := by ring
          _ ≤ (B.hiNat a : ℝ) * B.hiNat b := hm1
          _ ≤ ((Nat.shiftRight (B.hiNat a * B.hiNat b) 96 : ℕ) + 1) * 2 ^ 96 := s2.le
      exact le_of_mul_le_mul_right hm2 hS
  · rw [bsel_true]
    rcases bor_eq_true_iff.mp hbor with hza | hzb
    · have h0 : B.hiNat a = 0 := Nat.eq_of_beq_eq_true hza
      rw [h0, Nat.cast_zero] at hA2
      have hx0 : x * 2 ^ 96 = 0 := by linarith
      have : x = 0 := (mul_eq_zero.mp hx0).resolve_right hS.ne'
      rw [this, zero_mul]; exact Bin_of_M_eq_cO rfl
    · have h0 : B.hiNat b = 0 := Nat.eq_of_beq_eq_true hzb
      rw [h0, Nat.cast_zero] at hB2
      have hy0 : y * 2 ^ 96 = 0 := by linarith
      have : y = 0 := (mul_eq_zero.mp hy0).resolve_right hS.ne'
      rw [this, mul_zero]; exact Bin_of_M_eq_cO rfl

theorem Bmem_add {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.add a b) (x + y) := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  exact Bin_addR96 _ (ha ha_ok) (hb hb_ok)

theorem Bmem_neg {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.neg a) (-x) := fun hok => Bin_negR96 _ (ha hok)

theorem Bmem_sub {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.sub a b) (x - y) := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  rw [sub_eq_add_neg]
  exact Bin_addR96 _ (ha ha_ok) (Bin_negR96 true (hb hb_ok))

private theorem bsel_ok (c : Bool) (x y : B) : (bsel c x y).ok = bsel c x.ok y.ok := by
  cases c <;> rfl

private theorem bsel_same {α : Type} (c : Bool) (v : α) : bsel c v v = v := by
  cases c <;> rfl

private theorem fromNonnegBounds_eq (lo hi : ℕ) (k : Bool) :
    B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k := rfl

private theorem fromNonnegBounds_ok (lo hi : ℕ) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k :=
  (congrArg B.ok (fromNonnegBounds_eq lo hi k)).trans (mk_ok _ _ _)

private theorem bsel_ok_same (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by
  cases c
  · exact hy
  · exact hx

private theorem mulNonnegR_eq (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

private theorem mulNonnegR_ok (a b : B) (k : Bool) : (B.mulNonnegR a b k).ok = k :=
  (congrArg B.ok (mulNonnegR_eq a b k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok _ _ k))

theorem Bmem_mul {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.mul a b) (x * y) := by
  unfold B.mul
  dsimp only []
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [bsel_false]
    intro hok
    obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
    exact Bin_mulR96 _ (ha ha_ok) (hb hb_ok)
  · rw [bsel_true]
    intro hok
    rw [mulNonnegR_ok] at hok
    obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
    obtain ⟨hnnA, hnnB⟩ := band_eq_true_iff.mp hnn
    exact Bin_mulNonnegR96 _ hnnA hnnB (ha ha_ok) (hb hb_ok)

private theorem Bin_sqR96 {a : B} {x : ℝ} (k : Bool) (ha : Bin a x) :
    Bin (B.sqR a k) (x ^ 2) := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hxa := (Bin_iff_scaled a x).mp ha
  have habs_hi : |x * 2 ^ 96| ≤ (Nat.add (B.am a) a.R : ℝ) := by
    simp only [Nat.add_eq, Nat.cast_add, am_cast96]
    have := abs_sub_abs_le_abs_sub (x * 2 ^ 96) ((a.M : ℝ) - 2 ^ 192)
    linarith
  have habs_lo : (Nat.sub (B.am a) a.R : ℝ) ≤ |x * 2 ^ 96| := by
    simp only [Nat.sub_eq]
    rcases le_total (B.am a) a.R with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; exact abs_nonneg _
    · rw [Nat.cast_sub hle, am_cast96]
      have := abs_sub_abs_le_abs_sub ((a.M : ℝ) - 2 ^ 192) (x * 2 ^ 96)
      rw [abs_sub_comm ((a.M : ℝ) - 2 ^ 192) (x * 2 ^ 96)] at this
      linarith
  unfold B.sqR
  dsimp only []
  cases hb : Nat.beq (Nat.add (B.am a) a.R) 0
  · rw [bsel_false]
    apply Bin_fromNonnegBounds
    · rw [div_le_iff₀ hS]
      have h0 : (0 : ℝ) ≤ (Nat.sub (B.am a) a.R : ℝ) := Nat.cast_nonneg _
      have hm1 : (Nat.sub (B.am a) a.R : ℝ) * (Nat.sub (B.am a) a.R : ℝ) ≤
          |x * 2 ^ 96| * |x * 2 ^ 96| :=
        mul_le_mul habs_lo habs_lo h0 (abs_nonneg _)
      obtain ⟨s1, _⟩ := shr_bounds96 (Nat.mul (Nat.sub (B.am a) a.R) (Nat.sub (B.am a) a.R)) 96
      simp only [Nat.mul_eq, Nat.cast_mul] at s1
      have hm2 :
          ((Nat.shiftRight (Nat.mul (Nat.sub (B.am a) a.R) (Nat.sub (B.am a) a.R)) 96 : ℕ) : ℝ) *
            2 ^ 96 ≤ (x ^ 2 * 2 ^ 96) * 2 ^ 96 := by
        simp only [Nat.mul_eq]
        calc ((Nat.shiftRight ((B.am a - a.R) * (B.am a - a.R)) 96 : ℕ) : ℝ) * 2 ^ 96
            ≤ (Nat.sub (B.am a) a.R : ℝ) * (Nat.sub (B.am a) a.R : ℝ) := s1
          _ ≤ |x * 2 ^ 96| * |x * 2 ^ 96| := hm1
          _ = (x ^ 2 * 2 ^ 96) * 2 ^ 96 := by rw [← sq, sq_abs]; ring
      exact le_of_mul_le_mul_right hm2 hS
    · rw [le_div_iff₀ hS]
      have hm1 : |x * 2 ^ 96| * |x * 2 ^ 96| ≤
          (Nat.add (B.am a) a.R : ℝ) * (Nat.add (B.am a) a.R : ℝ) :=
        mul_le_mul habs_hi habs_hi (abs_nonneg _) (Nat.cast_nonneg _)
      obtain ⟨_, s2⟩ := shr_bounds96 (Nat.mul (Nat.add (B.am a) a.R) (Nat.add (B.am a) a.R)) 96
      simp only [Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add] at s2
      have hm2 : (x ^ 2 * 2 ^ 96) * 2 ^ 96 ≤
          ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (B.am a) a.R) (Nat.add (B.am a) a.R)) 96) 1 :
            ℕ) : ℝ) * 2 ^ 96 := by
        simp only [Nat.add_eq, Nat.mul_eq]
        push_cast
        calc (x ^ 2 * 2 ^ 96) * 2 ^ 96 = |x * 2 ^ 96| * |x * 2 ^ 96| := by rw [← sq, sq_abs]; ring
          _ ≤ ((B.am a : ℝ) + a.R) * ((B.am a : ℝ) + a.R) := by simpa [Nat.add_eq] using hm1
          _ ≤ ((Nat.shiftRight ((B.am a + a.R) * (B.am a + a.R)) 96 : ℕ) + 1) * 2 ^ 96 := s2.le
      exact le_of_mul_le_mul_right hm2 hS
  · rw [bsel_true]
    have h0 : Nat.add (B.am a) a.R = 0 := Nat.eq_of_beq_eq_true hb
    rw [h0, Nat.cast_zero] at habs_hi
    have hx0 : x * 2 ^ 96 = 0 := abs_nonpos_iff.mp habs_hi
    have : x = 0 := (mul_eq_zero.mp hx0).resolve_right hS.ne'
    rw [this, sq, zero_mul]; exact Bin_of_M_eq_cO rfl

private theorem sqR_ok (a : B) (k : Bool) : (B.sqR a k).ok = k :=
  (bsel_ok _ _ _).trans (bsel_same _ k)

theorem Bmem_sq {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.sq a) (x ^ 2) := by
  intro hok
  rw [B.sq, sqR_ok] at hok
  exact Bin_sqR96 _ (ha hok)

private theorem inv_err96 {X A R : ℝ} (hx : |X - A| ≤ R) (hR : 0 ≤ R) (hRA : R < |A|) :
    |X⁻¹ - A / (A ^ 2 - R ^ 2)| ≤ R / (A ^ 2 - R ^ 2) := by
  have hA2 : R ^ 2 < A ^ 2 := by
    rw [← sq_abs A]
    exact pow_lt_pow_left₀ hRA hR (by norm_num)
  have hD : 0 < A ^ 2 - R ^ 2 := by linarith
  have hXpos : 0 < |X| := by
    have := abs_sub_abs_le_abs_sub A X
    rw [abs_sub_comm] at this
    linarith
  have hX : X ≠ 0 := abs_pos.mp hXpos
  have key : |A ^ 2 - R ^ 2 - A * X| ≤ R * |X| := by
    have he : (X - A) ^ 2 ≤ R ^ 2 := by
      have h := abs_le.mp hx
      nlinarith [h.1, h.2]
    have hsq : (A ^ 2 - R ^ 2 - A * X) ^ 2 ≤ (R * |X|) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [he, hA2, sq_nonneg (X - A), mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hA2.le)]
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have e : X⁻¹ - A / (A ^ 2 - R ^ 2) = (A ^ 2 - R ^ 2 - A * X) / (X * (A ^ 2 - R ^ 2)) := by
    field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hD, div_le_div_iff₀ (by positivity) hD]
  calc |A ^ 2 - R ^ 2 - A * X| * (A ^ 2 - R ^ 2) ≤ R * |X| * (A ^ 2 - R ^ 2) :=
        mul_le_mul_of_nonneg_right key hD.le
    _ = R * (|X| * (A ^ 2 - R ^ 2)) := by ring

theorem ne_zero_of_invV {a : B} {x : ℝ} (hv : B.invV a = true) (ha : Bin a x) : x ≠ 0 := by
  rw [Bin_iff_scaled] at ha
  have hlt : a.R < B.am a := Eq.mp Nat.blt_eq hv
  have hlt' : (a.R : ℝ) < |(a.M : ℝ) - 2 ^ 192| := by rw [← am_cast96]; exact_mod_cast hlt
  intro hx
  rw [hx, zero_mul, zero_sub, abs_neg] at ha
  linarith

private theorem Bin_invR96 {a : B} {x : ℝ} (k : Bool) (hv : B.invV a = true) (ha : Bin a x) :
    Bin (B.invR a k) x⁻¹ := by
  have hne := ne_zero_of_invV hv ha
  rw [Bin_iff_scaled] at *
  have hlt : a.R < B.am a := Eq.mp Nat.blt_eq hv
  have hlt' : (a.R : ℝ) < |(a.M : ℝ) - 2 ^ 192| := by rw [← am_cast96]; exact_mod_cast hlt
  have hRR : a.R * a.R ≤ B.am a * B.am a := Nat.mul_le_mul hlt.le hlt.le
  have hDcast : ((B.invD a : ℕ) : ℝ) = ((a.M : ℝ) - 2 ^ 192) ^ 2 - (a.R : ℝ) ^ 2 := by
    change ((B.am a * B.am a - a.R * a.R : ℕ) : ℝ) = _
    rw [Nat.cast_sub hRR]
    push_cast
    rw [am_cast96]
    have : |(a.M : ℝ) - 2 ^ 192| * |(a.M : ℝ) - 2 ^ 192| = ((a.M : ℝ) - 2 ^ 192) ^ 2 := by
      rw [← sq, sq_abs]
    rw [this]; ring
  have hDpos : 0 < B.invD a := by
    change 0 < B.am a * B.am a - a.R * a.R
    have : a.R * a.R < B.am a * B.am a := Nat.mul_self_lt_mul_self hlt
    omega
  have hpn : ((a.M - B.cO : ℕ) : ℝ) - ((B.cO - a.M : ℕ) : ℝ) = (a.M : ℝ) - 2 ^ 192 := by
    rw [natsub_cast96 a.M B.cO, cO_cast96]; ring
  change |x⁻¹ * 2 ^ 96 - (((B.cO + Nat.shiftLeft (a.M - B.cO) 192 / B.invD a -
      Nat.shiftLeft (B.cO - a.M) 192 / B.invD a : ℕ) : ℝ) - 2 ^ 192)| ≤
    ((Nat.shiftLeft a.R 192 / B.invD a + 3 +
      (Nat.shiftLeft (B.cO - a.M) 192 / B.invD a - (B.cO + Nat.shiftLeft (a.M - B.cO) 192 / B.invD a)) :
        ℕ) : ℝ)
  generalize hDd : B.invD a = D at *
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
  obtain ⟨q1, q2⟩ := div_bounds96 (Nat.shiftLeft (a.M - B.cO) 192) D hDpos
  obtain ⟨q3, q4⟩ := div_bounds96 (Nat.shiftLeft (B.cO - a.M) 192) D hDpos
  obtain ⟨q5, q6⟩ := div_bounds96 (Nat.shiftLeft a.R 192) D hDpos
  rw [shl_cast96] at q1 q2 q3 q4 q5 q6
  have hres :=
    natsub_cast96 (B.cO + Nat.shiftLeft (a.M - B.cO) 192 / D) (Nat.shiftLeft (B.cO - a.M) 192 / D)
  generalize Nat.shiftLeft (a.M - B.cO) 192 / D = pq at *
  generalize Nat.shiftLeft (B.cO - a.M) 192 / D = nq at *
  generalize Nat.shiftLeft a.R 192 / D = rq at *
  generalize hp : a.M - B.cO = pn at *
  generalize hn : B.cO - a.M = nn at *
  rw [hres]
  push_cast
  rw [cO_cast96]
  set A := (a.M : ℝ) - 2 ^ 192
  set X := x * 2 ^ 96
  have hR0 : (0 : ℝ) ≤ a.R := Nat.cast_nonneg _
  have hinv := inv_err96 ha hR0 hlt'
  rw [← hDcast] at hinv
  have hxinv : x⁻¹ * 2 ^ 96 = 2 ^ 192 * X⁻¹ := by
    simp only [X]; field_simp
  rw [hxinv]
  have hO : (0 : ℝ) < 2 ^ 192 := by positivity
  have hinvO : |2 ^ 192 * X⁻¹ - A * 2 ^ 192 / D| ≤ (a.R : ℝ) * 2 ^ 192 / D := by
    have e1 : 2 ^ 192 * X⁻¹ - A * 2 ^ 192 / D = 2 ^ 192 * (X⁻¹ - A / D) := by ring
    rw [e1, abs_mul, abs_of_pos hO]
    calc 2 ^ 192 * |X⁻¹ - A / D| ≤ 2 ^ 192 * ((a.R : ℝ) / D) :=
          mul_le_mul_of_nonneg_left hinv hO.le
      _ = (a.R : ℝ) * 2 ^ 192 / D := by ring
  have hq1 : (pq : ℝ) ≤ (pn : ℝ) * 2 ^ 192 / D := by rw [le_div_iff₀ hDr]; exact q1
  have hq2 : (pn : ℝ) * 2 ^ 192 / D < pq + 1 := by rw [div_lt_iff₀ hDr]; exact q2
  have hq3 : (nq : ℝ) ≤ (nn : ℝ) * 2 ^ 192 / D := by rw [le_div_iff₀ hDr]; exact q3
  have hq4 : (nn : ℝ) * 2 ^ 192 / D < nq + 1 := by rw [div_lt_iff₀ hDr]; exact q4
  have hq6 : (a.R : ℝ) * 2 ^ 192 / D < rq + 1 := by rw [div_lt_iff₀ hDr]; exact q6
  have hc : A * 2 ^ 192 / D = (pn : ℝ) * 2 ^ 192 / D - (nn : ℝ) * 2 ^ 192 / D := by
    rw [← hpn]; ring
  rw [hc] at hinvO
  rw [abs_le] at hinvO ⊢
  have hres0 : (0 : ℝ) ≤ ((nq - (B.cO + pq) : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith [hinvO.1, hinvO.2]

theorem Bmem_inv {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.inv a) x⁻¹ := by
  intro hok
  obtain ⟨ha_ok, hv⟩ := band_eq_true_iff.mp hok
  exact Bin_invR96 _ hv (ha ha_ok)

theorem Bmem_div {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.div a b) (x / y) := by
  rw [div_eq_mul_inv]
  exact Bmem_mul ha (Bmem_inv hb)

theorem pos_of_sqrtV {a : B} {x : ℝ} (hv : B.sqrtV a = true) (ha : Bin a x) : 0 < x := by
  rw [Bin_iff_scaled] at ha
  have hv1 := (band_eq_true_iff.mp hv).1
  have hlt : a.R < a.M - B.cO := Eq.mp Nat.blt_eq hv1
  have hMO : B.cO ≤ a.M := by omega
  have hp : ((a.M - B.cO : ℕ) : ℝ) = (a.M : ℝ) - 2 ^ 192 := by rw [Nat.cast_sub hMO, cO_cast96]
  have hlt' : (a.R : ℝ) < (a.M : ℝ) - 2 ^ 192 := by rw [← hp]; exact_mod_cast hlt
  have h := (abs_le.mp ha).1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have : 0 < x * 2 ^ 96 := by linarith
  exact (mul_pos_iff_of_pos_right hS).mp this

private theorem sqrtE_gt96 {s N : ℕ} (hs : 0 < s) :
    |Real.sqrt N - s| < (B.sqrtE s N : ℝ) := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hE : |(s : ℝ) ^ 2 - N| / s < (B.sqrtE s N : ℝ) := by
    change |(s : ℝ) ^ 2 - N| / s < ((((s * s - N) + (N - s * s)) / s + 1 : ℕ) : ℝ)
    have hsum : (((s * s - N) + (N - s * s) : ℕ) : ℝ) = |(s : ℝ) ^ 2 - N| := by
      rcases le_total (s * s) N with h | h
      · have h' : (s : ℝ) ^ 2 ≤ N := by rw [sq]; exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
        push_cast; ring
      · have h' : (N : ℝ) ≤ (s : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]
        push_cast; ring
    obtain ⟨_, d2⟩ := div_bounds96 ((s * s - N) + (N - s * s)) s hs
    rw [hsum] at d2
    push_cast
    rw [div_lt_iff₀ hsr]
    linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hw0 := Real.sqrt_nonneg (N : ℝ)
  have hw2 := Real.sq_sqrt hN0
  have h1 : |Real.sqrt N - s| * (Real.sqrt N + s) = |(s : ℝ) ^ 2 - N| := by
    have hid : (s : ℝ) ^ 2 - N = -((Real.sqrt N - s) * (Real.sqrt N + s)) := by
      linear_combination hw2
    rw [hid, abs_neg, abs_mul, abs_of_pos (add_pos_of_nonneg_of_pos hw0 hsr)]
  have h2 : |Real.sqrt N - s| * s ≤ |Real.sqrt N - s| * (Real.sqrt N + s) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : |Real.sqrt N - s| ≤ |(s : ℝ) ^ 2 - N| / s := by
    rw [le_div_iff₀ hsr]; linarith
  linarith

private theorem sqrtLoNat_le {X : ℕ} (hv : B.sqrtPtV X = true) :
    (B.sqrtLoNat X : ℝ) ≤ Real.sqrt ((X : ℝ) * 2 ^ 96) := by
  unfold B.sqrtPtV at hv
  unfold B.sqrtLoNat
  dsimp only []
  generalize B.newton (Nat.shiftLeft X 96) = s at hv ⊢
  have hN : ((Nat.shiftLeft X 96 : ℕ) : ℝ) = (X : ℝ) * 2 ^ 96 := shl_cast96 X 96
  generalize Nat.shiftLeft X 96 = N at hN ⊢
  cases hb : Nat.beq X 0
  · rw [hb, bsel_false] at hv
    rw [bsel_false]
    have hs : 0 < s := Eq.mp Nat.blt_eq hv
    have herr := sqrtE_gt96 (N := N) hs
    rw [← hN]
    simp only [Nat.sub_eq]
    rcases le_total s (B.sqrtE s N) with hse | hse
    · rw [Nat.sub_eq_zero_of_le hse, Nat.cast_zero]
      exact Real.sqrt_nonneg _
    · rw [Nat.cast_sub hse]
      linarith [(abs_lt.mp herr).1]
  · rw [bsel_true, Nat.cast_zero]
    exact Real.sqrt_nonneg _

private theorem le_sqrtHiNat {X : ℕ} (hv : B.sqrtPtV X = true) :
    Real.sqrt ((X : ℝ) * 2 ^ 96) ≤ (B.sqrtHiNat X : ℝ) := by
  unfold B.sqrtPtV at hv
  unfold B.sqrtHiNat
  dsimp only []
  generalize B.newton (Nat.shiftLeft X 96) = s at hv ⊢
  have hN : ((Nat.shiftLeft X 96 : ℕ) : ℝ) = (X : ℝ) * 2 ^ 96 := shl_cast96 X 96
  generalize Nat.shiftLeft X 96 = N at hN ⊢
  cases hb : Nat.beq X 0
  · rw [hb, bsel_false] at hv
    rw [bsel_false]
    have hs : 0 < s := Eq.mp Nat.blt_eq hv
    have herr := sqrtE_gt96 (N := N) hs
    rw [← hN]
    simp only [Nat.add_eq]
    push_cast
    linarith [(abs_lt.mp herr).2]
  · have hX0 : X = 0 := Nat.eq_of_beq_eq_true hb
    rw [bsel_true, hX0]
    simp

private theorem sqrt_div_two_pow96 (X : ℕ) :
    Real.sqrt ((X : ℝ) / 2 ^ 96) = Real.sqrt ((X : ℝ) * 2 ^ 96) / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  rw [eq_div_iff hS.ne']
  have he : (X : ℝ) * 2 ^ 96 = ((X : ℝ) / 2 ^ 96) * (2 ^ 96 * 2 ^ 96) := by field_simp
  rw [he, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hS.le]

private theorem Bin_sqrtNonnegR96 {a : B} {x : ℝ} (k : Bool)
    (hv : B.sqrtNonnegV a = true) (ha : Bin a x) :
    Bin (B.sqrtNonnegR a k) (Real.sqrt x) := by
  obtain ⟨hv_lo, hv_hi⟩ := band_eq_true_iff.mp hv
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hxa := abs_le.mp ((Bin_iff_scaled a x).mp ha)
  unfold B.sqrtNonnegR
  apply Bin_fromNonnegBounds
  · rcases le_total a.M (B.cO + a.R) with hle | hle
    · have hlo0 : B.loNat a = 0 := Nat.sub_eq_zero_of_le hle
      rw [hlo0]
      have h0 : B.sqrtLoNat 0 = 0 := rfl
      rw [h0, Nat.cast_zero, zero_div]
      exact Real.sqrt_nonneg x
    · have hlo_cast : (B.loNat a : ℝ) = (a.M : ℝ) - 2 ^ 192 - a.R := by
        unfold B.loNat
        simp only [Nat.sub_eq, Nat.add_eq]
        rw [Nat.cast_sub hle, Nat.cast_add, cO_cast96]; ring
      have hx_lo : (B.loNat a : ℝ) / 2 ^ 96 ≤ x := by
        rw [div_le_iff₀ hS, hlo_cast]; linarith [hxa.1]
      calc (B.sqrtLoNat (B.loNat a) : ℝ) / 2 ^ 96
          ≤ Real.sqrt ((B.loNat a : ℝ) * 2 ^ 96) / 2 ^ 96 :=
            div_le_div_of_nonneg_right (sqrtLoNat_le hv_lo) hS.le
        _ = Real.sqrt ((B.loNat a : ℝ) / 2 ^ 96) := (sqrt_div_two_pow96 _).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx_lo
  · have hhi_ge : x ≤ (B.hiNat a : ℝ) / 2 ^ 96 := by
      rw [le_div_iff₀ hS]
      unfold B.hiNat
      simp only [Nat.sub_eq, Nat.add_eq]
      rw [natsub_cast96 (a.M + a.R) B.cO, cO_cast96]
      push_cast
      have : (0 : ℝ) ≤ ((B.cO - (a.M + a.R) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [hxa.2]
    calc Real.sqrt x ≤ Real.sqrt ((B.hiNat a : ℝ) / 2 ^ 96) := Real.sqrt_le_sqrt hhi_ge
      _ = Real.sqrt ((B.hiNat a : ℝ) * 2 ^ 96) / 2 ^ 96 := sqrt_div_two_pow96 _
      _ ≤ (B.sqrtHiNat (B.hiNat a) : ℝ) / 2 ^ 96 :=
          div_le_div_of_nonneg_right (le_sqrtHiNat hv_hi) hS.le

private theorem sqrtNonnegR_ok (a : B) (k : Bool) : (B.sqrtNonnegR a k).ok = k := rfl

private theorem sqrtR_ok (a : B) (k : Bool) : (B.sqrtR a k).ok = k := rfl

theorem Bmem_sqrtNonneg {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.sqrtNonneg a) (Real.sqrt x) := by
  intro hok
  rw [B.sqrtNonneg, sqrtNonnegR_ok] at hok
  obtain ⟨ha_ok, hv⟩ := band_eq_true_iff.mp hok
  exact Bin_sqrtNonnegR96 _ hv (ha ha_ok)

theorem Bmem_sqrt {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.sqrt a) (Real.sqrt x) := by
  intro hok
  rw [B.sqrt, sqrtR_ok] at hok
  obtain ⟨ha_ok, hv⟩ := band_eq_true_iff.mp hok
  obtain ⟨_, hv_nn⟩ := band_eq_true_iff.mp hv
  exact Bin_sqrtNonnegR96 _ hv_nn (ha ha_ok)

/-! ## `π` and `√π` Enclosures -/

theorem Bmem_pi : Bmem B.pi Real.pi := by
  unfold B.pi
  refine Bmem_hull
    (Bmem_ofRat 314159265358979323846 100000000000000000000)
    (Bmem_ofRat 314159265358979323847 100000000000000000000)
    ⟨?_, ?_⟩
  · refine le_trans (min_le_left _ _) (le_trans ?_ Real.pi_gt_d20.le)
    norm_num
  · refine le_trans (le_trans Real.pi_lt_d20.le ?_) (le_max_right _ _)
    norm_num

theorem Bmem_sqrtPi : Bmem B.sqrtPi (Real.sqrt Real.pi) :=
  Bmem_sqrt Bmem_pi

/-! ## Certified Comparisons -/

theorem B.pos_sound {a : B} {x : ℝ} (h : B.pos a = true) (hx : Bmem a x) : 0 < x := by
  obtain ⟨hok, hlt⟩ := band_eq_true_iff.mp h
  have ha := (Bin_iff_scaled a x).mp (hx hok)
  have hlt' : B.cO + a.R < a.M := Eq.mp Nat.blt_eq hlt
  have hO : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hlt'' : (2 : ℝ) ^ 192 + a.R < a.M := by rw [← hO]; exact_mod_cast hlt'
  have h1 := (abs_le.mp ha).1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  exact (mul_pos_iff_of_pos_right hS).mp (by linarith)

theorem B.nonneg_sound {a : B} {x : ℝ} (h : B.nonneg a = true) (hx : Bmem a x) : 0 ≤ x := by
  obtain ⟨hok, hge⟩ := band_eq_true_iff.mp h
  have ha := (Bin_iff_scaled a x).mp (hx hok)
  have hge' : B.cO + a.R ≤ a.M := by
    cases hblt : Nat.blt a.M (Nat.add B.cO a.R)
    · exact Nat.le_of_not_lt (fun hlt => by
        change Nat.blt a.M (B.cO + a.R) = false at hblt
        rw [Nat.blt_eq.mpr hlt] at hblt; cases hblt)
    · rw [hblt] at hge; cases hge
  have hO : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hge'' : (2 : ℝ) ^ 192 + a.R ≤ a.M := by rw [← hO]; exact_mod_cast hge'
  have h1 := (abs_le.mp ha).1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  exact nonneg_of_mul_nonneg_left (by linarith) hS

theorem B.lt_sound {a b : B} {x y : ℝ} (h : B.lt a b = true) (hx : Bmem a x) (hy : Bmem b y) :
    x < y := by
  obtain ⟨hab, hlt⟩ := band_eq_true_iff.mp h
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hab
  have hxa := (Bin_iff_scaled a x).mp (hx ha_ok)
  have hyb := (Bin_iff_scaled b y).mp (hy hb_ok)
  have hlt' : a.M + (a.R + b.R) < b.M := Eq.mp Nat.blt_eq hlt
  have hlt'' : (a.M : ℝ) + a.R + b.R < b.M := by
    have : (a.M : ℝ) + ((a.R : ℝ) + b.R) < b.M := by exact_mod_cast hlt'
    linarith
  have h1 := (abs_le.mp hxa).2
  have h2 := (abs_le.mp hyb).1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hmul : x * 2 ^ 96 < y * 2 ^ 96 := by linarith
  exact lt_of_mul_lt_mul_right hmul hS.le

theorem B.le_sound {a b : B} {x y : ℝ} (h : B.le a b = true) (hx : Bmem a x) (hy : Bmem b y) :
    x ≤ y := by
  obtain ⟨hab, hle⟩ := band_eq_true_iff.mp h
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hab
  have hxa := (Bin_iff_scaled a x).mp (hx ha_ok)
  have hyb := (Bin_iff_scaled b y).mp (hy hb_ok)
  have hle' : a.M + (a.R + b.R) ≤ b.M := by
    cases hblt : Nat.blt b.M (Nat.add a.M (Nat.add a.R b.R))
    · exact Nat.le_of_not_lt (fun hlt => by
        change Nat.blt b.M (a.M + (a.R + b.R)) = false at hblt
        rw [Nat.blt_eq.mpr hlt] at hblt; cases hblt)
    · rw [hblt] at hle; cases hle
  have hle'' : (a.M : ℝ) + a.R + b.R ≤ b.M := by
    have : (a.M : ℝ) + ((a.R : ℝ) + b.R) ≤ b.M := by exact_mod_cast hle'
    linarith
  have h1 := (abs_le.mp hxa).2
  have h2 := (abs_le.mp hyb).1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  exact le_of_mul_le_mul_right (by linarith) hS

theorem B.negPred_sound {a : B} {x : ℝ} (h : B.negPred a = true) (hx : Bmem a x) : x < 0 :=
  B.lt_sound h hx Bmem_zero

theorem B.nonpos_sound {a : B} {x : ℝ} (h : B.nonpos a = true) (hx : Bmem a x) : x ≤ 0 :=
  B.le_sound h hx Bmem_zero

theorem B.exactEq_sound {a b : B} {x y : ℝ} (h : B.exactEq a b = true)
    (hx : Bmem a x) (hy : Bmem b y) : x = y := by
  obtain ⟨hab, hrest⟩ := band_eq_true_iff.mp h
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hab
  obtain ⟨hRR, hMM⟩ := band_eq_true_iff.mp hrest
  obtain ⟨haR, hbR⟩ := band_eq_true_iff.mp hRR
  have haR0 : a.R = 0 := Nat.eq_of_beq_eq_true haR
  have hbR0 : b.R = 0 := Nat.eq_of_beq_eq_true hbR
  have hM : a.M = b.M := Nat.eq_of_beq_eq_true hMM
  have hxa := hx ha_ok
  have hyb := hy hb_ok
  unfold Bin B.mid B.rad at hxa hyb
  rw [haR0] at hxa
  rw [hbR0, ← hM] at hyb
  simp only [Nat.cast_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at hxa hyb
  exact hxa.trans hyb.symm

@[simp] theorem B.normNat_eq (n : Nat) : B.normNat n = n := by
  cases n <;> rfl

@[simp] theorem B.normB_eq (a : B) : B.normB a = a := by
  cases a
  simp [B.normB]

@[simp] theorem B.withNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    B.withNat n k = k n := by
  cases n <;> rfl

@[simp] theorem B.withStrict_eq {α : Type} (a : B) (k : B → α) :
    B.withStrict a k = k a := by
  rcases a with ⟨_ | m, _ | r, _ | _⟩ <;> rfl

@[simp] theorem B.withStrict2_eq {α : Type} (ab : B × B) (k : B → B → α) :
    B.withStrict2 ab k = k ab.1 ab.2 := by
  rcases ab with ⟨a0, b0⟩
  simp [B.withStrict2]

end YuHalf.Cert

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Cert.ProfileEval`: Certified Gaussian Isoperimetric Profile `S_iso` (Computational Core)

Pure Lean 4 core (`YuHalf.Cert.Ball96` only — zero Mathlib imports).
Implements certified enclosures of:
* `expNeg32 u`: `exp(-u)` on `u ∈ [0, 4]` via degree-31 Horner polynomial + remainder `2⁻⁵⁰`
  (`4³² / 32! ≈ 7.01 × 10⁻¹⁷ < 2⁻⁵³`).
* `erfInt32 e`: `∫₀ᵉ exp(-t²) dt` on `e ∈ [0, 2]` via degree-31 odd Horner polynomial + remainder `2⁻⁵⁰`
  (`2 · 4³² / 32! ≈ 1.40 × 10⁻¹⁶ < 2⁻⁵²`).
* `YValDerivLeft c`: `(Y(c), Y'(c))` on `c ∈ [1/256, 1/2]` (`Y(c) = exp(-e²)`, `Y'(c) = 2 √π e` where
  `∫₀ᵉ exp(-t²) dt = (√π / 2)(1 - 2c)`), using an untrusted 60-bit fixed-point Newton guess verified
  *a posteriori* by monotonicity of `erfInt32` at exact radius-0 bracket endpoints `[e_lo, e_hi] ⊆ [0, 2]`.
* `A1`, `A2`, `rhoIso`, `kap0Iso`, `SValPt`, `SDerivPt`, `SValDerivPt`, `SD2Encl` matching
  `refs/adel_090_1_gm/cert_yu_gm_arb.py` (lines 81–86, 435–556) verbatim, with `B.withStrict` and
  kernel-verified pre-evaluated rational tables eliminating call-by-name WHNF re-evaluation.
-/

namespace YuHalf.Cert.ProfileEval

/-! ## Exact Knots and Collar Constants -/

/-- `a₁ = 1 / 256`. -/
def cA1 : B := B.ofRat 1 256

/-- `a₂ = 1 / 4`. -/
def cA2 : B := B.ofRat 1 4

/-- `c_collar = 1 / 512`. -/
def cHalfCollar : B := B.ofRat 1 512

/-- `x_small_ratio = 1 / 500 = 0.002`. -/
def xSmallRatio : B := B.ofRat 1 500

/-! ## Pre-Evaluated Exact Horner Coefficient Tables (Kernel-Verified) -/

/-- Pre-evaluated `B.inv (B.ofInt (k + 1))` for `k = 0..30`, eliminating 124 192-bit divisions per `expNeg32`! -/
def invIntB : Nat → B
  | 0  => ⟨6277101735386680763835789423286894578616619782057578463232, 3, true⟩
  | 1  => ⟨6277101735386680763835789423247280497359487613260806488064, 3, true⟩
  | 2  => ⟨6277101735386680763835789423234075803607110223661882496341, 3, true⟩
  | 3  => ⟨6277101735386680763835789423227473456730921528862420500480, 3, true⟩
  | 4  => ⟨6277101735386680763835789423223512048605208311982743302963, 3, true⟩
  | 5  => ⟨6277101735386680763835789423220871109854732834062958504618, 3, true⟩
  | 6  => ⟨6277101735386680763835789423218984725032964635548826505801, 3, true⟩
  | 7  => ⟨6277101735386680763835789423217569936416638486663227506688, 3, true⟩
  | 8  => ⟨6277101735386680763835789423216469545270607037529983840711, 3, true⟩
  | 9  => ⟨6277101735386680763835789423215589232353781878223388907929, 3, true⟩
  | 10 => ⟨6277101735386680763835789423214868976330924929699811235653, 3, true⟩
  | 11 => ⟨6277101735386680763835789423214268762978544139263496508757, 3, true⟩
  | 12 => ⟨6277101735386680763835789423213760890141914239663537893691, 3, true⟩
  | 13 => ⟨6277101735386680763835789423213325570567660040006430509348, 3, true⟩
  | 14 => ⟨6277101735386680763835789423212948293603306400303604109585, 3, true⟩
  | 15 => ⟨6277101735386680763835789423212618176259496965563631009792, 3, true⟩
  | 16 => ⟨6277101735386680763835789423212326896250253346675419451151, 3, true⟩
  | 17 => ⟨6277101735386680763835789423212067980686481240997009176803, 3, true⟩
  | 18 => ⟨6277101735386680763835789423211836319392579883284747352387, 3, true⟩
  | 19 => ⟨6277101735386680763835789423211627824228068661343711710412, 3, true⟩
  | 20 => ⟨6277101735386680763835789423211439185745891841492298510531, 3, true⟩
  | 21 => ⟨6277101735386680763835789423211267696216640187081922874274, 3, true⟩
  | 22 => ⟨6277101735386680763835789423211111118820366937402884249867, 3, true⟩
  | 23 => ⟨6277101735386680763835789423210967589540449791863765510826, 3, true⟩
  | 24 => ⟨6277101735386680763835789423210835542602926017967776270909, 3, true⟩
  | 25 => ⟨6277101735386680763835789423210713653122134842063786203293, 3, true⟩
  | 26 => ⟨6277101735386680763835789423210600792491772642152684288834, 3, true⟩
  | 27 => ⟨6277101735386680763835789423210495993335007742235232511122, 3, true⟩
  | 28 => ⟨6277101735386680763835789423210398421706295594036225683597, 3, true⟩
  | 29 => ⟨6277101735386680763835789423210307354852830922383819311240, 3, true⟩
  | 30 => ⟨6277101735386680763835789423210222163280234939225116575810, 3, true⟩
  | k  => B.inv (B.ofInt (Int.ofNat (k + 1)))

private theorem invIntB_fin : ∀ kf : Fin 31,
    invIntB kf.val = B.inv (B.ofInt (Int.ofNat (kf.val + 1))) := by
  decide +kernel

theorem invIntB_eq (k : Nat) : invIntB k = B.inv (B.ofInt (Int.ofNat (k + 1))) := by
  by_cases h : k < 31
  · exact invIntB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 31 := ⟨k - 31, by omega⟩
    rfl

/-- Pre-evaluated `B.ofRat (2m - 1) ((2m + 1) * m)` for `k = m - 1 ∈ 0..30`. -/
def erfRatioB : Nat → B
  | 0  => ⟨6277101735386680763835789423234075803607110223661882496341, 1, true⟩
  | 1  => ⟨6277101735386680763835789423231434864856634745742097697996, 1, true⟩
  | 2  => ⟨6277101735386680763835789423226530264320037429605354501071, 1, true⟩
  | 3  => ⟨6277101735386680763835789423223071892146795732329445836572, 1, true⟩
  | 4  => ⟨6277101735386680763835789423220631024513780517888432613860, 1, true⟩
  | 5  => ⟨6277101735386680763835789423218839618508213235663124044353, 1, true⟩
  | 6  => ⟨6277101735386680763835789423217475617175550076737520906747, 1, true⟩
  | 7  => ⟨6277101735386680763835789423216404816379664011110381272124, 1, true⟩
  | 8  => ⟨6277101735386680763835789423215542900095001606680936543046, 1, true⟩
  | 9  => ⟨6277101735386680763835789423214834678425074598817736108402, 1, true⟩
  | 10 => ⟨6277101735386680763835789423214242666745831930983656738022, 1, true⟩
  | 11 => ⟨6277101735386680763835789423213740575228449043679539549088, 1, true⟩
  | 12 => ⟨6277101735386680763835789423213309447620465440019130235854, 1, true⟩
  | 13 => ⟨6277101735386680763835789423212935284052811447210403199248, 1, true⟩
  | 14 => ⟨6277101735386680763835789423212607527312922467668793167863, 1, true⟩
  | 15 => ⟨6277101735386680763835789423212318069583306570345473646343, 1, true⟩
  | 16 => ⟨6277101735386680763835789423212060583098944895120483168965, 1, true⟩
  | 17 => ⟨6277101735386680763835789423211830058276528495238470005781, 1, true⟩
  | 18 => ⟨6277101735386680763835789423211622478198209399242659514464, 1, true⟩
  | 19 => ⟨6277101735386680763835789423211434584807302162959337212972, 1, true⟩
  | 20 => ⟨6277101735386680763835789423211263708088052939304937394361, 1, true⟩
  | 21 => ⟨6277101735386680763835789423211107639322671976298905613769, 1, true⟩
  | 22 => ⟨6277101735386680763835789423210964535725983469618252346166, 1, true⟩
  | 23 => ⟨6277101735386680763835789423210832847767466349112756082339, 1, true⟩
  | 24 => ⟨6277101735386680763835789423210711263132315407242139339222, 1, true⟩
  | 25 => ⟨6277101735386680763835789423210598663045916751588323875354, 1, true⟩
  | 26 => ⟨6277101735386680763835789423210494087895793834964006115163, 1, true⟩
  | 27 => ⟨6277101735386680763835789423210396709923335731787120300658, 1, true⟩
  | 28 => ⟨6277101735386680763835789423210305811346839995745642932048, 1, true⟩
  | 29 => ⟨6277101735386680763835789423210220766697077628025793580147, 1, true⟩
  | 30 => ⟨6277101735386680763835789423210141028449191145740637780161, 1, true⟩
  | k  =>
    let m := Nat.add k 1
    B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m)

private theorem erfRatioB_fin : ∀ kf : Fin 31,
    erfRatioB kf.val =
      let m := Nat.add kf.val 1
      B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m) := by
  decide +kernel

theorem erfRatioB_eq (k : Nat) :
    erfRatioB k =
      let m := Nat.add k 1
      B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m) := by
  by_cases h : k < 31
  · exact erfRatioB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 31 := ⟨k - 31, by omega⟩
    rfl

/-! ## Certified 32-Term Series for `exp(-u)` (`u ∈ [0, 4]`) and `∫₀ᵉ exp(-t²) dt` (`e ∈ [0, 2]`) -/

/-- Backward Horner loop for `∑_{j=0}^{31} (-u)^j / j!`. -/
def expNegHorner (u : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    expNegHorner u k (B.sub B.one (B.mul (B.mul u (invIntB k)) acc))

/-- Certified enclosure of `Real.exp (-u)` for `u ∈ [0, 4]` (`R` padded by `2⁴⁶ / 2⁹⁶ = 2⁻⁵⁰ > 4³²/32!`). -/
def expNeg32 (u : B) : B :=
  let okDom := band (B.nonneg u) (B.le u B.four)
  let poly := expNegHorner u 31 B.one
  ⟨poly.M, Nat.add poly.R (Nat.shiftLeft 1 46), band okDom poly.ok⟩

/-- Backward Horner loop for `∑_{j=0}^{31} (-w)^j / ((2j + 1) · j!)`. -/
def erfIntHorner (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    erfIntHorner w k (B.sub B.one (B.mul (B.mul w (erfRatioB k)) acc))

/-- Certified enclosure of `∫₀ᵉ exp(-t²) dt` for `e ∈ [0, 2]` (`R` padded by `2⁴⁶ / 2⁹⁶ = 2⁻⁵⁰ > 2·4³²/32!`). -/
def erfInt32 (e : B) : B :=
  bsel (B.exactEq e B.zero) B.zero
    (let okDom := band (B.nonneg e) (B.le e B.two)
     let w := B.sq e
     let q := erfIntHorner w 31 B.one
     let poly := B.mul e q
     ⟨poly.M, Nat.add poly.R (Nat.shiftLeft 1 46), band okDom poly.ok⟩)

/-! ## Fast Untrusted 60-Bit Fixed-Point Newton Guess + Certified Monotone Bracket -/

/-- Untrusted 60-bit fixed-point Horner approximation to `2⁶⁰ · exp(-u)` for `u = u60 / 2⁶⁰ ∈ [0, 4]`. -/
def expNeg60Loop (u60 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    expNeg60Loop u60 k
      (Nat.sub (Nat.shiftLeft 1 60)
        (Nat.div (Nat.mul u60 acc) (Nat.shiftLeft (k + 1) 60)))

/-- Untrusted 60-bit fixed-point Horner approximation to `2⁶⁰ · (∫₀ˣ exp(-t²) dt) / x`. -/
def erfQ60Loop (w60 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let m := k + 1
    let num := 2 * m - 1
    let den := (2 * m + 1) * m
    erfQ60Loop w60 k
      (Nat.sub (Nat.shiftLeft 1 60)
        (Nat.div (Nat.mul (Nat.mul w60 num) acc) (Nat.shiftLeft den 60)))

/-- One untrusted 60-bit fixed-point Newton step for `∫₀ˣ exp(-t²) dt = t60 / 2⁶⁰` with `nTerms` terms. -/
def newtonStep60 (t60 x60 nTerms : Nat) : Nat :=
  let s60 := Nat.shiftLeft 1 60
  let two60 := Nat.shiftLeft 2 60
  let w60 := Nat.shiftRight (Nat.mul x60 x60) 60
  let fx60 := Nat.shiftRight (Nat.mul x60 (erfQ60Loop w60 nTerms s60)) 60
  let dfx60 := B.natMax 1 (expNeg60Loop w60 nTerms s60)
  let raw :=
    bsel (Nat.blt t60 fx60)
      (Nat.sub x60 (Nat.div (Nat.shiftLeft (Nat.sub fx60 t60) 60) dfx60))
      (Nat.add x60 (Nat.div (Nat.shiftLeft (Nat.sub t60 fx60) 60) dfx60))
  B.natMin two60 raw

/-- Fast untrusted guess returning `x · 2⁹⁶` for `∫₀ˣ exp(-t²) dt ≈ T` (zero soundness proof needed!). -/
def newtonErfGuess96 (T : B) : Nat :=
  let t60 := B.natMin (Nat.shiftLeft 2 60) (Nat.shiftRight (B.loNat T) 36)
  let x1 := newtonStep60 t60 t60 12
  let x2 := newtonStep60 t60 x1 12
  let x3 := newtonStep60 t60 x2 16
  let x4 := newtonStep60 t60 x3 20
  let x5 := newtonStep60 t60 x4 24
  let x6 := newtonStep60 t60 x5 28
  let x7 := newtonStep60 t60 x6 30
  let x8 := newtonStep60 t60 x7 31
  Nat.shiftLeft x8 36

/-- Certified enclosure of `e ∈ [0, 2]` solving `∫₀ᵉ exp(-t²) dt = (√π / 2)(1 - 2c)` on `c ∈ [1/256, 1/2]`. -/
def erfcinv2c (c : B) : B :=
  bsel (B.exactEq c B.half) B.zero
    (let T := B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two c))
     let tLo := T.lowerBall
     let tHi := T.upperBall
     let pad : Nat := Nat.shiftLeft 1 54
     let narrow := bsel (Nat.blt (Nat.shiftLeft 1 50) T.R) false true
     let gLo := Nat.add B.cO (newtonErfGuess96 tLo)
     let gHi := bsel narrow gLo (Nat.add B.cO (newtonErfGuess96 tHi))
     let eLo : B := ⟨B.natMax B.cO (Nat.sub gLo pad), 0, T.ok⟩
     let eHi : B := ⟨B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add gHi pad), 0, T.ok⟩
     let okBracket :=
       band (band (B.nonneg eLo) (B.le eLo eHi))
         (band (B.le eHi B.two)
           (band (B.le (erfInt32 eLo) tLo) (B.le tHi (erfInt32 eHi))))
     B.hull ⟨eLo.M, 0, okBracket⟩ ⟨eHi.M, 0, okBracket⟩)

/-- Certified `(Y(c), Y'(c))` for `Y(c) = √(2π) I(c) = exp(-e²)` and `Y'(c) = 2 √π e` on `c ∈ [1/256, 1/2]`. -/
def YValDerivLeft (c : B) : B × B :=
  bsel (B.exactEq c B.half) (B.one, B.zero)
    (let e := erfcinv2c c
     (expNeg32 (B.sq e), B.mul (B.mul B.two B.fastSqrtPi) e))

/-- Certified `Y(c) = exp(-e²)` alone on `c ∈ [1/256, 1/2]` (used in `SD2Encl`). -/
def YValLeft (c : B) : B :=
  bsel (B.exactEq c B.half) B.one (expNeg32 (B.sq (erfcinv2c c)))

/-! ## Closed-Form Concave Symmetric Profile `S_iso` (`[0, 1] → [0, 1]`) -/

def y1Pair : B × B := YValDerivLeft cA1
def y2Pair : B × B := YValDerivLeft cA2

def cY1  : B := y1Pair.1
def cY1p : B := y1Pair.2
def cY2  : B := y2Pair.1
def cY2p : B := y2Pair.2

def wY1 : B := B.sub cY1 (B.mul cA1 cY1p)
def wY2 : B := B.sub cY2 (B.mul cA2 cY2p)

/-- `ρ_iso = (Y(a₂) - a₂ Y'(a₂)) / ((Y(a₂) - a₂ Y'(a₂)) - (Y(a₁) - a₁ Y'(a₁)))`. -/
def rhoIso : B := B.div wY2 (B.sub wY2 wY1)

/-- `κ₀ = Y'(a₂) + ρ_iso · (Y'(a₁) - Y'(a₂))`. -/
def kap0Iso : B := B.add cY2p (B.mul rhoIso (B.sub cY1p cY2p))

/-- Pre-evaluated `B` literals equal to `(cY1, cY1p, rhoIso, kap0Iso)` (verified by `decide +kernel` below). -/
def fastCY1     : B := ⟨6277101735386680763835789423209969737930580404449304037901, 329224915923922973, true⟩
def fastCY1p    : B := ⟨6277101735386680763835789423735943984201840835686832699982, 63859380440145810, true⟩
def fastRhoIso  : B := ⟨6277101735386680763835789423287541036302375724045104879676, 1076369110199685333, true⟩
def fastKap0Iso : B := ⟨6277101735386680763835789423739161472143824930763788875278, 5549822604476489967, true⟩

theorem fastCY1_eq     : fastCY1 = cY1         := by decide +kernel
theorem fastCY1p_eq    : fastCY1p = cY1p       := by decide +kernel
theorem fastRhoIso_eq  : fastRhoIso = rhoIso   := by decide +kernel
theorem fastKap0Iso_eq : fastKap0Iso = kap0Iso := by decide +kernel

/-- Evaluate `(S_iso(p), S_iso'(p))` simultaneously at an exact radius-0 point `p0 ∈ [0, 1]`. -/
def SValDerivExactPt (p0 : B) : B × B :=
  let okPt := band p0.ok (band (Nat.beq p0.R 0) (band (B.nonneg p0) (B.le p0 B.one)))
  let isRight := B.lt B.half p0
  let p := bsel isRight (B.sub B.one p0) p0
  let resLeft : B × B :=
    bsel (B.exactEq p B.zero) (B.zero, fastKap0Iso)
      (bsel (B.exactEq p B.half) (B.one, B.zero)
        (bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)
          (let yp := YValDerivLeft p
           bsel (B.le cA2 p) yp
             (B.sub (B.mul fastKap0Iso p) (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1))) yp.1)),
              B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))))
  let sv := resLeft.1
  let sdv := bsel isRight (B.neg resLeft.2) resLeft.2
  (⟨sv.M, sv.R, band okPt sv.ok⟩, ⟨sdv.M, sdv.R, band okPt sdv.ok⟩)

/-- Evaluate `S_iso(p)` at an exact radius-0 point `p0 ∈ [0, 1]`. -/
def SValExactPt (p0 : B) : B :=
  (SValDerivExactPt p0).1

/-- Evaluate `S_iso'(p)` at an exact radius-0 point `p0 ∈ [0, 1]`. -/
def SDerivExactPt (p0 : B) : B :=
  (SValDerivExactPt p0).2

/-- Simultaneous sound enclosure of `(S_iso(c), S_iso'(c))` on ANY ball `c` enclosing a real `x ∈ [0, 1]`. -/
def SValDerivPt (c : B) : B × B :=
  let cl := c.lower01
  let ch := c.upper01
  bsel (B.exactEq cl ch) (SValDerivExactPt cl)
    (let pl := SValDerivExactPt cl
     let ph := SValDerivExactPt ch
     let lo := B.min pl.1 ph.1
     let hi := bsel (band (B.lt cl B.half) (B.lt B.half ch)) B.one (B.max pl.1 ph.1)
     (B.hull lo hi, B.hull ph.2 pl.2))

/-- Sound enclosure of concave symmetric `S_iso(c)` on ANY ball `c` enclosing a real `x ∈ [0, 1]`. -/
def SValPt (c : B) : B :=
  (SValDerivPt c).1

/-- Sound enclosure of non-increasing `S_iso'(c)` on ANY ball `c` enclosing a real `x ∈ [0, 1]`. -/
def SDerivPt (c : B) : B :=
  (SValDerivPt c).2

/-- Lambda-free interval union helper (`⟨0, 0, false⟩` acts as identity when `cur.ok = false`!). -/
def mergeB (cur nxt : B) : B :=
  bsel cur.ok (B.hull cur nxt) nxt

/-- Certified enclosure of piecewise `S_iso''(u) ≤ 0` across all smooth pieces intersecting `[uLo, uHi] ⊆ [0, 1]`. -/
def SD2Encl (uLo uHi : B) : B :=
  let ul := uLo.lower01
  let uh := uHi.upper01
  let okOrd := B.le ul uh
  let wPair :=
    bsel (B.le uh B.half) (ul, uh)
      (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)
        ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))
  let wLo := wPair.1
  let wHi := wPair.2
  let isPt := B.exactEq wLo wHi
  let acc0 : B := ⟨0, 0, false⟩
  let acc1 :=
    bsel (bor (B.lt wLo cA1) (band isPt (B.exactEq wLo cA1)))
      (mergeB acc0 B.zero)
      acc0
  let twoPi := B.mul B.two B.fastPi
  let acc2 :=
    bsel (bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
              (band isPt (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))))
      (let pLo := (B.max wLo cA1).lower01
       let pHi := (B.min wHi cA2).upper01
       let yLo := YValLeft pLo
       let yHi := bsel (B.exactEq pLo pHi) yLo (YValLeft pHi)
       let twoPiRho := B.mul twoPi fastRhoIso
       mergeB acc1 (B.hull (B.neg (B.div twoPiRho yLo)) (B.neg (B.div twoPiRho yHi))))
      acc1
  let acc3 :=
    bsel (bor (B.lt cA2 wHi) (band isPt (B.exactEq wHi cA2)))
      (let pLo := (B.max wLo cA2).lower01
       let pHi := wHi.upper01
       let yLo := YValLeft pLo
       let yHi :=
         bsel (B.exactEq pHi B.half) B.one
           (bsel (B.exactEq pLo pHi) yLo (YValLeft pHi))
       mergeB acc2 (B.hull (B.neg (B.div twoPi yLo)) (B.neg (B.div twoPi yHi))))
      acc2
  ⟨acc3.M, acc3.R, band okOrd acc3.ok⟩

end YuHalf.Cert.ProfileEval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 9 of (M): definitions (stage B, `13/25 ≤ |ρ| ≤ R_old`)

Definitions for the dimension induction of (M) Section 9 (`refs/M/qstability_below_one_v6.txt`, l. 2135-3263)
with the cells of (C) Proposition `induction` (`refs/check/corrections_and_improvements.tex`, l. 440-488: cell 0
starts at `r = 1.1139`). The cell data are those of `refs/check/programs/induction.py` (`ROWS`, `COEFS`), which are
authoritative; `COEFS` agree with (M) Table 3 (l. 3231-3263) and `ROWS` with (M) Table 2 (l. 2351-2376) except
`r₀` of cell 0.

Notation local to Section 9 lives in the namespace `QStab.Sec9`.

* `psi = D - 1` ((M) l. 2162), the splitting `G` ((M) (9.3)-(9.4), l. 2224-2229), the functions `N, M, R` of
  (M) Lemma 9.2(d) ((9.5)-(9.7), l. 2236-2244);
* correlations: `r = D(ρ)`, `s = √(1-ρ²) = r² - 1`, `δ = (1-ρ)/2`, `ρ = rhoOf r = √(1 - (r²-1)²)` ((M) (9.2));
* the cells (`Cell`, `cell : Fin 10 → Cell`), profiles `Phat`, `Bhat` ((M) (9.9)), the polynomial divided
  differences `A`, `C` ((M) (9.10)-(9.11)), the cap `bcap = b` ((M) (9.8)) and the domain `Ω` ((M) l. 2347);
* the pair quantities `D, S, w` of (M) (9.12) (`pairD`, `pairS`, `pairW`);
* the closure data `V₀, V₁, J₁` of (M) Lemma 9.9 (l. 2950-2956);
* active coordinates, sections, and the seven base functions of (M) Lemma 9.11 (l. 3058-3059).
-/

namespace QStab.Sec9

open Finset

/-! ## The splitting `G` ((M) Sec. 9.2) -/

/-- `L_G = 0.654` ((M) (9.3), l. 2224). -/
def LG : ℚ := 327 / 500

/-- `U_G = -0.24` ((M) (9.3)). -/
def UG : ℚ := -6 / 25

/-- `V_G = 0.113` ((M) (9.3)). -/
def VG : ℚ := 113 / 1000

/-- `g₀ = 2 L_G = 1.308` ((M) (9.3)). -/
def g0 : ℚ := 327 / 250

/-- `ψ(x) = D(x) - 1` ((M) l. 2162). -/
noncomputable def psi (x : ℝ) : ℝ := Spec.D x - 1

/-- `λ(h) = L_G + U_G h + V_G h²` ((M) (9.3)). -/
noncomputable def lam (h : ℝ) : ℝ := (LG : ℝ) + (UG : ℝ) * h + (VG : ℝ) * h ^ 2

/-- `h(p) = 2√(p(1-p)) = H(2p - 1)` ((M) l. 2226). -/
noncomputable def hfun (p : ℝ) : ℝ := 2 * Real.sqrt (p * (1 - p))

/-- The asymmetric splitting `G(p) = ψ(2p-1) (2p + hλ(h))/(1 + hλ(h))`, `h = h(p)` ((M) (9.4), l. 2227-2229).
Used for `p ∈ [0, 1]`. -/
noncomputable def G (p : ℝ) : ℝ :=
  psi (2 * p - 1) * ((2 * p + hfun p * lam (hfun p)) / (1 + hfun p * lam (hfun p)))

/-- `c(y) = √(1 - y²)` ((M) Lemma 9.2(d), l. 2236). -/
noncomputable def cy (y : ℝ) : ℝ := Real.sqrt (1 - y ^ 2)

/-- `h = 2yc` ((M) Lemma 9.2(d)). -/
noncomputable def hy (y : ℝ) : ℝ := 2 * y * cy y

/-- `η = (1 + hλ(h))⁻¹` ((M) Lemma 9.2(d)). -/
noncomputable def etay (y : ℝ) : ℝ := 1 / (1 + hy y * lam (hy y))

/-- `a = 1 - y/(1 + c)` ((M) Lemma 9.2(d)). -/
noncomputable def ay (y : ℝ) : ℝ := 1 - y / (1 + cy y)

/-- `N(y) = 2a(y + cλ(h))η` ((M) (9.5), l. 2237). -/
noncomputable def Nfun (y : ℝ) : ℝ := 2 * ay y * (y + cy y * lam (hy y)) * etay y

/-- `M(y) = η[-2 + 2L_G y/(1+c) - 4c²(U_G + 2V_G yc) + 2(y + cλ(h))/(1+c) + 4L_G cλ(h)]`
((M) (9.6), l. 2238-2243). -/
noncomputable def Mfun (y : ℝ) : ℝ :=
  etay y * (-2 + 2 * (LG : ℝ) * y / (1 + cy y) - 4 * cy y ^ 2 * ((UG : ℝ) + 2 * (VG : ℝ) * y * cy y) +
    2 * (y + cy y * lam (hy y)) / (1 + cy y) + 4 * (LG : ℝ) * cy y * lam (hy y))

/-- `R(y) = 2ca(c + yλ(h))η` ((M) (9.7), l. 2244). -/
noncomputable def Rfun (y : ℝ) : ℝ := 2 * cy y * ay y * (cy y + y * lam (hy y)) * etay y

/-! ## Correlation parameters ((M) (9.2), l. 2184-2196) -/

/-- `ρ(r) = √(1 - (r² - 1)²)`, the inverse of `ρ ↦ r = D(ρ)` on `[0, 1]`. -/
noncomputable def rhoOf (r : ℝ) : ℝ := Real.sqrt (1 - (r ^ 2 - 1) ^ 2)

/-! ## The cells ((M) Table 2 with (C) Proposition `induction`) -/

/-- A correlation cell ((M) Sec. 9.4, l. 2313-2321): the `r`-range `[r₀, r₁]`, the parameters `(α, Λ, μ)`, the
dyadic `δ`-range `[d₀, d₁]`, and the profile coefficients `10⁹ c_j` (`j = 1, …, 12`; `coef ⟨j-1, _⟩ = 10⁹ c_j`). -/
structure Cell where
  /-- left end of the `r`-range -/
  r0 : ℚ
  /-- right end of the `r`-range -/
  r1 : ℚ
  /-- `α` -/
  alpha : ℚ
  /-- `Λ` -/
  Lam : ℚ
  /-- `μ` -/
  mu : ℚ
  /-- left end of the `δ`-range -/
  d0 : ℚ
  /-- right end of the `δ`-range -/
  d1 : ℚ
  /-- `coef ⟨j - 1, _⟩ = 10⁹ c_j` for `j = 1, …, 12` -/
  coef : Fin 12 → ℤ

/-- Cell 0: `induction.py` `ROWS[0]` = ('1.1139', '1.1270', '.681', '1.091', '.20414', '15/1024', '77/4096'),
`COEFS[0]` ((C) l. 444: `r₀ = 1.1139`). -/
def cell0 : Cell where
  r0 := 11139 / 10000
  r1 := 11270 / 10000
  alpha := 681 / 1000
  Lam := 1091 / 1000
  mu := 20414 / 100000
  d0 := 15 / 1024
  d1 := 77 / 4096
  coef := ![264670981, 228606882, -5719068, 89920525, 1152315223, -812498686, -3429772965, 4540961293,
    4303981751, -6904162262, -1667199233, 3615317480]

/-- Cell 1: `ROWS[1]` = ('1.1270', '1.1550', '.667', '1.127', '.20498', '19/1024', '59/2048'), `COEFS[1]`. -/
def cell1 : Cell where
  r0 := 11270 / 10000
  r1 := 11550 / 10000
  alpha := 667 / 1000
  Lam := 1127 / 1000
  mu := 20498 / 100000
  d0 := 19 / 1024
  d1 := 59 / 2048
  coef := ![285332075, 224439952, 48108221, 230688361, 757734549, -1066550367, -2141352413, 4407304257,
    2720213240, -6302691559, -964876438, 3291007765]

/-- Cell 2: `ROWS[2]` = ('1.1550', '1.2000', '.634', '1.248', '.20755', '117/4096', '209/4096'), `COEFS[2]`. -/
def cell2 : Cell where
  r0 := 11550 / 10000
  r1 := 12000 / 10000
  alpha := 634 / 1000
  Lam := 1248 / 1000
  mu := 20755 / 100000
  d0 := 117 / 4096
  d1 := 209 / 4096
  coef := ![328079478, 204663299, 145262260, 710739422, 57069301, -2495675384, 366988746, 6137658204,
    -675712181, -6926286156, 670919798, 3251353580]

/-- Cell 3: `ROWS[3]` = ('1.2000', '1.2600', '.609', '1.227', '.20877', '13/256', '391/4096'), `COEFS[3]`. -/
def cell3 : Cell where
  r0 := 12000 / 10000
  r1 := 12600 / 10000
  alpha := 609 / 1000
  Lam := 1227 / 1000
  mu := 20877 / 100000
  d0 := 13 / 256
  d1 := 391 / 4096
  coef := ![408490111, 258943480, 145052956, 552585619, 188894730, -1676807553, 484719146, 4652531082,
    -1143338639, -5626654164, 1096119584, 2912417237]

/-- Cell 4: `ROWS[4]` = ('1.2600', '1.3050', '.577', '1.226', '.20991', '195/2048', '37/256'), `COEFS[4]`. -/
def cell4 : Cell where
  r0 := 12600 / 10000
  r1 := 13050 / 10000
  alpha := 577 / 1000
  Lam := 1226 / 1000
  mu := 20991 / 100000
  d0 := 195 / 2048
  d1 := 37 / 256
  coef := ![480803907, 341086560, 248731597, 429456150, -138236335, -1066535258, 1865641547, 3921619034,
    -3254130389, -5472990391, 2398894516, 3273669600]

/-- Cell 5: `ROWS[5]` = ('1.3050', '1.3330', '.559', '1.207', '.21050', '591/4096', '759/4096'), `COEFS[5]`. -/
def cell5 : Cell where
  r0 := 13050 / 10000
  r1 := 13330 / 10000
  alpha := 559 / 1000
  Lam := 1207 / 1000
  mu := 21050 / 100000
  d0 := 591 / 4096
  d1 := 759 / 4096
  coef := ![527048118, 399019768, 352504423, 420696519, -438787892, -909118217, 2926976775, 3903778879,
    -4732003696, -5733790294, 3317057392, 3658212902]

/-- Cell 6: `ROWS[6]` = ('1.3330', '1.3500', '.538', '1.218', '.21128', '379/2048', '221/1024'), `COEFS[6]`. -/
def cell6 : Cell where
  r0 := 13330 / 10000
  r1 := 13500 / 10000
  alpha := 538 / 1000
  Lam := 1218 / 1000
  mu := 21128 / 100000
  d0 := 379 / 2048
  d1 := 221 / 1024
  coef := ![552295655, 432433998, 383845433, 370082405, -406372575, -479870138, 2968547181, 2978238071,
    -4895357858, -4816778242, 3552162501, 3436627211]

/-- Cell 7: `ROWS[7]` = ('1.3500', '1.3560', '.524', '1.227', '.21161', '883/4096', '933/4096'), `COEFS[7]`. -/
def cell7 : Cell where
  r0 := 13500 / 10000
  r1 := 13560 / 10000
  alpha := 524 / 1000
  Lam := 1227 / 1000
  mu := 21161 / 100000
  d0 := 883 / 4096
  d1 := 933 / 4096
  coef := ![564695852, 449919573, 392577756, 346962528, -300565912, -213264491, 2694153254, 2290986335,
    -4537947575, -3981628016, 3438529936, 3113854368]

/-- Cell 8: `ROWS[8]` = ('1.3560', '1.3610', '.519', '1.229', '.21160', '233/1024', '977/4096'), `COEFS[8]`. -/
def cell8 : Cell where
  r0 := 13560 / 10000
  r1 := 13610 / 10000
  alpha := 519 / 1000
  Lam := 1229 / 1000
  mu := 21160 / 100000
  d0 := 233 / 1024
  d1 := 977 / 4096
  coef := ![570057005, 456345581, 393192664, 336942586, -247489835, -106651842, 2548375382, 2007949555,
    -4352099493, -3635024282, 3376964421, 2981241909]

/-- Cell 9: `ROWS[9]` = ('1.3610', '1.3635', '.515', '1.231', '.21156', '61/256', '125/512'), `COEFS[9]`. -/
def cell9 : Cell where
  r0 := 13610 / 10000
  r1 := 13635 / 10000
  alpha := 515 / 1000
  Lam := 1231 / 1000
  mu := 21156 / 100000
  d0 := 61 / 256
  d1 := 125 / 512
  coef := ![573657000, 461015649, 394068223, 334003193, -201710554, -47723910, 2418076060, 1842081436,
    -4184364350, -3417715265, 3319712332, 2897080115]

/-- The ten cells. -/
def cell : Fin 10 → Cell :=
  ![cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9]

/-- `ρ` belongs to the cell `c`: `0 < ρ < 1` and `r = D(ρ) ∈ [r₀, r₁]` ((M) Prop. 9.6, l. 2425). -/
def InCell (c : Cell) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ (c.r0 : ℝ) ≤ Spec.D ρ ∧ Spec.D ρ ≤ (c.r1 : ℝ)

/-! ## Profiles and their divided differences ((M) (9.9)-(9.11)) -/

/-- `P̂(m) = 1 + Σ_{j=1}^{12} c_j m^j` ((M) (9.9), l. 2318). -/
noncomputable def Phat (c : Cell) (m : ℝ) : ℝ :=
  1 + ∑ j : Fin 12, ((c.coef j : ℝ) / 10 ^ 9) * m ^ (j.val + 1)

/-- `B̂(m) = (1 - m²) P̂(m)` ((M) (9.9)). -/
noncomputable def Bhat (c : Cell) (m : ℝ) : ℝ := (1 - m ^ 2) * Phat c m

/-- The coefficients of `P̂`: `c₀ = 1`, `c_j = coef(j-1)/10⁹` for `1 ≤ j ≤ 12`, `0` otherwise. -/
def pcoef (c : Cell) (j : ℕ) : ℚ :=
  if j = 0 then 1 else if h : j ≤ 12 then (c.coef ⟨j - 1, by omega⟩ : ℚ) / 10 ^ 9 else 0

/-- The power coefficients `b_k = c_k - c_{k-2}` of `B̂(m) = Σ_{k=0}^{14} b_k m^k`. -/
def bcoef (c : Cell) (k : ℕ) : ℚ :=
  pcoef c k - if 2 ≤ k then pcoef c (k - 2) else 0

/-- `Σ_{k=0}^{n} b_k m^k`. -/
noncomputable def polyEval (b : ℕ → ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), b k * m ^ k

/-- The polynomial `C` of (M) (9.11), l. 2340-2342, for `B̂ = Σ_{k ≤ n} b_k m^k`:
`C = Σ_k b_k Σ_{1 ≤ j ≤ k, j odd} binom(k, j) m^{k-j} x^{j-1}`
(`= (B̂(m+x) - B̂(m-x))/(2x)` for `x ≠ 0`; used also at `x = 0`). -/
noncomputable def ddC (b : ℕ → ℝ) (n : ℕ) (m x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), b k * ∑ j ∈ range (k + 1),
    if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0

/-- The polynomial `A` of (M) (9.11): `A = -Σ_k b_k Σ_{2 ≤ j ≤ k, j even} binom(k, j) m^{k-j} x^{j-2}`
(`= (2B̂(m) - B̂(m+x) - B̂(m-x))/(2x²)` for `x ≠ 0`; used also at `x = 0`). -/
noncomputable def ddA (b : ℕ → ℝ) (n : ℕ) (m x : ℝ) : ℝ :=
  -∑ k ∈ range (n + 1), b k * ∑ j ∈ range (k + 1),
    if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0

/-- `C` for the profile of the cell `c`. -/
noncomputable def Cc (c : Cell) (m x : ℝ) : ℝ := ddC (fun k => (bcoef c k : ℝ)) 14 m x

/-- `A` for the profile of the cell `c`. -/
noncomputable def Ac (c : Cell) (m x : ℝ) : ℝ := ddA (fun k => (bcoef c k : ℝ)) 14 m x

/-- The cap `b(m) = min{3/8, 9/16 - |m|/2, 1 - |m|}` ((M) (9.8), l. 2290-2292). -/
noncomputable def bcap (m : ℝ) : ℝ := min (min (3 / 8) (9 / 16 - |m| / 2)) (1 - |m|)

/-- The domain `Ω = {(m, x) : -1 ≤ m ≤ 1, 0 ≤ x ≤ b(m)}` ((M) l. 2347-2348). -/
def InOmega (m x : ℝ) : Prop := -1 ≤ m ∧ m ≤ 1 ∧ 0 ≤ x ∧ x ≤ bcap m

/-! ## Closure data ((M) (9.14) and Lemma 9.9) -/

/-- The left side of (M) (9.14): `A [B̂(m) + (2α - 1) x C + (Λ - 1) x² A]`. -/
noncomputable def closureLHS (c : Cell) (m x : ℝ) : ℝ :=
  Ac c m x * (Bhat c m + (2 * (c.alpha : ℝ) - 1) * x * Cc c m x + ((c.Lam : ℝ) - 1) * x ^ 2 * Ac c m x)

/-- The right side of (M) (9.14): `μ (1 + r)² (1 - ((r - 1)/L_G) C)²`. -/
noncomputable def closureRHS (c : Cell) (r m x : ℝ) : ℝ :=
  (c.mu : ℝ) * (1 + r) ^ 2 * (1 - (r - 1) / (LG : ℝ) * Cc c m x) ^ 2

/-- `V_i = μ(1 + r_i)²(1 - k_i C)² - A[B̂ + (2α - 1)xC + (Λ - 1)x²A]` at `r = r_i` ((M) Lemma 9.9,
l. 2953): `Vend c r m x = closureRHS c r m x - closureLHS c m x`. -/
noncomputable def Vend (c : Cell) (r m x : ℝ) : ℝ := closureRHS c r m x - closureLHS c m x

/-- `J₁ = 1 - k₁ C`, `k₁ = (r₁ - 1)/L_G` ((M) Lemma 9.9, l. 2955). -/
noncomputable def J1 (c : Cell) (m x : ℝ) : ℝ := 1 - ((c.r1 : ℝ) - 1) / (LG : ℝ) * Cc c m x

/-! ## The pair quantities ((M) (9.12), l. 2379-2383) -/

/-- `D = (G(p_δ) + G(p_{1-δ}) - G(p₀) - G(p₁))/2`, `p_t = p₀ + t(p₁ - p₀)`. -/
noncomputable def pairD (δ p0 p1 : ℝ) : ℝ :=
  (G (p0 + δ * (p1 - p0)) + G (p0 + (1 - δ) * (p1 - p0)) - G p0 - G p1) / 2

/-- `S = αG(p₁) + (1 - α)G(p₀)`. -/
noncomputable def pairS (α p0 p1 : ℝ) : ℝ := α * G p1 + (1 - α) * G p0

/-- `w = z - (G(p₁) - G(p₀))/g₀`, `z = p₁ - p₀`. -/
noncomputable def pairW (p0 p1 : ℝ) : ℝ := (p1 - p0) - (G p1 - G p0) / (g0 : ℝ)

/-! ## Active coordinates and sections ((M) Sec. 9.3) -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate `i` is active for `f` (`f` depends on `x_i`) ((M) l. 2286). -/
def IsActive (f : (ι → Bool) → ℝ) (i : ι) : Prop :=
  ∃ x, f (Function.update x i true) ≠ f (Function.update x i false)

open Classical in
/-- The set of active coordinates of `f`. -/
noncomputable def activeSet (f : (ι → Bool) → ℝ) : Finset ι :=
  Finset.univ.filter (IsActive f)

/-- `f` is constant. -/
def IsConst (f : (ι → Bool) → ℝ) : Prop := ∀ x y, f x = f y

/-- The section `f₊ = f|_{x_i = 1}` (as a function on the whole cube, independent of `x_i`). -/
def secPlus (i : ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ := fun x => f (Function.update x i true)

/-- The section `f₋ = f|_{x_i = -1}` (as a function on the whole cube, independent of `x_i`). -/
def secMinus (i : ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ := fun x => f (Function.update x i false)

end Cube

/-! ## The base functions of (M) Lemma 9.11 (l. 3058-3059) -/

/-- Binary code of a point of `{-1,1}³` (`-1 ↦ 0`, `1 ↦ 1`, coordinate `k` is bit `k`), as in `induction.py`. -/
def code3 (x : Fin 3 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0)

/-- The positive sets of the seven base functions (`induction.py`, l. 354-356): `{7}`, `{7,6}`, `{7,6,5}`, their
duals `{1,…,7}`, `{2,…,7}`, `{3,…,7}`, and majority `{3,5,6,7}`. -/
def baseSets : Fin 7 → Finset ℕ :=
  ![{7}, {7, 6}, {7, 6, 5}, {1, 2, 3, 4, 5, 6, 7}, {2, 3, 4, 5, 6, 7}, {3, 4, 5, 6, 7}, {3, 5, 6, 7}]

/-- The Boolean function on `{-1,1}³` with positive set `S` (in binary coding). -/
def baseFun (S : Finset ℕ) : (Fin 3 → Bool) → ℝ := fun x => if code3 x ∈ S then 1 else -1

end QStab.Sec9

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Profile.IsoHelpers`: Analytical & Ball-Arithmetic Helpers for `IsoProfile`
-/

namespace YuHalf.Profile.IsoHelpers

open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval

noncomputable section

/-! ## 1. Elementary `Ball96` Helpers -/

theorem Bin_mid (a : B) : Bin a a.mid := by
  unfold Bin B.rad
  rw [sub_self, abs_zero]
  positivity

theorem Bmem_mid_of_rad_zero {a : B} : Bmem a a.mid :=
  Bmem_of_Bin (Bin_mid a)

theorem lbOf_mk_zero (m : Nat) (ok1 ok2 : Bool) :
    (⟨m, 0, ok1⟩ : B).lbOf = (⟨m, 0, ok2⟩ : B).mid := by
  unfold B.lbOf B.mid B.rad
  simp

theorem ubOf_mk_zero (m : Nat) (ok1 ok2 : Bool) :
    (⟨m, 0, ok1⟩ : B).ubOf = (⟨m, 0, ok2⟩ : B).mid := by
  unfold B.ubOf B.mid B.rad
  simp

theorem lbOf_mk_zero_of_R_zero (e : B) (hR : e.R = 0) (ok1 : Bool) :
    (⟨e.M, 0, ok1⟩ : B).lbOf = e.mid := by
  rcases e with ⟨m, r, ok2⟩
  dsimp only [] at hR
  subst hR
  exact lbOf_mk_zero m ok1 ok2

theorem ubOf_mk_zero_of_R_zero (e : B) (hR : e.R = 0) (ok1 : Bool) :
    (⟨e.M, 0, ok1⟩ : B).ubOf = e.mid := by
  rcases e with ⟨m, r, ok2⟩
  dsimp only [] at hR
  subst hR
  exact ubOf_mk_zero m ok1 ok2

theorem eq_mid_of_Bin_rad_zero {a : B} {x : ℝ} (hR : a.R = 0) (hx : Bin a x) : x = a.mid := by
  unfold Bin B.rad at hx
  rw [hR, Nat.cast_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at hx
  exact hx

theorem Bmem_hull_left' {a b : B} {x : ℝ} (ha : Bmem a x) : Bmem (B.hull a b) x :=
  Bmem_hull_left ha (fun _ => ⟨b.mid, Bin_mid b⟩)

theorem Bmem_hull_right' {a b : B} {x : ℝ} (hb : Bmem b x) : Bmem (B.hull a b) x :=
  Bmem_hull (Bmem_of_Bin (Bin_mid a)) hb ⟨min_le_right _ _, le_max_right _ _⟩

theorem Bmem_mergeB_right {cur nxt : B} {x : ℝ} (hnxt : Bmem nxt x) :
    Bmem (mergeB cur nxt) x := by
  unfold mergeB
  cases cur.ok
  · exact hnxt
  · exact Bmem_hull_right' hnxt

theorem Bmem_mergeB_left {cur nxt : B} {x : ℝ} (hcur_ok : cur.ok = true) (hcur : Bmem cur x) :
    Bmem (mergeB cur nxt) x := by
  unfold mergeB
  rw [hcur_ok]
  exact Bmem_hull_left' hcur

theorem le_false_of_rad_zero {a b : B} {x y : ℝ}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true)
    (ha_R : a.R = 0) (hb_R : b.R = 0)
    (hx : Bmem a x) (hy : Bmem b y)
    (hle : B.le a b = false) : y < x := by
  have hxa := eq_mid_of_Bin_rad_zero ha_R (hx ha_ok)
  have hyb := eq_mid_of_Bin_rad_zero hb_R (hy hb_ok)
  unfold B.le at hle
  rw [ha_ok, hb_ok, ha_R, hb_R] at hle
  simp only [band, Nat.add_eq, Nat.add_zero] at hle
  have hltM : b.M < a.M := by
    cases hblt : Nat.blt b.M a.M
    · rw [hblt, bsel_false] at hle; cases hle
    · exact Eq.mp Nat.blt_eq hblt
  rw [hxa, hyb]
  unfold B.mid
  have hltR : (b.M : ℝ) < (a.M : ℝ) := by exact_mod_cast hltM
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  exact div_lt_div_of_pos_right (by linarith) hS

theorem lt_false_of_rad_zero {a b : B} {x y : ℝ}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true)
    (ha_R : a.R = 0) (hb_R : b.R = 0)
    (hx : Bmem a x) (hy : Bmem b y)
    (hlt : B.lt a b = false) : y ≤ x := by
  have hxa := eq_mid_of_Bin_rad_zero ha_R (hx ha_ok)
  have hyb := eq_mid_of_Bin_rad_zero hb_R (hy hb_ok)
  unfold B.lt at hlt
  rw [ha_ok, hb_ok, ha_R, hb_R] at hlt
  simp only [band, Nat.add_eq, Nat.add_zero] at hlt
  have hleM : b.M ≤ a.M := by
    refine Nat.le_of_not_lt (fun h => ?_)
    have hbtrue : Nat.blt a.M b.M = true := Nat.blt_eq.mpr h
    rw [hbtrue] at hlt
    cases hlt
  rw [hxa, hyb]
  unfold B.mid
  have hleR : (b.M : ℝ) ≤ (a.M : ℝ) := by exact_mod_cast hleM
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hS.le

theorem le_true_of_ubOf_le_lbOf {a b : B}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true)
    (hle : a.ubOf ≤ b.lbOf) : B.le a b = true := by
  unfold B.ubOf B.lbOf B.mid B.rad at hle
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hscaled : (a.M : ℝ) + a.R + b.R ≤ (b.M : ℝ) := by
    have h1 : (((a.M : ℝ) - 2 ^ 192) + a.R) / 2 ^ 96 ≤ (((b.M : ℝ) - 2 ^ 192) - b.R) / 2 ^ 96 := by
      linarith
    have h2 := (div_le_div_iff_of_pos_right hS).mp h1
    linarith
  have hnat : a.M + (a.R + b.R) ≤ b.M := by
    have : (a.M : ℝ) + ((a.R : ℝ) + b.R) ≤ b.M := by linarith
    exact_mod_cast this
  unfold B.le
  rw [ha_ok, hb_ok]
  simp only [band, Nat.add_eq]
  cases hblt : Nat.blt b.M (a.M + (a.R + b.R))
  · rfl
  · exfalso
    exact Nat.not_lt_of_ge hnat (Eq.mp Nat.blt_eq hblt)

theorem sub_one_rad_zero {p0 : B} {x : ℝ}
    (hok : p0.ok = true) (hR : p0.R = 0) (hx : Bmem p0 x) (hx1 : x ≤ 1) :
    (B.sub B.one p0).ok = true ∧ (B.sub B.one p0).R = 0 := by
  have hxm := eq_mid_of_Bin_rad_zero hR (hx hok)
  rw [hxm] at hx1
  unfold B.mid at hx1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hMle : (p0.M : ℝ) ≤ 2 ^ 192 + 2 ^ 96 := by
    have := (div_le_iff₀ hS).mp hx1
    linarith
  have hMnat : p0.M ≤ 2 ^ 192 + 2 ^ 96 := by exact_mod_cast hMle
  have hcO : B.cO = 2 ^ 192 := by unfold B.cO; norm_num
  have hcO2 : B.cO2 = 2 * 2 ^ 192 := by unfold B.cO2; norm_num
  have hcS : B.cS = 2 ^ 96 := by unfold B.cS; norm_num
  constructor
  · unfold B.sub B.subR B.addR B.one
    rw [hok]
    rfl
  · unfold B.sub B.subR B.addR B.negR B.one
    rw [hR, hcO, hcO2, hcS]
    simp only [Nat.add_eq, Nat.sub_eq]
    omega

theorem Bmem_padRadius {poly : B} {okDom : Bool} {pad : Nat} {x y : ℝ}
    (hpoly : Bmem poly y)
    (herr : okDom = true → poly.ok = true → |x - y| ≤ (pad : ℝ) / 2 ^ 96) :
    Bmem ⟨poly.M, Nat.add poly.R pad, band okDom poly.ok⟩ x := by
  intro hok
  obtain ⟨hdom, hp_ok⟩ := band_eq_true_iff.mp hok
  have hy : |y - poly.mid| ≤ poly.rad := hpoly hp_ok
  have hxy := herr hdom hp_ok
  unfold Bin B.mid B.rad at hy ⊢
  simp only [Nat.add_eq, Nat.cast_add]
  calc |x - ((poly.M : ℝ) - 2 ^ 192) / 2 ^ 96|
      = |(x - y) + (y - ((poly.M : ℝ) - 2 ^ 192) / 2 ^ 96)| := by congr 1; ring
    _ ≤ |x - y| + |y - ((poly.M : ℝ) - 2 ^ 192) / 2 ^ 96| := abs_add_le _ _
    _ ≤ (pad : ℝ) / 2 ^ 96 + (poly.R : ℝ) / 2 ^ 96 := add_le_add hxy hy
    _ = ((poly.R : ℝ) + (pad : ℝ)) / 2 ^ 96 := by ring

/-! ## 2. Monotonicity on `[a, b]` with Non-Negative Derivative Outside a Finite Set -/

theorem le_of_hasDerivAt_nonneg_off_finset (K : Finset ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, x ∉ K → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  induction K using Finset.induction generalizing a b with
  | empty =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · choose f' hf' hd using fun x (hx : x ∈ Set.Ioo a b) =>
        hderiv x hx (Finset.notMem_empty x)
      let g : ℝ → ℝ := fun x => if hx : x ∈ Set.Ioo a b then f' x hx else 0
      have hg : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x := by
        intro x hx
        simp only [g, dif_pos hx]
        exact hf' x hx
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g hlt hcont hg
      have hgc : 0 ≤ g c := by simp only [g, dif_pos hc]; exact hd c hc
      rw [hslope, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hgc
      linarith
  | @insert p K hp ih =>
    by_cases hpab : p ∈ Set.Ioo a b
    · have h1 : f a ≤ f p := ih hpab.1.le
        (hcont.mono (Set.Icc_subset_Icc_right hpab.2.le))
        (fun x hx hxK => hderiv x ⟨hx.1, hx.2.trans hpab.2⟩
          (fun hm => by rcases Finset.mem_insert.mp hm with rfl | h; exact hx.2.ne rfl; exact hxK h))
      have h2 : f p ≤ f b := ih hpab.2.le
        (hcont.mono (Set.Icc_subset_Icc_left hpab.1.le))
        (fun x hx hxK => hderiv x ⟨hpab.1.trans hx.1, hx.2⟩
          (fun hm => by rcases Finset.mem_insert.mp hm with rfl | h; exact hx.1.ne' rfl; exact hxK h))
      exact h1.trans h2
    · exact ih hab hcont (fun x hx hxK =>
        hderiv x hx (fun hm => by
          rcases Finset.mem_insert.mp hm with rfl | h
          · exact hpab hx
          · exact hxK h))

theorem monotoneOn_Icc_of_hasDerivAt_nonneg_off_finset (K : Finset ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, x ∉ K → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    MonotoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  exact le_of_hasDerivAt_nonneg_off_finset K hxy
    (hcont.mono (Set.Icc_subset_Icc hx.1 hy.2))
    (fun z hz hzK => hderiv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩ hzK)

/-! ## 3. Alternating Taylor Series & Soundness of `expNeg32` and `erfInt32` -/

noncomputable def expPartSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-u) ^ j / (j.factorial : ℝ)

theorem hasDerivAt_expPartSum (n : ℕ) (u : ℝ) :
    HasDerivAt (expPartSum (n + 1)) (-expPartSum n u) u := by
  induction n with
  | zero =>
    have hfn : expPartSum 1 = fun _ : ℝ => (1 : ℝ) := by
      ext x; simp [expPartSum]
    have hrhs : -expPartSum 0 u = 0 := by simp [expPartSum]
    rw [hfn, hrhs]
    exact hasDerivAt_const u (1 : ℝ)
  | succ k ih =>
    have hfn : expPartSum (k + 2) =
        fun x : ℝ => expPartSum (k + 1) x + (-x) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      ext x; unfold expPartSum; exact Finset.sum_range_succ _ (k + 1)
    have hrhs : -expPartSum (k + 1) u =
        -expPartSum k u + -((-u) ^ k / (k.factorial : ℝ)) := by
      unfold expPartSum; rw [Finset.sum_range_succ]; ring
    rw [hfn, hrhs]
    refine ih.add ?_
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
    have h2 : HasDerivAt (fun x : ℝ => (-x) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (-u) ^ k * (-1)) u :=
      h1.pow (k + 1)
    refine (h2.div_const (((k + 1).factorial : ℝ))).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hne]

theorem abs_exp_neg_sub_expPartSum_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - expPartSum n u| ≤ u ^ n / (n.factorial : ℝ) := by
  induction n generalizing u with
  | zero =>
    simp only [expPartSum, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ k ih =>
    let R : ℝ → ℝ := fun x => Real.exp (-x) - expPartSum (k + 1) x
    have hR0 : R 0 = 0 := by
      simp [R, expPartSum, Finset.sum_range_succ']
    have hR_deriv : ∀ x : ℝ, HasDerivAt R (-(Real.exp (-x) - expPartSum k x)) x := by
      intro x
      have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).congr_deriv (by ring)
      exact (he.sub (hasDerivAt_expPartSum k x)).congr_deriv (by ring)
    let Bnd : ℝ → ℝ := fun x => x ^ (k + 1) / ((k + 1).factorial : ℝ)
    have hB0 : Bnd 0 = 0 := by simp [Bnd]
    have hB_deriv : ∀ x : ℝ, HasDerivAt Bnd (x ^ k / (k.factorial : ℝ)) x := by
      intro x
      have hp : HasDerivAt (fun z : ℝ => z ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
        simpa using hasDerivAt_pow (k + 1) x
      refine (hp.div_const (((k + 1).factorial : ℝ))).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hne]
    have hpos : 0 ≤ Bnd u - R u := by
      let fp : ℝ → ℝ := fun x => Bnd x - R x
      have hfp_deriv : ∀ x : ℝ, HasDerivAt fp
          (x ^ k / (k.factorial : ℝ) + (Real.exp (-x) - expPartSum k x)) x :=
        fun x => ((hB_deriv x).sub (hR_deriv x)).congr_deriv (by ring)
      have h0 : fp 0 = 0 := by simp [fp, hB0, hR0]
      have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hu
        (fun x _ => (hfp_deriv x).continuousAt.continuousWithinAt)
        (fun x hx _ => ⟨_, hfp_deriv x, by have hih := (abs_le.mp (ih hx.1.le)).1; linarith⟩)
      dsimp only [fp] at h0 hle
      linarith
    have hneg : 0 ≤ Bnd u + R u := by
      let fm : ℝ → ℝ := fun x => Bnd x + R x
      have hfm_deriv : ∀ x : ℝ, HasDerivAt fm
          (x ^ k / (k.factorial : ℝ) - (Real.exp (-x) - expPartSum k x)) x :=
        fun x => ((hB_deriv x).add (hR_deriv x)).congr_deriv (by ring)
      have h0 : fm 0 = 0 := by simp [fm, hB0, hR0]
      have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hu
        (fun x _ => (hfm_deriv x).continuousAt.continuousWithinAt)
        (fun x hx _ => ⟨_, hfm_deriv x, by have hih := (abs_le.mp (ih hx.1.le)).2; linarith⟩)
      dsimp only [fm] at h0 hle
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def expTail (u : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-u) ^ j * (k.factorial : ℝ) / ((k + j).factorial : ℝ)

theorem expTail_zero_right (u : ℝ) (k : ℕ) : expTail u k 0 = 1 := by
  unfold expTail
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne')

theorem expTail_zero_left (u : ℝ) (m : ℕ) : expTail u 0 m = expPartSum (m + 1) u := by
  unfold expTail expPartSum
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

theorem expTail_step (u : ℝ) (k m : ℕ) :
    1 - (u * ((k + 1 : ℝ)⁻¹)) * expTail u (k + 1) m = expTail u k (m + 1) := by
  unfold expTail
  have h0term : (-u) ^ 0 * (k.factorial : ℝ) / ((k + 0).factorial : ℝ) = 1 := by
    simp only [pow_zero, one_mul, add_zero]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne')
  rw [Finset.sum_range_succ' _ (m + 1), h0term, Finset.mul_sum]
  have hsum : ∑ x ∈ Finset.range (m + 1),
      u * (k + 1 : ℝ)⁻¹ * ((-u) ^ x * ((k + 1).factorial : ℝ) / ((k + 1 + x).factorial : ℝ)) =
      -∑ x ∈ Finset.range (m + 1),
        (-u) ^ (x + 1) * (k.factorial : ℝ) / ((k + (x + 1)).factorial : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hadd : k + 1 + j = k + (j + 1) := by omega
    rw [hadd, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    field_simp [hk1]
  rw [hsum]
  ring

def brecLoop {α : Type} (step : Nat → α → α) : Nat → α → α
  | 0, acc => acc
  | k + 1, acc => brecLoop step k (step k acc)

theorem brecLoop_zero {α : Type} (step : Nat → α → α) (acc : α) :
    brecLoop step 0 acc = acc := rfl

theorem brecLoop_succ {α : Type} (step : Nat → α → α) (k : Nat) (acc : α) :
    brecLoop step (k + 1) acc = brecLoop step k (step k acc) := rfl

private theorem expNegHorner_eq_brecLoop (u : B) (t : Nat) (acc : B) :
    expNegHorner u t acc =
      brecLoop (fun k a => B.sub B.one (B.mul (B.mul u (invIntB k)) a)) t acc := by
  have hf : expNegHorner._f u =
      brecLoop._f (fun k a => B.sub B.one (B.mul (B.mul u (invIntB k)) a)) := by
    funext x f a; cases x <;> rfl
  delta expNegHorner brecLoop
  rw [hf]

theorem expNegHorner_zero (u acc : B) : expNegHorner u 0 acc = acc := rfl

theorem expNegHorner_succ (u : B) (k : Nat) (acc : B) :
    expNegHorner u (k + 1) acc =
      expNegHorner u k (B.sub B.one (B.mul (B.mul u (invIntB k)) acc)) := by
  rw [expNegHorner_eq_brecLoop, brecLoop_succ, ← expNegHorner_eq_brecLoop]

theorem Bmem_expNegHorner {uB : B} {u : ℝ} (hu : Bmem uB u) (k : ℕ) :
    ∀ (m : ℕ) {accB : B}, Bmem accB (expTail u k m) →
      Bmem (expNegHorner uB k accB) (expTail u 0 (k + m)) := by
  induction k with
  | zero =>
    intro m accB hacc
    rw [expNegHorner_zero, zero_add]
    exact hacc
  | succ k ih =>
    intro m accB hacc
    rw [expNegHorner_succ]
    have hinv : Bmem (invIntB k) ((k + 1 : ℝ)⁻¹) := by
      rw [invIntB_eq]
      have hcast : ((Int.ofNat (k + 1) : Int) : ℝ) = (k + 1 : ℝ) := by
        change ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1
        push_cast; ring
      rw [← hcast]
      exact Bmem_inv (Bmem_ofInt (Int.ofNat (k + 1)))
    have hstep : Bmem (B.sub B.one (B.mul (B.mul uB (invIntB k)) accB)) (expTail u k (m + 1)) := by
      rw [← expTail_step]
      exact Bmem_sub Bmem_one (Bmem_mul (Bmem_mul hu hinv) hacc)
    have hres := ih (m + 1) hstep
    rwa [show k + (m + 1) = k + 1 + m by omega] at hres

theorem Bmem_expNeg32_aux {uB : B} {u : ℝ} (hu : Bmem uB u) :
    Bmem (expNeg32 uB) (Real.exp (-u)) := by
  unfold expNeg32
  have hpoly : Bmem (expNegHorner uB 31 B.one) (expPartSum 32 u) := by
    rw [← expTail_zero_left u 31]
    have h1 : Bmem B.one (expTail u 31 0) := by rw [expTail_zero_right]; exact Bmem_one
    exact Bmem_expNegHorner hu 31 0 h1
  refine Bmem_padRadius hpoly (fun hdom _ => ?_)
  obtain ⟨h0, h4⟩ := band_eq_true_iff.mp hdom
  have hu0 : 0 ≤ u := B.nonneg_sound h0 hu
  have hu4 : u ≤ 4 := B.le_sound h4 hu Bmem_four
  have hrem := abs_exp_neg_sub_expPartSum_le 32 hu0
  have hpow : u ^ 32 ≤ (4 : ℝ) ^ 32 := pow_le_pow_left₀ hu0 hu4 32
  have hnum : (4 : ℝ) ^ 32 / (Nat.factorial 32 : ℝ) ≤
      ((Nat.shiftLeft 1 46 : ℕ) : ℝ) / 2 ^ 96 := by
    have hsh : Nat.shiftLeft 1 46 = 2 ^ 46 := rfl
    rw [hsh]
    norm_num [Nat.factorial]
  have hfac : (0 : ℝ) < (Nat.factorial 32 : ℝ) := by positivity
  exact hrem.trans ((div_le_div_of_nonneg_right hpow hfac.le).trans hnum)

/-! ### Error-Integral `erfInt_real_aux` & `erfInt32` -/

noncomputable def erfInt_real_aux (e : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..e, Real.exp (-(t ^ 2))

theorem erfInt_zero : erfInt_real_aux 0 = 0 := by
  simp [erfInt_real_aux]

theorem erfInt_hasDerivAt (e : ℝ) :
    HasDerivAt erfInt_real_aux (Real.exp (-(e ^ 2))) e := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

theorem erfInt_differentiable : Differentiable ℝ erfInt_real_aux :=
  fun e => (erfInt_hasDerivAt e).differentiableAt

theorem erfInt_continuous : Continuous erfInt_real_aux :=
  erfInt_differentiable.continuous

theorem erfInt_strictMono : StrictMono erfInt_real_aux :=
  strictMono_of_hasDerivAt_pos erfInt_hasDerivAt (fun _ => Real.exp_pos _)

theorem erfInt_neg (e : ℝ) : erfInt_real_aux (-e) = -erfInt_real_aux e := by
  let g : ℝ → ℝ := fun x => erfInt_real_aux (-x) + erfInt_real_aux x
  let ng : ℝ → ℝ := fun x => -g x
  have hg0 : g 0 = 0 := by simp [g, erfInt_zero]
  have hg' : ∀ x : ℝ, HasDerivAt g 0 x := by
    intro x
    have h1 : HasDerivAt (fun z => erfInt_real_aux (-z)) (Real.exp (-((-x) ^ 2)) * (-1)) x :=
      (erfInt_hasDerivAt (-x)).comp x (hasDerivAt_id x).neg
    exact (h1.add (erfInt_hasDerivAt x)).congr_deriv (by ring)
  have hng' : ∀ x : ℝ, HasDerivAt ng 0 x :=
    fun x => (hg' x).neg.congr_deriv (by ring)
  have hconst : g e = g 0 := by
    rcases le_total 0 e with he | he
    · have h1 := le_of_hasDerivAt_nonneg_off_finset ∅ he
        (fun x _ => (hg' x).continuousAt.continuousWithinAt)
        (fun x _ _ => ⟨0, hg' x, le_rfl⟩)
      have h2 := le_of_hasDerivAt_nonneg_off_finset ∅ he
        (fun x _ => (hng' x).continuousAt.continuousWithinAt)
        (fun x _ _ => ⟨0, hng' x, le_rfl⟩)
      dsimp only [ng] at h2
      linarith
    · have h1 := le_of_hasDerivAt_nonneg_off_finset ∅ he
        (fun x _ => (hg' x).continuousAt.continuousWithinAt)
        (fun x _ _ => ⟨0, hg' x, le_rfl⟩)
      have h2 := le_of_hasDerivAt_nonneg_off_finset ∅ he
        (fun x _ => (hng' x).continuousAt.continuousWithinAt)
        (fun x _ _ => ⟨0, hng' x, le_rfl⟩)
      dsimp only [ng] at h2
      linarith
  have : erfInt_real_aux (-e) + erfInt_real_aux e = 0 := hconst.trans hg0
  linarith

noncomputable def erfPartSum (n : ℕ) (e : ℝ) : ℝ :=
  e * ∑ j ∈ Finset.range n, (-(e ^ 2)) ^ j / ((2 * j + 1 : ℝ) * (j.factorial : ℝ))

theorem erfPartSum_eq_sum (n : ℕ) (e : ℝ) :
    erfPartSum n e = ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ j * e ^ (2 * j + 1) / ((2 * j + 1 : ℝ) * (j.factorial : ℝ)) := by
  unfold erfPartSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hpow : e * (-(e ^ 2)) ^ j = (-1 : ℝ) ^ j * e ^ (2 * j + 1) := by
    rw [show -(e ^ 2) = (-1 : ℝ) * e ^ 2 by ring, mul_pow, ← pow_mul, mul_comm (2 : ℕ) j]
    ring
  rw [← mul_div_assoc, hpow]

theorem hasDerivAt_erfPartSum (n : ℕ) (e : ℝ) :
    HasDerivAt (erfPartSum n) (expPartSum n (e ^ 2)) e := by
  have hfn : erfPartSum n = fun x => ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1 : ℝ) * (j.factorial : ℝ)) := by
    ext x; exact erfPartSum_eq_sum n x
  rw [hfn]
  unfold expPartSum
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  have hp : HasDerivAt (fun x : ℝ => x ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * e ^ (2 * j)) e := by
    simpa using hasDerivAt_pow (2 * j + 1) e
  refine ((hp.const_mul ((-1 : ℝ) ^ j)).div_const
      ((2 * j + 1 : ℝ) * (j.factorial : ℝ))).congr_deriv ?_
  have h2j1 : (2 * j + 1 : ℝ) ≠ 0 := by positivity
  have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
  rw [hcast, show -(e ^ 2) = (-1 : ℝ) * e ^ 2 by ring, mul_pow, ← pow_mul]
  field_simp [h2j1]

theorem abs_erfInt_sub_erfPartSum_le (n : ℕ) {e : ℝ} (he0 : 0 ≤ e) (he2 : e ≤ 2) :
    |erfInt_real_aux e - erfPartSum n e| ≤ e * (4 : ℝ) ^ n / (n.factorial : ℝ) := by
  let E : ℝ → ℝ := fun t => erfInt_real_aux t - erfPartSum n t
  have hE0 : E 0 = 0 := by simp [E, erfInt_zero, erfPartSum]
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (Real.exp (-(t ^ 2)) - expPartSum n (t ^ 2)) t :=
    fun t => (erfInt_hasDerivAt t).sub (hasDerivAt_erfPartSum n t)
  let C : ℝ := (4 : ℝ) ^ n / (n.factorial : ℝ)
  have hbound : ∀ t ∈ Set.Ioo 0 e, |Real.exp (-(t ^ 2)) - expPartSum n (t ^ 2)| ≤ C := by
    intro t ht
    have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
    have ht2_4 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2, he2]
    exact (abs_exp_neg_sub_expPartSum_le n ht2_0).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht2_0 ht2_4 n) (by positivity))
  have hpos : 0 ≤ C * e - E e := by
    let fp : ℝ → ℝ := fun t => C * t - E t
    have hfp_deriv : ∀ t : ℝ, HasDerivAt fp
        (C - (Real.exp (-(t ^ 2)) - expPartSum n (t ^ 2))) t :=
      fun t => (((hasDerivAt_id t).const_mul C).sub (hE_deriv t)).congr_deriv (by ring)
    have h0 : fp 0 = 0 := by simp [fp, hE0]
    have hle := le_of_hasDerivAt_nonneg_off_finset ∅ he0
      (fun t _ => (hfp_deriv t).continuousAt.continuousWithinAt)
      (fun t ht _ => ⟨_, hfp_deriv t, by have := (abs_le.mp (hbound t ht)).2; linarith⟩)
    dsimp only [fp] at h0 hle
    linarith
  have hneg : 0 ≤ C * e + E e := by
    let fm : ℝ → ℝ := fun t => C * t + E t
    have hfm_deriv : ∀ t : ℝ, HasDerivAt fm
        (C + (Real.exp (-(t ^ 2)) - expPartSum n (t ^ 2))) t :=
      fun t => (((hasDerivAt_id t).const_mul C).add (hE_deriv t)).congr_deriv (by ring)
    have h0 : fm 0 = 0 := by simp [fm, hE0]
    have hle := le_of_hasDerivAt_nonneg_off_finset ∅ he0
      (fun t _ => (hfm_deriv t).continuousAt.continuousWithinAt)
      (fun t ht _ => ⟨_, hfm_deriv t, by have := (abs_le.mp (hbound t ht)).1; linarith⟩)
    dsimp only [fm] at h0 hle
    linarith
  have hCe : C * e = e * (4 : ℝ) ^ n / (n.factorial : ℝ) := by unfold C; ring
  rw [← hCe]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def erfTail (w : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (-w) ^ j * ((2 * k + 1 : ℝ) * (k.factorial : ℝ)) /
      ((2 * (k + j) + 1 : ℝ) * ((k + j).factorial : ℝ))

theorem erfTail_zero_right (w : ℝ) (k : ℕ) : erfTail w k 0 = 1 := by
  unfold erfTail
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero, Nat.cast_zero]
  have hne : (2 * (k : ℝ) + 1) * (k.factorial : ℝ) ≠ 0 := by positivity
  exact div_self hne

theorem erfTail_zero_left (e : ℝ) (m : ℕ) :
    e * erfTail (e ^ 2) 0 m = erfPartSum (m + 1) e := by
  unfold erfTail erfPartSum
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

theorem erfTail_step (w : ℝ) (k m : ℕ) :
    let m1 := k + 1
    let ratio := ((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)
    1 - (w * ratio) * erfTail w (k + 1) m = erfTail w k (m + 1) := by
  intro m1 ratio
  unfold erfTail
  have h0term : (-w) ^ 0 * ((2 * (k : ℝ) + 1) * (k.factorial : ℝ)) /
      ((2 * ((k : ℝ) + (0 : ℕ)) + 1) * ((k + 0).factorial : ℝ)) = 1 := by
    simp only [pow_zero, one_mul, add_zero, Nat.cast_zero]
    have hne : (2 * (k : ℝ) + 1) * (k.factorial : ℝ) ≠ 0 := by positivity
    exact div_self hne
  rw [Finset.sum_range_succ' _ (m + 1), h0term, Finset.mul_sum]
  have hsum : ∑ x ∈ Finset.range (m + 1),
      w * ratio *
        ((-w) ^ x * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * ((k + 1).factorial : ℝ)) /
          ((2 * (((k + 1 : ℕ) : ℝ) + (x : ℝ)) + 1) * ((k + 1 + x).factorial : ℝ))) =
      -∑ x ∈ Finset.range (m + 1),
        (-w) ^ (x + 1) * ((2 * (k : ℝ) + 1) * (k.factorial : ℝ)) /
          ((2 * ((k : ℝ) + ((x + 1 : ℕ) : ℝ)) + 1) * ((k + (x + 1)).factorial : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hnum : ((2 * m1 - 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
      have : 2 * m1 - 1 = 2 * k + 1 := by omega
      rw [this]; push_cast; ring
    have hden : (((2 * m1 + 1) * m1 : ℕ) : ℝ) = (2 * ((k + 1 : ℕ) : ℝ) + 1) * (k + 1 : ℝ) := by
      unfold m1; push_cast; ring
    have hrat : ratio = (2 * (k : ℝ) + 1) / ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (k + 1 : ℝ)) := by
      unfold ratio; rw [hnum, hden]
    have hadd : k + 1 + j = k + (j + 1) := by omega
    have hden_ne : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (k + 1 : ℝ) ≠ 0 := by positivity
    have hden2_ne : (2 * ((k : ℝ) + ((j + 1 : ℕ) : ℝ)) + 1) * ((k + (j + 1)).factorial : ℝ) ≠ 0 := by
      positivity
    rw [hrat, hadd, Nat.factorial_succ k, Nat.cast_mul, pow_succ]
    have hkj : (2 * (((k + 1 : ℕ) : ℝ) + (j : ℝ)) + 1) = (2 * ((k : ℝ) + ((j + 1 : ℕ) : ℝ)) + 1) := by
      push_cast; ring
    rw [hkj]
    have hden_ne' : (2 * ((k : ℝ) + 1) + 1) * ((k : ℝ) + 1) ≠ 0 := by positivity
    have hden2_ne' : (2 * ((k : ℝ) + ((j : ℝ) + 1)) + 1) * ((k + (j + 1)).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hden_ne', hden2_ne']
  rw [hsum]
  ring

private theorem erfIntHorner_eq_brecLoop (w : B) (t : Nat) (acc : B) :
    erfIntHorner w t acc =
      brecLoop (fun k a => B.sub B.one (B.mul (B.mul w (erfRatioB k)) a)) t acc := by
  have hf : erfIntHorner._f w =
      brecLoop._f (fun k a => B.sub B.one (B.mul (B.mul w (erfRatioB k)) a)) := by
    funext x f a; cases x <;> rfl
  delta erfIntHorner brecLoop
  rw [hf]

theorem erfIntHorner_zero (w acc : B) : erfIntHorner w 0 acc = acc := rfl

theorem erfIntHorner_succ (w : B) (k : Nat) (acc : B) :
    erfIntHorner w (k + 1) acc =
      erfIntHorner w k (B.sub B.one (B.mul (B.mul w (erfRatioB k)) acc)) := by
  rw [erfIntHorner_eq_brecLoop, brecLoop_succ, ← erfIntHorner_eq_brecLoop]

theorem Bmem_erfIntHorner {wB : B} {w : ℝ} (hw : Bmem wB w) (k : ℕ) :
    ∀ (m : ℕ) {accB : B}, Bmem accB (erfTail w k m) →
      Bmem (erfIntHorner wB k accB) (erfTail w 0 (k + m)) := by
  induction k with
  | zero =>
    intro m accB hacc
    rw [erfIntHorner_zero, zero_add]
    exact hacc
  | succ k ih =>
    intro m accB hacc
    rw [erfIntHorner_succ]
    let m1 := k + 1
    have hrat : Bmem (erfRatioB k) (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) := by
      rw [erfRatioB_eq]
      simpa [m1, Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using
        Bmem_ofRat (Int.ofNat (2 * m1 - 1)) ((2 * m1 + 1) * m1)
    have hstep : Bmem (B.sub B.one (B.mul (B.mul wB (erfRatioB k)) accB)) (erfTail w k (m + 1)) := by
      rw [← erfTail_step]
      exact Bmem_sub Bmem_one (Bmem_mul (Bmem_mul hw hrat) hacc)
    have hres := ih (m + 1) hstep
    rwa [show k + (m + 1) = k + 1 + m by omega] at hres

theorem Bmem_erfInt32_aux {eB : B} {e : ℝ} (he : Bmem eB e) :
    Bmem (erfInt32 eB) (erfInt_real_aux e) := by
  unfold erfInt32
  cases heq : B.exactEq eB B.zero
  · simp only [bsel_false]
    have hq : Bmem (erfIntHorner (B.sq eB) 31 B.one) (erfTail (e ^ 2) 0 31) := by
      have h1 : Bmem B.one (erfTail (e ^ 2) 31 0) := by rw [erfTail_zero_right]; exact Bmem_one
      exact Bmem_erfIntHorner (Bmem_sq he) 31 0 h1
    have hpoly : Bmem (B.mul eB (erfIntHorner (B.sq eB) 31 B.one)) (erfPartSum 32 e) := by
      rw [← erfTail_zero_left]
      exact Bmem_mul he hq
    refine Bmem_padRadius hpoly (fun hdom _ => ?_)
    obtain ⟨h0, h2⟩ := band_eq_true_iff.mp hdom
    have he0 : 0 ≤ e := B.nonneg_sound h0 he
    have he2 : e ≤ 2 := B.le_sound h2 he Bmem_two
    have hrem := abs_erfInt_sub_erfPartSum_le 32 he0 he2
    have hle2 : e * (4 : ℝ) ^ 32 / (Nat.factorial 32 : ℝ) ≤
        2 * (4 : ℝ) ^ 32 / (Nat.factorial 32 : ℝ) := by
      gcongr
    have hnum : 2 * (4 : ℝ) ^ 32 / (Nat.factorial 32 : ℝ) ≤
        ((Nat.shiftLeft 1 46 : ℕ) : ℝ) / 2 ^ 96 := by
      have hsh : Nat.shiftLeft 1 46 = 2 ^ 46 := rfl
      rw [hsh]
      norm_num [Nat.factorial]
    exact hrem.trans (hle2.trans hnum)
  · simp only [bsel_true]
    have he0 : e = 0 := B.exactEq_sound heq he Bmem_zero
    rw [he0, erfInt_zero]
    exact Bmem_zero

/-! ## 4. Extended Inverse Error Function `e_ext` on `[3/1024, 1021/1024]` -/

theorem target_at_3_1024_lt_erfInt_two :
    (Real.sqrt Real.pi / 2) * (1 - 2 * (3 / 1024 : ℝ)) < erfInt_real_aux 2 := by
  have hlt : B.lt
      (B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two (B.ofRat 3 1024))))
      (erfInt32 B.two) = true := by decide +kernel
  have h1 : Bmem (B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two (B.ofRat 3 1024))))
      ((Real.sqrt Real.pi / 2) * (1 - 2 * (3 / 1024 : ℝ))) := by
    rw [B.fastSqrtPi_eq]
    refine Bmem_mul (Bmem_div Bmem_sqrtPi Bmem_two)
      (Bmem_sub Bmem_one (Bmem_mul Bmem_two ?_))
    simpa using Bmem_ofRat 3 1024
  exact B.lt_sound hlt h1 (Bmem_erfInt32_aux Bmem_two)

noncomputable def e_ext (c : ℝ) : ℝ :=
  if h : ∃ e ∈ Set.Icc (-2 : ℝ) 2,
      erfInt_real_aux e = (Real.sqrt Real.pi / 2) * (1 - 2 * c)
  then Classical.choose h
  else 0

theorem e_ext_spec {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1021 / 1024) :
    e_ext c ∈ Set.Icc (-2 : ℝ) 2 ∧
    erfInt_real_aux (e_ext c) = (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
  have hsp : 0 < Real.sqrt Real.pi / 2 := by positivity
  have hhi := target_at_3_1024_lt_erfInt_two
  have hlo : erfInt_real_aux (-2) < -(Real.sqrt Real.pi / 2) * (1 - 2 * (3 / 1024 : ℝ)) := by
    rw [erfInt_neg]
    linarith
  have ht_hi : (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ erfInt_real_aux 2 := by
    have : 1 - 2 * c ≤ 1 - 2 * (3 / 1024 : ℝ) := by linarith
    nlinarith
  have ht_lo : erfInt_real_aux (-2) ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
    have : -(1 - 2 * (3 / 1024 : ℝ)) ≤ 1 - 2 * c := by linarith
    nlinarith
  have hex : ∃ e ∈ Set.Icc (-2 : ℝ) 2,
      erfInt_real_aux e = (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
    have hmem := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
      erfInt_continuous.continuousOn ⟨ht_lo, ht_hi⟩
    rcases hmem with ⟨e, heIcc, heEq⟩
    exact ⟨e, heIcc, heEq⟩
  unfold e_ext
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem e_ext_nonneg {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    0 ≤ e_ext c := by
  have hspec := (e_ext_spec hc0 (by linarith)).2
  have hsp : 0 ≤ Real.sqrt Real.pi / 2 := by positivity
  have hrhs : 0 ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) := mul_nonneg hsp (by linarith)
  rw [← hspec, ← erfInt_zero] at hrhs
  exact erfInt_strictMono.le_iff_le.mp hrhs

theorem e_ext_symm {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1021 / 1024) :
    e_ext (1 - c) = -e_ext c := by
  have hs1 := (e_ext_spec hc0 hc1).2
  have hs2 := (e_ext_spec (by linarith : 3 / 1024 ≤ 1 - c) (by linarith : 1 - c ≤ 1021 / 1024)).2
  apply erfInt_strictMono.injective
  rw [hs2, erfInt_neg, hs1]
  ring

theorem e_ext_half : e_ext (1 / 2) = 0 := by
  have hs := (e_ext_spec (c := 1 / 2) (by norm_num) (by norm_num)).2
  apply erfInt_strictMono.injective
  rw [hs, erfInt_zero]
  ring

theorem e_ext_strictAntiOn : StrictAntiOn e_ext (Set.Icc (3 / 1024) (1021 / 1024)) := by
  intro c1 hc1 c2 hc2 hlt
  have hs1 := (e_ext_spec hc1.1 hc1.2).2
  have hs2 := (e_ext_spec hc2.1 hc2.2).2
  rw [← erfInt_strictMono.lt_iff_lt, hs2, hs1]
  have hsp : 0 < Real.sqrt Real.pi / 2 := by positivity
  nlinarith

theorem erfInt_lipschitz_inv {e1 e2 : ℝ}
    (he1 : e1 ∈ Set.Icc (-2 : ℝ) 2) (he2 : e2 ∈ Set.Icc (-2 : ℝ) 2) :
    |e2 - e1| ≤ Real.exp 4 * |erfInt_real_aux e2 - erfInt_real_aux e1| := by
  have hstep : ∀ a b : ℝ, a ∈ Set.Icc (-2 : ℝ) 2 → b ∈ Set.Icc (-2 : ℝ) 2 → a ≤ b →
      Real.exp (-4) * (b - a) ≤ erfInt_real_aux b - erfInt_real_aux a := by
    intro a b ha hb hab
    let g : ℝ → ℝ := fun x => erfInt_real_aux x - Real.exp (-4) * x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.exp (-(x ^ 2)) - Real.exp (-4)) x :=
      fun x => ((erfInt_hasDerivAt x).sub ((hasDerivAt_id x).const_mul (Real.exp (-4)))).congr_deriv (by ring)
    have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x hx _ => ⟨_, hg_deriv x, by
        have hx2 : x ^ 2 ≤ 4 := by nlinarith [ha.1, hb.2, hx.1, hx.2]
        have hexp : Real.exp (-4) ≤ Real.exp (-(x ^ 2)) := Real.exp_le_exp.mpr (by linarith)
        linarith⟩)
    dsimp only [g] at hle
    linarith
  rcases le_total e1 e2 with hle | hle
  · have h := hstep e1 e2 he1 he2 hle
    have hdiff : 0 ≤ erfInt_real_aux e2 - erfInt_real_aux e1 :=
      sub_nonneg.mpr (erfInt_strictMono.monotone hle)
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hdiff]
    calc e2 - e1 = Real.exp 4 * (Real.exp (-4) * (e2 - e1)) := by
          rw [← mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ Real.exp 4 * (erfInt_real_aux e2 - erfInt_real_aux e1) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos 4).le
  · have h := hstep e2 e1 he2 he1 hle
    have hdiff : 0 ≤ erfInt_real_aux e1 - erfInt_real_aux e2 :=
      sub_nonneg.mpr (erfInt_strictMono.monotone hle)
    rw [abs_sub_comm e2 e1, abs_of_nonneg (sub_nonneg.mpr hle),
      abs_sub_comm (erfInt_real_aux e2), abs_of_nonneg hdiff]
    calc e1 - e2 = Real.exp 4 * (Real.exp (-4) * (e1 - e2)) := by
          rw [← mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ Real.exp 4 * (erfInt_real_aux e1 - erfInt_real_aux e2) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos 4).le

theorem e_ext_continuousAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    ContinuousAt e_ext c := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L := Real.exp 4 * Real.sqrt Real.pi + 1
  have hL : 0 < L := by positivity
  refine ⟨min (min (c - 3 / 1024) (1021 / 1024 - c)) (ε / L), ?_, ?_⟩
  · refine lt_min (lt_min (by linarith) (by linarith)) (div_pos hε hL)
  · intro x hx
    rw [Real.dist_eq] at hx ⊢
    have hx1 : |x - c| < c - 3 / 1024 := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _))
    have hx2 : |x - c| < 1021 / 1024 - c := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _))
    have hx3 : |x - c| < ε / L := lt_of_lt_of_le hx (min_le_right _ _)
    have hxc0 : 3 / 1024 ≤ x := by linarith [(abs_lt.mp hx1).1]
    have hxc1 : x ≤ 1021 / 1024 := by linarith [(abs_lt.mp hx2).2]
    have hsx := e_ext_spec hxc0 hxc1
    have hsc := e_ext_spec hc0.le hc1.le
    have hlip := erfInt_lipschitz_inv hsc.1 hsx.1
    rw [hsx.2, hsc.2] at hlip
    have heq : (Real.sqrt Real.pi / 2) * (1 - 2 * x) - (Real.sqrt Real.pi / 2) * (1 - 2 * c) =
        -(Real.sqrt Real.pi * (x - c)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)] at hlip
    calc |e_ext x - e_ext c|
        ≤ Real.exp 4 * (Real.sqrt Real.pi * |x - c|) := hlip
      _ ≤ L * |x - c| := by unfold L; nlinarith [abs_nonneg (x - c)]
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hx3 hL
      _ = ε := mul_div_cancel₀ ε hL.ne'

theorem e_ext_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt e_ext (-Real.sqrt Real.pi / Real.exp (-(e_ext c) ^ 2)) c := by
  let f : ℝ → ℝ := fun e => 1 / 2 - erfInt_real_aux e / Real.sqrt Real.pi
  have hf_deriv : HasDerivAt f (-Real.exp (-(e_ext c) ^ 2) / Real.sqrt Real.pi) (e_ext c) := by
    have h1 := (erfInt_hasDerivAt (e_ext c)).div_const (Real.sqrt Real.pi)
    exact ((hasDerivAt_const (e_ext c) (1 / 2 : ℝ)).sub h1).congr_deriv (by ring)
  have hf_ne : -Real.exp (-(e_ext c) ^ 2) / Real.sqrt Real.pi ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Real.exp_pos _).ne') (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfg : ∀ᶠ y in nhds c, f (e_ext y) = y := by
    filter_upwards [Ioo_mem_nhds hc0 hc1] with y hy
    have hsy := (e_ext_spec hy.1.le hy.2.le).2
    unfold f
    rw [hsy]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp]
    ring
  have hinv := HasDerivAt.of_local_left_inverse (e_ext_continuousAt hc0 hc1) hf_deriv hf_ne hfg
  refine hinv.congr_deriv ?_
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp : Real.exp (-(e_ext c) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hsp, hexp]

noncomputable def Y_ext (c : ℝ) : ℝ :=
  Real.exp (-(e_ext c) ^ 2)

noncomputable def Y_ext_deriv (c : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * e_ext c

theorem Y_ext_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt Y_ext (Y_ext_deriv c) c := by
  unfold Y_ext Y_ext_deriv
  have he := e_ext_hasDerivAt hc0 hc1
  have hp : HasDerivAt (fun x => (e_ext x) ^ 2)
      (2 * e_ext c * (-Real.sqrt Real.pi / Real.exp (-(e_ext c) ^ 2))) c := by
    exact (he.pow 2).congr_deriv (by ring)
  have hsq : HasDerivAt (fun x => -((e_ext x) ^ 2))
      (-(2 * e_ext c * (-Real.sqrt Real.pi / Real.exp (-(e_ext c) ^ 2)))) c := hp.neg
  have hexp := (Real.hasDerivAt_exp (-(e_ext c) ^ 2)).comp c hsq
  refine hexp.congr_deriv ?_
  have hne : Real.exp (-(e_ext c) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hne]

theorem Y_ext_deriv_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt Y_ext_deriv (-(2 * Real.pi) / Y_ext c) c := by
  unfold Y_ext_deriv Y_ext
  have he := (e_ext_hasDerivAt hc0 hc1).const_mul (2 * Real.sqrt Real.pi)
  refine he.congr_deriv ?_
  have hne : Real.exp (-(e_ext c) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  field_simp [hne]
  nlinarith [hsq]

theorem Y_ext_strictMonoOn_left : StrictMonoOn Y_ext (Set.Icc (3 / 1024) (1 / 2)) := by
  intro c1 hc1 c2 hc2 hlt
  unfold Y_ext
  refine Real.exp_lt_exp.mpr (neg_lt_neg ?_)
  have he2_nn : 0 ≤ e_ext c2 := e_ext_nonneg (hc1.1.trans hlt.le) hc2.2
  have hanti : e_ext c2 < e_ext c1 :=
    e_ext_strictAntiOn ⟨hc1.1, by linarith [hc1.2]⟩ ⟨hc2.1, by linarith [hc2.2]⟩ hlt
  exact sq_lt_sq.mpr (by rwa [abs_of_nonneg he2_nn, abs_of_nonneg (he2_nn.trans hanti.le)])

def erfcinv2cOk (T eLo eHi : B) : Bool :=
  band (band (B.nonneg eLo) (B.le eLo eHi))
    (band (B.le eHi B.two)
      (band (B.le (erfInt32 eLo) T.lowerBall) (B.le T.upperBall (erfInt32 eHi))))

def erfcinv2cStep (T : B) (g1 g2 : Nat) : B :=
  let pad : Nat := Nat.shiftLeft 1 54
  let narrow := bsel (Nat.blt (Nat.shiftLeft 1 50) T.R) false true
  let gLo := Nat.add B.cO g1
  let gHi := bsel narrow gLo (Nat.add B.cO g2)
  let eLo : B := ⟨B.natMax B.cO (Nat.sub gLo pad), 0, T.ok⟩
  let eHi : B := ⟨B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add gHi pad), 0, T.ok⟩
  B.hull ⟨eLo.M, 0, erfcinv2cOk T eLo eHi⟩ ⟨eHi.M, 0, erfcinv2cOk T eLo eHi⟩

theorem erfcinv2c_eq_step (c : B) :
    erfcinv2c c =
      bsel (B.exactEq c B.half) B.zero
        (let T := B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two c))
         erfcinv2cStep T (newtonErfGuess96 T.lowerBall) (newtonErfGuess96 T.upperBall)) := rfl

private theorem hull_ok (a b : B) : (B.hull a b).ok = band a.ok b.ok := rfl

private theorem nonneg_ok {a : B} (h : B.nonneg a = true) : a.ok = true :=
  (band_eq_true_iff.mp h).1

theorem Bmem_erfcinv2cBracket {T eLo eHi : B} {c : ℝ}
    (hT : Bmem T ((Real.sqrt Real.pi / 2) * (1 - 2 * c)))
    (heLoOk : eLo.ok = T.ok) (heLoR : eLo.R = 0) (heHiR : eHi.R = 0)
    (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (B.hull ⟨eLo.M, 0, erfcinv2cOk T eLo eHi⟩ ⟨eHi.M, 0, erfcinv2cOk T eLo eHi⟩)
      (e_ext c) := by
  intro hok
  rw [hull_ok] at hok
  have hokB : erfcinv2cOk T eLo eHi = true := (band_eq_true_iff.mp hok).1
  unfold erfcinv2cOk at hokB
  obtain ⟨h12, h345⟩ := band_eq_true_iff.mp hokB
  obtain ⟨hnonneg, _⟩ := band_eq_true_iff.mp h12
  obtain ⟨_, h45⟩ := band_eq_true_iff.mp h345
  obtain ⟨hleLo, hleHi⟩ := band_eq_true_iff.mp h45
  have hTok : T.ok = true := heLoOk ▸ nonneg_ok hnonneg
  have hT_in := (Bin_iff_Icc T ((Real.sqrt Real.pi / 2) * (1 - 2 * c))).mp (hT hTok)
  have hespec := (e_ext_spec hc0 (by linarith)).2
  have h_erf_lo : erfInt_real_aux eLo.mid ≤ erfInt_real_aux (e_ext c) := by
    have h1 := B.le_sound hleLo (Bmem_erfInt32_aux Bmem_mid_of_rad_zero) (Bmem_lowerBall_lbOf T)
    linarith [hT_in.1, hespec]
  have h_erf_hi : erfInt_real_aux (e_ext c) ≤ erfInt_real_aux eHi.mid := by
    have h1 := B.le_sound hleHi (Bmem_upperBall_ubOf T) (Bmem_erfInt32_aux Bmem_mid_of_rad_zero)
    linarith [hT_in.2, hespec]
  have hlo_le : eLo.mid ≤ e_ext c := erfInt_strictMono.le_iff_le.mp h_erf_lo
  have hhi_le : e_ext c ≤ eHi.mid := erfInt_strictMono.le_iff_le.mp h_erf_hi
  have haLo := lbOf_mk_zero_of_R_zero eLo heLoR (erfcinv2cOk T eLo eHi)
  have haHi := ubOf_mk_zero_of_R_zero eHi heHiR (erfcinv2cOk T eLo eHi)
  exact Bmem_hull_Icc (haLo.trans_le hlo_le) (hhi_le.trans haHi.symm.le)
    (by rw [hull_ok]; exact hok)

theorem Bmem_erfcinv2cStep {T : B} {c : ℝ} (g1 g2 : Nat)
    (hT : Bmem T ((Real.sqrt Real.pi / 2) * (1 - 2 * c)))
    (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (erfcinv2cStep T g1 g2) (e_ext c) :=
  Bmem_erfcinv2cBracket hT rfl rfl rfl hc0 hc1

theorem Bmem_erfcinv2c_ext {cB : B} {c : ℝ}
    (hc : Bmem cB c) (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (erfcinv2c cB) (e_ext c) := by
  rw [erfcinv2c_eq_step]
  cases heq : B.exactEq cB B.half
  · rw [bsel_false]
    have hT : Bmem (B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two cB)))
        ((Real.sqrt Real.pi / 2) * (1 - 2 * c)) := by
      rw [B.fastSqrtPi_eq]
      exact Bmem_mul (Bmem_div Bmem_sqrtPi Bmem_two)
        (Bmem_sub Bmem_one (Bmem_mul Bmem_two hc))
    exact Bmem_erfcinv2cStep _ _ hT hc0 hc1
  · rw [bsel_true]
    have hc_half : c = 1 / 2 := B.exactEq_sound heq hc Bmem_half
    rw [hc_half, e_ext_half]
    exact Bmem_zero

theorem YValLeft_ext_sound {cB : B} {c : ℝ}
    (hc : Bmem cB c) (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (YValLeft cB) (Y_ext c) := by
  unfold YValLeft Y_ext
  cases heq : B.exactEq cB B.half
  · simp only [bsel_false]
    exact Bmem_expNeg32_aux (Bmem_sq (Bmem_erfcinv2c_ext hc hc0 hc1))
  · simp only [bsel_true]
    have hc_half : c = 1 / 2 := B.exactEq_sound heq hc Bmem_half
    rw [hc_half, e_ext_half]
    simpa using Bmem_one

end

end YuHalf.Profile.IsoHelpers


