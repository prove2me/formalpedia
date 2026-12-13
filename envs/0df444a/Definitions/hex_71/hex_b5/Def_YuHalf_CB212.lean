-- Prove2me | Definitions.hex_71.hex_b5.Def_YuHalf_CB212
-- name    : YuHalf_CB212
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T02:29:32.240187+00:00
-- url     : https://prove2.me/theorems/71b545ca-56a4-5bc0-978c-785ae7a3e4e3

import Mathlib.Data.Real.Basic

import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Finset.Interval

import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Order.Interval.Finset.Basic

import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Tactic.Ring

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.GCongr

import Mathlib.Tactic.IntervalCases

import Mathlib.Tactic.LinearCombination

import Mathlib.Tactic.SplitIfs

import Mathlib.Analysis.MeanInequalities

import Mathlib.Algebra.BigOperators.Field

import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Algebra.Ring.Parity

import Mathlib.Algebra.SkewMonoidAlgebra.Single

import Mathlib.AlgebraicGeometry.StructureSheaf

import Mathlib.CategoryTheory.Preadditive.Basic

import Mathlib.Data.ENat.Basic

import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Insert

import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Finsupp.Order

import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Geometry.Manifold.PartitionOfUnity

import Mathlib.Logic.Function.Basic

import Mathlib.MeasureTheory.Measure.MeasureSpace

import Mathlib.Order.Defs.LinearOrder

import Mathlib.Order.Interval.Finset.Defs

import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Algebra.Order.Ring.Abs

import Mathlib.Algebra.Order.Ring.Basic

import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.EuclideanDomain.Defs

import Mathlib.Algebra.Polynomial.FieldDivision

import Mathlib.CategoryTheory.Abelian.NonPreadditive

import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive

import Mathlib.Computability.Primrec.Basic

import Mathlib.Data.Fin.Basic

import Mathlib.Data.Nat.Bits

import Mathlib.Order.Basic

import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.Algebra.Lie.Derivation.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

import Definitions.hex_a4.hex_77.Def_YuHalf_CB203

import Definitions.hex_83.hex_8f.Def_YuHalf_CB202

import Definitions.hex_3d.hex_47.Def_YuHalf_CB204

import Definitions.hex_57.hex_69.Def_YuHalf_CB205

import Definitions.hex_b8.hex_ad.Def_YuHalf_CB207

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Fourier facts and moment bounds for balanced (monotone) Boolean functions
((M) Lemmas 7.3 and 7.4; blueprint A2, A3)

Notation in the contracts: `f` Boolean, balanced (`E f = 0`), `a_i = f̂({i}) = fc f {i}`, `W = W1 f`,
`u = T_ρ f`, `L = radSum (fun i => fc f {i}) = Σ_i a_i x_i`; for monotone `f`, `i0` is a coordinate with the
largest level-one coefficient `a = a_{i0}`, and `α = 1 - a`.
-/

/-!
## Proof infrastructure

Auxiliary lemmas live in the namespace `QStab.FF`: elementary facts about `E`, reflections in one
coordinate (`FF.Inv i g`: `g` does not depend on `x_i`), the sections `secS`/`secD`, the noise operator
(`FF.T_sgn_mul`, `FF.E_T_sq_le`), Rademacher sums, a Hölder inequality (`FF.E_holder`), and the
explicit forms `FF.Pk_two`, `FF.Pk_three` of the polynomials `Pk`.
-/

namespace QStab

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace FF

/-! ### Elementary facts about `E` -/

theorem E_congr {f g : (ι → Bool) → ℝ} (h : ∀ x, f x = g x) : E f = E g := by
  rw [show f = g from funext h]

theorem E_sub (f g : (ι → Bool) → ℝ) : E (fun x => f x - g x) = E f - E g := by
  unfold E; rw [Finset.sum_sub_distrib, sub_div]

theorem E_neg (f : (ι → Bool) → ℝ) : E (fun x => -f x) = -E f := by
  unfold E; rw [Finset.sum_neg_distrib, neg_div]

theorem E_sum {κ : Type*} (s : Finset κ) (g : κ → (ι → Bool) → ℝ) :
    E (fun x => ∑ k ∈ s, g k x) = ∑ k ∈ s, E (g k) := by
  unfold E; rw [Finset.sum_comm, Finset.sum_div]

theorem E_nonneg {f : (ι → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ E f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

theorem eq_zero_of_E_le_zero {f : (ι → Bool) → ℝ} (h0 : ∀ x, 0 ≤ f x) (h : E f ≤ 0)
    (x : ι → Bool) : f x = 0 := by
  have hs : ∑ y, f y ≤ 0 := by
    unfold E at h
    rwa [div_le_iff₀ (by positivity), zero_mul] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => h0 y)).1
    (le_antisymm hs (Finset.sum_nonneg fun y _ => h0 y)) x (Finset.mem_univ x)

/-- Cauchy–Schwarz for `E`. -/
theorem E_mul_sq_le (g h : (ι → Bool) → ℝ) :
    E (fun x => g x * h x) ^ 2 ≤ E (fun x => g x ^ 2) * E (fun x => h x ^ 2) := by
  unfold E
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

/-! ### Signs, characters and reflections -/

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

omit [Fintype ι] [DecidableEq ι] in
theorem chi_singleton (i : ι) (x : ι → Bool) : chi {i} x = sgn (x i) := by simp [chi]

theorem fc_singleton (f : (ι → Bool) → ℝ) (i : ι) : fc f {i} = E (fun x => f x * sgn (x i)) := by
  unfold fc; simp only [chi_singleton]

/-- The mask of the single coordinate `i`. -/
def maskAt (i : ι) : ι → Bool := fun j => decide (j = i)

omit [Fintype ι] in
theorem reflect_self (i : ι) (x : ι → Bool) : reflectMask (maskAt i) x i = !x i := by
  simp [reflectMask, maskAt]

omit [Fintype ι] in
theorem reflect_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : reflectMask (maskAt i) x j = x j := by
  simp [reflectMask, maskAt, h]

omit [Fintype ι] in
theorem update_reflect (i : ι) (x : ι → Bool) (b : Bool) :
    Function.update (reflectMask (maskAt i) x) i b = Function.update x i b := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h, reflect_ne h]

/-- Reflection in a mask, as an involutive equivalence. -/
def reflEquiv (m : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun := reflectMask m
  invFun := reflectMask m
  left_inv x := by funext j; simp [reflectMask]
  right_inv x := by funext j; simp [reflectMask]

/-- `g` does not depend on the coordinate `i`. -/
def Inv (i : ι) (g : (ι → Bool) → ℝ) : Prop := ∀ x, g (reflectMask (maskAt i) x) = g x

omit [Fintype ι] in
theorem Inv.mul {i : ι} {g h : (ι → Bool) → ℝ} (hg : Inv i g) (hh : Inv i h) :
    Inv i (fun x => g x * h x) := fun x => by simp only [hg x, hh x]

omit [Fintype ι] in
theorem Inv.add {i : ι} {g h : (ι → Bool) → ℝ} (hg : Inv i g) (hh : Inv i h) :
    Inv i (fun x => g x + h x) := fun x => by simp only [hg x, hh x]

omit [Fintype ι] in
theorem Inv.pow {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) (n : ℕ) :
    Inv i (fun x => g x ^ n) := fun x => by simp only [hg x]

omit [Fintype ι] in
theorem Inv.const_mul {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) (c : ℝ) :
    Inv i (fun x => c * g x) := fun x => by simp only [hg x]

omit [Fintype ι] in
theorem inv_sgn {i j : ι} (h : j ≠ i) : Inv i (fun x => sgn (x j)) := fun x => by
  simp only [reflect_ne h]

/-- The key symmetry fact: `E[x_i g] = 0` if `g` does not depend on `x_i`. -/
theorem E_sgn_mul_eq_zero {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) :
    E (fun x => sgn (x i) * g x) = 0 := by
  have h := E_comp_reflectMask (maskAt i) (fun x => sgn (x i) * g x)
  have hg' : ∀ x, g (reflectMask (maskAt i) x) = g x := hg
  simp only [reflect_self, sgn_not, hg'] at h
  have h2 : E (fun x => -sgn (x i) * g x) = -E (fun x => sgn (x i) * g x) := by
    rw [← E_neg]; exact E_congr fun x => by ring
  linarith

theorem E_sgn (i : ι) : E (fun x : ι → Bool => sgn (x i)) = 0 := by
  have := E_sgn_mul_eq_zero (i := i) (g := fun _ => 1) (fun _ => rfl)
  simpa using this

theorem E_sgn_mul_sgn (i j : ι) :
    E (fun x : ι → Bool => sgn (x j) * sgn (x i)) = if j = i then 1 else 0 := by
  have := E_chi_mul_chi ({j} : Finset ι) {i}
  simpa only [chi_singleton, Finset.singleton_inj] using this

/-! ### Sections -/

omit [Fintype ι] in
theorem decomp (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = secS i f x + sgn (x i) * secD i f x := by
  unfold secS secD
  cases hx : x i
  · have : Function.update x i false = x := by rw [← hx]; exact Function.update_eq_self i x
    rw [this]; simp [sgn]; ring
  · have : Function.update x i true = x := by rw [← hx]; exact Function.update_eq_self i x
    rw [this]; simp [sgn]; ring

omit [Fintype ι] in
theorem inv_secS (i : ι) (f : (ι → Bool) → ℝ) : Inv i (secS i f) := fun x => by
  simp only [secS, update_reflect]

omit [Fintype ι] in
theorem inv_secD (i : ι) (f : (ι → Bool) → ℝ) : Inv i (secD i f) := fun x => by
  simp only [secD, update_reflect]

omit [Fintype ι] in
theorem update_false_le_true (i : ι) (x : ι → Bool) :
    Function.update x i false ≤ Function.update x i true := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

omit [Fintype ι] in
theorem secD_nonneg {f : (ι → Bool) → ℝ} (hmono : Monotone f) (i : ι) (x : ι → Bool) :
    0 ≤ secD i f x := by
  unfold secD
  have := hmono (update_false_le_true i x)
  linarith

omit [Fintype ι] in
theorem secSD_cases {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f) (i : ι)
    (x : ι → Bool) :
    (secD i f x = 0 ∧ (secS i f x = 1 ∨ secS i f x = -1)) ∨
      (secD i f x = 1 ∧ secS i f x = 0) := by
  have hle := hmono (update_false_le_true i x)
  unfold secS secD
  rcases hB (Function.update x i true) with h1 | h1 <;>
    rcases hB (Function.update x i false) with h2 | h2 <;>
    rw [h1, h2] at hle ⊢
  · left; norm_num
  · right; norm_num
  · norm_num at hle
  · left; norm_num

theorem E_secD (f : (ι → Bool) → ℝ) (i : ι) : E (secD i f) = fc f {i} := by
  rw [fc_singleton]
  have : ∀ x, f x * sgn (x i) = sgn (x i) * secS i f x + secD i f x := fun x => by
    linear_combination sgn (x i) * decomp i f x + secD i f x * sgn_sq (x i)
  rw [E_congr this, E_add, E_sgn_mul_eq_zero (inv_secS i f), zero_add]

theorem E_secS (f : (ι → Bool) → ℝ) (i : ι) : E (secS i f) = E f := by
  rw [E_congr (decomp i f), E_add, E_sgn_mul_eq_zero (inv_secD i f), add_zero]

theorem E_secS_mul_sgn (f : (ι → Bool) → ℝ) {i j : ι} (h : j ≠ i) :
    E (fun x => secS i f x * sgn (x j)) = fc f {j} := by
  rw [fc_singleton]
  have : ∀ x, f x * sgn (x j) = secS i f x * sgn (x j) + sgn (x i) * (secD i f x * sgn (x j)) :=
    fun x => by linear_combination sgn (x j) * decomp i f x
  rw [E_congr this, E_add, E_sgn_mul_eq_zero ((inv_secD i f).mul (inv_sgn h)), add_zero]

/-! ### The noise operator -/

theorem T_sum {κ : Type*} (ρ : ℝ) (s : Finset κ) (g : κ → (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => ∑ k ∈ s, g k y) x = ∑ k ∈ s, T ρ (g k) x := by
  unfold T
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem T_sub (ρ : ℝ) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f y - g y) x = T ρ f x - T ρ g x := by
  unfold T; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]

theorem T_radSum (ρ : ℝ) (b : ι → ℝ) (x : ι → Bool) : T ρ (radSum b) x = ρ * radSum b x := by
  have h : radSum b = fun y => ∑ i, b i * sgn (y i) := rfl
  rw [h, T_sum]
  simp_rw [T_smul, T_sgn]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem inv_T (ρ : ℝ) {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) : Inv i (T ρ g) := by
  intro x
  rw [← T_comp_reflectMask]
  have hg' : ∀ y, g (reflectMask (maskAt i) y) = g y := hg
  simp only [hg']

theorem kfac_sum (ρ : ℝ) (a b : Bool) : kfac ρ a b + kfac ρ a (!b) = 1 := by
  cases a <;> cases b <;> simp [kfac] <;> ring

theorem kfac_diff (ρ : ℝ) (a b : Bool) : sgn b * (kfac ρ a b - kfac ρ a (!b)) = ρ * sgn a := by
  cases a <;> cases b <;> simp [kfac, sgn] <;> ring

theorem kernel_reflect (ρ : ℝ) (i : ι) (x y : ι → Bool) :
    (∏ j, kfac ρ (x j) (reflectMask (maskAt i) y j)) =
      kfac ρ (x i) (!y i) * ∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j) := by
  rw [Fintype.prod_eq_mul_prod_compl i, reflect_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [reflect_ne (by simpa using hj)]

/-- `T_ρ (x_i g) = ρ x_i T_ρ g` if `g` does not depend on `x_i`. -/
theorem T_sgn_mul (ρ : ℝ) {i : ι} {g : (ι → Bool) → ℝ} (hg : Inv i g) (x : ι → Bool) :
    T ρ (fun y => sgn (y i) * g y) x = ρ * sgn (x i) * T ρ g x := by
  let K : (ι → Bool) → ℝ := fun y => ∏ j, kfac ρ (x j) (y j)
  let r := reflEquiv (maskAt i)
  have hT1 : T ρ (fun y => sgn (y i) * g y) x = ∑ y, K y * (sgn (y i) * g y) := rfl
  have hT2 : T ρ g x = ∑ y, K y * g y := rfl
  rw [hT1, hT2]
  have h1 : ∑ y, K y * (sgn (y i) * g y) = ∑ y, K (r y) * (sgn ((r y) i) * g (r y)) :=
    (Equiv.sum_comp r (fun y => K y * (sgn (y i) * g y))).symm
  have h2 : ∑ y, K y * g y = ∑ y, K (r y) * g (r y) :=
    (Equiv.sum_comp r (fun y => K y * g y)).symm
  have h3 : ∀ y, K y * (sgn (y i) * g y) + K (r y) * (sgn ((r y) i) * g (r y)) =
      ρ * sgn (x i) * (K y * g y + K (r y) * g (r y)) := by
    intro y
    have hr : r y = reflectMask (maskAt i) y := rfl
    rw [hr, hg y, reflect_self, sgn_not]
    have eK : K y = kfac ρ (x i) (y i) * ∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j) :=
      Fintype.prod_eq_mul_prod_compl i _
    have eK' : K (reflectMask (maskAt i) y) =
        kfac ρ (x i) (!y i) * ∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j) := kernel_reflect ρ i x y
    rw [eK, eK']
    linear_combination (∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j)) * g y * kfac_diff ρ (x i) (y i) -
      ρ * sgn (x i) * (∏ j ∈ {i}ᶜ, kfac ρ (x j) (y j)) * g y * kfac_sum ρ (x i) (y i)
  have h4 : 2 * ∑ y, K y * (sgn (y i) * g y) = ρ * sgn (x i) * (2 * ∑ y, K y * g y) := by
    calc 2 * ∑ y, K y * (sgn (y i) * g y)
        = ∑ y, K y * (sgn (y i) * g y) + ∑ y, K (r y) * (sgn ((r y) i) * g (r y)) := by
          rw [← h1]; ring
      _ = ∑ y, (K y * (sgn (y i) * g y) + K (r y) * (sgn ((r y) i) * g (r y))) := by
          rw [Finset.sum_add_distrib]
      _ = ∑ y, ρ * sgn (x i) * (K y * g y + K (r y) * g (r y)) :=
          Finset.sum_congr rfl fun y _ => h3 y
      _ = ρ * sgn (x i) * (∑ y, K y * g y + ∑ y, K (r y) * g (r y)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = ρ * sgn (x i) * (2 * ∑ y, K y * g y) := by rw [← h2]; ring
  linarith

theorem T_mem_Icc {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : (ι → Bool) → ℝ} (h0 : ∀ x, 0 ≤ g x)
    (h1 : ∀ x, g x ≤ 1) (x : ι → Bool) : 0 ≤ T ρ g x ∧ T ρ g x ≤ 1 := by
  have hb : IsBounded (fun y => 2 * g y - 1) := fun y => by
    rw [abs_le]; constructor <;> linarith [h0 y, h1 y]
  have := abs_T_le_one hρ hb x
  have e : T ρ (fun y => 2 * g y - 1) x = 2 * T ρ g x - 1 := by
    rw [T_sub ρ (fun y => 2 * g y) (fun _ => 1), T_smul, T_const]
  rw [e, abs_le] at this
  constructor <;> linarith [this.1, this.2]

/-! ### Parseval -/

theorem E_sq_eq (g : (ι → Bool) → ℝ) : E (fun x => g x ^ 2) = ∑ S, fc g S ^ 2 := by
  rw [E_congr (g := fun x => g x * g x) (fun x => sq (g x)), plancherel]
  exact Finset.sum_congr rfl fun S _ => (sq (fc g S)).symm

theorem E_T_sq (ρ : ℝ) (g : (ι → Bool) → ℝ) :
    E (fun x => T ρ g x ^ 2) = ∑ S, (ρ ^ 2) ^ S.card * fc g S ^ 2 := by
  rw [E_sq_eq]
  exact Finset.sum_congr rfl fun S _ => by rw [fc_T]; ring

theorem E_T_sq_le {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {g : (ι → Bool) → ℝ} (hg : E g = 0) :
    E (fun x => T ρ g x ^ 2) ≤ ρ ^ 2 * E (fun x => g x ^ 2) := by
  rw [E_T_sq, E_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rcases Nat.eq_zero_or_pos S.card with h | h
  · rw [Finset.card_eq_zero.1 h, fc_empty, hg]; simp
  · exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (sq_nonneg ρ) hρ (by omega)) (sq_nonneg _)

omit [DecidableEq ι] in
theorem sum_card_one (c : Finset ι → ℝ) :
    ∑ S, (if S.card = 1 then c S else 0) = ∑ i, c {i} := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun S : Finset ι => S.card = 1) = Finset.univ.powersetCard 1 := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [this, Finset.powersetCard_one, Finset.sum_map]
  rfl

/-! ### Rademacher sums -/

theorem E_radSum_mul_sgn (b : ι → ℝ) (i : ι) : E (fun x => radSum b x * sgn (x i)) = b i := by
  have h : ∀ x, radSum b x * sgn (x i) = ∑ j, b j * (sgn (x j) * sgn (x i)) := fun x => by
    unfold radSum; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [E_congr h, E_sum]
  simp_rw [E_smul, E_sgn_mul_sgn]
  simp

theorem E_mul_radSum (f : (ι → Bool) → ℝ) (b : ι → ℝ) :
    E (fun x => f x * radSum b x) = ∑ i, b i * fc f {i} := by
  have h : ∀ x, f x * radSum b x = ∑ j, b j * (f x * sgn (x j)) := fun x => by
    unfold radSum; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [E_congr h, E_sum]
  simp_rw [E_smul, ← fc_singleton]

theorem E_radSum (b : ι → ℝ) : E (radSum b) = 0 := by
  have h : ∀ x, radSum b x = ∑ j, b j * sgn (x j) := fun x => rfl
  rw [E_congr h, E_sum]
  simp_rw [E_smul, E_sgn]
  simp

omit [DecidableEq ι] in
theorem radSum_not (b : ι → ℝ) (x : ι → Bool) : radSum b (fun i => !x i) = -radSum b x := by
  unfold radSum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [sgn_not]; ring

theorem E_sq_of_isBoolean {f : (ι → Bool) → ℝ} (hB : IsBoolean f) : E (fun x => f x ^ 2) = 1 := by
  rw [E_congr (g := fun _ => 1) (fun x => by rcases hB x with h | h <;> rw [h] <;> norm_num),
    E_const]

end FF

/-- Monotone functions have nonnegative level-one coefficients. -/
theorem fc_singleton_nonneg_of_monotone {f : (ι → Bool) → ℝ} (hmono : Monotone f) (i : ι) :
    0 ≤ fc f {i} := by
  rw [← FF.E_secD]
  exact FF.E_nonneg (FF.secD_nonneg hmono i)

/-- `|f̂(S)| ≤ 1` for bounded `f`. -/
theorem abs_fc_le_one {f : (ι → Bool) → ℝ} (hf : IsBounded f) (S : Finset ι) : |fc f S| ≤ 1 := by
  have hchi : ∀ x, |chi S x| = 1 := fun x => by
    unfold chi; rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => FF.abs_sgn _
  have hb : ∀ x, |f x * chi S x| ≤ 1 := fun x => by
    rw [abs_mul, hchi, mul_one]; exact hf x
  unfold fc
  rw [abs_le]
  constructor
  · calc (-1 : ℝ) = E (fun _ : ι → Bool => (-1 : ℝ)) := (E_const _).symm
      _ ≤ _ := E_mono fun x => (abs_le.1 (hb x)).1
  · calc E _ ≤ E (fun _ : ι → Bool => (1 : ℝ)) := E_mono fun x => (abs_le.1 (hb x)).2
      _ = 1 := E_const 1

/-- `W₁(f) ≤ 1` for Boolean `f`. -/
theorem W1_le_one {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : W1 f ≤ 1 := by
  unfold W1
  rw [← FF.sum_card_one (fun S => fc f S ^ 2), ← sum_fc_sq_of_isBoolean hf]
  apply Finset.sum_le_sum; intro S _
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

namespace FF

/-! ### Arithmetic helpers for (M) Lemma 7.3 -/

theorem le_of_sq_le_mul {V α : ℝ} (hV : 0 ≤ V) (hα : 0 ≤ α) (h : V ^ 2 ≤ α * V) : V ≤ α := by
  rcases eq_or_lt_of_le hV with h0 | hpos
  · rw [← h0]; exact hα
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h) hpos

theorem var_le_sq_sub (m2 m c : ℝ) : m2 - m ^ 2 ≤ m2 - 2 * c * m + c ^ 2 := by
  nlinarith [sq_nonneg (m - c)]

theorem iii_arith {ρ a X1 X2 X3 : ℝ} (h1 : X1 ≤ 9 * ρ ^ 4 * (1 - a) ^ 2)
    (h2 : X2 ≤ ρ ^ 2 * (a - a ^ 2)) (h3 : X3 ≤ ρ ^ 2 * (1 - a)) :
    2 * X1 + 8 * ρ ^ 4 * X2 + 4 * ρ ^ 2 * X3 ≤
      ρ ^ 4 * (1 - a) * (4 + 18 * (1 - a) + 8 * ρ ^ 2) := by
  have hfin : a - a ^ 2 ≤ 1 - a := by nlinarith [sq_nonneg (1 - a)]
  have e2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 8 * ρ ^ 4)
  have e3 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 4 * ρ ^ 2)
  have e4 := mul_le_mul_of_nonneg_left hfin (by positivity : (0:ℝ) ≤ 8 * ρ ^ 6)
  nlinarith [e2, e3, e4]

theorem iii_pt_A {us ud a ρ : ℝ} (hud0 : 0 ≤ ud) (hud1 : ud ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (us ^ 2 + ρ ^ 2 * ud ^ 2 - ρ ^ 2 * a ^ 2) ^ 2 ≤ 2 * us ^ 4 + 8 * ρ ^ 4 * (ud - a) ^ 2 := by
  have e : us ^ 2 + ρ ^ 2 * ud ^ 2 - ρ ^ 2 * a ^ 2 = us ^ 2 + ρ ^ 2 * ((ud - a) * (ud + a)) := by
    ring
  rw [e]
  have hb : ((ud - a) * (ud + a)) ^ 2 ≤ 4 * (ud - a) ^ 2 := by
    rw [mul_pow]
    have : (ud + a) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (ud - a)]
  nlinarith [sq_nonneg (us ^ 2 - ρ ^ 2 * ((ud - a) * (ud + a))),
    mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ ρ ^ 4)]

theorem iii_pt_B {us ud ρ : ℝ} (hud0 : 0 ≤ ud) (hud1 : ud ≤ 1) :
    (2 * ρ * us * ud) ^ 2 ≤ 4 * ρ ^ 2 * us ^ 2 := by
  have : ud ^ 2 ≤ 1 := by nlinarith
  have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * ρ ^ 2 * us ^ 2)
  nlinarith [h]

end FF

/-- (M) Lemma 7.3(i): `W ≤ a² + min{α, √3 α^{3/2}}`, written as two bounds. -/
theorem fourierFacts_i {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (_hbal : E f = 0) (hmono : Monotone f)
    {i0 : ι} (_hmax : ∀ j, fc f {j} ≤ fc f {i0}) :
    W1 f ≤ 1 - fc f {i0} + fc f {i0} ^ 2 ∧
      W1 f ≤ fc f {i0} ^ 2 + Real.sqrt (3 * (1 - fc f {i0}) ^ 3) := by
  clear _hmax _hbal
  have hcases := FF.secSD_cases hB hmono i0
  have hEd : E (secD i0 f) = fc f {i0} := FF.E_secD f i0
  set a := fc f {i0} with ha_def
  set s := secS i0 f with hs_def
  set d := secD i0 f with hd_def
  have hs2 : ∀ x, s x ^ 2 = 1 - d x := fun x => by
    rcases hcases x with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  have hd1 : ∀ x, d x ≤ 1 := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have ha1 : a ≤ 1 := by
    rw [← hEd]
    calc E d ≤ E (fun _ : ι → Bool => (1 : ℝ)) := E_mono hd1
      _ = 1 := E_const 1
  have hα : 0 ≤ 1 - a := by linarith
  have hEs2 : E (fun x => s x ^ 2) = 1 - a := by
    rw [FF.E_congr hs2, FF.E_sub, E_const, hEd]
  set b : ι → ℝ := fun j => if j = i0 then 0 else fc f {j} with hb_def
  set Y := radSum b with hY_def
  set V := pow_sum b 2 with hV_def
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsY : E (fun x => s x * Y x) = V := by
    rw [FF.E_mul_radSum]
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : j = i0
    · simp [b, hj]
    · rw [FF.fc_singleton, FF.E_secS_mul_sgn f hj]
      simp [b, hj, sq]
  have hY2 : E (fun x => Y x ^ 2) = V := E_radSum_pow_two b
  have hY4 : E (fun x => Y x ^ 4) ≤ 3 * V ^ 2 := by
    rw [E_radSum_pow_four]
    have : 0 ≤ pow_sum b 4 := Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hW : W1 f = a ^ 2 + V := by
    have hpt : ∀ j, fc f {j} ^ 2 = (if j = i0 then a ^ 2 else 0) + b j ^ 2 := fun j => by
      by_cases hj : j = i0
      · rw [hj]; simp [b, ha_def]
      · simp [b, hj]
    unfold W1
    rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib]
    simp [V, pow_sum]
  constructor
  · -- `V ≤ α` by Cauchy–Schwarz
    have cs := FF.E_mul_sq_le s Y
    rw [hsY, hEs2, hY2] at cs
    have hVa : V ≤ 1 - a := FF.le_of_sq_le_mul hV0 hα cs
    rw [hW]; linarith
  · have hs3 : ∀ x, s x ^ 2 * (s x * Y x) = s x * Y x := fun x => by
      rcases hcases x with ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> ring
    have hs4 : ∀ x, (s x ^ 2) ^ 2 = s x ^ 2 := fun x => by
      rcases hcases x with ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> ring
    set Z := E (fun x => s x ^ 2 * Y x ^ 2) with hZ_def
    have cs2 := FF.E_mul_sq_le (fun x => s x ^ 2) (fun x => s x * Y x)
    rw [FF.E_congr hs3, hsY, FF.E_congr hs4, hEs2,
      FF.E_congr (fun x => mul_pow (s x) (Y x) 2)] at cs2
    have cs3 := FF.E_mul_sq_le (fun x => s x ^ 2) (fun x => Y x ^ 2)
    rw [FF.E_congr hs4, hEs2, ← hZ_def,
      FF.E_congr (fun x => (pow_mul (Y x) 2 2).symm)] at cs3
    -- `V⁴ ≤ α² Z² ≤ 3 α³ V²`
    have h4 : V ^ 2 * V ^ 2 ≤ (3 * (1 - a) ^ 3) * V ^ 2 := by
      have e1 : (V ^ 2) ^ 2 ≤ ((1 - a) * Z) ^ 2 := pow_le_pow_left₀ (sq_nonneg V) cs2 2
      have e2 : (1 - a) ^ 2 * Z ^ 2 ≤ (1 - a) ^ 2 * ((1 - a) * (3 * V ^ 2)) :=
        mul_le_mul_of_nonneg_left (cs3.trans (mul_le_mul_of_nonneg_left hY4 hα)) (sq_nonneg _)
      calc V ^ 2 * V ^ 2 = (V ^ 2) ^ 2 := by ring
        _ ≤ ((1 - a) * Z) ^ 2 := e1
        _ = (1 - a) ^ 2 * Z ^ 2 := by ring
        _ ≤ (1 - a) ^ 2 * ((1 - a) * (3 * V ^ 2)) := e2
        _ = (3 * (1 - a) ^ 3) * V ^ 2 := by ring
    rw [hW]
    rcases eq_or_lt_of_le hV0 with hV | hV
    · rw [← hV]; simp
    · have : V ^ 2 ≤ 3 * (1 - a) ^ 3 := le_of_mul_le_mul_right h4 (by positivity)
      have := Real.abs_le_sqrt this
      rw [abs_of_nonneg hV0] at this
      linarith

namespace FF

/-! ### The level-`≥ 2` part `f - L` and the FKN-type bound -/

/-- For balanced `f`, `f - L` has no Fourier weight on levels `0` and `1`. -/
theorem fc_sub_radSum_eq_zero {f : (ι → Bool) → ℝ} (hbal : E f = 0) (S : Finset ι)
    (hS : S.card ≤ 1) : fc (fun x => f x - radSum (fun i => fc f {i}) x) S = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h0 | h1
  · rw [Finset.card_eq_zero.1 h0, fc_empty, E_sub, hbal, E_radSum]; simp
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    rw [fc_singleton, E_congr (fun x => sub_mul (f x) (radSum _ x) (sgn (x i))), E_sub,
      ← fc_singleton, E_radSum_mul_sgn]
    simp

/-- For Boolean `f`, `E (f - L)² = 1 - W`. -/
theorem E_sub_radSum_sq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    E (fun x => (f x - radSum (fun i => fc f {i}) x) ^ 2) = 1 - W1 f := by
  have e : ∀ x, (f x - radSum (fun i => fc f {i}) x) ^ 2 =
      f x ^ 2 + (-2) * (f x * radSum (fun i => fc f {i}) x) +
        radSum (fun i => fc f {i}) x ^ 2 := fun x => by ring
  rw [E_congr e, E_add, E_add, E_smul, E_sq_of_isBoolean hB, E_mul_radSum, E_radSum_pow_two]
  have : ∑ i, fc f {i} * fc f {i} = W1 f := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [this]
  unfold pow_sum W1
  ring

theorem radSum_reflect (b : ι → ℝ) (i : ι) (x : ι → Bool) :
    radSum b (reflectMask (maskAt i) x) = radSum b x - 2 * b i * sgn (x i) := by
  have h : radSum b (reflectMask (maskAt i) x) - radSum b x = -2 * b i * sgn (x i) := by
    unfold radSum
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [reflect_self, sgn_not]; ring
    · intro j _ hj; rw [reflect_ne hj]; ring
    · intro h; exact absurd (Finset.mem_univ i) h
  linarith

/-- `E[L³ x_i] = 3 b_i σ₂ - 2 b_i³`. -/
theorem E_radSum_cube_mul_sgn (b : ι → ℝ) (i : ι) :
    E (fun x => radSum b x ^ 3 * sgn (x i)) = 3 * b i * pow_sum b 2 - 2 * b i ^ 3 := by
  set L := radSum b with hL
  set Li : (ι → Bool) → ℝ := fun x => L x - b i * sgn (x i) with hLi
  have hInv : Inv i Li := fun x => by
    simp only [Li, L, radSum_reflect, reflect_self, sgn_not]; ring
  have hLi2 : E (fun x => Li x ^ 2) = pow_sum b 2 - b i ^ 2 := by
    have e : ∀ x, Li x ^ 2 = L x ^ 2 + (-2 * b i) * (L x * sgn (x i)) + b i ^ 2 := fun x => by
      simp only [Li]; linear_combination b i ^ 2 * sgn_sq (x i)
    rw [E_congr e, E_add, E_add, E_smul, E_const, E_radSum_pow_two, E_radSum_mul_sgn]; ring
  have e : ∀ x, L x ^ 3 * sgn (x i) =
      sgn (x i) * (Li x ^ 3 + 3 * b i ^ 2 * Li x) + (3 * b i * Li x ^ 2 + b i ^ 3) := fun x => by
    have hL' : L x = Li x + b i * sgn (x i) := by simp only [Li]; ring
    rw [hL']
    linear_combination (3 * Li x ^ 2 * b i + 3 * Li x * b i ^ 2 * sgn (x i) +
      b i ^ 3 * (sgn (x i) ^ 2 + 1)) * sgn_sq (x i)
  rw [E_congr e, E_add, E_sgn_mul_eq_zero ((hInv.pow 3).add (hInv.const_mul (3 * b i ^ 2))),
    zero_add, E_add, E_smul, E_const, hLi2]
  ring

/-- Arithmetic of the FKN-type bound: from `V - X ≤ -2Q`, `Q² ≤ 3XV` deduce `X ≥ (c'/2) V`. -/
theorem ii_arith {W a V X Q : ℝ} (hX0 : 0 ≤ X)
    (hVa : 2 * W * (W - a ^ 2) ≤ V) (hVQ : V - X ≤ -2 * Q) (hQ : Q ^ 2 ≤ 3 * X * V) :
    (1435 / 10000 : ℝ) * W * (W - a ^ 2) ≤ X := by
  by_contra hcon
  rw [not_le] at hcon
  have hκ : X < 287 / 4000 * V := by nlinarith
  have hVpos : 0 < V := by nlinarith
  have h1 : 3713 / 4000 * V < V - X := by linarith
  have h2 : (V - X) ^ 2 ≤ 4 * Q ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hVQ 2
    linarith [show (-2 * Q) ^ 2 = 4 * Q ^ 2 by ring]
  have h3 : (3713 / 4000 * V) ^ 2 < (V - X) ^ 2 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  have h4 : X * V < 287 / 4000 * V * V := mul_lt_mul_of_pos_right hκ hVpos
  nlinarith

end FF

/-- (M) Lemma 7.3(ii) (FKN-type bound) with `c' = 1435/10000 < c_⋆ = 2(7 - 4√3)`:
`c' W (W - a²) ≤ 1 - W`, where `a = max_i |a_i|`. -/
theorem fourierFacts_ii {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {a : ℝ} (ha : ∀ j, |fc f {j}| ≤ a) :
    (1435 / 10000 : ℝ) * W1 f * (W1 f - a ^ 2) ≤ 1 - W1 f := by
  have hW1 : W1 f ≤ 1 := W1_le_one hB
  have hR2 := FF.E_sub_radSum_sq hB
  have hRi : ∀ i, E (fun x => (f x - radSum (fun i => fc f {i}) x) * sgn (x i)) = 0 := fun i => by
    have := FF.fc_sub_radSum_eq_zero hbal {i} (by simp)
    rwa [FF.fc_singleton] at this
  set b : ι → ℝ := fun i => fc f {i} with hb_def
  set L := radSum b with hL_def
  set W := W1 f with hW_def
  have hWb : W = pow_sum b 2 := rfl
  set R : (ι → Bool) → ℝ := fun x => f x - L x with hR_def
  set σ4 := pow_sum b 4 with hσ4_def
  set σ6 := pow_sum b 6 with hσ6_def
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
  -- `m_i = E[L³ x_i]`
  set m : ι → ℝ := fun i => 3 * b i * W - 2 * b i ^ 3 with hm_def
  have hLm : ∀ i, E (fun x => L x ^ 3 * sgn (x i)) = m i := fun i => FF.E_radSum_cube_mul_sgn b i
  set M : (ι → Bool) → ℝ := fun x => L x ^ 3 - radSum m x with hM_def
  -- `E[R L³] = E[R M]`
  have hRm : E (fun x => R x * radSum m x) = 0 := by
    rw [FF.E_mul_radSum]
    exact Finset.sum_eq_zero fun i _ => by rw [FF.fc_singleton, hRi, mul_zero]
  have hRL3 : E (fun x => R x * L x ^ 3) = E (fun x => R x * M x) := by
    have e : ∀ x, R x * L x ^ 3 = R x * M x + R x * radSum m x := fun x => by
      simp only [M]; ring
    rw [FF.E_congr e, E_add, hRm, add_zero]
  -- `E M² = 6W³ - 18Wσ₄ + 12σ₆`
  have hsum_m : pow_sum m 2 = 9 * W ^ 3 - 12 * W * σ4 + 4 * σ6 := by
    have e : ∀ i, m i ^ 2 = 9 * W ^ 2 * b i ^ 2 + (-12 * W) * b i ^ 4 + 4 * b i ^ 6 :=
      fun i => by simp only [m]; ring
    unfold pow_sum
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hσ4_def, hσ6_def, hWb]
    unfold pow_sum
    ring
  have hL3m : E (fun x => L x ^ 3 * radSum m x) = pow_sum m 2 := by
    rw [FF.E_mul_radSum]
    unfold pow_sum
    exact Finset.sum_congr rfl fun i _ => by rw [FF.fc_singleton, hLm, sq]
  have hM2 : E (fun x => M x ^ 2) = 6 * W ^ 3 - 18 * W * σ4 + 12 * σ6 := by
    have e : ∀ x, M x ^ 2 = L x ^ 6 + (-2) * (L x ^ 3 * radSum m x) + radSum m x ^ 2 :=
      fun x => by simp only [M]; ring
    rw [FF.E_congr e, E_add, E_add, E_smul, E_radSum_pow_six, E_radSum_pow_two, hL3m, hsum_m,
      ← hWb]
    ring
  -- power-sum inequalities
  have hb2W : ∀ i, b i ^ 2 ≤ W := fun i =>
    Finset.single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hσ6 : σ6 ≤ W * σ4 := by
    rw [hσ6_def, hσ4_def]; unfold pow_sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc b i ^ 6 = b i ^ 2 * b i ^ 4 := by ring
        _ ≤ W * b i ^ 4 := mul_le_mul_of_nonneg_right (hb2W i) (by positivity)
  have hσ4a : σ4 ≤ a ^ 2 * W := by
    rw [hσ4_def, hWb]; unfold pow_sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have : b i ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
      calc b i ^ 4 = b i ^ 2 * b i ^ 2 := by ring
        _ ≤ a ^ 2 * b i ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hσ4W : σ4 ≤ W ^ 2 := by
    rw [hσ4_def, sq, hWb]; unfold pow_sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc b i ^ 4 = b i ^ 2 * b i ^ 2 := by ring
        _ ≤ (∑ j, b j ^ 2) * b i ^ 2 := mul_le_mul_of_nonneg_right (hb2W i) (sq_nonneg _)
  -- the identity `W = E L⁴ + 2 E[R L³] + E[R² L²]`
  have hid : W = (3 * W ^ 2 - 2 * σ4) + 2 * E (fun x => R x * L x ^ 3) +
      E (fun x => R x ^ 2 * L x ^ 2) := by
    have e : ∀ x, L x ^ 2 = L x ^ 4 + 2 * (R x * L x ^ 3) + R x ^ 2 * L x ^ 2 := fun x => by
      simp only [R]
      have hf2 : f x ^ 2 = 1 := by rcases hB x with h | h <;> rw [h] <;> norm_num
      linear_combination (-(L x ^ 2)) * hf2
    have h := FF.E_congr e
    rw [E_radSum_pow_two, E_add, E_add, E_smul, E_radSum_pow_four] at h
    rw [hWb]; linarith
  have hRRLL : 0 ≤ E (fun x => R x ^ 2 * L x ^ 2) := FF.E_nonneg fun x => by positivity
  set Q := E (fun x => R x * L x ^ 3) with hQ_def
  have hCS : Q ^ 2 ≤ (1 - W) * (6 * W ^ 3 - 18 * W * σ4 + 12 * σ6) := by
    have := FF.E_mul_sq_le R M
    rw [← hRL3, hR2, hM2] at this
    exact this
  -- assemble
  have hX0 : 0 ≤ 1 - W := by linarith
  have hV0 : 0 ≤ 2 * (W ^ 2 - σ4) := by linarith
  have hVa : 2 * W * (W - a ^ 2) ≤ 2 * (W ^ 2 - σ4) := by nlinarith
  have hVQ : 2 * (W ^ 2 - σ4) - (1 - W) ≤ -2 * Q := by nlinarith [sq_nonneg (1 - W)]
  have hM2le : 6 * W ^ 3 - 18 * W * σ4 + 12 * σ6 ≤ 3 * (2 * (W ^ 2 - σ4)) := by
    nlinarith [mul_nonneg hV0 hX0]
  have hQ : Q ^ 2 ≤ 3 * (1 - W) * (2 * (W ^ 2 - σ4)) := by
    calc Q ^ 2 ≤ (1 - W) * (6 * W ^ 3 - 18 * W * σ4 + 12 * σ6) := hCS
      _ ≤ (1 - W) * (3 * (2 * (W ^ 2 - σ4))) := mul_le_mul_of_nonneg_left hM2le hX0
      _ = 3 * (1 - W) * (2 * (W ^ 2 - σ4)) := by ring
  exact FF.ii_arith hX0 hVa hVQ hQ

/-- (M) Lemma 7.3(iii): for `0 ≤ ρ ≤ 1/√3`, `Var(u²) ≤ ρ⁴ α (4 + 18α + 8ρ²)`. -/
theorem fourierFacts_iii {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) (hmono : Monotone f)
    {i0 : ι} (_hmax : ∀ j, fc f {j} ≤ fc f {i0}) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 3 * ρ ^ 2 ≤ 1) :
    Var (fun x => T ρ f x ^ 2) ≤
      ρ ^ 4 * (1 - fc f {i0}) * (4 + 18 * (1 - fc f {i0}) + 8 * ρ ^ 2) := by
  clear _hmax
  have hcases := FF.secSD_cases hB hmono i0
  have hEd : E (secD i0 f) = fc f {i0} := FF.E_secD f i0
  have hEs : E (secS i0 f) = 0 := by rw [FF.E_secS, hbal]
  have ha0 : 0 ≤ fc f {i0} := fc_singleton_nonneg_of_monotone hmono i0
  have hdec : ∀ x, T ρ f x = T ρ (secS i0 f) x + ρ * sgn (x i0) * T ρ (secD i0 f) x := fun x => by
    calc T ρ f x = T ρ (fun y => secS i0 f y + sgn (y i0) * secD i0 f y) x := by
          congr 1; funext y; exact FF.decomp i0 f y
      _ = T ρ (secS i0 f) x + T ρ (fun y => sgn (y i0) * secD i0 f y) x := T_add ρ _ _ x
      _ = _ := by rw [FF.T_sgn_mul ρ (FF.inv_secD i0 f)]
  have hIs : FF.Inv i0 (T ρ (secS i0 f)) := FF.inv_T ρ (FF.inv_secS i0 f)
  have hId : FF.Inv i0 (T ρ (secD i0 f)) := FF.inv_T ρ (FF.inv_secD i0 f)
  set a := fc f {i0} with ha_def
  set s := secS i0 f with hs_def
  set d := secD i0 f with hd_def
  set Us := T ρ s with hUs_def
  set Ud := T ρ d with hUd_def
  have hρ' : |ρ| ≤ 1 := by rw [abs_of_nonneg hρ0]; nlinarith
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have hs2 : ∀ x, s x ^ 2 = 1 - d x := fun x => by
    rcases hcases x with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  have hd2 : ∀ x, d x ^ 2 = d x := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have hd0 : ∀ x, 0 ≤ d x := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have hd1 : ∀ x, d x ≤ 1 := fun x => by
    rcases hcases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have ha1 : a ≤ 1 := by
    rw [← hEd]
    calc E d ≤ E (fun _ : ι → Bool => (1 : ℝ)) := E_mono hd1
      _ = 1 := E_const 1
  have hEs2 : E (fun x => s x ^ 2) = 1 - a := by
    rw [FF.E_congr hs2, FF.E_sub, E_const, hEd]
  have hUd01 : ∀ x, 0 ≤ Ud x ∧ Ud x ≤ 1 := FF.T_mem_Icc hρ' hd0 hd1
  -- moments of `Us`
  have hUs4 : E (fun x => Us x ^ 4) ≤ 9 * ρ ^ 4 * (1 - a) ^ 2 := by
    have h := hypercontractive_four_level hρ1 1 s (fun S hS => by
      rw [Finset.card_eq_zero.1 (show S.card = 0 by omega), fc_empty, hEs])
    rw [hEs2] at h
    calc E (fun x => Us x ^ 4) ≤ (3 * ρ ^ 2) ^ (2 * 1) * (1 - a) ^ 2 := h
      _ = 9 * ρ ^ 4 * (1 - a) ^ 2 := by ring
  have hUs2 : E (fun x => Us x ^ 2) ≤ ρ ^ 2 * (1 - a) := by
    have := FF.E_T_sq_le hρ2 hEs
    rwa [hEs2] at this
  -- variance of `Ud`
  have hUd2 : E (fun x => (Ud x - a) ^ 2) ≤ ρ ^ 2 * (a - a ^ 2) := by
    have hsub : ∀ x, Ud x - a = T ρ (fun y => d y - a) x := fun x => by
      rw [FF.T_sub, T_const]
    have hE0 : E (fun y => d y - a) = 0 := by rw [FF.E_sub, E_const, hEd]; ring
    have h := FF.E_T_sq_le hρ2 hE0
    have hvar : E (fun y => (d y - a) ^ 2) = a - a ^ 2 := by
      have : ∀ y, (d y - a) ^ 2 = (1 - 2 * a) * d y + a ^ 2 := fun y => by
        linear_combination hd2 y
      rw [FF.E_congr this, E_add, E_smul, E_const, hEd]; ring
    rw [hvar] at h
    rw [FF.E_congr (fun x => by rw [hsub x])]
    exact h
  -- decomposition of `u²`
  set A : (ι → Bool) → ℝ := fun x => Us x ^ 2 + ρ ^ 2 * Ud x ^ 2 with hA_def
  set B : (ι → Bool) → ℝ := fun x => 2 * ρ * Us x * Ud x with hB_def
  have hIA : FF.Inv i0 A := fun x => by simp only [A, hIs x, hId x]
  have hIB : FF.Inv i0 B := fun x => by simp only [B, hIs x, hId x]
  have hu2 : ∀ x, T ρ f x ^ 2 = A x + sgn (x i0) * B x := fun x => by
    rw [hdec x]; simp only [A, B]
    linear_combination ρ ^ 2 * Ud x ^ 2 * FF.sgn_sq (x i0)
  have hu4 : ∀ x, (T ρ f x ^ 2) ^ 2 = (A x ^ 2 + B x ^ 2) + sgn (x i0) * (2 * (A x * B x)) :=
    fun x => by rw [hu2 x]; linear_combination B x ^ 2 * FF.sgn_sq (x i0)
  have hEu2 : E (fun x => T ρ f x ^ 2) = E A := by
    rw [FF.E_congr hu2, E_add, FF.E_sgn_mul_eq_zero hIB, add_zero]
  have hEu4 : E (fun x => (T ρ f x ^ 2) ^ 2) = E (fun x => A x ^ 2) + E (fun x => B x ^ 2) := by
    rw [FF.E_congr hu4, E_add, FF.E_sgn_mul_eq_zero ((hIA.mul hIB).const_mul 2), add_zero, E_add]
  unfold Var
  rw [hEu4, hEu2]
  -- `Var A ≤ E (A - ρ²a²)²`
  set c := ρ ^ 2 * a ^ 2 with hc_def
  have hvarA : E (fun x => A x ^ 2) - E A ^ 2 ≤ E (fun x => (A x - c) ^ 2) := by
    have : E (fun x => (A x - c) ^ 2) = E (fun x => A x ^ 2) - 2 * c * E A + c ^ 2 := by
      have e : ∀ x, (A x - c) ^ 2 = A x ^ 2 + (-2 * c) * A x + c ^ 2 := fun x => by ring
      rw [FF.E_congr e, E_add, E_add, E_smul, E_const]; ring
    rw [this]; exact FF.var_le_sq_sub _ _ _
  have hEAc : E (fun x => (A x - c) ^ 2) ≤ 2 * E (fun x => Us x ^ 4) +
      8 * ρ ^ 4 * E (fun x => (Ud x - a) ^ 2) := by
    rw [← E_smul, ← E_smul, ← E_add]
    exact E_mono fun x => FF.iii_pt_A (hUd01 x).1 (hUd01 x).2 ha0 ha1
  have hEB : E (fun x => B x ^ 2) ≤ 4 * ρ ^ 2 * E (fun x => Us x ^ 2) := by
    rw [← E_smul]
    exact E_mono fun x => FF.iii_pt_B (hUd01 x).1 (hUd01 x).2
  have := FF.iii_arith hUs4 hUd2 hUs2
  linarith

/-- (M) Lemma 7.3(iv): `E u² ≤ ρ² W + ρ⁴ (1 - W)` for `|ρ| ≤ 1`. -/
theorem fourierFacts_iv {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) :
    E (fun x => T ρ f x ^ 2) ≤ ρ ^ 2 * W1 f + ρ ^ 4 * (1 - W1 f) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg ρ) hρ
  have hsum := sum_fc_sq_of_isBoolean hB
  have hW : W1 f = ∑ S, (if S.card = 1 then fc f S ^ 2 else 0) := by
    unfold W1; rw [FF.sum_card_one (fun S => fc f S ^ 2)]
  rw [FF.E_T_sq]
  have key : ∀ S : Finset ι, (ρ ^ 2) ^ S.card * fc f S ^ 2 ≤
      ρ ^ 4 * fc f S ^ 2 + (ρ ^ 2 - ρ ^ 4) * (if S.card = 1 then fc f S ^ 2 else 0) := by
    intro S
    rcases Nat.lt_or_ge S.card 2 with h | h
    · interval_cases hc : S.card
      · rw [Finset.card_eq_zero.1 hc, fc_empty, hbal]; simp
      · simp only [pow_one, if_true]; ring_nf; exact le_rfl
    · have : S.card ≠ 1 := by omega
      rw [if_neg this, mul_zero, add_zero]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 2 := pow_le_pow_of_le_one (sq_nonneg _) hρ2 h
        _ = ρ ^ 4 := by ring
  calc ∑ S, (ρ ^ 2) ^ S.card * fc f S ^ 2
      ≤ ∑ S, (ρ ^ 4 * fc f S ^ 2 + (ρ ^ 2 - ρ ^ 4) * (if S.card = 1 then fc f S ^ 2 else 0)) :=
        Finset.sum_le_sum fun S _ => key S
    _ = ρ ^ 4 * ∑ S, fc f S ^ 2 +
          (ρ ^ 2 - ρ ^ 4) * ∑ S, (if S.card = 1 then fc f S ^ 2 else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = ρ ^ 2 * W1 f + ρ ^ 4 * (1 - W1 f) := by rw [hsum, ← hW]; ring

/-- (M) Lemma 7.4, first part: `E L⁴ ≤ E₂(a, W)` and `E L⁶ ≤ E₃(a, W)` for `a = max_i |a_i|` (attained). -/
theorem moments_L {f : (ι → Bool) → ℝ} (_hB : IsBoolean f) {a : ℝ} (ha : ∀ j, |fc f {j}| ≤ a)
    (hatt : ∃ i, |fc f {i}| = a) :
    E (fun x => radSum (fun i => fc f {i}) x ^ 4) ≤ E2 a (W1 f) ∧
      E (fun x => radSum (fun i => fc f {i}) x ^ 6) ≤ E3 a (W1 f) := by
  clear _hB
  obtain ⟨i0, hi0⟩ := hatt
  set b : ι → ℝ := fun i => fc f {i} with hb
  have hW : W1 f = pow_sum b 2 := rfl
  have hb2 : ∀ j, b j ^ 2 ≤ a ^ 2 := fun j => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
  have hai : b i0 ^ 2 = a ^ 2 := by rw [← sq_abs]; exact congrArg (· ^ 2) hi0
  have hs4 : a ^ 4 ≤ pow_sum b 4 := by
    unfold pow_sum
    have : a ^ 4 = b i0 ^ 4 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, hai]
    rw [this]
    exact Finset.single_le_sum (f := fun j => b j ^ 4) (fun j _ => by positivity)
      (Finset.mem_univ i0)
  have hs6 : pow_sum b 6 ≤ a ^ 2 * pow_sum b 4 := by
    unfold pow_sum; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    calc b j ^ 6 = b j ^ 2 * b j ^ 4 := by ring
      _ ≤ a ^ 2 * b j ^ 4 := mul_le_mul_of_nonneg_right (hb2 j) (by positivity)
  have hW2 : a ^ 2 ≤ pow_sum b 2 := by
    unfold pow_sum; rw [← hai]
    exact Finset.single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i0)
  constructor
  · rw [E_radSum_pow_four, E2, hW]
    linarith
  · rw [E_radSum_pow_six, E3, hW]
    have h1 : 0 ≤ 30 * pow_sum b 2 - 16 * a ^ 2 := by nlinarith [sq_nonneg a]
    nlinarith [mul_nonneg (sub_nonneg.2 hs4) h1]

namespace FF

/-! ### Tools for (M) Lemma 7.4 -/

omit [Fintype ι] [DecidableEq ι] in
theorem chi_not (S : Finset ι) (x : ι → Bool) :
    chi S (fun i => !x i) = (-1) ^ S.card * chi S x := by
  unfold chi
  simp_rw [sgn_not]
  rw [Finset.prod_neg]

/-- Odd functions have no Fourier weight on even levels. -/
theorem fc_eq_zero_of_odd {h : (ι → Bool) → ℝ} (hodd : ∀ x, h (fun i => !x i) = -h x)
    {S : Finset ι} (hS : Even S.card) : fc h S = 0 := by
  unfold fc
  have e := E_comp_not (fun x => h x * chi S x)
  simp only [hodd, chi_not, hS.neg_one_pow, one_mul] at e
  have : E (fun x => -h x * chi S x) = -E (fun x => h x * chi S x) := by
    rw [← E_neg]; exact E_congr fun x => by ring
  linarith

/-- The `j = 1` term: if `g` has no weight on levels `≤ 1` and `h` none on levels `0, 2`, then
`E[h T_ρ g]² ≤ ρ⁶ E h² E g²` (only levels `≥ 3` contribute). -/
theorem E_mul_T_sq_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {g h : (ι → Bool) → ℝ}
    (hg : ∀ S : Finset ι, S.card ≤ 1 → fc g S = 0)
    (hh : ∀ S : Finset ι, S.card = 0 ∨ S.card = 2 → fc h S = 0) :
    E (fun x => h x * T ρ g x) ^ 2 ≤ ρ ^ 6 * (E (fun x => h x ^ 2) * E (fun x => g x ^ 2)) := by
  rw [plancherel, E_sq_eq, E_sq_eq]
  have hpt : ∀ S : Finset ι, |fc h S * fc (T ρ g) S| ≤ ρ ^ 3 * (|fc h S| * |fc g S|) := by
    intro S
    rw [fc_T, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0 _)]
    rcases Nat.lt_or_ge S.card 3 with h3 | h3
    · interval_cases hc : S.card
      · rw [hg S (by omega)]; simp
      · rw [hg S (by omega)]; simp
      · rw [hh S (Or.inr hc)]; simp
    · have : ρ ^ S.card ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ0 hρ1 h3
      have h0 : 0 ≤ |fc h S| * |fc g S| := by positivity
      nlinarith
  have h1 : |∑ S, fc h S * fc (T ρ g) S| ≤ ρ ^ 3 * ∑ S, |fc h S| * |fc g S| := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => hpt S)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun S => |fc h S|) (fun S => |fc g S|)
  simp only [sq_abs] at h2
  calc (∑ S, fc h S * fc (T ρ g) S) ^ 2 = |∑ S, fc h S * fc (T ρ g) S| ^ 2 := (sq_abs _).symm
    _ ≤ (ρ ^ 3 * ∑ S, |fc h S| * |fc g S|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ρ ^ 6 * (∑ S, |fc h S| * |fc g S|) ^ 2 := by ring
    _ ≤ ρ ^ 6 * ((∑ S, fc h S ^ 2) * ∑ S, fc g S ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Weighted AM–GM with natural weights: `(p+q) x^p y^q ≤ p x^{p+q} + q y^{p+q}`. -/
theorem young_nat {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p q : ℕ) (hn : 0 < p + q) :
    ((p + q : ℕ) : ℝ) * (x ^ p * y ^ q) ≤ p * x ^ (p + q) + q * y ^ (p + q) := by
  have hn' : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast hn
  have hw : (p : ℝ) / ((p + q : ℕ) : ℝ) + (q : ℝ) / ((p + q : ℕ) : ℝ) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hn'.ne']; push_cast; ring
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p : ℝ) / ((p + q : ℕ) : ℝ))
    (w₂ := (q : ℝ) / ((p + q : ℕ) : ℝ)) (p₁ := x ^ (p + q)) (p₂ := y ^ (p + q))
    (by positivity) (by positivity) (by positivity) (by positivity) hw
  have e1 : (x ^ (p + q)) ^ ((p : ℝ) / ((p + q : ℕ) : ℝ)) = x ^ p := by
    rw [← Real.rpow_natCast x (p + q), ← Real.rpow_mul hx,
      show ((p + q : ℕ) : ℝ) * ((p : ℝ) / ((p + q : ℕ) : ℝ)) = p by field_simp, Real.rpow_natCast]
  have e2 : (y ^ (p + q)) ^ ((q : ℝ) / ((p + q : ℕ) : ℝ)) = y ^ q := by
    rw [← Real.rpow_natCast y (p + q), ← Real.rpow_mul hy,
      show ((p + q : ℕ) : ℝ) * ((q : ℝ) / ((p + q : ℕ) : ℝ)) = q by field_simp, Real.rpow_natCast]
  rw [e1, e2] at h
  calc ((p + q : ℕ) : ℝ) * (x ^ p * y ^ q)
      ≤ ((p + q : ℕ) : ℝ) * ((p : ℝ) / ((p + q : ℕ) : ℝ) * x ^ (p + q) +
          (q : ℝ) / ((p + q : ℕ) : ℝ) * y ^ (p + q)) := mul_le_mul_of_nonneg_left h hn'.le
    _ = p * x ^ (p + q) + q * y ^ (p + q) := by field_simp

/-- Hölder's inequality for `E` in the form needed by (M) Lemma 7.4. -/
theorem E_holder {X Y : (ι → Bool) → ℝ} {p q : ℕ} (hn : 0 < p + q) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hX : E (fun x => |X x| ^ (p + q)) ≤ A ^ (p + q))
    (hY : E (fun x => |Y x| ^ (p + q)) ≤ B ^ (p + q)) :
    E (fun x => |X x| ^ p * |Y x| ^ q) ≤ A ^ p * B ^ q := by
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have h0 : E (fun x => |X x| ^ (p + q)) ≤ 0 := by
      rw [← hA0, zero_pow hn.ne'] at hX; exact hX
    have hX0 : ∀ x, X x = 0 := fun x => by
      have := eq_zero_of_E_le_zero (fun x => by positivity) h0 x
      exact abs_eq_zero.1 ((pow_eq_zero_iff hn.ne').1 this)
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simpa using hY
    · have e : ∀ x, |X x| ^ p * |Y x| ^ q = 0 := fun x => by rw [hX0 x]; simp [hp.ne']
      rw [E_congr e, E_const, ← hA0, zero_pow hp.ne', zero_mul]
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have h0 : E (fun x => |Y x| ^ (p + q)) ≤ 0 := by
      rw [← hB0, zero_pow hn.ne'] at hY; exact hY
    have hY0 : ∀ x, Y x = 0 := fun x => by
      have := eq_zero_of_E_le_zero (fun x => by positivity) h0 x
      exact abs_eq_zero.1 ((pow_eq_zero_iff hn.ne').1 this)
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simpa using hX
    · have e : ∀ x, |X x| ^ p * |Y x| ^ q = 0 := fun x => by rw [hY0 x]; simp [hq.ne']
      rw [E_congr e, E_const, ← hB0, zero_pow hq.ne', mul_zero]
  have hpt : ∀ x, ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (|X x| ^ p * |Y x| ^ q) ≤
      (p * B ^ (p + q)) * |X x| ^ (p + q) + (q * A ^ (p + q)) * |Y x| ^ (p + q) := fun x => by
    have := young_nat (mul_nonneg (abs_nonneg (X x)) hB) (mul_nonneg (abs_nonneg (Y x)) hA)
      p q hn
    calc ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (|X x| ^ p * |Y x| ^ q)
        = ((p + q : ℕ) : ℝ) * ((|X x| * B) ^ p * (|Y x| * A) ^ q) := by ring
      _ ≤ p * (|X x| * B) ^ (p + q) + q * (|Y x| * A) ^ (p + q) := this
      _ = (p * B ^ (p + q)) * |X x| ^ (p + q) + (q * A ^ (p + q)) * |Y x| ^ (p + q) := by ring
  have hE := E_mono hpt
  rw [E_smul, E_add, E_smul, E_smul] at hE
  have h2 : (p * B ^ (p + q)) * E (fun x => |X x| ^ (p + q)) +
      (q * A ^ (p + q)) * E (fun x => |Y x| ^ (p + q)) ≤
      ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) * (A ^ p * B ^ q) := by
    calc _ ≤ (p * B ^ (p + q)) * A ^ (p + q) + (q * A ^ (p + q)) * B ^ (p + q) :=
          add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
            (mul_le_mul_of_nonneg_left hY (by positivity))
      _ = _ := by push_cast; ring
  have hpos : 0 < ((p + q : ℕ) : ℝ) * (B ^ p * A ^ q) := by
    have : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast hn
    positivity
  exact le_of_mul_le_mul_left (hE.trans h2) hpos

/-- Hölder with even total exponent `n = p + q`. -/
theorem E_mul_pow_le {X Y : (ι → Bool) → ℝ} {p q n : ℕ} (hpq : p + q = n) (hn : Even n)
    (hn0 : 0 < n) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : E (fun x => X x ^ n) ≤ A ^ n) (hY : E (fun x => Y x ^ n) ≤ B ^ n) :
    E (fun x => X x ^ p * Y x ^ q) ≤ A ^ p * B ^ q := by
  subst hpq
  have hX' : E (fun x => |X x| ^ (p + q)) ≤ A ^ (p + q) := by
    simpa only [hn.pow_abs] using hX
  have hY' : E (fun x => |Y x| ^ (p + q)) ≤ B ^ (p + q) := by
    simpa only [hn.pow_abs] using hY
  calc E (fun x => X x ^ p * Y x ^ q) ≤ E (fun x => |X x| ^ p * |Y x| ^ q) := E_mono fun x => by
        rw [← abs_pow, ← abs_pow, ← abs_mul]; exact le_abs_self _
    _ ≤ A ^ p * B ^ q := E_holder hn0 hA hB hX' hY'

/-- The `j = 1` term of (M) Lemma 7.4 for `L^{2k+1}` against `R = T_ρ (f - L)`. -/
theorem E_Lpow_mul_R_le {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) {D : ℝ}
    (hD : E (fun x => radSum (fun i => fc f {i}) x ^ (2 * (2 * k + 1))) ≤ D) :
    E (fun x => radSum (fun i => fc f {i}) x ^ (2 * k + 1) *
        T ρ (fun y => f y - radSum (fun i => fc f {i}) y) x) ≤
      ρ ^ 3 * Real.sqrt (D * (1 - W1 f)) := by
  set L := radSum (fun i => fc f {i}) with hL
  have hpar : ∀ S : Finset ι, S.card = 0 ∨ S.card = 2 →
      fc (fun x => L x ^ (2 * k + 1)) S = 0 := by
    intro S hS
    apply fc_eq_zero_of_odd
    · intro x; simp only [L, radSum_not]; exact Odd.neg_pow ⟨k, rfl⟩ _
    · rcases hS with h | h <;> rw [h]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h := E_mul_T_sq_le hρ0 hρ1 (fc_sub_radSum_eq_zero hbal) hpar
  rw [E_sub_radSum_sq hB] at h
  have hW1 : 0 ≤ 1 - W1 f := sub_nonneg.2 (W1_le_one hB)
  have e : E (fun x => (L x ^ (2 * k + 1)) ^ 2) = E (fun x => L x ^ (2 * (2 * k + 1))) :=
    E_congr fun x => by rw [← pow_mul, mul_comm]
  rw [e] at h
  have h' : E (fun x => L x ^ (2 * k + 1) * T ρ (fun y => f y - L y) x) ^ 2 ≤
      (ρ ^ 3) ^ 2 * (D * (1 - W1 f)) := by
    calc _ ≤ ρ ^ 6 * (E (fun x => L x ^ (2 * (2 * k + 1))) * (1 - W1 f)) := h
      _ ≤ ρ ^ 6 * (D * (1 - W1 f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD hW1) (by positivity)
      _ = _ := by ring
  calc _ ≤ |E (fun x => L x ^ (2 * k + 1) * T ρ (fun y => f y - L y) x)| := le_abs_self _
    _ ≤ Real.sqrt ((ρ ^ 3) ^ 2 * (D * (1 - W1 f))) := Real.abs_le_sqrt h'
    _ = ρ ^ 3 * Real.sqrt (D * (1 - W1 f)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem Pk_two (Ek ρ W : ℝ) : Pk 2 Ek ρ W =
    Ek + 4 * ρ ^ 2 * Real.sqrt (15 * W ^ 3 * (1 - W)) +
      (6 * (Ek ^ ((1 : ℝ) / 4)) ^ 2 * (3 * ρ * Real.sqrt (1 - W)) ^ 2 +
        4 * (Ek ^ ((1 : ℝ) / 4)) ^ 1 * (3 * ρ * Real.sqrt (1 - W)) ^ 3 +
        (3 * ρ * Real.sqrt (1 - W)) ^ 4) := by
  unfold Pk dfac
  rw [show Finset.Icc 2 (2 * 2) = {2, 3, 4} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

theorem Pk_three (Ek ρ W : ℝ) : Pk 3 Ek ρ W =
    Ek + 6 * ρ ^ 2 * Real.sqrt (945 * W ^ 5 * (1 - W)) +
      (15 * (Ek ^ ((1 : ℝ) / 6)) ^ 4 * (5 * ρ * Real.sqrt (1 - W)) ^ 2 +
        20 * (Ek ^ ((1 : ℝ) / 6)) ^ 3 * (5 * ρ * Real.sqrt (1 - W)) ^ 3 +
        15 * (Ek ^ ((1 : ℝ) / 6)) ^ 2 * (5 * ρ * Real.sqrt (1 - W)) ^ 4 +
        6 * (Ek ^ ((1 : ℝ) / 6)) ^ 1 * (5 * ρ * Real.sqrt (1 - W)) ^ 5 +
        (5 * ρ * Real.sqrt (1 - W)) ^ 6) := by
  unfold Pk dfac
  rw [show Finset.Icc 2 (2 * 3) = {2, 3, 4, 5, 6} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

end FF

/-- (M) Lemma 7.4, `k = 2`: for `0 ≤ ρ`, `3ρ² ≤ 1`, `E u⁴ ≤ ρ⁴ P₂`. -/
theorem moments_u_four {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {a : ℝ}
    (ha : ∀ j, |fc f {j}| ≤ a) (hatt : ∃ i, |fc f {i}| = a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 3 * ρ ^ 2 ≤ 1) :
    E (fun x => T ρ f x ^ 4) ≤ ρ ^ 4 * Pk 2 (E2 a (W1 f)) ρ (W1 f) := by
  have hL4 := (moments_L hB ha hatt).1
  have hW1 : W1 f ≤ 1 := W1_le_one hB
  have hg2 := FF.E_sub_radSum_sq hB
  have hρ1' : ρ ≤ 1 := by nlinarith
  have hD : E (fun x => radSum (fun i => fc f {i}) x ^ (2 * (2 * 1 + 1))) ≤ 15 * W1 f ^ 3 := by
    have := E_radSum_pow_le (fun i => fc f {i}) 3
    have h15 : ((2 * 3 - 1).doubleFactorial : ℝ) = 15 := by
      rw [show Nat.doubleFactorial (2 * 3 - 1) = 15 from by decide]; norm_num
    rw [h15] at this
    exact this
  have hj1 := FF.E_Lpow_mul_R_le hB hbal hρ0 hρ1' 1 hD
  set b : ι → ℝ := fun i => fc f {i} with hb_def
  set L := radSum b with hL_def
  set W := W1 f with hW_def
  set g : (ι → Bool) → ℝ := fun y => f y - L y with hg_def
  set R := T ρ g with hR_def
  have hu : ∀ x, T ρ f x = ρ * L x + R x := fun x => by
    calc T ρ f x = T ρ (fun y => L y + g y) x := by congr 1; funext y; simp only [g]; ring
      _ = T ρ L x + T ρ g x := T_add ρ _ _ x
      _ = ρ * L x + R x := by rw [FF.T_radSum]
  -- moments of `R`
  set r := 3 * ρ * Real.sqrt (1 - W) with hr_def
  have hR4 : E (fun x => R x ^ 4) ≤ (ρ * r) ^ 4 := by
    have h := hypercontractive_four_level hρ1 2 g
      (fun S hS => FF.fc_sub_radSum_eq_zero hbal S (by omega))
    rw [hg2] at h
    have hs : Real.sqrt (1 - W) ^ 2 = 1 - W := Real.sq_sqrt (by linarith)
    calc E (fun x => R x ^ 4) ≤ (3 * ρ ^ 2) ^ (2 * 2) * (1 - W) ^ 2 := h
      _ = (ρ * r) ^ 4 := by
          rw [hr_def, show (ρ * (3 * ρ * Real.sqrt (1 - W))) ^ 4 =
            (3 * ρ ^ 2) ^ (2 * 2) * (Real.sqrt (1 - W) ^ 2) ^ 2 by ring, hs]
  -- moments of `L`
  have hE2 : 0 ≤ E2 a W := le_trans (FF.E_nonneg fun x => by positivity) hL4
  set ℓ := E2 a W ^ ((1 : ℝ) / 4) with hℓ_def
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hE2 _
  have hℓ4 : ℓ ^ 4 = E2 a W := by
    rw [hℓ_def, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hE2 (by norm_num)
  have hL4' : E (fun x => L x ^ 4) ≤ ℓ ^ 4 := by rw [hℓ4]; exact hL4
  have hBr : 0 ≤ ρ * r := by positivity
  have hj2 : E (fun x => L x ^ 2 * R x ^ 2) ≤ ℓ ^ 2 * (ρ * r) ^ 2 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL4' hR4
  have hj3 : E (fun x => L x ^ 1 * R x ^ 3) ≤ ℓ ^ 1 * (ρ * r) ^ 3 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL4' hR4
  have hexp : ∀ x, T ρ f x ^ 4 = ρ ^ 4 * L x ^ 4 + 4 * ρ ^ 3 * (L x ^ (2 * 1 + 1) * R x) +
      6 * ρ ^ 2 * (L x ^ 2 * R x ^ 2) + 4 * ρ * (L x ^ 1 * R x ^ 3) + R x ^ 4 := fun x => by
    rw [hu x]; ring
  rw [FF.E_congr hexp, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul, FF.Pk_two]
  calc ρ ^ 4 * E (fun x => L x ^ 4) + 4 * ρ ^ 3 * E (fun x => L x ^ (2 * 1 + 1) * R x) +
        6 * ρ ^ 2 * E (fun x => L x ^ 2 * R x ^ 2) + 4 * ρ * E (fun x => L x ^ 1 * R x ^ 3) +
        E (fun x => R x ^ 4)
      ≤ ρ ^ 4 * E2 a W + 4 * ρ ^ 3 * (ρ ^ 3 * Real.sqrt (15 * W ^ 3 * (1 - W))) +
        6 * ρ ^ 2 * (ℓ ^ 2 * (ρ * r) ^ 2) + 4 * ρ * (ℓ ^ 1 * (ρ * r) ^ 3) + (ρ * r) ^ 4 := by
        gcongr
    _ = _ := by ring

/-- (M) Lemma 7.4, `k = 3`: for `0 ≤ ρ`, `5ρ² ≤ 1`, `E u⁶ ≤ ρ⁶ P₃`. -/
theorem moments_u_six {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) {a : ℝ}
    (ha : ∀ j, |fc f {j}| ≤ a) (hatt : ∃ i, |fc f {i}| = a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : 5 * ρ ^ 2 ≤ 1) :
    E (fun x => T ρ f x ^ 6) ≤ ρ ^ 6 * Pk 3 (E3 a (W1 f)) ρ (W1 f) := by
  have hL6 := (moments_L hB ha hatt).2
  have hW1 : W1 f ≤ 1 := W1_le_one hB
  have hg2 := FF.E_sub_radSum_sq hB
  have hρ1' : ρ ≤ 1 := by nlinarith
  have hD : E (fun x => radSum (fun i => fc f {i}) x ^ (2 * (2 * 2 + 1))) ≤ 945 * W1 f ^ 5 := by
    have := E_radSum_pow_le (fun i => fc f {i}) 5
    have h945 : ((2 * 5 - 1).doubleFactorial : ℝ) = 945 := by
      rw [show Nat.doubleFactorial (2 * 5 - 1) = 945 from by decide]; norm_num
    rw [h945] at this
    exact this
  have hj1 := FF.E_Lpow_mul_R_le hB hbal hρ0 hρ1' 2 hD
  set b : ι → ℝ := fun i => fc f {i} with hb_def
  set L := radSum b with hL_def
  set W := W1 f with hW_def
  set g : (ι → Bool) → ℝ := fun y => f y - L y with hg_def
  set R := T ρ g with hR_def
  have hu : ∀ x, T ρ f x = ρ * L x + R x := fun x => by
    calc T ρ f x = T ρ (fun y => L y + g y) x := by congr 1; funext y; simp only [g]; ring
      _ = T ρ L x + T ρ g x := T_add ρ _ _ x
      _ = ρ * L x + R x := by rw [FF.T_radSum]
  -- moments of `R`
  set r := 5 * ρ * Real.sqrt (1 - W) with hr_def
  have hR6 : E (fun x => R x ^ 6) ≤ (ρ * r) ^ 6 := by
    have h := hypercontractive_six_level hρ1 2 g
      (fun S hS => FF.fc_sub_radSum_eq_zero hbal S (by omega))
    rw [hg2] at h
    have hs : Real.sqrt (1 - W) ^ 2 = 1 - W := Real.sq_sqrt (by linarith)
    calc E (fun x => R x ^ 6) ≤ (5 * ρ ^ 2) ^ (3 * 2) * (1 - W) ^ 3 := h
      _ = (ρ * r) ^ 6 := by
          rw [hr_def, show (ρ * (5 * ρ * Real.sqrt (1 - W))) ^ 6 =
            (5 * ρ ^ 2) ^ (3 * 2) * (Real.sqrt (1 - W) ^ 2) ^ 3 by ring, hs]
  -- moments of `L`
  have hE3 : 0 ≤ E3 a W := le_trans (FF.E_nonneg fun x => by positivity) hL6
  set ℓ := E3 a W ^ ((1 : ℝ) / 6) with hℓ_def
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hE3 _
  have hℓ6 : ℓ ^ 6 = E3 a W := by
    rw [hℓ_def, show (1 : ℝ) / 6 = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hE3 (by norm_num)
  have hL6' : E (fun x => L x ^ 6) ≤ ℓ ^ 6 := by rw [hℓ6]; exact hL6
  have hBr : 0 ≤ ρ * r := by positivity
  have hj2 : E (fun x => L x ^ 4 * R x ^ 2) ≤ ℓ ^ 4 * (ρ * r) ^ 2 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hj3 : E (fun x => L x ^ 3 * R x ^ 3) ≤ ℓ ^ 3 * (ρ * r) ^ 3 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hj4 : E (fun x => L x ^ 2 * R x ^ 4) ≤ ℓ ^ 2 * (ρ * r) ^ 4 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hj5 : E (fun x => L x ^ 1 * R x ^ 5) ≤ ℓ ^ 1 * (ρ * r) ^ 5 :=
    FF.E_mul_pow_le (by norm_num) (by decide) (by norm_num) hℓ0 hBr hL6' hR6
  have hexp : ∀ x, T ρ f x ^ 6 = ρ ^ 6 * L x ^ 6 + 6 * ρ ^ 5 * (L x ^ (2 * 2 + 1) * R x) +
      15 * ρ ^ 4 * (L x ^ 4 * R x ^ 2) + 20 * ρ ^ 3 * (L x ^ 3 * R x ^ 3) +
      15 * ρ ^ 2 * (L x ^ 2 * R x ^ 4) + 6 * ρ * (L x ^ 1 * R x ^ 5) + R x ^ 6 := fun x => by
    rw [hu x]; ring
  rw [FF.E_congr hexp, E_add, E_add, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul,
    E_smul, E_smul, FF.Pk_three]
  calc ρ ^ 6 * E (fun x => L x ^ 6) + 6 * ρ ^ 5 * E (fun x => L x ^ (2 * 2 + 1) * R x) +
        15 * ρ ^ 4 * E (fun x => L x ^ 4 * R x ^ 2) + 20 * ρ ^ 3 * E (fun x => L x ^ 3 * R x ^ 3) +
        15 * ρ ^ 2 * E (fun x => L x ^ 2 * R x ^ 4) + 6 * ρ * E (fun x => L x ^ 1 * R x ^ 5) +
        E (fun x => R x ^ 6)
      ≤ ρ ^ 6 * E3 a W + 6 * ρ ^ 5 * (ρ ^ 3 * Real.sqrt (945 * W ^ 5 * (1 - W))) +
        15 * ρ ^ 4 * (ℓ ^ 4 * (ρ * r) ^ 2) + 20 * ρ ^ 3 * (ℓ ^ 3 * (ρ * r) ^ 3) +
        15 * ρ ^ 2 * (ℓ ^ 2 * (ρ * r) ^ 4) + 6 * ρ * (ℓ ^ 1 * (ρ * r) ^ 5) + (ρ * r) ^ 6 := by
        gcongr
    _ = _ := by ring

end QStab

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# The low-influence cap ((M) Lemma 7.5; blueprint A4)

`H` is the degree-5 polynomial with `N_H H(y) = Σ_i η_i y^i`, `N_H = 4042912500`,
`η = (1260006516, 3660186285, -1008169920, 191446315, -17928800, 637696)`; the identity (7.3)
`N_H (H(r²) - r) = (r - 3/4)² (r - 2)² (r - 3)² Π(r)` with
`Π(r) = 637696 r⁴ + 7333504 r³ + 32887600 r² + 69981024 r + 62222544` gives `|z| ≤ H(z²)`.
With `Z = Σ_j b_j x_j`, `b_j = F̂({j}) / √W₁(F)`, `t = σ₄ ≤ β`, the moment formulas give
`N_H E H(Z²) ≤ K_β(t)`, hence `√W₁(F) = E[F Z] ≤ E|Z| ≤ E H(Z²) ≤ K_β(t)/N_H`.

The contract is stated in the form used by the bulk domain `Dbulk` (an existential over `t ∈ [0, β]` instead of
the maximum `K^*(β)`), together with the monotonicity of `K_β(t)` in `β` used by the box exclusion.
-/

namespace QStab

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Helpers -/

/-- Explicit form of `K_β(t)` (the values of `e₀, …, e₆`). -/
private lemma Kpoly_eq (β t : ℝ) :
    Kpoly β t = 3487476486 + (-214438410) * t + 1507452800 * t ^ 2 +
      β * t * (1459014320 + (-4285317120) * t) + ((-2928765440) + 5060755456 * β) * t ^ 3 := by
  simp [Kpoly, ecoef]

private lemma NH_eq : (NH : ℝ) = 4042912500 := by simp [NH]

/-- `N_H |z| ≤ N_H H(z²) = Σ_i η_i z^{2i}`, from the Hermite identity (7.3) at `r = |z|`
(`Π` has positive coefficients, so the right-hand side of (7.3) is nonnegative for `r ≥ 0`). -/
private lemma hermite_bound (z : ℝ) :
    4042912500 * |z| ≤ 1260006516 + 3660186285 * z ^ 2 + (-1008169920) * z ^ 4 +
      191446315 * z ^ 6 + (-17928800) * z ^ 8 + 637696 * z ^ 10 := by
  -- (7.3)
  have key : (1260006516 : ℝ) + 3660186285 * |z| ^ 2 + (-1008169920) * |z| ^ 4 +
      191446315 * |z| ^ 6 + (-17928800) * |z| ^ 8 + 637696 * |z| ^ 10 - 4042912500 * |z| =
      (|z| - 3 / 4) ^ 2 * (|z| - 2) ^ 2 * (|z| - 3) ^ 2 *
        (637696 * |z| ^ 4 + 7333504 * |z| ^ 3 + 32887600 * |z| ^ 2 + 69981024 * |z| + 62222544) := by
    ring
  have hpos : 0 ≤ (|z| - 3 / 4) ^ 2 * (|z| - 2) ^ 2 * (|z| - 3) ^ 2 *
      (637696 * |z| ^ 4 + 7333504 * |z| ^ 3 + 32887600 * |z| ^ 2 + 69981024 * |z| + 62222544) := by
    positivity
  have h : 4042912500 * |z| ≤ 1260006516 + 3660186285 * |z| ^ 2 + (-1008169920) * |z| ^ 4 +
      191446315 * |z| ^ 6 + (-17928800) * |z| ^ 8 + 637696 * |z| ^ 10 := by
    linarith
  rwa [Even.pow_abs (⟨1, rfl⟩ : Even 2), Even.pow_abs (⟨2, rfl⟩ : Even 4),
    Even.pow_abs (⟨3, rfl⟩ : Even 6), Even.pow_abs (⟨4, rfl⟩ : Even 8),
    Even.pow_abs (⟨5, rfl⟩ : Even 10)] at h

/-- Linearity of `E` over finite sums. -/
private lemma E_finsum {κ : Type*} (S : Finset κ) (g : κ → (ι → Bool) → ℝ) :
    E (fun x => ∑ k ∈ S, g k x) = ∑ k ∈ S, E (g k) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

/-! ## The cap -/

/-- (M) Lemma 7.5: if `F : {-1,1}^ι → [-1,1]` has `W₁(F) > 0` and `F̂({j})² ≤ β W₁(F)` for all `j`, with
`β ≤ 1/3`, then `√W₁(F) ≤ K_β(t)/N_H` for some `t ∈ [0, β]`. -/
theorem lowInfluence_cap {F : (ι → Bool) → ℝ} (hF : IsBounded F) (hW : 0 < W1 F) {β : ℝ}
    (hβ : ∀ j, fc F {j} ^ 2 ≤ β * W1 F) (hβ3 : β ≤ 1 / 3) :
    ∃ t ∈ Set.Icc (0 : ℝ) β, Real.sqrt (W1 F) ≤ Kpoly β t / NH := by
  /- Plan ((M) proof of Lemma 7.5). `b_j = F̂({j})/√W`, `Z = radSum b`, `σ_p = pow_sum b p`, so `σ₂ = 1` and
  `b_j² ≤ β`; hence `t := σ₄ ≤ β`, `σ₆ ≤ βt`, `σ₁₀ ≤ βσ₈`, and `σ₈ ≥ t³` (Cauchy-Schwarz twice:
  `t² ≤ σ₂σ₆`, `σ₆² ≤ σ₄σ₈`). Then `√W = E[F Z] ≤ E|Z|` and `N_H E|Z| ≤ Σ η_i E Z^{2i}` (Hermite bound), and the
  moment formulas give `Σ η_i E Z^{2i} = e₀ + e₁t + e₂t² + σ₆(e₃ + e₄t) + e₅σ₈ + e₆σ₁₀ ≤ K_β(t)` since
  `e₃ + e₄t > 0`, `e₆ > 0`, `e₅ + e₆β < 0`. -/
  set W := W1 F with hWdef
  set s := Real.sqrt W with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hW
  have hss : s * s = W := Real.mul_self_sqrt hW.le
  set b : ι → ℝ := fun j => fc F {j} / s with hbdef
  have hb2 : ∀ j, b j ^ 2 = fc F {j} ^ 2 / W := fun j => by
    rw [hbdef, div_pow, sq s, hss]
  -- the power sums
  have hσ2 : pow_sum b 2 = 1 := by
    unfold pow_sum
    simp_rw [hb2]
    rw [← Finset.sum_div]
    change W / W = 1
    exact div_self hW.ne'
  have hbβ : ∀ j, b j ^ 2 ≤ β := fun j => by
    rw [hb2, div_le_iff₀ hW]
    exact hβ j
  have hstep : ∀ p : ℕ, Even p → pow_sum b (p + 2) ≤ β * pow_sum b p := by
    intro p hp
    unfold pow_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : 0 ≤ b j ^ p := hp.pow_nonneg _
    calc b j ^ (p + 2) = b j ^ 2 * b j ^ p := by ring
      _ ≤ β * b j ^ p := mul_le_mul_of_nonneg_right (hbβ j) h1
  set t := pow_sum b 4 with htdef
  set σ6 := pow_sum b 6 with hσ6def
  set σ8 := pow_sum b 8 with hσ8def
  set σ10 := pow_sum b 10 with hσ10def
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun j _ => Even.pow_nonneg ⟨2, rfl⟩ _
  have hσ8nn : 0 ≤ σ8 := Finset.sum_nonneg fun j _ => Even.pow_nonneg ⟨4, rfl⟩ _
  have htβ : t ≤ β := by
    have := hstep 2 ⟨1, rfl⟩
    rw [hσ2, mul_one] at this
    exact this
  have hσ6 : σ6 ≤ β * t := hstep 4 ⟨2, rfl⟩
  have hσ10 : σ10 ≤ β * σ8 := hstep 8 ⟨4, rfl⟩
  -- `σ₈ ≥ t³` by Cauchy-Schwarz twice
  have hcs1 : t ^ 2 ≤ σ6 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => b j ^ 3)
    have e1 : ∑ i, b i * b i ^ 3 = t := Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (b i ^ 3) ^ 2 = σ6 := Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2] at h
    change t ^ 2 ≤ pow_sum b 2 * σ6 at h
    rw [hσ2, one_mul] at h
    exact h
  have hcs2 : σ6 ^ 2 ≤ t * σ8 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => b j ^ 2) (fun j => b j ^ 4)
    have e1 : ∑ i, b i ^ 2 * b i ^ 4 = σ6 := Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (b i ^ 2) ^ 2 = t := Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, (b i ^ 4) ^ 2 = σ8 := Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3] at h
    exact h
  have hσ8 : t ^ 3 ≤ σ8 := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]
      simpa using hσ8nn
    · have h4 : t * t ^ 3 ≤ t * σ8 := by
        have : (t ^ 2) ^ 2 ≤ σ6 ^ 2 := pow_le_pow_left₀ (sq_nonneg t) hcs1 2
        nlinarith
      exact le_of_mul_le_mul_left h4 h
  -- `√W = W/√W = E[F Z]`
  have hEFZ : E (fun x => F x * radSum b x) = W / s := by
    have hfun : (fun x => F x * radSum b x) = fun x => ∑ j, b j * (F x * chi {j} x) := by
      funext x
      simp only [radSum, chi, Finset.prod_singleton, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, E_finsum]
    simp only [E_smul]
    change ∑ j, b j * fc F {j} = W / s
    rw [hWdef, W1, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hbdef]; ring
  have hWs : W / s = s := by
    rw [div_eq_iff hs0.ne', hss]
  -- `E[F Z] ≤ E|Z|` since `|F| ≤ 1`
  have hFZ : ∀ x, F x * radSum b x ≤ |radSum b x| := fun x => by
    calc F x * radSum b x ≤ |F x * radSum b x| := le_abs_self _
      _ = |F x| * |radSum b x| := abs_mul _ _
      _ ≤ 1 * |radSum b x| := by gcongr; exact hF x
      _ = |radSum b x| := one_mul _
  have h1 : s ≤ E (fun x => |radSum b x|) := by
    rw [← hWs, ← hEFZ]
    exact E_mono hFZ
  -- `N_H E|Z| ≤ N_H E H(Z²)`
  have h2 : 4042912500 * E (fun x => |radSum b x|) ≤
      E (fun x => 1260006516 + 3660186285 * radSum b x ^ 2 + (-1008169920) * radSum b x ^ 4 +
        191446315 * radSum b x ^ 6 + (-17928800) * radSum b x ^ 8 + 637696 * radSum b x ^ 10) := by
    rw [← E_smul]
    exact E_mono fun x => hermite_bound _
  -- the moment formulas, with `σ₂ = 1`
  rw [E_add, E_add, E_add, E_add, E_add, E_const, E_smul, E_smul, E_smul, E_smul, E_smul,
    E_radSum_pow_two, E_radSum_pow_four, E_radSum_pow_six, E_radSum_pow_eight, E_radSum_pow_ten,
    hσ2] at h2
  refine ⟨t, ⟨ht0, htβ⟩, ?_⟩
  rw [NH_eq, le_div_iff₀ (by norm_num), Kpoly_eq]
  -- `K_β(t) - N_H E H(Z²) = (βt - σ₆)(e₃ + e₄t) + e₆(βσ₈ - σ₁₀) - (e₅ + e₆β)(σ₈ - t³) ≥ 0`
  have f1 : 0 ≤ (β * t - σ6) * (1459014320 + (-4285317120) * t) :=
    mul_nonneg (sub_nonneg.2 hσ6) (by linarith)
  have f2 : 0 ≤ 5060755456 * (β * σ8 - σ10) :=
    mul_nonneg (by norm_num) (sub_nonneg.2 hσ10)
  have f3 : 0 ≤ (-((-2928765440) + 5060755456 * β)) * (σ8 - t ^ 3) :=
    mul_nonneg (by linarith) (sub_nonneg.2 hσ8)
  nlinarith [f1, f2, f3, h1, h2]

/-- `K_β(t)` is nondecreasing in `β` for `t ≥ 0` (`∂_β K_β(t) = t(e₃ + e₄t + e₆t²)`, which is `0` at `t = 0` and
`> 0` for `t > 0` since `e₄² < 4e₃e₆`). -/
theorem Kpoly_mono_beta {β β' t : ℝ} (ht : 0 ≤ t) (hββ' : β ≤ β') : Kpoly β t ≤ Kpoly β' t := by
  -- `K_{β'}(t) - K_β(t) = (β' - β) t (e₃ + e₄t + e₆t²)` and `4e₆(e₃ + e₄t + e₆t²) = (2e₆t + e₄)² + (4e₃e₆ - e₄²)`
  have hq : 0 ≤ (1459014320 : ℝ) + (-4285317120) * t + 5060755456 * t ^ 2 := by
    nlinarith [sq_nonneg (2 * 5060755456 * t - 4285317120)]
  have h2 : 0 ≤ (β' - β) * t * (1459014320 + (-4285317120) * t + 5060755456 * t ^ 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hββ') ht) hq
  rw [Kpoly_eq, Kpoly_eq]
  nlinarith [h2]

end QStab

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Check2.Reg123_Ball`: Ball96 Endpoint, Exact-Box Cover, and Corner-Constant Helpers

Shared pure-ball and interval-enclosure lemmas for Check 2 Regions 1–3c.
-/

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

/-! ## Auxiliary Mirror Definitions (Defeq to `Regions123.TwoPtIneq` and `Regions123.Box3`) -/

def TwoPtIneqAux (al mu lam p0 p1 d : ℝ) : Prop :=
  0 ≤ D_twoPt p0 p1 d ∧
  mu * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 ≤
    D_twoPt p0 p1 d * (Spair_twoPt al p0 p1 + lam * D_twoPt p0 p1 d)

def Box3Aux (x0 y0 x1 y1 x2 y2 : B) (u0 u1 u2 : ℝ) : Prop :=
  (x0.lbOf ≤ u0 ∧ u0 ≤ y0.ubOf) ∧
  (x1.lbOf ≤ u1 ∧ u1 ≤ y1.ubOf) ∧
  (x2.lbOf ≤ u2 ∧ u2 ≤ y2.ubOf)

/-! ## Basic `B.rad`, `lbOf`, `ubOf`, and `.ok` Propagation -/

theorem B.rad_nonneg (a : B) : 0 ≤ a.rad := by
  unfold B.rad; positivity

theorem B.lbOf_le_mid (a : B) : a.lbOf ≤ a.mid := by
  unfold B.lbOf; linarith [B.rad_nonneg a]

theorem B.mid_le_ubOf (a : B) : a.mid ≤ a.ubOf := by
  unfold B.ubOf; linarith [B.rad_nonneg a]

theorem B.lbOf_le_ubOf (a : B) : a.lbOf ≤ a.ubOf :=
  (B.lbOf_le_mid a).trans (B.mid_le_ubOf a)

theorem Bin_lbOf (a : B) : Bin a a.lbOf := by
  rw [Bin_iff_Icc]; exact ⟨le_rfl, B.lbOf_le_ubOf a⟩

theorem Bin_ubOf (a : B) : Bin a a.ubOf := by
  rw [Bin_iff_Icc]; exact ⟨B.lbOf_le_ubOf a, le_rfl⟩

theorem Bmem_lbOf (a : B) : Bmem a a.lbOf := Bmem_of_Bin (Bin_lbOf a)
theorem Bmem_ubOf (a : B) : Bmem a a.ubOf := Bmem_of_Bin (Bin_ubOf a)

theorem B.cO_eq : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
theorem B.cS_eq : ((B.cS : ℕ) : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num

theorem mul_le_mul_of_nonneg_right_val {a1 a2 b1 b2 : ℝ}
    (ha0 : 0 ≤ a1) (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hb2 : 0 ≤ b2) :
    a1 * b1 ≤ a2 * b2 := by
  rcases le_or_gt 0 b1 with hb1 | hb1
  · exact mul_le_mul ha hb hb1 (ha0.trans ha)
  · exact (mul_nonpos_of_nonneg_of_nonpos ha0 hb1.le).trans (mul_nonneg (ha0.trans ha) hb2)

private theorem mk_ok (m r : ℕ) (k : Bool) : (B.mk m r k).ok = k := rfl

private theorem ok_bsel_eq (c : Bool) {x y : B} {k : Bool} (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by
  cases c
  · exact hy
  · exact hx

private theorem fromNonnegBounds_eq_mk (lo hi : ℕ) (k : Bool) :
    B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k := rfl

private theorem fromNonnegBounds_ok_eq (lo hi : ℕ) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k :=
  (congrArg B.ok (fromNonnegBounds_eq_mk lo hi k)).trans (mk_ok _ _ _)

private theorem mulNonnegR_eq_bsel (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

private theorem mulNonnegR_ok_eq (a b : B) (k : Bool) : (B.mulNonnegR a b k).ok = k :=
  (congrArg B.ok (mulNonnegR_eq_bsel a b k)).trans
    (ok_bsel_eq _ (mk_ok _ _ k) (fromNonnegBounds_ok_eq _ _ k))

private theorem mulR_eq_mk (a b : B) (k : Bool) :
    B.mulR a b k =
      B.mk (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul a.M b.M) B.cC) (Nat.shiftLeft (Nat.add a.M b.M) 192)) 96)
        (Nat.add
          (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (B.am a) b.R) (Nat.mul (Nat.add (B.am b) b.R) a.R)) 96) 3)
          (Nat.shiftRight (Nat.sub (Nat.shiftLeft (Nat.add a.M b.M) 192) (Nat.add (Nat.mul a.M b.M) B.cC)) 96))
        k := rfl

private theorem mulR_ok_eq (a b : B) (k : Bool) : (B.mulR a b k).ok = k :=
  (congrArg B.ok (mulR_eq_mk a b k)).trans (mk_ok _ _ _)

private theorem mul_eq_bsel (a b : B) :
    B.mul a b =
      bsel (band (B.isNonnegRaw a) (B.isNonnegRaw b))
        (B.mulNonnegR a b (band a.ok b.ok))
        (B.mulR a b (band a.ok b.ok)) := rfl

private theorem absMax_eq_mk (a : B) :
    a.absMax = B.mk (Nat.add B.cO (Nat.add (B.am a) a.R)) 0 a.ok := rfl

private theorem add_eq_mk (a b : B) :
    B.add a b =
      B.mk (Nat.sub (Nat.add a.M b.M) B.cO)
        (Nat.add (Nat.add a.R b.R) (Nat.sub B.cO (Nat.add a.M b.M)))
        (band a.ok b.ok) := rfl

private theorem negR_eq_mk (a : B) (k : Bool) :
    B.negR a k = B.mk (Nat.sub B.cO2 a.M) (Nat.add a.R (Nat.sub a.M B.cO2)) k := rfl

private theorem sub_eq_addR (a b : B) :
    B.sub a b =
      B.mk (Nat.sub (Nat.add a.M (B.negR b true).M) B.cO)
        (Nat.add (Nat.add a.R (B.negR b true).R) (Nat.sub B.cO (Nat.add a.M (B.negR b true).M)))
        (band a.ok b.ok) := rfl

private theorem inv_eq_mk (a : B) :
    B.inv a =
      B.mk (Nat.sub (Nat.add B.cO (Nat.div (Nat.shiftLeft (Nat.sub a.M B.cO) 192) (B.invD a)))
          (Nat.div (Nat.shiftLeft (Nat.sub B.cO a.M) 192) (B.invD a)))
        (Nat.add (Nat.add (Nat.div (Nat.shiftLeft a.R 192) (B.invD a)) 3)
          (Nat.sub (Nat.div (Nat.shiftLeft (Nat.sub B.cO a.M) 192) (B.invD a))
            (Nat.add B.cO (Nat.div (Nat.shiftLeft (Nat.sub a.M B.cO) 192) (B.invD a)))))
        (band a.ok (B.invV a)) := rfl

private theorem fromShifted_eq_mk (loShift hiExact shift : ℕ) (k : Bool) :
    B.fromShifted loShift hiExact shift k =
      B.mk (Nat.shiftRight (Nat.sub (Nat.add loShift hiExact) shift) 1)
        (Nat.add
          (Nat.add (Nat.shiftRight (Nat.sub (Nat.add hiExact shift) loShift) 1) 2)
          (Nat.add (Nat.sub shift (Nat.add loShift hiExact))
            (Nat.sub loShift (Nat.add hiExact shift))))
        k := rfl

private theorem fromShifted_ok_eq (loShift hiExact shift : ℕ) (k : Bool) :
    (B.fromShifted loShift hiExact shift k).ok = k :=
  (congrArg B.ok (fromShifted_eq_mk loShift hiExact shift k)).trans (mk_ok _ _ _)

theorem B.ok_add (a b : B) : (B.add a b).ok = band a.ok b.ok :=
  (congrArg B.ok (add_eq_mk a b)).trans (mk_ok _ _ _)
theorem B.ok_neg (a : B) : (B.neg a).ok = a.ok :=
  (congrArg B.ok (negR_eq_mk a a.ok)).trans (mk_ok _ _ _)
theorem B.ok_sub (a b : B) : (B.sub a b).ok = band a.ok b.ok :=
  (congrArg B.ok (sub_eq_addR a b)).trans (mk_ok _ _ _)
private theorem sq_eq_bsel (a : B) :
    B.sq a =
      bsel (Nat.beq (Nat.add (B.am a) a.R) 0)
        ⟨B.cO, 0, a.ok⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (Nat.sub (B.am a) a.R) (Nat.sub (B.am a) a.R)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (B.am a) a.R) (Nat.add (B.am a) a.R)) 96) 1)
          a.ok) := rfl

theorem B.ok_sq (a : B) : (B.sq a).ok = a.ok :=
  (congrArg B.ok (sq_eq_bsel a)).trans (ok_bsel_eq _ (mk_ok _ _ a.ok) (fromNonnegBounds_ok_eq _ _ a.ok))
theorem B.ok_mul_eq (a b : B) : (B.mul a b).ok = band a.ok b.ok :=
  (congrArg B.ok (mul_eq_bsel a b)).trans (ok_bsel_eq _ (mulNonnegR_ok_eq _ _ _) (mulR_ok_eq _ _ _))
theorem B.ok_inv_eq (a : B) : (B.inv a).ok = band a.ok (B.invV a) :=
  (congrArg B.ok (inv_eq_mk a)).trans (mk_ok _ _ _)
theorem B.ok_sqrt_eq (a : B) : (B.sqrt a).ok = band a.ok (B.sqrtV a) :=
  fromNonnegBounds_ok_eq _ _ _
theorem B.ok_sqrtNonneg_eq (a : B) : (B.sqrtNonneg a).ok = band a.ok (B.sqrtNonnegV a) :=
  fromNonnegBounds_ok_eq _ _ _
theorem B.ok_hull (a b : B) : (B.hull a b).ok = band a.ok b.ok :=
  fromShifted_ok_eq _ _ _ _
theorem B.ok_max (a b : B) : (B.max a b).ok = band a.ok b.ok :=
  fromShifted_ok_eq _ _ _ _
theorem B.ok_min (a b : B) : (B.min a b).ok = band a.ok b.ok :=
  fromShifted_ok_eq _ _ _ _
theorem B.ok_inter (a b : B) : (B.inter a b).ok = band a.ok b.ok :=
  fromShifted_ok_eq _ _ _ _
theorem B.ok_interOpt (a b : B) : (B.interOpt a b).ok = a.ok :=
  ok_bsel_eq _ (fromShifted_ok_eq _ _ _ _) rfl
theorem B.ok_upperBall (a : B) : a.upperBall.ok = a.ok := (B.upperBall_spec a).1
theorem B.ok_lowerBall (a : B) : a.lowerBall.ok = a.ok := (B.lowerBall_spec a).1
theorem B.ok_absMax (a : B) : a.absMax.ok = a.ok :=
  (congrArg B.ok (absMax_eq_mk a)).trans (mk_ok _ _ _)

theorem B.ok_mul {a b : B} (h : (B.mul a b).ok = true) : a.ok = true ∧ b.ok = true := by
  rwa [B.ok_mul_eq, band_eq_true_iff] at h

theorem B.ok_inv {a : B} (h : (B.inv a).ok = true) : a.ok = true ∧ B.invV a = true :=
  band_eq_true_iff.mp h

theorem B.ok_div {a b : B} (h : (B.div a b).ok = true) :
    a.ok = true ∧ b.ok = true ∧ B.invV b = true := by
  obtain ⟨ha, hbi⟩ := B.ok_mul h
  obtain ⟨hb, hv⟩ := B.ok_inv hbi
  exact ⟨ha, hb, hv⟩

theorem B.ok_sqrt {a : B} (h : (B.sqrt a).ok = true) : a.ok = true ∧ B.sqrtV a = true :=
  band_eq_true_iff.mp h

theorem B.ok_sqrtNonneg {a : B} (h : (B.sqrtNonneg a).ok = true) :
    a.ok = true ∧ B.sqrtNonnegV a = true :=
  band_eq_true_iff.mp h

theorem B.ok_pos {a : B} (h : B.pos a = true) : a.ok = true := (band_eq_true_iff.mp h).1
theorem B.ok_nonneg {a : B} (h : B.nonneg a = true) : a.ok = true := (band_eq_true_iff.mp h).1
theorem B.ok_lt {a b : B} (h : B.lt a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1
theorem B.ok_le {a b : B} (h : B.le a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1

/-! ## Nonnegativity of `fromNonnegBounds`, `sq`, and `sqrtNonneg` Lower Endpoints -/

theorem B.lbOf_nonneg_of_cO_add_R_le {a : B} (h : B.cO + a.R ≤ a.M) : 0 ≤ a.lbOf := by
  unfold B.lbOf B.mid B.rad
  have hpos : (0 : ℝ) < 2 ^ 96 := by positivity
  rw [← sub_div]
  apply div_nonneg _ hpos.le
  have hcast : ((B.cO : ℝ) + (a.R : ℝ)) ≤ (a.M : ℝ) := by exact_mod_cast h
  rw [B.cO_eq] at hcast
  linarith

theorem B.fromNonnegBounds_lbOf_nonneg (lo hi : Nat) (k : Bool) :
    0 ≤ (B.fromNonnegBounds lo hi k).lbOf := by
  apply B.lbOf_nonneg_of_cO_add_R_le
  unfold B.fromNonnegBounds B.natMax
  dsimp only
  set mid := Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1
  have hmid : mid = (lo + hi + 1) / 2 := by
    simp only [mid, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow, Nat.add_eq]
  simp only [Nat.add_eq, Nat.sub_eq]
  cases hblt : Nat.blt (mid - lo) (hi - mid) <;> dsimp [bsel] <;> omega

theorem B.sq_lbOf_nonneg (a : B) : 0 ≤ (B.sq a).lbOf := by
  unfold B.sq B.sqR
  dsimp only
  cases Nat.beq (Nat.add (B.am a) a.R) 0
  · exact B.fromNonnegBounds_lbOf_nonneg _ _ _
  · exact B.lbOf_nonneg_of_cO_add_R_le (by dsimp [bsel]; omega)

theorem B.sqrtNonneg_lbOf_nonneg (a : B) : 0 ≤ (B.sqrtNonneg a).lbOf :=
  B.fromNonnegBounds_lbOf_nonneg _ _ _

theorem B.sqrt_lbOf_nonneg (a : B) : 0 ≤ (B.sqrt a).lbOf :=
  B.fromNonnegBounds_lbOf_nonneg _ _ _

/-! ## Radius-Zero Exact Balls (`BExact`) and Sub-Box Cover Soundness -/

def BExact (a : B) : Prop := a.ok = true ∧ a.R = 0

instance (a : B) : Decidable (BExact a) :=
  inferInstanceAs (Decidable (a.ok = true ∧ a.R = 0))

theorem B.zero_mid : B.zero.mid = 0 := by
  unfold B.zero B.mid; rw [B.cO_eq]; norm_num

theorem B.one_mid : B.one.mid = 1 := by
  unfold B.one B.mid; rw [Nat.add_eq]; push_cast; rw [B.cO_eq, B.cS_eq]; ring

namespace BExact

theorem rad_eq {a : B} (h : BExact a) : a.rad = 0 := by
  simp [B.rad, h.2]

theorem lbOf_eq {a : B} (h : BExact a) : a.lbOf = a.mid := by
  simp [B.lbOf, h.rad_eq]

theorem ubOf_eq {a : B} (h : BExact a) : a.ubOf = a.mid := by
  simp [B.ubOf, h.rad_eq]

theorem bin_mid {a : B} (h : BExact a) : Bin a a.mid := by
  rw [Bin_iff_Icc, h.lbOf_eq, h.ubOf_eq]; exact ⟨le_rfl, le_rfl⟩

theorem bmem_mid {a : B} (h : BExact a) : Bmem a a.mid :=
  Bmem_of_Bin h.bin_mid

theorem eq_of_bmem {a : B} {x : ℝ} (h : BExact a) (hx : Bmem a x) : x = a.mid := by
  have hbin := (Bin_iff_Icc a x).mp (hx h.1)
  rw [h.lbOf_eq, h.ubOf_eq] at hbin
  linarith [hbin.1, hbin.2]

theorem mid_le_iff_M_le {a b : B} : a.mid ≤ b.mid ↔ a.M ≤ b.M := by
  unfold B.mid
  have hpos : (0 : ℝ) < 2 ^ 96 := by positivity
  rw [div_le_div_iff_of_pos_right hpos, sub_le_sub_iff_right]
  exact_mod_cast Iff.rfl

theorem midPt {a b : B} (ha : BExact a) (hb : BExact b) : BExact (B.midPt a b) := by
  refine ⟨?_, rfl⟩
  simp [B.midPt, ha.1, hb.1, band]

theorem midPt_bounds {a b : B} (hle : a.mid ≤ b.mid) :
    a.mid ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.mid := by
  have hM : a.M ≤ b.M := mid_le_iff_M_le.mp hle
  have hmM : (B.midPt a b).M = (a.M + b.M) / 2 := by
    simp only [B.midPt, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow, Nat.add_eq]
  exact ⟨mid_le_iff_M_le.mpr (by omega), mid_le_iff_M_le.mpr (by omega)⟩

theorem upperBall {a : B} (hok : a.ok = true) : BExact a.upperBall :=
  ⟨hok, rfl⟩

theorem lowerBall_of_ge {a : B} (hok : a.ok = true) (hR : a.R ≤ a.M) :
    BExact a.lowerBall ∧ a.lowerBall.mid = a.lbOf := by
  have hR0 : a.lowerBall.R = 0 := by simp only [B.lowerBall, Nat.sub_eq]; omega
  have hex : BExact a.lowerBall := ⟨hok, hR0⟩
  have hlb := (B.lowerBall_spec a).2.1
  rw [hex.lbOf_eq] at hlb
  exact ⟨hex, hlb⟩

theorem one_sub_exact {v : B} (hv : BExact v) (h0 : 0 ≤ v.mid) (h1 : v.mid ≤ 1) :
    BExact (B.sub B.one v) ∧ (B.sub B.one v).mid = 1 - v.mid := by
  have hv0 : B.cO ≤ v.M := by
    have h0' : B.zero.mid ≤ v.mid := by rwa [B.zero_mid]
    exact mid_le_iff_M_le.mp h0'
  have hv1 : v.M ≤ B.cO + B.cS := by
    have h1' : v.mid ≤ B.one.mid := by rwa [B.one_mid]
    have hM := mid_le_iff_M_le.mp h1'
    simpa only [B.one, Nat.add_eq] using hM
  have hcO2 : B.cO2 = 2 * B.cO := by unfold B.cO2 B.cO; decide
  have hcS : B.cS < B.cO := by unfold B.cS B.cO; decide
  have hR : (B.sub B.one v).R = 0 := by
    simp only [B.sub, B.subR, B.addR, B.negR, B.one, hv.2, hcO2, Nat.add_eq, Nat.sub_eq]
    omega
  have hok : (B.sub B.one v).ok = true := by
    rw [B.ok_sub]; simp [B.one, hv.1, band]
  have hex : BExact (B.sub B.one v) := ⟨hok, hR⟩
  have hmem : Bmem (B.sub B.one v) (1 - v.mid) := Bmem_sub Bmem_one hv.bmem_mid
  exact ⟨hex, (hex.eq_of_bmem hmem).symm⟩

end BExact

theorem BExact_zero     : BExact B.zero               := by decide +kernel
theorem BExact_one      : BExact B.one                := by decide +kernel
theorem BExact_half     : BExact B.half               := by decide +kernel
theorem BExact_pMid     : BExact pMid                 := by decide +kernel
theorem BExact_pQuad    : BExact pQuad                := by decide +kernel
theorem BExact_tQuad    : BExact tQuad                := by decide +kernel
theorem BExact_t1Corner : BExact t1Corner             := by decide +kernel
theorem BExact_delta0   : BExact delta0               := by decide +kernel
theorem BExact_delta1   : BExact delta1               := by decide +kernel
theorem BExact_threeFour : BExact (B.ofRat 3 4)       := by decide +kernel
theorem BExact_1024     : BExact (B.ofInt 1024)       := by decide +kernel
theorem BExact_oneSubDelta1 : BExact (B.sub B.one delta1) := by decide +kernel

theorem mid_zero     : B.zero.mid = 0                     := B.zero_mid
theorem mid_one      : B.one.mid = 1                      := B.one_mid
theorem mid_pMid     : pMid.mid = 1 / 2                   := by have h := BExact_pMid.eq_of_bmem Bmem_half; exact h.symm
theorem mid_pQuad    : pQuad.mid = 63 / 64                := by
  have h := BExact_pQuad.eq_of_bmem (Bmem_ofRat 63 64); norm_num at h; exact h.symm
theorem mid_tQuad    : tQuad.mid = 1 / 8                  := by
  have h := BExact_tQuad.eq_of_bmem (Bmem_ofRat 1 8); norm_num at h; exact h.symm
theorem mid_t1Corner : t1Corner.mid = 1 / 16              := by
  have h := BExact_t1Corner.eq_of_bmem (Bmem_ofRat 1 16); norm_num at h; exact h.symm
theorem mid_delta1   : delta1.mid = 1 / 256               := by
  have h := BExact_delta1.eq_of_bmem (Bmem_ofRat 1 256); norm_num at h; exact h.symm
theorem mid_threeFour : (B.ofRat 3 4).mid = 3 / 4         := by
  have h := BExact_threeFour.eq_of_bmem (Bmem_ofRat 3 4); norm_num at h; exact h.symm
theorem mid_1024     : (B.ofInt 1024).mid = 1024          := by
  have h := BExact_1024.eq_of_bmem (Bmem_ofInt 1024); norm_num at h; exact h.symm
theorem mid_oneSubDelta1 : (B.sub B.one delta1).mid = 255 / 256 := by
  have h := BExact_oneSubDelta1.eq_of_bmem (Bmem_sub Bmem_one (Bmem_ofRat 1 256))
  norm_num at h; exact h.symm

/-- Sub-box invariant for exact radius-0 boxes inside a root box. -/
structure ExactSubBox (a0 b0 a1 b1 a2 b2 x0 y0 x1 y1 x2 y2 : B) (u0 u1 u2 : ℝ) : Prop where
  ex_x0 : BExact x0
  ex_y0 : BExact y0
  ex_x1 : BExact x1
  ex_y1 : BExact y1
  ex_x2 : BExact x2
  ex_y2 : BExact y2
  b0_lo : a0.mid ≤ x0.mid
  u0_lo : x0.mid ≤ u0
  u0_hi : u0 ≤ y0.mid
  b0_hi : y0.mid ≤ b0.mid
  b1_lo : a1.mid ≤ x1.mid
  u1_lo : x1.mid ≤ u1
  u1_hi : u1 ≤ y1.mid
  b1_hi : y1.mid ≤ b1.mid
  b2_lo : a2.mid ≤ x2.mid
  u2_lo : x2.mid ≤ u2
  u2_hi : u2 ≤ y2.mid
  b2_hi : y2.mid ≤ b2.mid

theorem evalC2Tree_sound_exact {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {r0 s0 r1 s1 r2 s2 x0 y0 x1 y1 x2 y2 : B} {t : C2Tree}
    (hEval : evalC2Tree leafFn x0 y0 x1 y1 x2 y2 t = true)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag u0 u1 u2,
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      ExactSubBox r0 s0 r1 s1 r2 s2 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2) :
    ∀ u0 u1 u2, ExactSubBox r0 s0 r1 s1 r2 s2 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2 := by
  induction t generalizing x0 y0 x1 y1 x2 y2 with
  | lf tag =>
    intro u0 u1 u2 hSub
    exact hLeaf x0 y0 x1 y1 x2 y2 tag u0 u1 u2 hEval hSub
  | spX l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x0 hS.ex_y0
    have hmB := BExact.midPt_bounds (hS.u0_lo.trans hS.u0_hi)
    rcases le_total u0 (B.midPt x0 y0).mid with hu | hu
    · exact ihL hEval.1 u0 u1 u2
        { hS with ex_y0 := hmEx, u0_hi := hu, b0_hi := hmB.2.trans hS.b0_hi }
    · exact ihR hEval.2 u0 u1 u2
        { hS with ex_x0 := hmEx, b0_lo := hS.b0_lo.trans hmB.1, u0_lo := hu }
  | spY l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x1 hS.ex_y1
    have hmB := BExact.midPt_bounds (hS.u1_lo.trans hS.u1_hi)
    rcases le_total u1 (B.midPt x1 y1).mid with hu | hu
    · exact ihL hEval.1 u0 u1 u2
        { hS with ex_y1 := hmEx, u1_hi := hu, b1_hi := hmB.2.trans hS.b1_hi }
    · exact ihR hEval.2 u0 u1 u2
        { hS with ex_x1 := hmEx, b1_lo := hS.b1_lo.trans hmB.1, u1_lo := hu }
  | spZ l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x2 hS.ex_y2
    have hmB := BExact.midPt_bounds (hS.u2_lo.trans hS.u2_hi)
    rcases le_total u2 (B.midPt x2 y2).mid with hu | hu
    · exact ihL hEval.1 u0 u1 u2
        { hS with ex_y2 := hmEx, u2_hi := hu, b2_hi := hmB.2.trans hS.b2_hi }
    · exact ihR hEval.2 u0 u1 u2
        { hS with ex_x2 := hmEx, b2_lo := hS.b2_lo.trans hmB.1, u2_lo := hu }

theorem C2Cover_sound_exact {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {a0 b0 a1 b1 a2 b2 : B}
    (hCov : C2Cover leafFn a0 b0 a1 b1 a2 b2)
    (hEx : BExact a0 ∧ BExact b0 ∧ BExact a1 ∧ BExact b1 ∧ BExact a2 ∧ BExact b2)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag u0 u1 u2,
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      ExactSubBox a0 b0 a1 b1 a2 b2 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2) :
    ∀ u0 u1 u2,
      (a0.mid ≤ u0 ∧ u0 ≤ b0.mid) →
      (a1.mid ≤ u1 ∧ u1 ≤ b1.mid) →
      (a2.mid ≤ u2 ∧ u2 ≤ b2.mid) →
      P u0 u1 u2 := by
  suffices hGen : ∀ {x0 y0 x1 y1 x2 y2},
      C2Cover leafFn x0 y0 x1 y1 x2 y2 →
      ∀ u0 u1 u2, ExactSubBox a0 b0 a1 b1 a2 b2 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2 by
    intro u0 u1 u2 h0 h1 h2
    exact hGen hCov u0 u1 u2
      ⟨hEx.1, hEx.2.1, hEx.2.2.1, hEx.2.2.2.1, hEx.2.2.2.2.1, hEx.2.2.2.2.2,
       le_rfl, h0.1, h0.2, le_rfl, le_rfl, h1.1, h1.2, le_rfl, le_rfl, h2.1, h2.2, le_rfl⟩
  intro x0 y0 x1 y1 x2 y2 hC
  induction hC with
  | tree t hEval => exact evalC2Tree_sound_exact hEval hLeaf
  | spX _ _ ihL ihR =>
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x0 hS.ex_y0
    have hmB := BExact.midPt_bounds (hS.u0_lo.trans hS.u0_hi)
    rcases le_total u0 (B.midPt _ _).mid with hu | hu
    · exact ihL u0 u1 u2 { hS with ex_y0 := hmEx, u0_hi := hu, b0_hi := hmB.2.trans hS.b0_hi }
    · exact ihR u0 u1 u2 { hS with ex_x0 := hmEx, b0_lo := hS.b0_lo.trans hmB.1, u0_lo := hu }
  | spY _ _ ihL ihR =>
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x1 hS.ex_y1
    have hmB := BExact.midPt_bounds (hS.u1_lo.trans hS.u1_hi)
    rcases le_total u1 (B.midPt _ _).mid with hu | hu
    · exact ihL u0 u1 u2 { hS with ex_y1 := hmEx, u1_hi := hu, b1_hi := hmB.2.trans hS.b1_hi }
    · exact ihR u0 u1 u2 { hS with ex_x1 := hmEx, b1_lo := hS.b1_lo.trans hmB.1, u1_lo := hu }
  | spZ _ _ ihL ihR =>
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x2 hS.ex_y2
    have hmB := BExact.midPt_bounds (hS.u2_lo.trans hS.u2_hi)
    rcases le_total u2 (B.midPt _ _).mid with hu | hu
    · exact ihL u0 u1 u2 { hS with ex_y2 := hmEx, u2_hi := hu, b2_hi := hmB.2.trans hS.b2_hi }
    · exact ihR u0 u1 u2 { hS with ex_x2 := hmEx, b2_lo := hS.b2_lo.trans hmB.1, u2_lo := hu }

/-! ## `BandSpec.Valid` Ball Endpoint Properties & `KOdeArb` / `dOverS2Arb` Bounds -/

def negUlpB : B := ⟨B.cO - 1, 0, true⟩

theorem RatPair.toB_nonneg_props {p : RatPair} (hp : 0 ≤ p.toR) :
    p.toB.ok = true ∧ p.toB.R ≤ 1 ∧ B.cO ≤ p.toB.M ∧
    BExact p.toB.lowerBall ∧ p.toB.lowerBall.mid = p.toB.lbOf ∧
    p.toB.lbOf ≤ p.toR ∧ p.toR ≤ p.toB.ubOf ∧
    p.toR - 2 / 2 ^ 96 ≤ p.toB.lbOf ∧ p.toB.ubOf ≤ p.toR + 2 / 2 ^ 96 := by
  have hok : p.toB.ok = true := B.ofRat_ok p.num p.den
  have hMR : p.toB.R ≤ 1 ∧ B.cO ≤ p.toB.M := by
    unfold RatPair.toB B.ofRat
    cases hn : p.num with
    | ofNat k =>
      simp only [Nat.add_eq]
      constructor
      · cases Nat.beq (Nat.mod (Nat.shiftLeft k 96) p.den) 0 <;> decide
      · omega
    | negSucc k =>
      have hden0 : p.den = 0 := by
        by_contra hne
        have hpos : (0 : ℝ) < (p.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
        have hneg : (p.num : ℝ) < 0 := by rw [hn]; exact Int.cast_lt_zero.mpr (Int.negSucc_lt_zero k)
        have hdiv : p.toR < 0 := div_neg_of_neg_of_pos hneg hpos
        linarith [hp, hdiv]
      rw [hden0]
      simp only [Nat.sub_eq, Nat.add_eq]
      have hd0 : ((k + 1).shiftLeft 96).div 0 = 0 := Nat.div_zero _
      rw [hd0, Nat.zero_sub, Nat.sub_zero]
      exact ⟨by cases (((k + 1).shiftLeft 96).mod 0).beq 0 <;> decide, le_rfl⟩
  have hcO1 : 1 ≤ B.cO := by unfold B.cO; decide
  obtain ⟨hexL, hmidL⟩ := BExact.lowerBall_of_ge hok (hMR.1.trans (hcO1.trans hMR.2))
  have hbin := (Bin_iff_Icc p.toB p.toR).mp (Bmem_RatPair_toB p hok)
  have hrad : p.toB.rad ≤ 1 / 2 ^ 96 := by
    unfold B.rad
    have hR' : (p.toB.R : ℝ) ≤ 1 := by exact_mod_cast hMR.1
    have hpos : (0 : ℝ) < 2 ^ 96 := by positivity
    exact div_le_div_of_nonneg_right hR' hpos.le
  have hw : p.toB.ubOf - p.toB.lbOf ≤ 2 / 2 ^ 96 := by
    unfold B.ubOf B.lbOf; linarith
  exact ⟨hok, hMR.1, hMR.2, hexL, hmidL, hbin.1, hbin.2, by linarith [hbin.2], by linarith [hbin.1]⟩

theorem BandSpec_dEndpoints {b : BandSpec} (hb : b.Valid) :
    BExact b.dLo.toB.lowerBall ∧
    BExact b.dHi.toB.upperBall ∧
    b.dLo.toB.lowerBall.mid ≤ b.dLoR ∧
    b.dHiR ≤ b.dHi.toB.upperBall.mid ∧
    b.dHi.toB.upperBall.mid < 1 / 16 ∧
    (0 ≤ b.dLo.toB.lowerBall.mid ∨ b.dLo.toB.lowerBall.M = B.cO - 1) := by
  have hLo := RatPair.toB_nonneg_props hb.dLo_nonneg
  have hHi := RatPair.toB_nonneg_props (hb.dLo_nonneg.trans hb.dLo_lt_dHi.le)
  have hexHi : BExact b.dHi.toB.upperBall := BExact.upperBall hHi.1
  have hmidHi : b.dHi.toB.upperBall.mid = b.dHi.toB.ubOf := by
    rw [← hexHi.ubOf_eq, (B.upperBall_spec b.dHi.toB).2.2]
  have h2p : (2 : ℝ) / 2 ^ 96 < 1 / 1000 := by norm_num
  have hHiLt : b.dHi.toB.upperBall.mid < 1 / 16 := by
    rw [hmidHi]
    have h1 := hHi.2.2.2.2.2.2.2.2
    have h2 := hb.dHi_le_max
    unfold BandSpec.dHiR at h2
    linarith
  have hcO1 : 1 ≤ B.cO := by unfold B.cO; decide
  have hLoCases : 0 ≤ b.dLo.toB.lowerBall.mid ∨ b.dLo.toB.lowerBall.M = B.cO - 1 := by
    have hMge : B.cO - 1 ≤ b.dLo.toB.lowerBall.M := by
      simp only [B.lowerBall, Nat.sub_eq]
      have := hLo.2.1; have := hLo.2.2.1; omega
    rcases Nat.eq_or_lt_of_le hMge with heq | hlt
    · exact Or.inr heq.symm
    · left
      have hMge' : B.cO ≤ b.dLo.toB.lowerBall.M := by omega
      have : B.zero.mid ≤ b.dLo.toB.lowerBall.mid := BExact.mid_le_iff_M_le.mpr hMge'
      rwa [mid_zero] at this
  refine ⟨hLo.2.2.2.1, hexHi, ?_, ?_, hHiLt, hLoCases⟩
  · rw [hLo.2.2.2.2.1]; exact hLo.2.2.2.2.2.1
  · rw [hmidHi]; exact hHi.2.2.2.2.2.2.1

theorem BandSpec_dLo_pos_of_ge {b : BandSpec} (hb : b.Valid) (h : 5 / 1000 ≤ b.dLoR) :
    4 / 1000 ≤ b.dLo.toB.lowerBall.mid := by
  have hLo := RatPair.toB_nonneg_props hb.dLo_nonneg
  have h2p : (2 : ℝ) / 2 ^ 96 < 1 / 1000 := by norm_num
  rw [hLo.2.2.2.2.1]
  have h1 := hLo.2.2.2.2.2.2.2.1
  unfold BandSpec.dLoR at h
  linarith

private theorem KOdeArb_negUlp_mem_one : Bmem (KOdeArb negUlpB) 1 := by
  have h1 : B.le (KOdeArb negUlpB).lowerBall B.one = true := by decide +kernel
  have h2 : B.le B.one (KOdeArb negUlpB).upperBall = true := by decide +kernel
  intro _
  rw [Bin_iff_Icc]
  have hlb := B.le_sound h1 (Bmem_lowerBall_lbOf _) Bmem_one
  have hub := B.le_sound h2 Bmem_one (Bmem_upperBall_ubOf _)
  exact ⟨hlb, hub⟩

private theorem dOverS2Arb_negUlp_mem_quarter : Bmem (dOverS2Arb negUlpB) (1 / 4) := by
  have h1 : B.le (dOverS2Arb negUlpB).lowerBall (B.ofRat 1 4) = true := by decide +kernel
  have h2 : B.le (B.ofRat 1 4) (dOverS2Arb negUlpB).upperBall = true := by decide +kernel
  intro _
  rw [Bin_iff_Icc]
  have hq : Bmem (B.ofRat 1 4) (1 / 4) := by simpa using Bmem_ofRat 1 4
  have hlb := B.le_sound h1 (Bmem_lowerBall_lbOf _) hq
  have hub := B.le_sound h2 hq (Bmem_upperBall_ubOf _)
  exact ⟨hlb, hub⟩

theorem KOdeArb_subbox_bound {b : BandSpec} (hb : b.Valid) {dlS : B} {d : ℝ}
    (hdlEx : BExact dlS) (hdlLo : b.dLo.toB.lowerBall.mid ≤ dlS.mid)
    (hdlD : dlS.mid ≤ d) (hd0 : 0 < d) (hd1 : d ≤ 1 / 16) :
    ∃ klo_val : ℝ, Bmem (KOdeArb dlS) klo_val ∧ 1 ≤ klo_val ∧ klo_val ≤ KOde_real d := by
  have hdE := BandSpec_dEndpoints hb
  rcases hdE.2.2.2.2.2 with hnn | hM
  · have hdl0 : 0 ≤ dlS.mid := hnn.trans hdlLo
    refine ⟨KOde_real dlS.mid,
      Bmem_KOdeArb hdlEx.bmem_mid hdl0 (hdlD.trans (hd1.trans (by norm_num))),
      KOde_ge_one hdl0 (hdlD.trans hd1), ?_⟩
    rcases hdlD.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (KOde_strictMonoOn ⟨hdl0, hdlD.trans hd1⟩ ⟨hd0.le, hd1⟩ hlt).le
  · have hcO1 : 1 ≤ B.cO := by unfold B.cO; decide
    have hMge : B.cO - 1 ≤ dlS.M := by
      rw [← hM]; exact BExact.mid_le_iff_M_le.mp hdlLo
    rcases Nat.eq_or_lt_of_le hMge with heq | hlt
    · have hdlEq : dlS = negUlpB := by
        cases dlS; simp only [BExact] at hdlEx
        unfold negUlpB; congr 1
        · exact heq.symm
        · exact hdlEx.2
        · exact hdlEx.1
      rw [hdlEq]
      exact ⟨1, KOdeArb_negUlp_mem_one, le_rfl, KOde_ge_one hd0.le hd1⟩
    · have hdl0 : 0 ≤ dlS.mid := by
        have hM' : B.cO ≤ dlS.M := by omega
        have := (BExact.mid_le_iff_M_le (a := B.zero)).mpr hM'
        rwa [mid_zero] at this
      refine ⟨KOde_real dlS.mid,
        Bmem_KOdeArb hdlEx.bmem_mid hdl0 (hdlD.trans (hd1.trans (by norm_num))),
        KOde_ge_one hdl0 (hdlD.trans hd1), ?_⟩
      rcases hdlD.eq_or_lt with heq | hlt'
      · rw [heq]
      · exact (KOde_strictMonoOn ⟨hdl0, hdlD.trans hd1⟩ ⟨hd0.le, hd1⟩ hlt').le

theorem dOverS2Arb_subbox_bound {b : BandSpec} (hb : b.Valid) {dlS : B} {d : ℝ}
    (hdlEx : BExact dlS) (hdlLo : b.dLo.toB.lowerBall.mid ≤ dlS.mid)
    (hdlD : dlS.mid ≤ d) (hd0 : 0 < d) (hd1 : d ≤ 1 / 16) :
    ∃ ds2_val : ℝ, Bmem (dOverS2Arb dlS) ds2_val ∧ 1 / 4 ≤ ds2_val ∧ ds2_val ≤ dOverS2_real d := by
  have hd0_val : dOverS2_real 0 = 1 / 4 := by unfold dOverS2_real; norm_num
  have hd_ge_q : ∀ x, 0 ≤ x → x ≤ 1 / 16 → 1 / 4 ≤ dOverS2_real x := by
    intro x hx0 hx1
    rw [← hd0_val]
    rcases hx0.eq_or_lt with rfl | hpos
    · exact le_rfl
    · exact (dOverS2_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hpos).le
  have hdE := BandSpec_dEndpoints hb
  rcases hdE.2.2.2.2.2 with hnn | hM
  · have hdl0 : 0 ≤ dlS.mid := hnn.trans hdlLo
    refine ⟨dOverS2_real dlS.mid,
      Bmem_dOverS2Arb hdlEx.bmem_mid hdl0 (hdlD.trans (hd1.trans (by norm_num))),
      hd_ge_q dlS.mid hdl0 (hdlD.trans hd1), ?_⟩
    rcases hdlD.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (dOverS2_strictMonoOn ⟨hdl0, hdlD.trans hd1⟩ ⟨hd0.le, hd1⟩ hlt).le
  · have hcO1 : 1 ≤ B.cO := by unfold B.cO; decide
    have hMge : B.cO - 1 ≤ dlS.M := by
      rw [← hM]; exact BExact.mid_le_iff_M_le.mp hdlLo
    rcases Nat.eq_or_lt_of_le hMge with heq | hlt
    · have hdlEq : dlS = negUlpB := by
        cases dlS; simp only [BExact] at hdlEx
        unfold negUlpB; congr 1
        · exact heq.symm
        · exact hdlEx.2
        · exact hdlEx.1
      rw [hdlEq]
      exact ⟨1 / 4, dOverS2Arb_negUlp_mem_quarter, le_rfl, hd_ge_q d hd0.le hd1⟩
    · have hdl0 : 0 ≤ dlS.mid := by
        have hM' : B.cO ≤ dlS.M := by omega
        have := (BExact.mid_le_iff_M_le (a := B.zero)).mpr hM'
        rwa [mid_zero] at this
      refine ⟨dOverS2_real dlS.mid,
        Bmem_dOverS2Arb hdlEx.bmem_mid hdl0 (hdlD.trans (hd1.trans (by norm_num))),
        hd_ge_q dlS.mid hdl0 (hdlD.trans hd1), ?_⟩
      rcases hdlD.eq_or_lt with heq | hlt'
      · rw [heq]
      · exact (dOverS2_strictMonoOn ⟨hdl0, hdlD.trans hd1⟩ ⟨hd0.le, hd1⟩ hlt').le

theorem dl_one_sub_dl_le_d_one_sub_d {dl d : ℝ} (hdlD : dl ≤ d) (_hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    dl * (1 - dl) ≤ d * (1 - d) := by
  nlinarith

/-! ## Certified Properties of Precomputed Corner Dictionaries (`fastCD0`, `fastCT0Small`, `fastCHalf`) -/

private theorem CornerConstsSound_extract {cc : CornerConsts} {tMax : ℝ}
    (hS : CornerConstsSound cc tMax)
    (hok : cc.w0Lo.ok = true ∧ cc.w0Hi.ok = true ∧ cc.phi1Hi.ok = true ∧
           cc.psiHi.ok = true ∧ cc.cgHi.ok = true ∧ cc.cqLo.ok = true) :
    (∀ t ∈ Set.Icc 0 tMax, cc.w0Lo.lbOf ≤ w0_kern t) ∧
    (∀ t ∈ Set.Icc 0 tMax, w0_kern t ≤ cc.w0Hi.ubOf) ∧
    (∀ t ∈ Set.Icc 0 tMax, phi1_kern t ≤ cc.phi1Hi.ubOf) ∧
    (∀ t ∈ Set.Icc 0 tMax, psi_kern t ≤ cc.psiHi.ubOf) ∧
    (∀ t ∈ Set.Icc 0 tMax, cg_kern t ≤ cc.cgHi.ubOf) ∧
    (∀ t ∈ Set.Icc 0 tMax, cc.cqLo.lbOf ≤ cq_kern t) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
          fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨v, hv, hle⟩ := hS.w0Lo_bound t ht
    exact ((Bin_iff_Icc _ _).mp (hv hok.1)).1.trans hle
  · obtain ⟨v, hv, hle⟩ := hS.w0Hi_bound t ht
    exact hle.trans ((Bin_iff_Icc _ _).mp (hv hok.2.1)).2
  · obtain ⟨v, hv, hle⟩ := hS.phi1Hi_bound t ht
    exact hle.trans ((Bin_iff_Icc _ _).mp (hv hok.2.2.1)).2
  · obtain ⟨v, hv, hle⟩ := hS.psiHi_bound t ht
    exact hle.trans ((Bin_iff_Icc _ _).mp (hv hok.2.2.2.1)).2
  · obtain ⟨v, hv, hle⟩ := hS.cgHi_bound t ht
    exact hle.trans ((Bin_iff_Icc _ _).mp (hv hok.2.2.2.2.1)).2
  · obtain ⟨v, hv, hle⟩ := hS.cqLo_bound t ht
    exact ((Bin_iff_Icc _ _).mp (hv hok.2.2.2.2.2)).1.trans hle

theorem fastCD0_props :
    0 < fastCD0.w0Lo.lbOf ∧
    0 < fastCD0.phi1Hi.ubOf ∧
    0 < fastCD0.psiHi.ubOf ∧
    0 < fastCD0.cgHi.ubOf ∧
    0 < 4 * cL_real - (1 / 16) * fastCD0.psiHi.ubOf ∧
    fastCD0.cgHi.ubOf * (1 / 8) < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), fastCD0.w0Lo.lbOf ≤ w0_kern t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), w0_kern t ≤ fastCD0.w0Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), phi1_kern t ≤ fastCD0.phi1Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), psi_kern t ≤ fastCD0.psiHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), cg_kern t ≤ fastCD0.cgHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), fastCD0.cqLo.lbOf ≤ cq_kern t) := by
  have hS : CornerConstsSound fastCD0 (1 / 16) := by
    rw [fastCD0_eq]
    exact precomputeCornerConsts_sound (by simpa [t1Corner] using Bmem_ofRat 1 16)
      (by norm_num) (by norm_num) (by decide)
  have hok : fastCD0.w0Lo.ok = true ∧ fastCD0.w0Hi.ok = true ∧ fastCD0.phi1Hi.ok = true ∧
      fastCD0.psiHi.ok = true ∧ fastCD0.cgHi.ok = true ∧ fastCD0.cqLo.ok = true := by decide +kernel
  have hE := CornerConstsSound_extract hS hok
  have hp1 : B.pos fastCD0.w0Lo = true := by decide +kernel
  have hp2 : B.pos fastCD0.phi1Hi = true := by decide +kernel
  have hp3 : B.pos fastCD0.psiHi = true := by decide +kernel
  have hp4 : B.pos fastCD0.cgHi = true := by decide +kernel
  have hp5 : B.pos (B.sub fourL (B.mul t1Corner fastCD0.psiHi)) = true := by decide +kernel
  have hp6 : B.lt (B.mul fastCD0.cgHi (B.ofRat 1 8)) B.one = true := by decide +kernel
  refine ⟨B.pos_sound hp1 (Bmem_lbOf _),
    B.pos_sound hp2 (Bmem_ubOf _),
    B.pos_sound hp3 (Bmem_ubOf _),
    B.pos_sound hp4 (Bmem_ubOf _),
    B.pos_sound hp5 (Bmem_sub (Bmem_mul Bmem_four Bmem_cL)
      (Bmem_mul (by simpa [t1Corner] using Bmem_ofRat 1 16) (Bmem_ubOf _))),
    B.lt_sound hp6 (Bmem_mul (Bmem_ubOf _) (by simpa using Bmem_ofRat 1 8)) Bmem_one,
    hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2⟩

theorem fastCT0Small_props :
    0 < fastCT0Small.w0Hi.ubOf ∧
    0 < fastCT0Small.cgHi.ubOf ∧
    0 < fastCT0Small.cqLo.lbOf ∧
    0 < 1 - fastCT0Small.cgHi.ubOf * (1 / 64) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), w0_kern t ≤ fastCT0Small.w0Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), cg_kern t ≤ fastCT0Small.cgHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), fastCT0Small.cqLo.lbOf ≤ cq_kern t) := by
  have hS : CornerConstsSound fastCT0Small (1 / 64) := by
    rw [fastCT0Small_eq]
    exact precomputeCornerConsts_sound (by simpa using Bmem_ofRat 1 64)
      (by norm_num) (by norm_num) (by decide)
  have hok : fastCT0Small.w0Lo.ok = true ∧ fastCT0Small.w0Hi.ok = true ∧ fastCT0Small.phi1Hi.ok = true ∧
      fastCT0Small.psiHi.ok = true ∧ fastCT0Small.cgHi.ok = true ∧ fastCT0Small.cqLo.ok = true := by decide +kernel
  have hE := CornerConstsSound_extract hS hok
  have hp1 : B.pos fastCT0Small.w0Hi = true := by decide +kernel
  have hp2 : B.pos fastCT0Small.cgHi = true := by decide +kernel
  have hp3 : B.pos fastCT0Small.cqLo = true := by decide +kernel
  have hp4 : B.pos (B.sub B.one (B.mul fastCT0Small.cgHi (B.ofRat 1 64))) = true := by decide +kernel
  refine ⟨B.pos_sound hp1 (Bmem_ubOf _),
    B.pos_sound hp2 (Bmem_ubOf _),
    B.pos_sound hp3 (Bmem_lbOf _),
    B.pos_sound hp4 (Bmem_sub Bmem_one (Bmem_mul (Bmem_ubOf _) (by simpa using Bmem_ofRat 1 64))),
    hE.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2⟩

theorem fastCHalf_props :
    0 < fastCHalf.w0Hi.ubOf ∧
    (∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ 1 / 2 → w0_kern t ≤ fastCHalf.w0Hi.ubOf) := by
  set tMaxB := (B.add (B.div B.one (B.sqrt B.two)) (B.ofRat 1 1000)).upperBall
  have htMaxOk : tMaxB.ok = true := by decide +kernel
  have htMaxLt : B.lt tMaxB (B.ofRat 3 4) = true := by decide +kernel
  have htMaxPos : B.pos tMaxB = true := by decide +kernel
  have hmemT : Bmem tMaxB tMaxB.ubOf := Bmem_ubOf tMaxB
  have ht0 : 0 < tMaxB.ubOf := B.pos_sound htMaxPos hmemT
  have ht1 : tMaxB.ubOf ≤ 3 / 4 :=
    (B.lt_sound htMaxLt hmemT (by simpa using Bmem_ofRat 3 4)).le
  have hS : CornerConstsSound fastCHalf tMaxB.ubOf := by
    rw [fastCHalf_eq]
    exact precomputeCornerConsts_sound hmemT ht0 ht1 (by decide)
  have hok : fastCHalf.w0Lo.ok = true ∧ fastCHalf.w0Hi.ok = true ∧ fastCHalf.phi1Hi.ok = true ∧
      fastCHalf.psiHi.ok = true ∧ fastCHalf.cgHi.ok = true ∧ fastCHalf.cqLo.ok = true := by decide +kernel
  have hE := CornerConstsSound_extract hS hok
  have hp1 : B.pos fastCHalf.w0Hi = true := by decide +kernel
  have hHalfLt : 1 / Real.sqrt 2 ≤ tMaxB.ubOf := by
    set innerB := B.add (B.div B.one (B.sqrt B.two)) (B.ofRat 1 1000)
    have hokI : innerB.ok = true := htMaxOk
    have hmemI : Bmem innerB (1 / Real.sqrt 2 + (1 : ℝ) / 1000) :=
      Bmem_add (Bmem_div Bmem_one (Bmem_sqrt Bmem_two)) (by simpa using Bmem_ofRat 1 1000)
    have hbin := (Bin_iff_Icc innerB _).mp (hmemI hokI)
    have heq : tMaxB.ubOf = innerB.ubOf := (B.upperBall_spec innerB).2.2
    linarith [hbin.2]
  refine ⟨B.pos_sound hp1 (Bmem_ubOf _), fun t ht_nn hsq => ?_⟩
  apply hE.2.1 t ⟨ht_nn, ?_⟩
  have ht_le : t ≤ Real.sqrt (1 / 2) := by
    rw [← Real.sqrt_sq ht_nn]; exact Real.sqrt_le_sqrt hsq
  have hsqrt_eq : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  linarith

end YuHalf.Check2

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Check2.Reg123_Analytic`: Analytic Kernel, `D_twoPt`, and `Kd_real` Lemmas

Proves shared real-analytic identities and inequalities for Check 2 Regions 1–3c:
* `HasDerivAt` chains for `G_kern` and `fSh_real` on `(0, 1)`.
* Global nonnegativity of `D_twoPt`, `Spair_twoPt`, and `sh_twoPt`.
* Second-difference bounds on `D_twoPt` via convexity/concavity of quadratic and `x^{3/2}` perturbations.
* Reflection identities (`D_twoPt_symm_kd_eq`, `D_twoPt_four_term_eq`) and `Kd_real` monotonicity/homogeneity.
* Monotonicity of `D_twoPt` in `(p₀, p₁, d)` and `d ↦ D_twoPt p₀ p₁ d / d`.
-/

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Kernel

theorem cL_real_pos : 0 < cL_real := by unfold cL_real; norm_num
theorem four_cL_real_pos : 0 < 4 * cL_real := by unfold cL_real; norm_num

/-! ## Derivatives and Continuity on `(0, 1)` -/

theorem G_kern_hasDerivAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt G_kern (deriv G_kern p) p := by
  have hj := GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) hp0 hp1
  exact hj.deriv1.self_of_nhds

theorem G_kern_deriv_hasDerivAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (deriv G_kern) (deriv (deriv G_kern) p) p := by
  have hj := GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) hp0 hp1
  exact hj.deriv2

theorem G_deriv1_eq_deriv {p : ℝ} (hp0 : 0 < p) : G_deriv1 p = deriv G_kern p := by
  unfold G_deriv1; simp [hp0.ne']

theorem G_deriv1_zero : G_deriv1 0 = 4 * cL_real := by
  unfold G_deriv1; simp

theorem G_deriv1_le_fourL {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) : G_deriv1 p ≤ 4 * cL_real := by
  rcases hp0.eq_or_lt with rfl | hpos
  · rw [G_deriv1_zero]
  · rw [← G_deriv1_zero]
    exact (G_deriv1_strictAntiOn ⟨le_rfl, zero_lt_one⟩ ⟨hp0, hp1⟩ hpos).le

theorem fSh_real_continuousOn : ContinuousOn fSh_real (Set.Icc 0 1) := by
  unfold fSh_real
  exact continuousOn_id.sub (G_kern_continuousOn.div_const _)

theorem fSh_real_hasDerivAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt fSh_real (1 - deriv G_kern p / (4 * cL_real)) p := by
  unfold fSh_real
  exact (hasDerivAt_id p).sub ((G_kern_hasDerivAt hp0 hp1).div_const (4 * cL_real))

/-! ## Elementary Mean Value Theorem Helpers -/

theorem mvt_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hder : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo a b, f b - f a = f' c * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hab hcont hder
    id (fun _ => 1) continuousOn_id (fun x _ => hasDerivAt_id x)
  refine ⟨c, hc, ?_⟩
  simp only [id_eq] at hslope
  linarith

theorem mvt_abs_sub_le {f f' : ℝ → ℝ} {lo hi a b M : ℝ}
    (_hM : 0 ≤ M) (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hcont : ContinuousOn f (Set.Icc lo hi))
    (hder : ∀ x ∈ Set.Ioo lo hi, HasDerivAt f (f' x) x ∧ |f' x| ≤ M) :
    |f b - f a| ≤ M * |b - a| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hsub : Set.Icc a b ⊆ Set.Icc lo hi := fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    have hsubO : Set.Ioo a b ⊆ Set.Ioo lo hi := fun x hx =>
      ⟨lt_of_le_of_lt ha.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩
    obtain ⟨c, hc, heq⟩ := mvt_hasDerivAt_Ioo hab (hcont.mono hsub)
      (fun x hx => (hder x (hsubO hx)).1)
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hder c (hsubO hc)).2 (abs_nonneg _)
  · simp
  · have hsub : Set.Icc b a ⊆ Set.Icc lo hi := fun x hx => ⟨hb.1.trans hx.1, hx.2.trans ha.2⟩
    have hsubO : Set.Ioo b a ⊆ Set.Ioo lo hi := fun x hx =>
      ⟨lt_of_le_of_lt hb.1 hx.1, lt_of_lt_of_le hx.2 ha.2⟩
    obtain ⟨c, hc, heq⟩ := mvt_hasDerivAt_Ioo hba (hcont.mono hsub)
      (fun x hx => (hder x (hsubO hx)).1)
    rw [abs_sub_comm, heq, abs_mul, abs_sub_comm (a := a)]
    exact mul_le_mul_of_nonneg_right (hder c (hsubO hc)).2 (abs_nonneg _)

/-! ## Global Nonnegativity of `D_twoPt`, `Spair_twoPt`, and `sh_twoPt` -/

theorem concaveOn_second_diff_nonneg {f : ℝ → ℝ} {a b d : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hab : a ≤ b) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ (f (a + d * (b - a)) + f (b - d * (b - a)) - f a - f b) / 2 := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hd1' : 0 ≤ 1 - d := by linarith
  have hsum : (1 - d) + d = 1 := by ring
  have hsum' : d + (1 - d) = 1 := by ring
  have h1 := hf.2 ha_mem hb_mem hd1' hd0 hsum
  have h2 := hf.2 ha_mem hb_mem hd0 hd1' hsum'
  simp only [smul_eq_mul] at h1 h2
  have eq1 : (1 - d) * a + d * b = a + d * (b - a) := by ring
  have eq2 : d * a + (1 - d) * b = b - d * (b - a) := by ring
  rw [eq1] at h1; rw [eq2] at h2
  linarith

theorem convexOn_second_diff_nonpos {f : ℝ → ℝ} {a b d : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hab : a ≤ b) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (f (a + d * (b - a)) + f (b - d * (b - a)) - f a - f b) / 2 ≤ 0 := by
  have := concaveOn_second_diff_nonneg hf.neg hab hd0 hd1
  simp only [Pi.neg_apply] at this
  linarith

theorem D_twoPt_nonneg {p0 p1 d : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : 0 ≤ D_twoPt p0 p1 d := by
  have hsub : Set.Icc p0 p1 ⊆ Set.Icc 0 1 := fun x hx => ⟨hp0.trans hx.1, hx.2.trans hp1⟩
  exact concaveOn_second_diff_nonneg
    (G_kern_strictConcaveOn.concaveOn.subset hsub (convex_Icc p0 p1)) hp01 hd0 hd1

theorem sh_twoPt_nonneg {p0 p1 : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1) :
    0 ≤ sh_twoPt p0 p1 := by
  unfold sh_twoPt
  have h := fSh_real_strictMonoOn.monotoneOn ⟨hp0, hp01.trans hp1⟩ ⟨hp0.trans hp01, hp1⟩ hp01
  linarith

theorem Spair_twoPt_nonneg {al p0 p1 : ℝ} (hal0 : 0 ≤ al) (hal1 : al ≤ 1)
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1) : 0 ≤ Spair_twoPt al p0 p1 := by
  unfold Spair_twoPt
  have hg0 := G_kern_nonneg hp0 (hp01.trans hp1)
  have hg1 := G_kern_nonneg (hp0.trans hp01) hp1
  have hal1' : 0 ≤ 1 - al := by linarith
  positivity

/-! ## Second-Difference Bounds on `D_twoPt` from `-G''` -/

theorem D_twoPt_ge_of_neg_d2_ge {a b d c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : ∀ w ∈ Set.Ioo a b, c ≤ -deriv (deriv G_kern) w) :
    (1 / 2) * d * (1 - d) * (b - a) ^ 2 * c ≤ D_twoPt a b d := by
  set R : ℝ → ℝ := fun x => G_kern x + (c / 2) * x ^ 2
  set R' : ℝ → ℝ := fun x => deriv G_kern x + c * x
  set R'' : ℝ → ℝ := fun x => deriv (deriv G_kern) x + c
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb1⟩
  have hcont : ContinuousOn R (Set.Icc a b) :=
    (G_kern_continuousOn.mono hsub).add (continuousOn_const.mul (continuousOn_pow 2))
  have hint : interior (Set.Icc a b) = Set.Ioo a b := interior_Icc
  have hconc : ConcaveOn ℝ (Set.Icc a b) R := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b) hcont (f' := R') (f'' := R'')
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hdq : HasDerivAt (fun y => (c / 2) * y ^ 2) (c * x) x :=
        ((hasDerivAt_pow 2 x).const_mul (c / 2)).congr_deriv (by push_cast; ring)
      exact ((G_kern_hasDerivAt hx0 hx1).add hdq).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hdl : HasDerivAt (fun y => c * y) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      exact ((G_kern_deriv_hasDerivAt hx0 hx1).add hdl).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have := hc x hx
      dsimp [R'']; linarith
  have hdiff := concaveOn_second_diff_nonneg hconc hab.le hd0 hd1
  dsimp [R] at hdiff
  unfold D_twoPt
  linarith [show ((a + d * (b - a)) ^ 2 + (b - d * (b - a)) ^ 2 - a ^ 2 - b ^ 2) =
    -2 * d * (1 - d) * (b - a) ^ 2 by ring]

theorem D_twoPt_le_of_neg_d2_le {a b d C : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hC : ∀ w ∈ Set.Ioo a b, -deriv (deriv G_kern) w ≤ C) :
    D_twoPt a b d ≤ (1 / 2) * d * (1 - d) * (b - a) ^ 2 * C := by
  set H : ℝ → ℝ := fun x => G_kern x + (C / 2) * x ^ 2
  set H' : ℝ → ℝ := fun x => deriv G_kern x + C * x
  set H'' : ℝ → ℝ := fun x => deriv (deriv G_kern) x + C
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb1⟩
  have hcont : ContinuousOn H (Set.Icc a b) :=
    (G_kern_continuousOn.mono hsub).add (continuousOn_const.mul (continuousOn_pow 2))
  have hint : interior (Set.Icc a b) = Set.Ioo a b := interior_Icc
  have hconv : ConvexOn ℝ (Set.Icc a b) H := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hcont (f' := H') (f'' := H'')
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hdq : HasDerivAt (fun y => (C / 2) * y ^ 2) (C * x) x :=
        ((hasDerivAt_pow 2 x).const_mul (C / 2)).congr_deriv (by push_cast; ring)
      exact ((G_kern_hasDerivAt hx0 hx1).add hdq).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hdl : HasDerivAt (fun y => C * y) C x := by
        simpa using (hasDerivAt_id x).const_mul C
      exact ((G_kern_deriv_hasDerivAt hx0 hx1).add hdl).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have := hC x hx
      dsimp [H'']; linarith
  have hdiff := convexOn_second_diff_nonpos hconv hab.le hd0 hd1
  dsimp [H] at hdiff
  unfold D_twoPt
  linarith [show ((a + d * (b - a)) ^ 2 + (b - d * (b - a)) ^ 2 - a ^ 2 - b ^ 2) =
    -2 * d * (1 - d) * (b - a) ^ 2 by ring]

theorem D_twoPt_le_of_neg_d2_le_div_sqrt {a b d M : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (hM0 : 0 ≤ M)
    (hM : ∀ w ∈ Set.Ioo a b, -deriv (deriv G_kern) w ≤ M / Real.sqrt w) :
    D_twoPt a b d ≤ M * d * (b - a) ^ 2 / (Real.sqrt b + Real.sqrt a) := by
  set ψ : ℝ → ℝ := fun x => (4 / 3 : ℝ) * x * Real.sqrt x
  set H : ℝ → ℝ := fun x => G_kern x + M * ψ x
  set H' : ℝ → ℝ := fun x => deriv G_kern x + M * (2 * Real.sqrt x)
  set H'' : ℝ → ℝ := fun x => deriv (deriv G_kern) x + M / Real.sqrt x
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb1⟩
  have hcont : ContinuousOn H (Set.Icc a b) :=
    (G_kern_continuousOn.mono hsub).add
      (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).mul Real.continuous_sqrt.continuousOn))
  have hint : interior (Set.Icc a b) = Set.Ioo a b := interior_Icc
  have hconv : ConvexOn ℝ (Set.Icc a b) H := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hcont (f' := H') (f'' := H'')
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hdψ : HasDerivAt ψ (2 * Real.sqrt x) x := by
        have h1 : HasDerivAt (fun y => (4 / 3 : ℝ) * y) (4 / 3) x := by
          simpa using (hasDerivAt_id x).const_mul (4 / 3 : ℝ)
        have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0.ne'
        refine (h1.mul h2).congr_deriv ?_
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
        field_simp; nlinarith
      exact ((G_kern_hasDerivAt hx0 hx1).add (hdψ.const_mul M)).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hd2 : HasDerivAt (fun y => M * (2 * Real.sqrt y)) (M / Real.sqrt x) x := by
        refine (((Real.hasDerivAt_sqrt hx0.ne').const_mul 2).const_mul M).congr_deriv ?_
        field_simp
      exact ((G_kern_deriv_hasDerivAt hx0 hx1).add hd2).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have := hM x hx
      dsimp [H'']; linarith
  have hdiff := convexOn_second_diff_nonpos hconv hab.le hd0 (hd1.trans (by norm_num))
  dsimp [H, ψ] at hdiff
  set u := d * (b - a)
  have hu0 : 0 ≤ u := mul_nonneg hd0 (sub_nonneg.mpr hab.le)
  have hbu0 : 0 ≤ b - u := by dsimp [u]; nlinarith
  have hau0 : 0 ≤ a + u := by linarith
  have hb0 : 0 < b := lt_of_le_of_lt ha hab
  -- Algebraic bounds on `(2/3)(x√x - y√y)` via `s = √y, t = √x`
  have hub_ineq : (2 / 3 : ℝ) * (b * Real.sqrt b - (b - u) * Real.sqrt (b - u)) ≤ u * Real.sqrt b := by
    set s := Real.sqrt (b - u)
    set t := Real.sqrt b
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = b - u := Real.sq_sqrt hbu0
    have ht2 : t ^ 2 = b := Real.sq_sqrt hb0.le
    have hu_eq : u = t ^ 2 - s ^ 2 := by linarith
    have hbt : b * t = t ^ 3 := by rw [← ht2]; ring
    have hbs : (b - u) * s = s ^ 3 := by rw [← hs2]; ring
    change (2 / 3 : ℝ) * (b * t - (b - u) * s) ≤ u * t
    rw [hbt, hbs, hu_eq]
    have hnn : 0 ≤ (t - s) ^ 2 * (t + 2 * s) := by positivity
    linarith [show (t - s) ^ 2 * (t + 2 * s) = t ^ 3 - 3 * s ^ 2 * t + 2 * s ^ 3 by ring]
  have hua_ineq : u * Real.sqrt a ≤ (2 / 3 : ℝ) * ((a + u) * Real.sqrt (a + u) - a * Real.sqrt a) := by
    set s := Real.sqrt a
    set t := Real.sqrt (a + u)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = a := Real.sq_sqrt ha
    have ht2 : t ^ 2 = a + u := Real.sq_sqrt hau0
    have hu_eq : u = t ^ 2 - s ^ 2 := by linarith
    have hat : (a + u) * t = t ^ 3 := by rw [← ht2]; ring
    have has : a * s = s ^ 3 := by rw [← hs2]; ring
    change u * s ≤ (2 / 3 : ℝ) * ((a + u) * t - a * s)
    rw [hat, has, hu_eq]
    have hnn : 0 ≤ (t - s) ^ 2 * (2 * t + s) := by positivity
    linarith [show (t - s) ^ 2 * (2 * t + s) = 2 * t ^ 3 - 3 * t ^ 2 * s + s ^ 3 by ring]
  have hD_le1 : D_twoPt a b d ≤
      M * ((2 / 3 : ℝ) * (b * Real.sqrt b - (b - u) * Real.sqrt (b - u)) -
           (2 / 3 : ℝ) * ((a + u) * Real.sqrt (a + u) - a * Real.sqrt a)) := by
    unfold D_twoPt; dsimp [u] at *; linarith
  have hD_le2 : D_twoPt a b d ≤ M * (u * (Real.sqrt b - Real.sqrt a)) :=
    hD_le1.trans (mul_le_mul_of_nonneg_left (by linarith) hM0)
  have hden_pos : 0 < Real.sqrt b + Real.sqrt a := by
    have := Real.sqrt_pos.mpr hb0; have := Real.sqrt_nonneg a; linarith
  have hrat : u * (Real.sqrt b - Real.sqrt a) = d * (b - a) ^ 2 / (Real.sqrt b + Real.sqrt a) := by
    rw [eq_div_iff hden_pos.ne']
    have hdiff_sq : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = b - a := by
      have h1 := Real.sq_sqrt hb0.le; have h2 := Real.sq_sqrt ha; nlinarith
    calc u * (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a)
        = u * ((Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a)) := by ring
      _ = d * (b - a) * (b - a) := by rw [hdiff_sq]
      _ = d * (b - a) ^ 2 := by ring
  rw [hrat, ← mul_div_assoc, ← mul_assoc] at hD_le2
  exact hD_le2

/-! ## `Kd_real` Properties and `D_twoPt` Reflection Identities -/

theorem Kd_real_pos {d a b : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b) : 0 < Kd_real d a b := by
  unfold Kd_real
  have hd1' : 0 < 1 - d := by linarith
  have hm_nn : 0 ≤ a * b + d * (1 - d) * (b - a) ^ 2 := by positivity
  have hm_pos : 0 < a * b + d * (1 - d) * (b - a) ^ 2 := by
    rcases ha.eq_or_lt with rfl | hapos
    · have hba : 0 < (b - 0) ^ 2 := by positivity
      positivity
    · have hab_pos : 0 < a * b := mul_pos hapos hb0
      linarith [show 0 ≤ d * (1 - d) * (b - a) ^ 2 by positivity]
  have hsm : 0 < Real.sqrt (a * b + d * (1 - d) * (b - a) ^ 2) := Real.sqrt_pos.mpr hm_pos
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hd1_pos : 0 < Real.sqrt (a * b + d * (1 - d) * (b - a) ^ 2) + Real.sqrt (a * b) := by
    linarith [Real.sqrt_nonneg (a * b)]
  have hd2_pos : 0 < Real.sqrt (a + b + 2 * Real.sqrt (a * b + d * (1 - d) * (b - a) ^ 2)) +
      Real.sqrt a + Real.sqrt b := by
    linarith [Real.sqrt_nonneg (a + b + 2 * Real.sqrt (a * b + d * (1 - d) * (b - a) ^ 2)),
              Real.sqrt_nonneg a]
  exact one_div_pos.mpr (mul_pos hd1_pos hd2_pos)

theorem Kd_real_anti_d {d1 d2 a b : ℝ} (hd1_0 : 0 < d1) (hd12 : d1 ≤ d2) (hd2_1 : d2 ≤ 1 / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b) :
    Kd_real d2 a b ≤ Kd_real d1 a b := by
  unfold Kd_real
  have hdd : d1 * (1 - d1) ≤ d2 * (1 - d2) := by nlinarith
  set m1 := a * b + d1 * (1 - d1) * (b - a) ^ 2
  set m2 := a * b + d2 * (1 - d2) * (b - a) ^ 2
  have hm12 : m1 ≤ m2 := by
    dsimp [m1, m2]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hdd (sq_nonneg _)) _
  have hsm12 : Real.sqrt m1 ≤ Real.sqrt m2 := Real.sqrt_le_sqrt hm12
  have hm1_pos : 0 < m1 := by
    have hd1' : 0 < 1 - d1 := by linarith
    rcases ha.eq_or_lt with rfl | hapos
    · dsimp [m1]; positivity
    · dsimp [m1]; linarith [mul_pos hapos hb0, show 0 ≤ d1 * (1 - d1) * (b - a) ^ 2 by positivity]
  have hf1_pos : 0 < Real.sqrt m1 + Real.sqrt (a * b) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hm1_pos) (Real.sqrt_nonneg _)
  have hf2_pos : 0 < Real.sqrt (a + b + 2 * Real.sqrt m1) + Real.sqrt a + Real.sqrt b := by
    linarith [Real.sqrt_nonneg (a + b + 2 * Real.sqrt m1), Real.sqrt_nonneg a, Real.sqrt_pos.mpr hb0]
  have hf1_le : Real.sqrt m1 + Real.sqrt (a * b) ≤ Real.sqrt m2 + Real.sqrt (a * b) := by linarith
  have hf2_le : Real.sqrt (a + b + 2 * Real.sqrt m1) + Real.sqrt a + Real.sqrt b ≤
      Real.sqrt (a + b + 2 * Real.sqrt m2) + Real.sqrt a + Real.sqrt b := by
    have := Real.sqrt_le_sqrt (by linarith : a + b + 2 * Real.sqrt m1 ≤ a + b + 2 * Real.sqrt m2)
    linarith
  exact one_div_le_one_div_of_le (mul_pos hf1_pos hf2_pos)
    (mul_le_mul hf1_le hf2_le hf2_pos.le (hf1_pos.le.trans hf1_le))

theorem Kd_real_homog {d r t0 : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (_hr : 0 ≤ r) (ht0 : 0 < t0) :
    Kd_real d (r ^ 2 * t0 ^ 2) (t0 ^ 2) = Kd_real d (r ^ 2) 1 / t0 ^ 3 := by
  unfold Kd_real
  dsimp only
  have hd1' : 0 ≤ 1 - d := by linarith
  set m1 := r ^ 2 * 1 + d * (1 - d) * (1 - r ^ 2) ^ 2
  have hm1_nn : 0 ≤ m1 := by dsimp [m1]; positivity
  have hm_eq : (r ^ 2 * t0 ^ 2) * t0 ^ 2 + d * (1 - d) * (t0 ^ 2 - r ^ 2 * t0 ^ 2) ^ 2 =
      (t0 ^ 2) ^ 2 * m1 := by dsimp [m1]; ring
  have hsm_eq : Real.sqrt ((r ^ 2 * t0 ^ 2) * t0 ^ 2 + d * (1 - d) * (t0 ^ 2 - r ^ 2 * t0 ^ 2) ^ 2) =
      t0 ^ 2 * Real.sqrt m1 := by
    rw [hm_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hab_eq : Real.sqrt ((r ^ 2 * t0 ^ 2) * t0 ^ 2) = t0 ^ 2 * Real.sqrt (r ^ 2 * 1) := by
    have : (r ^ 2 * t0 ^ 2) * t0 ^ 2 = (t0 ^ 2) ^ 2 * (r ^ 2 * 1) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hinner_eq : Real.sqrt (r ^ 2 * t0 ^ 2 + t0 ^ 2 + 2 * (t0 ^ 2 * Real.sqrt m1)) =
      t0 * Real.sqrt (r ^ 2 + 1 + 2 * Real.sqrt m1) := by
    have : r ^ 2 * t0 ^ 2 + t0 ^ 2 + 2 * (t0 ^ 2 * Real.sqrt m1) =
        t0 ^ 2 * (r ^ 2 + 1 + 2 * Real.sqrt m1) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq ht0.le]
  have hsa_eq : Real.sqrt (r ^ 2 * t0 ^ 2) = t0 * Real.sqrt (r ^ 2) := by
    rw [mul_comm, Real.sqrt_mul (by positivity), Real.sqrt_sq ht0.le]
  have hsb_eq : Real.sqrt (t0 ^ 2) = t0 * Real.sqrt 1 := by
    rw [Real.sqrt_sq ht0.le, Real.sqrt_one, mul_one]
  rw [hsm_eq, hab_eq, hinner_eq, hsa_eq, hsb_eq]
  set D1 := Real.sqrt m1 + Real.sqrt (r ^ 2 * 1)
  set D2 := Real.sqrt (r ^ 2 + 1 + 2 * Real.sqrt m1) + Real.sqrt (r ^ 2) + Real.sqrt 1
  have hprod : (t0 ^ 2 * D1) * (t0 * D2) = t0 ^ 3 * (D1 * D2) := by ring
  have hlin1 : t0 ^ 2 * Real.sqrt m1 + t0 ^ 2 * Real.sqrt (r ^ 2 * 1) = t0 ^ 2 * D1 := by dsimp [D1]; ring
  have hlin2 : t0 * Real.sqrt (r ^ 2 + 1 + 2 * Real.sqrt m1) + t0 * Real.sqrt (r ^ 2) +
      t0 * Real.sqrt 1 = t0 * D2 := by dsimp [D2]; ring
  rw [hlin1, hlin2, hprod, div_div, mul_comm]

theorem G_kern_one_sub (w : ℝ) : G_kern (1 - w) = 2 * b_kern w - G_kern w := by
  linarith [G_kern_add_symm w]

theorem D_twoPt_four_term_eq {p0 p1 d : ℝ} :
    let v := 1 - p1
    let z := p1 - p0
    D_twoPt p0 p1 d =
      2 * (Real.sqrt (v + d * z) - Real.sqrt v) -
      2 * (Real.sqrt p1 - Real.sqrt (p1 - d * z)) -
      (G_kern (v + d * z) - G_kern v) / 2 +
      (G_kern (p0 + d * z) - G_kern p0) / 2 := by
  intro v z
  have hp1 : p1 = 1 - v := by ring
  have hp1d : p1 - d * z = 1 - (v + d * z) := by ring
  have hg1 : G_kern p1 = 2 * b_kern v - G_kern v := by rw [hp1, G_kern_one_sub]
  have hg1d : G_kern (p1 - d * z) = 2 * b_kern (v + d * z) - G_kern (v + d * z) := by
    rw [hp1d, G_kern_one_sub]
  unfold D_twoPt
  change (G_kern (p0 + d * z) + G_kern (p1 - d * z) - G_kern p0 - G_kern p1) / 2 = _
  rw [hg1, hg1d]
  unfold b_kern
  have h1mv : 1 - v = p1 := by ring
  have h1mvd : 1 - (v + d * z) = p1 - d * z := by ring
  rw [h1mv, h1mvd]
  ring

theorem D_twoPt_symm_kd_eq {p0 p1 d : ℝ}
    (hp0 : 0 ≤ p0) (hp01 : p0 < p1) (hp1 : p1 ≤ 1) (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    let u := 1 - p0
    let v := 1 - p1
    let z := p1 - p0
    D_twoPt p0 p1 d =
      4 * d * (1 - d) * z ^ 2 * (Kd_real d v u + Kd_real d p0 p1) - D_twoPt v u d := by
  intro u v z
  have hp0_eq : p0 = 1 - u := by ring
  have hp1_eq : p1 = 1 - v := by ring
  have hq0_eq : p0 + d * z = 1 - (u - d * (u - v)) := by ring
  have hq1_eq : p1 - d * z = 1 - (v + d * (u - v)) := by ring
  have hg0 : G_kern p0 = 2 * b_kern u - G_kern u := by rw [hp0_eq, G_kern_one_sub]
  have hg1 : G_kern p1 = 2 * b_kern v - G_kern v := by rw [hp1_eq, G_kern_one_sub]
  have hgq0 : G_kern (p0 + d * z) = 2 * b_kern (u - d * (u - v)) - G_kern (u - d * (u - v)) := by
    rw [hq0_eq, G_kern_one_sub]
  have hgq1 : G_kern (p1 - d * z) = 2 * b_kern (v + d * (u - v)) - G_kern (v + d * (u - v)) := by
    rw [hq1_eq, G_kern_one_sub]
  have hD_rel : D_twoPt p0 p1 d =
      (b_kern (v + d * (u - v)) + b_kern (u - d * (u - v)) - b_kern v - b_kern u) - D_twoPt v u d := by
    unfold D_twoPt
    change (G_kern (p0 + d * z) + G_kern (p1 - d * z) - G_kern p0 - G_kern p1) / 2 = _
    rw [hg0, hg1, hgq0, hgq1]
    ring
  rw [hD_rel]
  have hs1 := sqrt_second_diff_eq (a := v) (b := u) hd0.le hd1 (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hs2 := sqrt_second_diff_eq (a := p0) (b := p1) hd0.le hd1 hp0 hp01.le hp1
    (lt_of_le_of_lt hp0 hp01) (by linarith)
  have hb_eq : b_kern (v + d * (u - v)) + b_kern (u - d * (u - v)) - b_kern v - b_kern u =
      2 * (Real.sqrt (v + d * (u - v)) + Real.sqrt (u - d * (u - v)) - Real.sqrt v - Real.sqrt u) +
      2 * (Real.sqrt (p0 + d * (p1 - p0)) + Real.sqrt (p1 - d * (p1 - p0)) - Real.sqrt p0 - Real.sqrt p1) := by
    unfold b_kern
    have e1 : 1 - (v + d * (u - v)) = p1 - d * (p1 - p0) := by ring
    have e2 : 1 - (u - d * (u - v)) = p0 + d * (p1 - p0) := by ring
    have e3 : 1 - v = p1 := by ring
    have e4 : 1 - u = p0 := by ring
    rw [e1, e2, e3, e4]; ring
  rw [hb_eq, hs1, hs2]
  have huv : u - v = z := by ring
  have hp10 : p1 - p0 = z := rfl
  rw [huv, hp10]; ring

/-! ## Monotonicity of `D_twoPt` in `(p₀, p₁, d)` and `D_twoPt / d` -/

theorem D_twoPt_mono_d {p0 p1 d1 d2 : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd1_0 : 0 ≤ d1) (hd12 : d1 ≤ d2) (hd2_1 : d2 ≤ 1 / 2) :
    D_twoPt p0 p1 d1 ≤ D_twoPt p0 p1 d2 := by
  rcases eq_or_lt_of_le (by linarith : d1 ≤ 1 / 2) with rfl | hd1_lt
  · have : d2 = 1 / 2 := le_antisymm hd2_1 hd12
    rw [this]
  · set q0 := p0 + d1 * (p1 - p0)
    set q1 := p1 - d1 * (p1 - p0)
    have hq01 : q0 ≤ q1 := by dsimp [q0, q1]; nlinarith
    have hsub : Set.Icc q0 q1 ⊆ Set.Icc 0 1 := fun x hx =>
      ⟨by have := hx.1; have := hx.2; dsimp [q0, q1] at *; nlinarith,
       by have := hx.1; have := hx.2; dsimp [q0, q1] at *; nlinarith⟩
    have hconc := G_kern_strictConcaveOn.concaveOn.subset hsub (convex_Icc q0 q1)
    set t := (d2 - d1) / (1 - 2 * d1)
    have hden : 0 < 1 - 2 * d1 := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden two_pos]; linarith
    have hd_diff := concaveOn_second_diff_nonneg hconc hq01 ht0 (ht1.trans (by norm_num))
    have eq_a : q0 + t * (q1 - q0) = p0 + d2 * (p1 - p0) := by
      dsimp [q0, q1, t]
      rw [div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ hden.ne', div_eq_iff hden.ne']
      ring
    have eq_b : q1 - t * (q1 - q0) = p1 - d2 * (p1 - p0) := by
      dsimp [q0, q1, t]
      rw [div_mul_eq_mul_div, sub_div' hden.ne', div_eq_iff hden.ne']
      ring
    rw [eq_a, eq_b] at hd_diff
    unfold D_twoPt; dsimp [q0, q1] at hd_diff; linarith

theorem D_twoPt_div_d_anti {p0 p1 d1 d2 : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd1_0 : 0 < d1) (hd12 : d1 ≤ d2) (hd2_1 : d2 ≤ 1 / 2) :
    D_twoPt p0 p1 d2 / d2 ≤ D_twoPt p0 p1 d1 / d1 := by
  have hd2_0 : 0 < d2 := lt_of_lt_of_le hd1_0 hd12
  set t := d1 / d2
  have ht0 : 0 ≤ t := div_nonneg hd1_0.le hd2_0.le
  have ht1 : t ≤ 1 := (div_le_one hd2_0).mpr hd12
  have ht1' : 0 ≤ 1 - t := by linarith
  have hconc := G_kern_strictConcaveOn.concaveOn
  have hp0_m : p0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp01.trans hp1⟩
  have hp1_m : p1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.trans hp01, hp1⟩
  have hq0_m : p0 + d2 * (p1 - p0) ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hq1_m : p1 - d2 * (p1 - p0) ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have h1 := hconc.2 hp0_m hq0_m ht1' ht0 (by ring)
  have h2 := hconc.2 hp1_m hq1_m ht1' ht0 (by ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (1 - t) * p0 + t * (p0 + d2 * (p1 - p0)) = p0 + d1 * (p1 - p0) := by
    calc (1 - t) * p0 + t * (p0 + d2 * (p1 - p0))
        = p0 + (t * d2) * (p1 - p0) := by ring
      _ = p0 + d1 * (p1 - p0) := by dsimp [t]; rw [div_mul_cancel₀ _ hd2_0.ne']
  have e2 : (1 - t) * p1 + t * (p1 - d2 * (p1 - p0)) = p1 - d1 * (p1 - p0) := by
    calc (1 - t) * p1 + t * (p1 - d2 * (p1 - p0))
        = p1 - (t * d2) * (p1 - p0) := by ring
      _ = p1 - d1 * (p1 - p0) := by dsimp [t]; rw [div_mul_cancel₀ _ hd2_0.ne']
  rw [e1] at h1; rw [e2] at h2
  have hsum : t * D_twoPt p0 p1 d2 ≤ D_twoPt p0 p1 d1 := by unfold D_twoPt; linarith
  rw [div_le_div_iff₀ hd2_0 hd1_0]
  dsimp [t] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum hd2_0.le
  have hcancel : d1 / d2 * D_twoPt p0 p1 d2 * d2 = D_twoPt p0 p1 d2 * d1 := by
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hd2_0.ne']; ring
  linarith

theorem D_twoPt_anti_p0 {a b p1 d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbp1 : b ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    D_twoPt b p1 d ≤ D_twoPt a p1 d := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · set f : ℝ → ℝ := fun x => D_twoPt x p1 d
    have hcont : ContinuousOn f (Set.Icc a b) := by
      unfold f D_twoPt
      have c1 : ContinuousOn (fun x => G_kern (x + d * (p1 - x))) (Set.Icc a b) :=
        G_kern_continuousOn.comp (continuousOn_id.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
          (fun x hx => ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩)
      have c2 : ContinuousOn (fun x => G_kern (p1 - d * (p1 - x))) (Set.Icc a b) :=
        G_kern_continuousOn.comp (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
          (fun x hx => ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩)
      have c3 : ContinuousOn G_kern (Set.Icc a b) :=
        G_kern_continuousOn.mono (fun x hx => ⟨ha.trans hx.1, hx.2.trans (hbp1.trans hp1)⟩)
      exact (((c1.add c2).sub c3).sub continuousOn_const).div_const 2
    obtain ⟨x, hx, heq⟩ := mvt_hasDerivAt_Ioo hlt hcont
      (f' := fun x => ((1 - d) * deriv G_kern (x + d * (p1 - x)) +
                        d * deriv G_kern (p1 - d * (p1 - x)) - deriv G_kern x) / 2)
      (fun x hx => by
        have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
        have hxp1 : x < p1 := lt_of_lt_of_le hx.2 hbp1
        have hq0_0 : 0 < x + d * (p1 - x) := by nlinarith
        have hq0_1 : x + d * (p1 - x) < 1 := by nlinarith
        have hq1_0 : 0 < p1 - d * (p1 - x) := by nlinarith
        have hq1_1 : p1 - d * (p1 - x) < 1 := by nlinarith
        have hd_q0 : HasDerivAt (fun y => G_kern (y + d * (p1 - y)))
            ((1 - d) * deriv G_kern (x + d * (p1 - x))) x := by
          have hl : HasDerivAt (fun y => y + d * (p1 - y)) (1 - d) x := by
            have h0 := (hasDerivAt_id x).add (((hasDerivAt_const x p1).sub (hasDerivAt_id x)).const_mul d)
            exact h0.congr_deriv (by ring)
          have hc := HasDerivAt.comp x (G_kern_hasDerivAt hq0_0 hq0_1) hl
          exact hc.congr_deriv (by ring)
        have hd_q1 : HasDerivAt (fun y => G_kern (p1 - d * (p1 - y)))
            (d * deriv G_kern (p1 - d * (p1 - x))) x := by
          have hl : HasDerivAt (fun y => p1 - d * (p1 - y)) d x := by
            have h0 := (hasDerivAt_const x p1).sub (((hasDerivAt_const x p1).sub (hasDerivAt_id x)).const_mul d)
            exact h0.congr_deriv (by ring)
          have hc := HasDerivAt.comp x (G_kern_hasDerivAt hq1_0 hq1_1) hl
          exact hc.congr_deriv (by ring)
        have htot := (((hd_q0.add hd_q1).sub (G_kern_hasDerivAt hx0 (lt_of_lt_of_le hxp1 hp1))).sub
          (hasDerivAt_const x (G_kern p1))).div_const 2
        exact htot.congr_deriv (by ring))
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    have hxp1 : x < p1 := lt_of_lt_of_le hx.2 hbp1
    have hlt1 : deriv G_kern (x + d * (p1 - x)) < deriv G_kern x := by
      rw [← G_deriv1_eq_deriv (by nlinarith), ← G_deriv1_eq_deriv hx0]
      exact G_deriv1_strictAntiOn ⟨hx0.le, lt_of_lt_of_le hxp1 hp1⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    have hlt2 : deriv G_kern (p1 - d * (p1 - x)) < deriv G_kern x := by
      rw [← G_deriv1_eq_deriv (by nlinarith), ← G_deriv1_eq_deriv hx0]
      exact G_deriv1_strictAntiOn ⟨hx0.le, lt_of_lt_of_le hxp1 hp1⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    have hneg : ((1 - d) * deriv G_kern (x + d * (p1 - x)) +
        d * deriv G_kern (p1 - d * (p1 - x)) - deriv G_kern x) / 2 < 0 := by nlinarith
    have hba : 0 < b - a := sub_pos.mpr hlt
    have : f b - f a < 0 := by rw [heq]; exact mul_neg_of_neg_of_pos hneg hba
    linarith

theorem D_twoPt_mono_p1 {p0 a b d : ℝ} (hp0 : 0 ≤ p0) (hp0a : p0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    D_twoPt p0 a d ≤ D_twoPt p0 b d := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · set f : ℝ → ℝ := fun y => D_twoPt p0 y d
    have hcont : ContinuousOn f (Set.Icc a b) := by
      unfold f D_twoPt
      have c1 : ContinuousOn (fun y => G_kern (p0 + d * (y - p0))) (Set.Icc a b) :=
        G_kern_continuousOn.comp (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
          (fun y hy => ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩)
      have c2 : ContinuousOn (fun y => G_kern (y - d * (y - p0))) (Set.Icc a b) :=
        G_kern_continuousOn.comp (continuousOn_id.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
          (fun y hy => ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩)
      have c3 : ContinuousOn G_kern (Set.Icc a b) :=
        G_kern_continuousOn.mono (fun y hy => ⟨(hp0.trans hp0a).trans hy.1, hy.2.trans hb1⟩)
      exact (((c1.add c2).sub continuousOn_const).sub c3).div_const 2
    obtain ⟨y, hy, heq⟩ := mvt_hasDerivAt_Ioo hlt hcont
      (f' := fun y => (d * deriv G_kern (p0 + d * (y - p0)) +
                        (1 - d) * deriv G_kern (y - d * (y - p0)) - deriv G_kern y) / 2)
      (fun y hy => by
        have hp0y : p0 < y := lt_of_le_of_lt hp0a hy.1
        have hy1 : y < 1 := lt_of_lt_of_le hy.2 hb1
        have hy0 : 0 < y := lt_of_le_of_lt hp0 hp0y
        have hq0_0 : 0 < p0 + d * (y - p0) := by nlinarith
        have hq0_1 : p0 + d * (y - p0) < 1 := by nlinarith
        have hq1_0 : 0 < y - d * (y - p0) := by nlinarith
        have hq1_1 : y - d * (y - p0) < 1 := by nlinarith
        have hd_q0 : HasDerivAt (fun w => G_kern (p0 + d * (w - p0)))
            (d * deriv G_kern (p0 + d * (y - p0))) y := by
          have hl : HasDerivAt (fun w => p0 + d * (w - p0)) d y := by
            have h0 := (hasDerivAt_const y p0).add (((hasDerivAt_id y).sub (hasDerivAt_const y p0)).const_mul d)
            exact h0.congr_deriv (by ring)
          have hc := HasDerivAt.comp y (G_kern_hasDerivAt hq0_0 hq0_1) hl
          exact hc.congr_deriv (by ring)
        have hd_q1 : HasDerivAt (fun w => G_kern (w - d * (w - p0)))
            ((1 - d) * deriv G_kern (y - d * (y - p0))) y := by
          have hl : HasDerivAt (fun w => w - d * (w - p0)) (1 - d) y := by
            have h0 := (hasDerivAt_id y).sub (((hasDerivAt_id y).sub (hasDerivAt_const y p0)).const_mul d)
            exact h0.congr_deriv (by ring)
          have hc := HasDerivAt.comp y (G_kern_hasDerivAt hq1_0 hq1_1) hl
          exact hc.congr_deriv (by ring)
        have htot := (((hd_q0.add hd_q1).sub (hasDerivAt_const y (G_kern p0))).sub
          (G_kern_hasDerivAt hy0 hy1)).div_const 2
        exact htot.congr_deriv (by ring))
    have hp0y : p0 < y := lt_of_le_of_lt hp0a hy.1
    have hy1 : y < 1 := lt_of_lt_of_le hy.2 hb1
    have hy0 : 0 < y := lt_of_le_of_lt hp0 hp0y
    have hgt1 : deriv G_kern y < deriv G_kern (p0 + d * (y - p0)) := by
      rw [← G_deriv1_eq_deriv hy0, ← G_deriv1_eq_deriv (by nlinarith)]
      exact G_deriv1_strictAntiOn ⟨by nlinarith, by nlinarith⟩ ⟨hy0.le, hy1⟩ (by nlinarith)
    have hgt2 : deriv G_kern y < deriv G_kern (y - d * (y - p0)) := by
      rw [← G_deriv1_eq_deriv hy0, ← G_deriv1_eq_deriv (by nlinarith)]
      exact G_deriv1_strictAntiOn ⟨by nlinarith, by nlinarith⟩ ⟨hy0.le, hy1⟩ (by nlinarith)
    have hpos : 0 < (d * deriv G_kern (p0 + d * (y - p0)) +
        (1 - d) * deriv G_kern (y - d * (y - p0)) - deriv G_kern y) / 2 := by nlinarith
    have hba : 0 < b - a := sub_pos.mpr hlt
    have : 0 < f b - f a := by rw [heq]; exact mul_pos hpos hba
    linarith

end YuHalf.Check2

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Cert.Check4Eval`: Check 4 Pure-Core Verifier (2D Cauchy–Schwarz Duality)

Pure Lean 4 core (`YuHalf.Cert.KernelEval`, `YuHalf.Cert.ProfileEval`, and `YuHalf.Cert.YTable` only — zero Mathlib imports).
Implements `csCoeffs`, `quadMinSym`, `evalHLinePairPos`, binary algebraic witness tree `C4Tree` +
compositional cover predicate `C4Cover` + `C4BandHolds`, matching
`refs/adel_090_1_gm/cert_yu_gm_arb.py` (lines 1617–1868) with zero coordinate drift (`B.midPt`
bisection on exact dyadic `(c, θ)` coordinates).
-/

namespace YuHalf.Cert.Check4Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.YTable

/-- Construct exact radius-0 ball `uN / 2^32`. -/
def uOfNat32 (uN : Nat) : B :=
  ⟨Nat.add B.cO (Nat.shiftLeft uN 64), 0, true⟩

/-- Certified `(A_lo, B_lo, A_hi, B_hi, C_0)` for `(u1, u2) ∈ (0, 1)²` and `s ∈ [sLo, sHi]`. -/
def csCoeffs (u1 u2 sLo sHi al mu lam : B) : Option (B × B × B × B × B) :=
  let okU := band (band (B.pos u1) (B.lt u1 B.one)) (band (B.pos u2) (B.lt u2 B.one))
  bsel okU
    (let t1 := B.sqrt (B.sub B.one (B.sq u1))
     let t2 := B.sqrt (B.sub B.one (B.sq u2))
     let rml := B.sqrt (B.div mu lam)
     let c01 := B.mul rml u1
     let c02 := B.mul rml u2
     let shLo := B.div sLo fourL
     let shHi := B.div sHi fourL
     let twoLam := B.mul B.two lam
     let omAl := B.sub B.one al
     let d1 := B.div (B.sub B.one t1) twoLam
     let d2 := B.div (B.sub B.one t2) twoLam
     let c1Hi1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shHi c01)
     let c1Hi2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shHi c02)
     let c2Lo1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shLo c01)
     let c2Lo2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shLo c02)
     let okPos := band (band (B.pos c1Hi1) (B.pos c1Hi2)) (band (B.pos c2Lo1) (B.pos c2Lo2))
     bsel okPos
       (let c1Lo1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shLo c01)
        let c1Lo2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shLo c02)
        let c2Hi1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shHi c01)
        let c2Hi2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shHi c02)
        let aLo := B.sqrt (B.mul c1Lo1 c2Lo2)
        let bLo := B.sqrt (B.mul c2Lo1 c1Lo2)
        let aHi := B.sqrt (B.mul c1Hi1 c2Hi2)
        let bHi := B.sqrt (B.mul c2Hi1 c1Hi2)
        let c0  := B.sqrt (B.mul c01 c02)
        some (aLo, bLo, aHi, bHi, c0))
       none)
    none

/-- Certified lower bound on `h0 + h1 · t + (1/2) l2 · t²` for `t ∈ [-h, +h]`. -/
def quadMinSym (h0 h1 l2 h : B) : B :=
  let q2 := B.div l2 B.two
  let q2h2 := B.mul q2 (B.sq h)
  let vL := B.add (B.sub h0 (B.mul h1 h)) q2h2
  let vR := B.add (B.add h0 (B.mul h1 h)) q2h2
  let best := B.min vL vR
  bsel (B.pos q2)
    (let tv := B.div (B.neg h1) l2
     bsel (bor (B.lt tv (B.neg h)) (B.lt h tv)) best
       (B.min best (B.sub h0 (B.div (B.sq h1) (B.mul B.two l2)))))
    (bsel (B.nonpos q2) best
      (let tIv := B.hull (B.neg h) h
       B.min best (B.add h0 (B.mul tIv (B.add h1 (B.mul q2 tIv))))))

/-- Certify strict positivity `H(c) > 0` across `c ∈ [cA, cB]` along `x(c) = alphaX · c + betaX`
simultaneously for both `s`-endpoints `(aLo, bLo)` and `(aHi, bHi)`, sharing all profile evaluations! -/
def evalHLinePairPos (cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 : B) : Bool :=
  let xM := B.add (B.mul alphaX cM) betaX
  let halfXM := B.div xM B.two
  let supPair := SValDerivPtTab (B.add cM halfXM)
  let sumPair := SValDerivPtTab (B.sub cM halfXM)
  let supM := supPair.1
  let sdupM := supPair.2
  let sumM := sumPair.1
  let sdumM := sumPair.2
  let c0xM := B.mul c0 xM
  let hMLo := B.sub (B.add (B.add (B.mul aLo supM) (B.mul bLo sumM)) c0xM) scM
  let hMHi := B.sub (B.add (B.add (B.mul aHi supM) (B.mul bHi sumM)) c0xM) scM
  band (band (B.pos hMLo) (B.pos hMHi))
    (let xCA := B.div (B.add (B.mul alphaX cA) betaX) B.two
     let xCB := B.div (B.add (B.mul alphaX cB) betaX) B.two
     let umLo := B.sub cA xCA
     let umHi := B.sub cB xCB
     let sp := B.add B.one (B.div alphaX B.two)
     let sm := B.sub B.one (B.div alphaX B.two)
     let spSdup := B.mul sp sdupM
     let smSdum := B.mul sm sdumM
     let c0Al := B.mul c0 alphaX
     let hpMLo := B.sub (B.add (B.add (B.mul aLo spSdup) (B.mul bLo smSdum)) c0Al) sdcM
     let hpMHi := B.sub (B.add (B.add (B.mul aHi spSdup) (B.mul bHi smSdum)) c0Al) sdcM
     let d2P := SD2EnclTab (B.add cA xCA) (B.add cB xCB)
     let d2M := SD2EnclTab (B.min umLo umHi) (B.max umLo umHi)
     let sp2D2P := B.mul (B.sq sp) d2P
     let sm2D2M := B.mul (B.sq sm) d2M
     let l2Lo := (B.sub (B.add (B.mul aLo sp2D2P) (B.mul bLo sm2D2M)) d2C).lowerBall
     let l2Hi := (B.sub (B.add (B.mul aHi sp2D2P) (B.mul bHi sm2D2M)) d2C).lowerBall
     band (B.pos (quadMinSym hMLo hpMLo l2Lo hC))
          (B.pos (quadMinSym hMHi hpMHi l2Hi hC)))

/-- Check a single `(c, θ)` leaf box at both `θ`-endpoints `thA, thB` and both `s`-endpoints `sLo, sHi`
(100% `Option`-free and `match`-free so `m_whnf_cache` shares all subexpressions across leaves). -/
def checkC4Leaf (sLo sHi al mu lam atSlope btInt xBot cA cB thA thB : B) (u1N u2N : Nat) : Bool :=
  let u1 := uOfNat32 u1N
  let u2 := uOfNat32 u2N
  let okU := band (band (B.pos u1) (B.lt u1 B.one)) (band (B.pos u2) (B.lt u2 B.one))
  band okU
    (let t1 := B.sqrt (B.sub B.one (B.sq u1))
     let t2 := B.sqrt (B.sub B.one (B.sq u2))
     let rml := B.sqrt (B.div mu lam)
     let c01 := B.mul rml u1
     let c02 := B.mul rml u2
     let shLo := B.div sLo fourL
     let shHi := B.div sHi fourL
     let twoLam := B.mul B.two lam
     let omAl := B.sub B.one al
     let d1 := B.div (B.sub B.one t1) twoLam
     let d2 := B.div (B.sub B.one t2) twoLam
     let c1Hi1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shHi c01)
     let c1Hi2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shHi c02)
     let c2Lo1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shLo c01)
     let c2Lo2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shLo c02)
     let okPos := band (band (B.pos c1Hi1) (B.pos c1Hi2)) (band (B.pos c2Lo1) (B.pos c2Lo2))
     band okPos
       (let c1Lo1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shLo c01)
        let c1Lo2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shLo c02)
        let c2Hi1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shHi c01)
        let c2Hi2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shHi c02)
        let aLo := B.sqrt (B.mul c1Lo1 c2Lo2)
        let bLo := B.sqrt (B.mul c2Lo1 c1Lo2)
        let aHi := B.sqrt (B.mul c1Hi1 c2Hi2)
        let bHi := B.sqrt (B.mul c2Hi1 c1Hi2)
        let c0  := B.sqrt (B.mul c01 c02)
        let cM := B.midPt cA cB
        let hC := B.max (B.sub cB cM) (B.sub cM cA)
        let scPair := SValDerivPtTab cM
        let scM := scPair.1
        let sdcM := scPair.2
        let d2C := SD2EnclTab cA cB
        let alA := B.mul thA atSlope
        let beA := B.add (B.mul xBot (B.sub B.one thA)) (B.mul thA btInt)
        band (evalHLinePairPos cA cB cM hC scM sdcM d2C alA beA aLo bLo aHi bHi c0)
          (let alB := B.mul thB atSlope
           let beB := B.add (B.mul xBot (B.sub B.one thB)) (B.mul thB btInt)
           evalHLinePairPos cA cB cM hC scM sdcM d2C alB beB aLo bLo aHi bHi c0)))

/-- Algebraic binary witness tree for 2D box `[cA, cB] × [thA, thB]`:
* `lf u1N u2N`: verify leaf `(cA, cB, thA, thB)` with 32-bit witnesses `(u1N, u2N)`
* `spC l r`: bisect `c` at `B.midPt cA cB`
* `spT l r`: bisect `θ` at `B.midPt thA thB`. -/
inductive C4Tree where
  | lf  : Nat → Nat → C4Tree
  | spC : C4Tree → C4Tree → C4Tree
  | spT : C4Tree → C4Tree → C4Tree
  deriving Repr, DecidableEq

/-- Replay a `C4Tree` over `[cA, cB] × [thA, thB]` with lambda-free `band` short-circuiting. -/
def evalC4Tree (leafFn : B → B → B → B → Nat → Nat → Bool)
    (cA cB thA thB : B) : C4Tree → Bool
  | .lf u1N u2N => leafFn cA cB thA thB u1N u2N
  | .spC l r =>
    let cM := B.midPt cA cB
    band (evalC4Tree leafFn cA cM thA thB l) (evalC4Tree leafFn cM cB thA thB r)
  | .spT l r =>
    let thM := B.midPt thA thB
    band (evalC4Tree leafFn cA cB thA thM l) (evalC4Tree leafFn cA cB thM thB r)

/-- Compositional `Prop` certificate that `[cA, cB] × [thA, thB]` is covered by `leafFn`-verified leaves. -/
inductive C4Cover (leafFn : B → B → B → B → Nat → Nat → Bool) :
    B → B → B → B → Prop where
  | tree {cA cB thA thB : B} (t : C4Tree)
      (h : evalC4Tree leafFn cA cB thA thB t = true) :
      C4Cover leafFn cA cB thA thB
  | spC {cA cB thA thB : B}
      (hL : C4Cover leafFn cA (B.midPt cA cB) thA thB)
      (hR : C4Cover leafFn (B.midPt cA cB) cB thA thB) :
      C4Cover leafFn cA cB thA thB
  | spT {cA cB thA thB : B}
      (hL : C4Cover leafFn cA cB thA (B.midPt thA thB))
      (hR : C4Cover leafFn cA cB (B.midPt thA thB) thB) :
      C4Cover leafFn cA cB thA thB

/-- Exact segment specifications `(atSlope, btInt, stripPairs)` for `segIdx = 0, 1, 2`. -/
def segSpec (segIdx : Nat) : B × B × List (B × B) :=
  match segIdx with
  | 0 =>
    (B.two, B.zero, [
      (B.ofRat 1 512, B.ofRat 1 256),
      (B.ofRat 1 256, B.ofRat 1 128),
      (B.ofRat 1 128, B.ofRat 1 64),
      (B.ofRat 1 64,  B.ofRat 1 32),
      (B.ofRat 1 32,  B.ofRat 1 16)
    ])
  | 1 =>
    (B.one, B.ofRat 1 16, [
      (B.ofRat 1 16, B.ofRat 1 8),
      (B.ofRat 1 8,  B.ofRat 3 16),
      (B.ofRat 3 16, B.ofRat 1 4),
      (B.ofRat 1 4,  B.ofRat 5 16)
    ])
  | _ =>
    (B.zero, B.ofRat 3 8, [
      (B.ofRat 5 16, B.ofRat 3 8),
      (B.ofRat 3 8,  B.ofRat 1 2)
    ])

/-- Certified Check 4 strip `[cLo, cHi] × [0, 1]` on band `(sLo, sHi, al, mu, lam)` and segment `(atSlope, btInt)`. -/
def C4StripHolds (sLo sHi al mu lam atSlope btInt cLo cHi : B) : Prop :=
  let xBot := (B.mul (SValPt cLo).lowerBall xSmallRatio).lowerBall
  band (B.pos xBot) (B.lt xBot (B.add (B.mul atSlope cLo) btInt)) = true ∧
  C4Cover (checkC4Leaf sLo sHi al mu lam atSlope btInt xBot) cLo cHi B.zero B.one

/-- Certified Check 4 strip list for one `b₄`-segment. -/
def C4StripListHolds (sLo sHi al mu lam atSlope btInt : B) : List (B × B) → Prop
  | [] => True
  | (cLo, cHi) :: sRest =>
    C4StripHolds sLo sHi al mu lam atSlope btInt cLo cHi ∧
    C4StripListHolds sLo sHi al mu lam atSlope btInt sRest

/-- Certified Check 4 segment `segIdx ∈ {0, 1, 2}` for band `b`. -/
def C4BandSegHolds (b : BandSpec) (segIdx : Nat) : Prop :=
  let (atSlope, btInt, strips) := segSpec segIdx
  C4StripListHolds (sArb b.dLo.toB) (sArb b.dHi.toB) b.al.toB b.mu.toB b.lam.toB atSlope btInt strips

/-- Complete compositional Check 4 certificate across all three `b₄`-segments for band `b`. -/
structure C4BandHolds (b : BandSpec) : Prop where
  seg0 : C4BandSegHolds b 0
  seg1 : C4BandSegHolds b 1
  seg2 : C4BandSegHolds b 2

end YuHalf.Cert.Check4Eval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B0a_sub_0 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.lf 0) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_1 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_2 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.lf 1))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1)))) (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1)) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1))))) (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_3 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_4 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.lf 1))))) (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1)) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1))))) = true := by
  decide +kernel

theorem c2_B0a_sub_5 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 1) (.lf 0)) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1)) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1)))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) = true := by
  decide +kernel

theorem c2_B0a_sub_6 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) = true := by
  decide +kernel

theorem c2_B0a_sub_7 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spX (.lf 2) (.lf 2)) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_8 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_9 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_10 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_11 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_12 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_13 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_14 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423252232257516629134360402984960, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_15 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423252232257516629134360402984960, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_16 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423252232257516629134360402984960, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_17 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2)))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_18 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) = true := by
  decide +kernel

theorem c2_B0a_sub_19 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B0a_sub_20 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_21 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_22 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_23 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_24 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_25 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_26 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423252232257516629134360402984960, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_27 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423252232257516629134360402984960, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_28 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_29 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_30 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) = true := by
  decide +kernel

theorem c2_B0a_sub_31 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_32 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_33 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_34 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_35 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))))) = true := by
  decide +kernel

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B0a_sub_36 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_37 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_38 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_39 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_40 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_41 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_42 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_43 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_44 :
    evalC2Tree fn2_B0a ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_45 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1)) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.lf 1)) (.lf 1))) (.lf 1)) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.lf 1)) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.lf 1))) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_46 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_47 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_48 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spX (.spY (.lf 1) (.lf 1)) (.lf 1)) (.lf 1)) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_49 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423207705101728583112597625110528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spX (.lf 1) (.lf 1)) (.lf 1)) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1))))) = true := by
  decide +kernel

theorem c2_B0a_sub_50 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207705101728583112597625110528, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) = true := by
  decide +kernel

theorem c2_B0a_sub_51 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) = true := by
  decide +kernel

theorem c2_B0a_sub_52 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1))) = true := by
  decide +kernel

theorem c2_B0a_sub_53 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.lf 1)) = true := by
  decide +kernel

theorem c2_B0a_sub_54 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) = true := by
  decide +kernel

theorem c2_B0a_sub_55 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_56 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_57 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_58 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_59 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_60 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spX (.spX (.spX (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1)))) = true := by
  decide +kernel

theorem c2_B0a_sub_61 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) = true := by
  decide +kernel

theorem c2_B0a_sub_62 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.lf 1) (.lf 1)) = true := by
  decide +kernel

theorem c2_B0a_sub_63 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_64 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_65 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_66 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_67 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_68 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_69 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_70 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_71 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423207705101728583112597625110528, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1))))) = true := by
  decide +kernel

theorem c2_B0a_sub_72 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207705101728583112597625110528, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) = true := by
  decide +kernel

theorem c2_B0a_sub_73 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) = true := by
  decide +kernel

theorem c2_B0a_sub_74 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) = true := by
  decide +kernel

theorem c2_B0a_sub_75 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.lf 1) (.lf 1)) = true := by
  decide +kernel

theorem c2_B0a_sub_76 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_77 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_78 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_79 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_80 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_81 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B0a_sub_82 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_83 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_84 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423207705101728583112597625110528, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_85 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207705101728583112597625110528, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) = true := by
  decide +kernel

theorem c2_B0a_sub_86 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1)))) = true := by
  decide +kernel

theorem c2_B0a_sub_87 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1))) = true := by
  decide +kernel

theorem c2_B0a_sub_88 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) = true := by
  decide +kernel

theorem c2_B0a_sub_89 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.lf 1) (.lf 1)) = true := by
  decide +kernel

theorem c2_B0a_sub_90 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_91 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_92 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_93 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_94 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_95 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423445350903645148457244666363904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_96 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423445350903645148457244666363904, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_97 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_98 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423207705101728583112597625110528, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_99 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207705101728583112597625110528, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_100 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) = true := by
  decide +kernel

theorem c2_B0a_sub_101 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) = true := by
  decide +kernel

theorem c2_B0a_sub_102 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) = true := by
  decide +kernel

theorem c2_B0a_sub_103 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.lf 1) (.lf 1)) = true := by
  decide +kernel

theorem c2_B0a_sub_104 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_105 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_106 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_107 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_108 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_109 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423683035391187941470025298214912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_110 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423683035391187941470025298214912, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_111 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_112 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423207705101728583112597625110528, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_113 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207705101728583112597625110528, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0a_sub_114 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) = true := by
  decide +kernel

theorem c2_B0a_sub_115 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)))) = true := by
  decide +kernel

theorem c2_B0a_sub_116 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) = true := by
  decide +kernel

theorem c2_B0a_sub_117 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) = true := by
  decide +kernel

theorem c2_B0a_sub_118 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.lf 1) (.lf 1)) = true := by
  decide +kernel

theorem c2_B0a_sub_119 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_120 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_121 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_122 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423524579066159412794838210314240, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 1) = true := by
  decide +kernel

theorem c2_B0a_sub_123 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789424158404366273527495586561916928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_124 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789424158404366273527495586561916928, 0, true⟩ ⟨6277101735386680763835789424475317016330584845960737718272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_125 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789424475317016330584845960737718272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))))) = true := by
  decide +kernel

theorem c2_B0a_sub_126 :
    evalC2Tree fn3a_B0a ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423207705101728583112597625110528, 0, true⟩ ⟨6277101735386680763835789423841491716216470145212386115584, 0, true⟩ ⟨6277101735386680763835789424475317016330584845960737718272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B0b_sub_104 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_105 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) = true := by
  decide +kernel

theorem c2_B0b_sub_106 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_107 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_108 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_109 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_110 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_111 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_112 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_113 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_114 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_115 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_116 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_117 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2)) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2))))) = true := by
  decide +kernel

theorem c2_B0b_sub_118 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_119 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.lf 0) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))))) (.spX (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 1) (.lf 1))) (.lf 1))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1)) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1)) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.lf 1)) (.lf 1)) (.spY (.spX (.lf 1) (.lf 1)) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_120 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spX (.spX (.spY (.spX (.spY (.spX (.lf 1) (.lf 1)) (.lf 1)) (.spY (.spX (.lf 1) (.lf 1)) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.spX (.lf 1) (.lf 1)) (.lf 1)) (.spY (.spX (.lf 1) (.lf 1)) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spX (.spY (.spX (.spY (.spX (.lf 1) (.lf 1)) (.lf 1)) (.spY (.spX (.lf 1) (.lf 1)) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.spX (.lf 1) (.lf 1)) (.lf 1)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spX (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 1)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 1))) (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.lf 1))))) = true := by
  decide +kernel

theorem c2_B0b_sub_121 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spX (.lf 2) (.lf 2)) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B0b_sub_122 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_123 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_124 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_125 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_126 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_127 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423252232257516629134360402984960, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_128 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423252232257516629134360402984960, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_129 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423252232257516629134360402984960, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_130 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_131 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))) = true := by
  decide +kernel

theorem c2_B0b_sub_132 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_133 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_134 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_135 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_136 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_137 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_138 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_139 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B0b_sub_140 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_141 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) = true := by
  decide +kernel

theorem c2_B0b_sub_142 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_143 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_144 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_145 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_146 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_147 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_148 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_149 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_150 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_151 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_152 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spX (.spY (.lf 2) (.lf 2)) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  decide +kernel

theorem c2_B0b_sub_153 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2)))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2)) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2))))) = true := by
  decide +kernel

theorem c2_B0b_sub_154 :
    evalC2Tree fn2_B0b ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207669585228856015037538254654, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190094, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2)))) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2)) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))) (.lf 2))))) = true := by
  decide +kernel

theorem c2_B0b_sub_155 :
    evalC2Tree fn3a_B0b ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448334, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spX (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1)) (.spY (.spX (.spY (.lf 1) (.lf 1)) (.lf 1)) (.lf 1))) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_156 :
    evalC2Tree fn3a_B0b ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448334, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B0b_sub_157 :
    evalC2Tree fn3a_B0b ⟨6277101735386680763835789423207676087508912361497432162304, 0, true⟩ ⟨6277101735386680763835789423207685758915469278530829811712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448334, 0, true⟩ ⟨6277101735386680763835789423207668792947230872394162319214, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spX (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.lf 1)) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))))) (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) (.spY (.spY (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.lf 1) (.lf 1)))) (.spY (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1))) (.spY (.spY (.lf 1) (.lf 1)) (.spY (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

end YuHalf.Cert.Data


