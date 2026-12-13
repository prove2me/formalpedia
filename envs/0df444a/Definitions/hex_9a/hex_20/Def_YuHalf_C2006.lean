-- Prove2me | Definitions.hex_9a.hex_20.Def_YuHalf_C2006
-- name    : YuHalf_C2006
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T03:13:13.89428+00:00
-- url     : https://prove2.me/theorems/9a20cbd9-64dd-5ec5-b305-3cb614d95f44

import Mathlib.Data.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.Ring

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.LinearCombination

import Mathlib.Tactic.SplitIfs

import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.DirectSum.Basic

import Mathlib.Algebra.Group.Action.Equidecomp

import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

import Mathlib.Algebra.SkewMonoidAlgebra.Single

import Mathlib.Data.Bool.Basic

import Mathlib.Data.Finset.Dedup

import Mathlib.Data.Finset.Empty

import Mathlib.Data.Finsupp.Order

import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Multiset.ZeroCons

import Mathlib.Logic.Function.Basic

import Mathlib.MeasureTheory.Measure.MeasureSpace

import Mathlib.Order.Interval.Set.Defs

import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Tactic.GCongr

import Mathlib.Algebra.BigOperators.Field

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Algebra.Ring.Parity

import Mathlib.CategoryTheory.Preadditive.Basic

import Mathlib.Data.Finset.BooleanAlgebra

import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.OfMap

import Mathlib.Data.Fintype.Option

import Mathlib.Data.Sigma.Basic

import Mathlib.Logic.Basic

import Mathlib.Logic.Equiv.Defs

import Mathlib.Topology.Category.Profinite.Nobeling.Successor

import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Defs

import Mathlib.Data.Finset.Erase

import Mathlib.Data.Finset.Insert

import Mathlib.Order.Defs.LinearOrder

import Mathlib.Probability.Kernel.Basic

import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Algebra.Category.CommBialgCat

import Definitions.hex_58.hex_4f.Def_YuHalf_C2003

import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001

import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Compression ((M) Lemma 7.2; blueprint A1)

For Boolean `f`, the compressions `S_i f = s_i f + x_i |d_i f|` make `f` monotone without increasing
`E Ψ(T_ρ f)` for even concave `Ψ`; for strictly concave `Ψ` and `0 < ρ < 1`, equality forces `f` to be a
reflection of its full compression. We need it for `Ψ = D` (and `ψ = D - 1`, which differs by a constant).

The contract below is the consequence used downstream (the end of (M) Lemma 7.2). The worker may state and
prove (a)-(c) of Lemma 7.2 as helper lemmas in this file.

## Proof outline (helpers in the namespace `QStab.Compression`)

* (a) `compress_of_true`, `compress_of_false`: `S_i f` is the max (at `x_i = 1`) / min (at `x_i = -1`)
  of the two restrictions; hence `isBoolean_compress`, `monoIn_compress_self`, `monoIn_compress`
  (monotonicity in `x_j`, `j ≠ i`, is preserved), and `E_compress` (via `secS_compress` and
  `E_secS : E (s_i u) = E u`).
* (b) `T_sgn_mul`: if `g` does not depend on `x_i` then `T_ρ (x_i g) = ρ x_i T_ρ g`, and `indepAt_T`:
  `T_ρ g` does not depend on `x_i`. Hence `T_decomp`: `T_ρ h = σ + ρ x_i δ` with `σ = T_ρ s_i h`,
  `δ = T_ρ d_i h`, and `E_comp_T_eq`: `E Ψ(T_ρ h) = E[(Ψ(σ + ρδ) + Ψ(σ - ρδ))/2]`. For `S_i f` the
  same holds with `δ♯ = T_ρ |d_i f|` (`secS_compress`, `secD_compress`), and `|δ| ≤ δ♯`
  (`abs_T_le_T_abs`), `σ ± ρδ♯ ∈ [-1, 1]` (`compress_bounds`). The two-point inequality
  `two_point_le` (concavity; evenness of `Ψ` is not needed) gives `E_T_compress_le`; the strict
  versions `abs_T_lt_T_abs`, `two_point_lt` give `E_T_compress_lt` when `d_i f` takes both values
  `±1` and `0 < ρ < 1`.
* (c) `compress_eq_or`: otherwise `S_i f ∈ {f, f ∘ R_i}`.
* Iteration over `Finset.univ.toList` (`compressList`): `monotone_of_monoIn` turns monotonicity in
  every coordinate into `Monotone`; in the equality case every step is an equality
  (`eq_reflect_of_E_T_compressList_eq`) and the reflections compose into one mask
  (`reflectMask_comp`). `compression_general` is the result for any `Ψ` concave on `[-1, 1]`
  (strictly concave for the equality case); `compression_main` is the case `Ψ = D`.
-/

namespace QStab

namespace Compression

open Finset

variable {ι : Type*}

/-! ## Reflections and Boolean facts -/

theorem reflectMask_false (x : ι → Bool) : reflectMask (fun _ => false) x = x := by
  funext j; simp [reflectMask]

theorem reflectMask_comp (m m' : ι → Bool) (x : ι → Bool) :
    reflectMask m (reflectMask m' x) = reflectMask (fun j => xor (m' j) (m j)) x := by
  funext j; simp [reflectMask]

theorem isBounded_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : IsBounded f := by
  intro x
  rcases hf x with h | h <;> rw [h] <;> norm_num

theorem kfac_nonneg {ρ : ℝ} (h0 : -1 ≤ ρ) (h1 : ρ ≤ 1) (a b : Bool) : 0 ≤ kfac ρ a b := by
  unfold kfac; split_ifs <;> linarith

theorem kfac_pos {ρ : ℝ} (h0 : -1 < ρ) (h1 : ρ < 1) (a b : Bool) : 0 < kfac ρ a b := by
  unfold kfac; split_ifs <;> linarith

theorem kfac_add_kfac_not (ρ : ℝ) (a b : Bool) : kfac ρ a b + kfac ρ a (!b) = 1 := by
  cases a <;> cases b <;> simp [kfac] <;> ring

theorem kfac_mul_sgn (ρ : ℝ) (a b : Bool) :
    kfac ρ a b * sgn b + kfac ρ a (!b) * sgn (!b) = ρ * sgn a := by
  cases a <;> cases b <;> simp [kfac, sgn] <;> ring

section NoFintype

variable [DecidableEq ι]

/-! ## Reflection of a single coordinate -/

/-- The mask of the single coordinate `i`. -/
def unitMask (i : ι) : ι → Bool := fun j => decide (j = i)

/-- The reflection `R_i` of the single coordinate `i`. -/
def flipAt (i : ι) (x : ι → Bool) : ι → Bool := reflectMask (unitMask i) x

theorem flipAt_apply_self (i : ι) (x : ι → Bool) : flipAt i x i = !x i := by
  simp [flipAt, reflectMask, unitMask]

theorem flipAt_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : flipAt i x j = x j := by
  simp [flipAt, reflectMask, unitMask, h]

theorem flipAt_eq_update (i : ι) (x : ι → Bool) : flipAt i x = Function.update x i (!x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipAt_apply_self]
  · rw [flipAt_apply_of_ne h, Function.update_of_ne h]

theorem flipAt_flipAt (i : ι) (x : ι → Bool) : flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipAt_apply_self]
  · rw [flipAt_apply_of_ne h, flipAt_apply_of_ne h]

/-! ## Functions not depending on a coordinate -/

/-- `g` does not depend on the coordinate `i`. -/
def IndepAt (i : ι) (g : (ι → Bool) → ℝ) : Prop :=
  ∀ x b, g (Function.update x i b) = g x

theorem IndepAt.flipAt_eq {i : ι} {g : (ι → Bool) → ℝ} (hg : IndepAt i g) (x : ι → Bool) :
    g (flipAt i x) = g x := by
  rw [flipAt_eq_update]; exact hg x _

theorem indepAt_of_flipAt {i : ι} {g : (ι → Bool) → ℝ} (hg : ∀ x, g (flipAt i x) = g x) :
    IndepAt i g := by
  intro x b
  by_cases hb : b = x i
  · rw [hb, Function.update_eq_self]
  · have : b = !x i := by cases b <;> cases h : x i <;> simp_all
    rw [this, ← flipAt_eq_update, hg]

theorem secS_update (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) (b : Bool) :
    secS i f (Function.update x i b) = secS i f x := by
  simp [secS, Function.update_idem]

theorem secD_update (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) (b : Bool) :
    secD i f (Function.update x i b) = secD i f x := by
  simp [secD, Function.update_idem]

theorem indepAt_secS (i : ι) (f : (ι → Bool) → ℝ) : IndepAt i (secS i f) := secS_update i f

theorem indepAt_secD (i : ι) (f : (ι → Bool) → ℝ) : IndepAt i (secD i f) := secD_update i f

/-- `f = s_i f + x_i d_i f`. -/
theorem secS_add_secD (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    secS i f x + sgn (x i) * secD i f x = f x := by
  unfold secS secD
  cases h : x i
  · have : Function.update x i false = x := by rw [← h, Function.update_eq_self]
    rw [this]; simp only [sgn, Bool.false_eq_true, if_false]; ring
  · have : Function.update x i true = x := by rw [← h, Function.update_eq_self]
    rw [this]; simp only [sgn, if_true]; ring

theorem secS_eq_flipAt (i : ι) (u : (ι → Bool) → ℝ) (x : ι → Bool) :
    secS i u x = (u x + u (flipAt i x)) / 2 := by
  unfold secS
  rw [flipAt_eq_update]
  cases h : x i
  · have : Function.update x i false = x := by rw [← h, Function.update_eq_self]
    simp only [Bool.not_false]
    rw [this]; ring
  · have : Function.update x i true = x := by rw [← h, Function.update_eq_self]
    simp only [Bool.not_true]
    rw [this]

/-! ## The compression `S_i f = s_i f + x_i |d_i f|` -/

theorem compress_update (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) (b : Bool) :
    compress i f (Function.update x i b) = secS i f x + sgn b * |secD i f x| := by
  simp [compress, secS_update, secD_update, Function.update_self]

theorem secS_compress (i : ι) (f : (ι → Bool) → ℝ) : secS i (compress i f) = secS i f := by
  funext x
  rw [secS, compress_update, compress_update]
  simp only [sgn, Bool.false_eq_true, if_false, if_true]
  ring

theorem secD_compress (i : ι) (f : (ι → Bool) → ℝ) :
    secD i (compress i f) = fun x => |secD i f x| := by
  funext x
  rw [secD, compress_update, compress_update]
  simp only [sgn, Bool.false_eq_true, if_false, if_true]
  ring

/-- At a point with `x_i = 1`, `S_i f` is the maximum of the two restrictions. -/
theorem compress_of_true (i : ι) (f : (ι → Bool) → ℝ) {x : ι → Bool} (hx : x i = true) :
    compress i f x = max (f (Function.update x i true)) (f (Function.update x i false)) := by
  unfold compress secS secD
  rw [hx]
  simp only [sgn, if_true, one_mul]
  rcases le_total (f (Function.update x i true)) (f (Function.update x i false)) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-- At a point with `x_i = -1`, `S_i f` is the minimum of the two restrictions. -/
theorem compress_of_false (i : ι) (f : (ι → Bool) → ℝ) {x : ι → Bool} (hx : x i = false) :
    compress i f x = min (f (Function.update x i true)) (f (Function.update x i false)) := by
  unfold compress secS secD
  rw [hx]
  simp only [sgn, Bool.false_eq_true, if_false, neg_one_mul]
  rcases le_total (f (Function.update x i true)) (f (Function.update x i false)) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- (M) Lemma 7.2 (a): `S_i f` is Boolean. -/
theorem isBoolean_compress {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (i : ι) :
    IsBoolean (compress i f) := by
  intro x
  cases hx : x i
  · rw [compress_of_false i f hx]
    rcases min_choice (f (Function.update x i true)) (f (Function.update x i false)) with h | h <;>
      rw [h] <;> exact hf _
  · rw [compress_of_true i f hx]
    rcases max_choice (f (Function.update x i true)) (f (Function.update x i false)) with h | h <;>
      rw [h] <;> exact hf _

/-! ## Monotonicity in a coordinate -/

/-- `f` is nondecreasing in the coordinate `j`. -/
def MonoIn (j : ι) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, f (Function.update x j false) ≤ f (Function.update x j true)

/-- (M) Lemma 7.2 (a): `S_i f` is nondecreasing in `x_i`. -/
theorem monoIn_compress_self (i : ι) (f : (ι → Bool) → ℝ) : MonoIn i (compress i f) := by
  intro x
  rw [compress_update, compress_update]
  simp only [sgn, Bool.false_eq_true, if_false, if_true]
  linarith [abs_nonneg (secD i f x)]

/-- (M) Lemma 7.2 (a): `S_i` preserves monotonicity in `x_j` for `j ≠ i`. -/
theorem monoIn_compress {i j : ι} (hji : j ≠ i) {f : (ι → Bool) → ℝ} (hf : MonoIn j f) :
    MonoIn j (compress i f) := by
  intro x
  have h0 : (Function.update x j false) i = x i := Function.update_of_ne (Ne.symm hji) _ _
  have h1 : (Function.update x j true) i = x i := Function.update_of_ne (Ne.symm hji) _ _
  cases hx : x i
  · rw [compress_of_false i f (h0.trans hx), compress_of_false i f (h1.trans hx)]
    simp only [Function.update_comm hji]
    exact min_le_min (hf _) (hf _)
  · rw [compress_of_true i f (h0.trans hx), compress_of_true i f (h1.trans hx)]
    simp only [Function.update_comm hji]
    exact max_le_max (hf _) (hf _)

/-- For Boolean `f`, `d_i f ∈ {1, 0, -1}`. -/
theorem secD_mem {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (i : ι) (x : ι → Bool) :
    secD i f x = 1 ∨ secD i f x = 0 ∨ secD i f x = -1 := by
  unfold secD
  rcases hf (Function.update x i true) with h1 | h1 <;>
    rcases hf (Function.update x i false) with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- (M) Lemma 7.2 (c): if `d_i f` does not take both values `±1`, then `S_i f ∈ {f, f ∘ R_i}`. -/
theorem compress_eq_or {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (i : ι)
    (h : ¬ ((∃ y, secD i f y = 1) ∧ (∃ y, secD i f y = -1))) :
    (∀ x, compress i f x = f x) ∨ (∀ x, compress i f x = f (flipAt i x)) := by
  by_cases h1 : ∃ y, secD i f y = 1
  · left
    intro x
    have habs : |secD i f x| = secD i f x := by
      rcases secD_mem hf i x with h' | h' | h'
      · rw [h']; norm_num
      · rw [h']; norm_num
      · exact absurd ⟨h1, x, h'⟩ h
    rw [compress, habs, secS_add_secD]
  · right
    intro x
    have habs : |secD i f x| = -secD i f x := by
      rcases secD_mem hf i x with h' | h' | h'
      · exact absurd ⟨x, h'⟩ h1
      · rw [h']; norm_num
      · rw [h']; norm_num
    rw [compress, habs, ← secS_add_secD i f (flipAt i x), (indepAt_secS i f).flipAt_eq,
      (indepAt_secD i f).flipAt_eq, flipAt_apply_self]
    cases x i <;> simp [sgn]

/-! ## Iterated compression -/

/-- Compression along all coordinates of a list (the last one first). -/
noncomputable def compressList (l : List ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  l.foldr compress f

theorem compressList_nil (f : (ι → Bool) → ℝ) : compressList ([] : List ι) f = f := rfl

theorem compressList_cons (i : ι) (l : List ι) (f : (ι → Bool) → ℝ) :
    compressList (i :: l) f = compress i (compressList l f) := rfl

theorem isBoolean_compressList {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (l : List ι) :
    IsBoolean (compressList l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact isBoolean_compress ih i

theorem monoIn_compressList (f : (ι → Bool) → ℝ) (l : List ι) :
    ∀ j ∈ l, MonoIn j (compressList l f) := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons i l ih =>
    intro j hj
    rw [compressList_cons]
    by_cases hji : j = i
    · subst hji; exact monoIn_compress_self j _
    · exact monoIn_compress hji (ih j ((List.mem_cons.1 hj).resolve_left hji))

end NoFintype

variable [Fintype ι] [DecidableEq ι]

/-- A function nondecreasing in every coordinate is monotone for the product order. -/
theorem monotone_of_monoIn {g : (ι → Bool) → ℝ} (hg : ∀ j, MonoIn j g) : Monotone g := by
  intro x y hxy
  suffices H : ∀ s : Finset ι, ∀ z : ι → Bool, z ≤ y → (∀ j, j ∉ s → z j = y j) → g z ≤ g y from
    H Finset.univ x hxy (fun j hj => absurd (Finset.mem_univ j) hj)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z _ hz
    have : z = y := funext fun j => hz j (Finset.notMem_empty j)
    rw [this]
  | insert a s ha ih =>
    intro z hzy hz
    have h1 : g z ≤ g (Function.update z a (y a)) := by
      by_cases hza : z a = y a
      · rw [← hza, Function.update_eq_self]
      · have hlt : z a < y a := lt_of_le_of_ne (hzy a) hza
        obtain ⟨h0, h1⟩ := Bool.lt_iff.1 hlt
        rw [h1]
        calc g z = g (Function.update z a false) := by rw [← h0, Function.update_eq_self]
          _ ≤ g (Function.update z a true) := hg a z
    have h2 : g (Function.update z a (y a)) ≤ g y := by
      apply ih
      · intro j
        by_cases hj : j = a
        · subst hj; simp
        · rw [Function.update_of_ne hj]; exact hzy j
      · intro j hj
        by_cases hja : j = a
        · subst hja; simp
        · rw [Function.update_of_ne hja]
          exact hz j (by simp [hja, hj])
    exact h1.trans h2

/-! ## Sums and expectations under `R_i` -/

theorem sum_comp_flipAt (i : ι) (F : (ι → Bool) → ℝ) : ∑ y, F (flipAt i y) = ∑ y, F y :=
  Fintype.sum_bijective (flipAt i) (Function.Involutive.bijective (flipAt_flipAt i)) _ _
    (fun _ => rfl)

theorem sum_eq_half_sum_add_flipAt (i : ι) (F : (ι → Bool) → ℝ) :
    ∑ y, F y = (1 / 2) * ∑ y, (F y + F (flipAt i y)) := by
  rw [Finset.sum_add_distrib, sum_comp_flipAt i F]; ring

/-- Averaging over `x_i` does not change the expectation. -/
theorem E_secS (i : ι) (u : (ι → Bool) → ℝ) : E (secS i u) = E u := by
  have h1 : secS i u = fun x => (1 / 2 : ℝ) * (u x + u (reflectMask (unitMask i) x)) := by
    funext x; rw [secS_eq_flipAt]; simp only [flipAt]; ring
  rw [h1, E_smul, E_add, E_comp_reflectMask]
  ring

/-- (M) Lemma 7.2 (a): `E S_i f = E f`. -/
theorem E_compress (i : ι) (f : (ι → Bool) → ℝ) : E (compress i f) = E f := by
  rw [← E_secS i (compress i f), secS_compress, E_secS]

theorem E_compressList (f : (ι → Bool) → ℝ) (l : List ι) : E (compressList l f) = E f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [compressList_cons, E_compress, ih]

/-! ## The noise operator and the coordinate `i` -/

theorem T_eq_half (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h x = (1 / 2) * ∑ y, ((∏ j, kfac ρ (x j) (y j)) * h y +
      (∏ j, kfac ρ (x j) (flipAt i y j)) * h (flipAt i y)) :=
  sum_eq_half_sum_add_flipAt i _

/-- The key identity: if `g` does not depend on `x_i`, then `T_ρ (x_i g) = ρ x_i T_ρ g`. -/
theorem T_sgn_mul (ρ : ℝ) (i : ι) {g : (ι → Bool) → ℝ} (hg : IndepAt i g) (x : ι → Bool) :
    T ρ (fun y => sgn (y i) * g y) x = ρ * sgn (x i) * T ρ g x := by
  rw [T_eq_half ρ i, T_eq_half ρ i g, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hK : ∀ z : ι → Bool, ∏ j, kfac ρ (x j) (z j) =
      kfac ρ (x i) (z i) * ∏ j ∈ univ.erase i, kfac ρ (x j) (z j) := fun z =>
    (Finset.mul_prod_erase univ (fun j => kfac ρ (x j) (z j)) (mem_univ i)).symm
  have hP : ∏ j ∈ univ.erase i, kfac ρ (x j) (flipAt i y j) =
      ∏ j ∈ univ.erase i, kfac ρ (x j) (y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [flipAt_apply_of_ne (ne_of_mem_erase hj)]
  rw [hK y, hK (flipAt i y), hP, flipAt_apply_self, hg.flipAt_eq]
  linear_combination
    (1 / 2 * (∏ j ∈ univ.erase i, kfac ρ (x j) (y j)) * g y) * kfac_mul_sgn ρ (x i) (y i) -
    (1 / 2 * ρ * sgn (x i) * (∏ j ∈ univ.erase i, kfac ρ (x j) (y j)) * g y) *
      kfac_add_kfac_not ρ (x i) (y i)

/-- If `g` does not depend on `x_i`, neither does `T_ρ g`. -/
theorem indepAt_T {i : ι} {g : (ι → Bool) → ℝ} (hg : IndepAt i g) (ρ : ℝ) :
    IndepAt i (T ρ g) := by
  apply indepAt_of_flipAt
  intro x
  have h := T_comp_reflectMask ρ (unitMask i) g x
  have h2 : (fun y => g (reflectMask (unitMask i) y)) = g := funext fun y => hg.flipAt_eq y
  rw [h2] at h
  exact h.symm

/-- `T_ρ h = σ + ρ x_i δ` with `σ = T_ρ s_i h`, `δ = T_ρ d_i h`. -/
theorem T_decomp (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h x = T ρ (secS i h) x + ρ * sgn (x i) * T ρ (secD i h) x := by
  have e : h = fun y => secS i h y + sgn (y i) * secD i h y :=
    funext fun y => (secS_add_secD i h y).symm
  conv_lhs => rw [e]
  rw [T_add, T_sgn_mul ρ i (indepAt_secD i h)]

theorem T_update_true (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h (Function.update x i true) = T ρ (secS i h) x + ρ * T ρ (secD i h) x := by
  rw [T_decomp ρ i h, Function.update_self, indepAt_T (indepAt_secS i h) ρ x true,
    indepAt_T (indepAt_secD i h) ρ x true]
  simp only [sgn, if_true, mul_one]

theorem T_update_false (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h (Function.update x i false) = T ρ (secS i h) x - ρ * T ρ (secD i h) x := by
  rw [T_decomp ρ i h, Function.update_self, indepAt_T (indepAt_secS i h) ρ x false,
    indepAt_T (indepAt_secD i h) ρ x false]
  simp only [sgn, Bool.false_eq_true, if_false]
  ring

/-- Averaging over `x_i`: `E Ψ(T_ρ h) = E[(Ψ(σ + ρδ) + Ψ(σ - ρδ))/2]`. -/
theorem E_comp_T_eq (Ψ : ℝ → ℝ) (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) :
    E (fun x => Ψ (T ρ h x)) = E (fun x => (Ψ (T ρ (secS i h) x + ρ * T ρ (secD i h) x) +
      Ψ (T ρ (secS i h) x - ρ * T ρ (secD i h) x)) / 2) := by
  refine (E_secS i (fun x => Ψ (T ρ h x))).symm.trans ?_
  congr 1
  funext x
  simp only [secS]
  rw [T_update_true, T_update_false]

/-- Positivity of the kernel: `|T_ρ g| ≤ T_ρ |g|` for `|ρ| ≤ 1`. -/
theorem abs_T_le_T_abs {ρ : ℝ} (h0 : -1 ≤ ρ) (h1 : ρ ≤ 1) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    |T ρ g x| ≤ T ρ (fun y => |g y|) x := by
  simp only [T]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro y _
  rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ => kfac_nonneg h0 h1 _ _)]

/-- Strict positivity of the kernel: if `g` takes both values `1` and `-1` and `|ρ| < 1`, then
`|T_ρ g| < T_ρ |g|` everywhere. -/
theorem abs_T_lt_T_abs {ρ : ℝ} (h0 : -1 < ρ) (h1 : ρ < 1) {g : (ι → Bool) → ℝ}
    {y₁ y₂ : ι → Bool} (hy₁ : g y₁ = 1) (hy₂ : g y₂ = -1) (x : ι → Bool) :
    |T ρ g x| < T ρ (fun y => |g y|) x := by
  have hK : ∀ y : ι → Bool, 0 < ∏ j, kfac ρ (x j) (y j) := fun y =>
    Finset.prod_pos fun j _ => kfac_pos h0 h1 _ _
  rw [abs_lt]
  constructor
  · have : 0 < T ρ (fun y => |g y|) x + T ρ g x := by
      simp only [T]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₁, Finset.mem_univ _, ?_⟩
      · rw [← mul_add]; exact mul_nonneg (hK y).le (by linarith [neg_abs_le (g y)])
      · rw [← mul_add, hy₁]; norm_num; exact hK y₁
    linarith
  · have : 0 < T ρ (fun y => |g y|) x - T ρ g x := by
      simp only [T]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₂, Finset.mem_univ _, ?_⟩
      · rw [← mul_sub]; exact mul_nonneg (hK y).le (by linarith [le_abs_self (g y)])
      · rw [← mul_sub, hy₂]; norm_num; exact hK y₂
    linarith

/-! ## Concavity: the two-point inequality -/

/-- For `Ψ` concave on `[-1,1]`, `w ↦ Ψ(c + w) + Ψ(c - w)` is nonincreasing in `|w|` on
`[-(1 - |c|), 1 - |c|]`. -/
theorem two_point_le {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {c w₁ w₂ : ℝ}
    (hw : |w₁| ≤ w₂) (hp : c + w₂ ∈ Set.Icc (-1 : ℝ) 1) (hm : c - w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    Ψ (c + w₂) + Ψ (c - w₂) ≤ Ψ (c + w₁) + Ψ (c - w₁) := by
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  rcases ((abs_nonneg w₁).trans hw).eq_or_lt with h0 | hpos
  · have h1 : w₁ = 0 := by linarith
    rw [h1, ← h0]
  · obtain ⟨t, ht⟩ : ∃ t, t = (w₂ + w₁) / (2 * w₂) := ⟨_, rfl⟩
    have hw₂ : w₂ ≠ 0 := ne_of_gt hpos
    have htw : t * (2 * w₂) = w₂ + w₁ := by rw [ht]; field_simp
    have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have i₁ := hΨ.2 hp hm ht0 ht1 (by ring)
    have i₂ := hΨ.2 hm hp ht0 ht1 (by ring)
    have e₁ : t • (c + w₂) + (1 - t) • (c - w₂) = c + w₁ := by
      simp only [smul_eq_mul]; linear_combination htw
    have e₂ : t • (c - w₂) + (1 - t) • (c + w₂) = c - w₁ := by
      simp only [smul_eq_mul]; linear_combination -htw
    rw [e₁] at i₁
    rw [e₂] at i₂
    simp only [smul_eq_mul] at i₁ i₂
    linarith

/-- Strict version of `two_point_le` for strictly concave `Ψ` and `|w₁| < w₂`. -/
theorem two_point_lt {Ψ : ℝ → ℝ} (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {c w₁ w₂ : ℝ}
    (hw : |w₁| < w₂) (hp : c + w₂ ∈ Set.Icc (-1 : ℝ) 1) (hm : c - w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    Ψ (c + w₂) + Ψ (c - w₂) < Ψ (c + w₁) + Ψ (c - w₁) := by
  obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
  have hpos : 0 < w₂ := (abs_nonneg w₁).trans_lt hw
  obtain ⟨t, ht⟩ : ∃ t, t = (w₂ + w₁) / (2 * w₂) := ⟨_, rfl⟩
  have hw₂ : w₂ ≠ 0 := ne_of_gt hpos
  have htw : t * (2 * w₂) = w₂ + w₁ := by rw [ht]; field_simp
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) (by linarith)
  have ht1 : 0 < 1 - t := by rw [ht, sub_pos, div_lt_one (by linarith)]; linarith
  have hne : c + w₂ ≠ c - w₂ := by intro h; linarith
  have i₁ := hΨ.2 hp hm hne ht0 ht1 (by ring)
  have i₂ := hΨ.2 hm hp hne.symm ht0 ht1 (by ring)
  have e₁ : t • (c + w₂) + (1 - t) • (c - w₂) = c + w₁ := by
    simp only [smul_eq_mul]; linear_combination htw
  have e₂ : t • (c - w₂) + (1 - t) • (c + w₂) = c - w₁ := by
    simp only [smul_eq_mul]; linear_combination -htw
  rw [e₁] at i₁
  rw [e₂] at i₂
  simp only [smul_eq_mul] at i₁ i₂
  linarith

/-! ## One compression step ((M) Lemma 7.2 (b)) -/

/-- `σ ± ρ δ♯` are values of `T_ρ S_i f`, hence lie in `[-1, 1]`. -/
theorem compress_bounds {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (i : ι) (x : ι → Bool) :
    T ρ (secS i f) x + ρ * T ρ (fun y => |secD i f y|) x ∈ Set.Icc (-1 : ℝ) 1 ∧
      T ρ (secS i f) x - ρ * T ρ (fun y => |secD i f y|) x ∈ Set.Icc (-1 : ℝ) 1 := by
  have hb : IsBounded (compress i f) := isBounded_of_isBoolean (isBoolean_compress hf i)
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  have hp := abs_le.1 (abs_T_le_one hρ hb (Function.update x i true))
  have hm := abs_le.1 (abs_T_le_one hρ hb (Function.update x i false))
  rw [T_update_true, secS_compress, secD_compress] at hp
  rw [T_update_false, secS_compress, secD_compress] at hm
  exact ⟨hp, hm⟩

/-- (M) Lemma 7.2 (b), inequality: `E Ψ(T_ρ S_i f) ≤ E Ψ(T_ρ f)` for `Ψ` concave on `[-1,1]`. -/
theorem E_T_compress_le {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (i : ι) :
    E (fun x => Ψ (T ρ (compress i f) x)) ≤ E (fun x => Ψ (T ρ f x)) := by
  rw [E_comp_T_eq Ψ ρ i (compress i f), E_comp_T_eq Ψ ρ i f, secS_compress, secD_compress]
  refine E_mono fun x => ?_
  have hw : |ρ * T ρ (secD i f) x| ≤ ρ * T ρ (fun y => |secD i f y|) x := by
    rw [abs_mul, abs_of_nonneg hρ0]
    exact mul_le_mul_of_nonneg_left (abs_T_le_T_abs (by linarith) hρ1 _ x) hρ0
  obtain ⟨hp, hm⟩ := compress_bounds hf hρ0 hρ1 i x
  have := two_point_le hΨ hw hp hm
  linarith

/-- (M) Lemma 7.2 (b), strictness: if `Ψ` is strictly concave, `0 < ρ < 1` and `d_i f` takes both
values `1` and `-1`, then `E Ψ(T_ρ S_i f) < E Ψ(T_ρ f)`. -/
theorem E_T_compress_lt {Ψ : ℝ → ℝ} (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (i : ι)
    {y₁ y₂ : ι → Bool} (hy₁ : secD i f y₁ = 1) (hy₂ : secD i f y₂ = -1) :
    E (fun x => Ψ (T ρ (compress i f) x)) < E (fun x => Ψ (T ρ f x)) := by
  rw [E_comp_T_eq Ψ ρ i (compress i f), E_comp_T_eq Ψ ρ i f, secS_compress, secD_compress]
  have hle : ∀ x, |ρ * T ρ (secD i f) x| ≤ ρ * T ρ (fun y => |secD i f y|) x := by
    intro x
    rw [abs_mul, abs_of_nonneg hρ0.le]
    exact mul_le_mul_of_nonneg_left (abs_T_le_T_abs (by linarith) hρ1.le _ x) hρ0.le
  refine E_lt_of_le_of_lt (fun x => ?_) (fun _ => true) ?_
  · obtain ⟨hp, hm⟩ := compress_bounds hf hρ0.le hρ1.le i x
    have := two_point_le hΨ.concaveOn (hle x) hp hm
    linarith
  · have hw : |ρ * T ρ (secD i f) (fun _ => true)| <
        ρ * T ρ (fun y => |secD i f y|) (fun _ => true) := by
      rw [abs_mul, abs_of_nonneg hρ0.le]
      exact mul_lt_mul_of_pos_left (abs_T_lt_T_abs (by linarith) hρ1 hy₁ hy₂ _) hρ0
    obtain ⟨hp, hm⟩ := compress_bounds hf hρ0.le hρ1.le i (fun _ => true)
    have := two_point_lt hΨ hw hp hm
    linarith

/-- (M) Lemma 7.2 (c), second part: reflections do not change `E Ψ(T_ρ f)`. -/
theorem E_T_comp_reflectMask (Ψ : ℝ → ℝ) (ρ : ℝ) (m : ι → Bool) (f : (ι → Bool) → ℝ) :
    E (fun x => Ψ (T ρ (fun y => f (reflectMask m y)) x)) = E (fun x => Ψ (T ρ f x)) := by
  simp only [T_comp_reflectMask]
  exact E_comp_reflectMask m (fun x => Ψ (T ρ f x))

/-! ## Iterated compression: inequality and equality case -/

theorem E_T_compressList_le {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (l : List ι) :
    E (fun x => Ψ (T ρ (compressList l f) x)) ≤ E (fun x => Ψ (T ρ f x)) := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [compressList_cons]
    exact (E_T_compress_le hΨ (isBoolean_compressList hf l) hρ0 hρ1 i).trans ih

theorem eq_reflect_of_E_T_compressList_eq {Ψ : ℝ → ℝ}
    (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {f : (ι → Bool) → ℝ} (hf : IsBoolean f)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (l : List ι)
    (heq : E (fun x => Ψ (T ρ (compressList l f) x)) = E (fun x => Ψ (T ρ f x))) :
    ∃ m : ι → Bool, ∀ x, compressList l f x = f (reflectMask m x) := by
  induction l with
  | nil => exact ⟨fun _ => false, fun x => by rw [compressList_nil, reflectMask_false]⟩
  | cons i l ih =>
    rw [compressList_cons] at heq ⊢
    have hgB : IsBoolean (compressList l f) := isBoolean_compressList hf l
    have h1 := E_T_compress_le hΨ.concaveOn hgB hρ0.le hρ1.le i
    have h2 := E_T_compressList_le hΨ.concaveOn hf hρ0.le hρ1.le l
    have hg_eq : E (fun x => Ψ (T ρ (compressList l f) x)) = E (fun x => Ψ (T ρ f x)) :=
      le_antisymm h2 (by rw [← heq]; exact h1)
    obtain ⟨m, hm⟩ := ih hg_eq
    have hstep : E (fun x => Ψ (T ρ (compress i (compressList l f)) x)) =
        E (fun x => Ψ (T ρ (compressList l f) x)) := by rw [heq, hg_eq]
    have hnot : ¬ ((∃ y, secD i (compressList l f) y = 1) ∧
        (∃ y, secD i (compressList l f) y = -1)) := by
      rintro ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
      exact (E_T_compress_lt hΨ hgB hρ0 hρ1 i hy₁ hy₂).ne hstep
    rcases compress_eq_or hgB i hnot with hc | hc
    · exact ⟨m, fun x => by rw [hc, hm]⟩
    · refine ⟨fun j => xor (unitMask i j) (m j), fun x => ?_⟩
      rw [hc, hm]
      show f (reflectMask m (reflectMask (unitMask i) x)) = _
      rw [reflectMask_comp]

/-- (M) Lemma 7.2 for a general concave `Ψ` on `[-1, 1]`. -/
theorem compression_general {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ g : (ι → Bool) → ℝ, IsBoolean g ∧ Monotone g ∧ E g = E f ∧
      E (fun x => Ψ (T ρ g x)) ≤ E (fun x => Ψ (T ρ f x)) ∧
      (StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ → 0 < ρ → ρ < 1 →
        E (fun x => Ψ (T ρ g x)) = E (fun x => Ψ (T ρ f x)) →
        ∃ m : ι → Bool, ∀ x, g x = f (reflectMask m x)) :=
  ⟨compressList (Finset.univ : Finset ι).toList f, isBoolean_compressList hf _,
    monotone_of_monoIn fun j =>
      monoIn_compressList f _ j (Finset.mem_toList.2 (Finset.mem_univ j)),
    E_compressList f _, E_T_compressList_le hΨ hf hρ0 hρ1 _,
    fun hs h0 h1 heq => eq_reflect_of_E_T_compressList_eq hs hf h0 h1 _ heq⟩

end Compression

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (M) Lemma 7.2, consequence: for Boolean `f` and `0 ≤ ρ ≤ 1` there is a monotone Boolean `g` with the same
mean and `E D(T_ρ g) ≤ E D(T_ρ f)`; if moreover `0 < ρ < 1` and equality holds, then `g = f ∘ R` for a
composition `R` of coordinate reflections. -/
theorem compression_main {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ g : (ι → Bool) → ℝ, IsBoolean g ∧ Monotone g ∧ E g = E f ∧
      E (fun x => Spec.D (T ρ g x)) ≤ E (fun x => Spec.D (T ρ f x)) ∧
      (0 < ρ → ρ < 1 → E (fun x => Spec.D (T ρ g x)) = E (fun x => Spec.D (T ρ f x)) →
        ∃ m : ι → Bool, ∀ x, g x = f (reflectMask m x)) := by
  obtain ⟨g, hgB, hgM, hgE, hgle, hgeq⟩ :=
    Compression.compression_general D_strictConcaveOn.concaveOn hf hρ0 hρ1
  exact ⟨g, hgB, hgM, hgE, hgle, fun h0 h1 heq => hgeq D_strictConcaveOn h0 h1 heq⟩

end QStab

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Auxiliary lemmas for `QStab.Fourier.Hypercontractive` (blueprint F4, F5)

Owner: worker W3. Everything lives in the namespace `QStab.HC`.

* Splitting off one coordinate: `ocons`, `E_option`, `T_option` (the cube `Option α → Bool` is
  `Bool × (α → Bool)`); transport along `α ≃ β`: `E_comp_equiv`, `T_comp_equiv`; the empty cube;
  and the induction principle `cube_induction` over finite index types (up to equivalence).
* Polynomial (root-free) forms of Cauchy–Schwarz, Hölder and Minkowski in `L²`, `L³` for `E`.
* The inductive steps `hc4_step`, `hc6_step` of Bonami's inequality: with `h = a + x_new b`,
  `T_σ h = T_σ a + σ x_new T_σ b`, the two-point inequalities
  `E_x (A + σ x B)^4 ≤ (A² + B²)²` (`σ² ≤ 1/3`) and `E_x (A + σ x B)^6 ≤ (A² + B²)³` (`σ² ≤ 1/5`),
  then Minkowski in `L²` (resp. `L³`) and the induction hypothesis; and the resulting
  inequalities `hc4_all`, `hc6_all` for every finite index type.
* Combinatorics for the Gaussian domination of Rademacher moments: the even part of
  `(z + β)^{2k}`, and `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`.
* The semigroup law `T_a T_b = T_{ab}` and the level bound `‖T_τ h‖₂² ≤ τ^{2d} ‖h‖₂²`.
-/

namespace QStab

open Finset

open scoped Nat

universe u v

namespace HC

/-! ## Splitting off one coordinate -/

section Split

variable {α : Type u}

/-- Prepend a value `c` for the new coordinate `none` of `Option α`. -/
def ocons (c : Bool) (x : α → Bool) : Option α → Bool := fun o => Option.elim o c x

@[simp] lemma ocons_none (c : Bool) (x : α → Bool) : ocons c x none = c := rfl

@[simp] lemma ocons_some (c : Bool) (x : α → Bool) (i : α) : ocons c x (some i) = x i := rfl

/-- `(Option α → Bool) ≃ Bool × (α → Bool)`. -/
def optCube : (Option α → Bool) ≃ Bool × (α → Bool) where
  toFun y := (y none, fun i => y (some i))
  invFun p := ocons p.1 p.2
  left_inv y := by funext o; cases o <;> rfl
  right_inv _ := rfl

variable [Fintype α] [DecidableEq α]

lemma sum_cube_option (F : (Option α → Bool) → ℝ) :
    ∑ y, F y = ∑ x, F (ocons true x) + ∑ x, F (ocons false x) := by
  rw [← Equiv.sum_comp (optCube (α := α)).symm F, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- Averaging over `Option α → Bool` = averaging over the new coordinate, then over `α → Bool`. -/
lemma E_option (F : (Option α → Bool) → ℝ) :
    E F = (E (fun x => F (ocons true x)) + E (fun x => F (ocons false x))) / 2 := by
  unfold E
  rw [sum_cube_option, Fintype.card_option, pow_succ]
  field_simp

/-- `T_ρ h = T_ρ a + ρ x_new T_ρ b` with `a, b` the two sections of `h` in the new coordinate. -/
lemma T_option (ρ : ℝ) (h : (Option α → Bool) → ℝ) (c : Bool) (x : α → Bool) :
    T ρ h (ocons c x) = T ρ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x +
      ρ * sgn c * T ρ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x := by
  unfold T
  rw [sum_cube_option]
  simp only [Fintype.prod_option, ocons_none, ocons_some]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases c <;> simp [kfac, sgn] <;> ring

variable {β : Type v} [Fintype β] [DecidableEq β]

lemma E_comp_equiv (e : α ≃ β) (g : (β → Bool) → ℝ) :
    E (fun x : α → Bool => g (x ∘ e.symm)) = E g := by
  unfold E
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun x => rfl)

lemma T_comp_equiv (e : α ≃ β) (ρ : ℝ) (h : (β → Bool) → ℝ) (x : α → Bool) :
    T ρ (fun y : α → Bool => h (y ∘ e.symm)) x = T ρ h (x ∘ e.symm) := by
  unfold T
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun y => ?_)
  congr 1
  exact (Equiv.prod_comp e.symm (fun i => kfac ρ (x i) (y i))).symm

lemma E_of_isEmpty [IsEmpty α] (g : (α → Bool) → ℝ) (x : α → Bool) : E g = g x := by
  unfold E
  rw [Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

lemma T_of_isEmpty [IsEmpty α] (ρ : ℝ) (h : (α → Bool) → ℝ) (x : α → Bool) : T ρ h x = h x := by
  unfold T
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1
  exact Subsingleton.elim _ _

end Split

/-- Induction over finite index types (with decidable equality), up to equivalence. -/
theorem cube_induction {P : ∀ (α : Type u) [Fintype α] [DecidableEq α], Prop}
    (of_equiv : ∀ (α β : Type u) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      α ≃ β → P α → P β)
    (h_empty : ∀ (α : Type u) [Fintype α] [DecidableEq α] [IsEmpty α], P α)
    (h_option : ∀ (α : Type u) [Fintype α] [DecidableEq α], P α → P (Option α))
    (α : Type u) [Fintype α] [DecidableEq α] : P α := by
  have key : ∀ (γ : Type u) [Finite γ], ∀ [Fintype γ] [DecidableEq γ], P γ := by
    intro γ _
    refine Finite.induction_empty_option
      (P := fun γ => ∀ [Fintype γ] [DecidableEq γ], P γ) ?_ ?_ ?_ γ
    · intro α β e hα _ _
      let _ : Fintype α := Fintype.ofEquiv β e.symm
      let _ : DecidableEq α := Classical.decEq α
      exact of_equiv α β e hα
    · intro _ _
      exact h_empty PEmpty
    · intro α _ hα _ _
      let _ : DecidableEq α := Classical.decEq α
      convert h_option α hα
  exact key α

/-! ## Cauchy–Schwarz, Hölder and Minkowski for `E` (polynomial forms) -/

section Ineq

variable {α : Type u} [Fintype α] [DecidableEq α]

lemma E_nonneg_of {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ E f := by
  have := E_mono (f := fun _ => (0 : ℝ)) (g := f) hf
  rwa [E_const] at this

lemma eq_zero_of_E_nonpos {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) (h : E f ≤ 0)
    (x : α → Bool) : f x = 0 := by
  by_contra hx
  have hlt : (fun _ => (0 : ℝ)) x < f x := lt_of_le_of_ne (hf x) (Ne.symm hx)
  have := E_lt_of_le_of_lt (f := fun _ => (0 : ℝ)) (g := f) hf x hlt
  rw [E_const] at this
  linarith

lemma E_half_add (f g : (α → Bool) → ℝ) : (E f + E g) / 2 = E (fun x => (f x + g x) / 2) := by
  have h1 := E_smul (1 / 2) (fun x => f x + g x)
  rw [E_add] at h1
  rw [show (fun x => (f x + g x) / 2) = (fun x => 1 / 2 * (f x + g x)) from
    funext fun x => by ring, h1]
  ring

lemma E_finset_sum {κ : Type*} (s : Finset κ) (g : κ → (α → Bool) → ℝ) :
    E (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, E (g j) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

/-- Cauchy–Schwarz for `E`. -/
lemma E_mul_sq_le (u w : (α → Bool) → ℝ) :
    E (fun x => u x * w x) ^ 2 ≤ E (fun x => u x ^ 2) * E (fun x => w x ^ 2) := by
  unfold E
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Minkowski's inequality in `L²`: `‖u + w‖₂ ≤ ‖u‖₂ + ‖w‖₂` (squared). -/
lemma E_add_sq_le {u w : (α → Bool) → ℝ} {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 2) ≤ P ^ 2) (hw : E (fun x => w x ^ 2) ≤ Q ^ 2) :
    E (fun x => (u x + w x) ^ 2) ≤ (P + Q) ^ 2 := by
  have h1 : E (fun x => (u x + w x) ^ 2) =
      E (fun x => u x ^ 2) + 2 * E (fun x => u x * w x) + E (fun x => w x ^ 2) := by
    rw [show (fun x => (u x + w x) ^ 2) =
      (fun x => u x ^ 2 + 2 * (u x * w x) + w x ^ 2) from funext fun x => by ring,
      E_add, E_add, E_smul]
  have hw0 : 0 ≤ E (fun x => w x ^ 2) := E_nonneg_of fun x => sq_nonneg _
  have h2 : E (fun x => u x * w x) ^ 2 ≤ (P * Q) ^ 2 := by
    calc _ ≤ E (fun x => u x ^ 2) * E (fun x => w x ^ 2) := E_mul_sq_le u w
      _ ≤ P ^ 2 * Q ^ 2 := mul_le_mul hu hw hw0 (sq_nonneg _)
      _ = (P * Q) ^ 2 := by ring
  have h3 : E (fun x => u x * w x) ≤ P * Q := by
    nlinarith [mul_nonneg hP hQ]
  rw [h1]
  nlinarith

/-- Hölder's inequality `E[u² w] ≤ ‖u‖₃² ‖w‖₃` for `u, w ≥ 0`. -/
lemma E_sq_mul_le {u w : (α → Bool) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 3) ≤ P ^ 3) (hw : E (fun x => w x ^ 3) ≤ Q ^ 3) :
    E (fun x => u x ^ 2 * w x) ≤ P ^ 2 * Q := by
  rcases hP.eq_or_lt with rfl | hP'
  · have hz : ∀ x, u x = 0 := fun x => by
      have := eq_zero_of_E_nonpos (f := fun x => u x ^ 3) (fun x => pow_nonneg (hu0 x) 3)
        (by simpa using hu) x
      simpa using this
    simp [hz, E_const]
  rcases hQ.eq_or_lt with rfl | hQ'
  · have hz : ∀ x, w x = 0 := fun x => by
      have := eq_zero_of_E_nonpos (f := fun x => w x ^ 3) (fun x => pow_nonneg (hw0 x) 3)
        (by simpa using hw) x
      simpa using this
    simp [hz, E_const]
  -- AM-GM: `3 X² Y ≤ 2 X³ + Y³` with `X = Q u`, `Y = P w`.
  have key : ∀ x, 3 * P * Q ^ 2 * (u x ^ 2 * w x) ≤ 2 * Q ^ 3 * u x ^ 3 + P ^ 3 * w x ^ 3 := by
    intro x
    have hX := mul_nonneg hQ (hu0 x)
    have hY := mul_nonneg hP (hw0 x)
    nlinarith [mul_nonneg (sq_nonneg (Q * u x - P * w x)) (add_nonneg (add_nonneg hX hX) hY)]
  have h1 := E_mono key
  rw [E_smul, E_add, E_smul, E_smul] at h1
  have h2 : 3 * P * Q ^ 2 * E (fun x => u x ^ 2 * w x) ≤ 3 * P * Q ^ 2 * (P ^ 2 * Q) := by
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 * Q ^ 3)
    have := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ P ^ 3)
    nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- Minkowski's inequality in `L³`: `‖u + w‖₃ ≤ ‖u‖₃ + ‖w‖₃` (cubed), for `u, w ≥ 0`. -/
lemma E_add_cube_le {u w : (α → Bool) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 3) ≤ P ^ 3) (hw : E (fun x => w x ^ 3) ≤ Q ^ 3) :
    E (fun x => (u x + w x) ^ 3) ≤ (P + Q) ^ 3 := by
  have h1 : E (fun x => (u x + w x) ^ 3) = E (fun x => u x ^ 3) +
      3 * E (fun x => u x ^ 2 * w x) + 3 * E (fun x => w x ^ 2 * u x) + E (fun x => w x ^ 3) := by
    rw [show (fun x => (u x + w x) ^ 3) = (fun x => u x ^ 3 + 3 * (u x ^ 2 * w x) +
      3 * (w x ^ 2 * u x) + w x ^ 3) from funext fun x => by ring,
      E_add, E_add, E_add, E_smul, E_smul]
  have h2 := E_sq_mul_le hu0 hw0 hP hQ hu hw
  have h3 := E_sq_mul_le hw0 hu0 hQ hP hw hu
  rw [h1]
  nlinarith

end Ineq

/-! ## Bonami's inequality for `p = 4, 6` -/

section Bonami

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- An even moment of `T_σ h` on `Option α`, split over the new coordinate. -/
lemma E_T_pow_option (σ : ℝ) (h : (Option α → Bool) → ℝ) (n : ℕ) :
    E (fun x => T σ h x ^ n) = E (fun x =>
      ((T σ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x +
          σ * T σ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x) ^ n +
       (T σ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x -
          σ * T σ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x) ^ n) / 2) := by
  rw [E_option, E_half_add]
  congr 1
  funext x
  rw [T_option, T_option]
  simp only [sgn, if_true, Bool.false_eq_true, if_false]
  ring

/-- `‖h‖₂² = ‖a‖₂² + ‖b‖₂²` for the sections `a, b` of `h` in the new coordinate. -/
lemma E_sq_option (h : (Option α → Bool) → ℝ) :
    E (fun x => h x ^ 2) = E (fun x => ((h (ocons true x) + h (ocons false x)) / 2) ^ 2) +
      E (fun x => ((h (ocons true x) - h (ocons false x)) / 2) ^ 2) := by
  rw [E_option, E_half_add, ← E_add]
  congr 1
  funext x
  ring

lemma hc4_step {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3)
    (ih : ∀ g : (α → Bool) → ℝ, E (fun x => T σ g x ^ 4) ≤ E (fun x => g x ^ 2) ^ 2)
    (h : (Option α → Bool) → ℝ) :
    E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 := by
  rw [E_T_pow_option, E_sq_option]
  set a : (α → Bool) → ℝ := fun y => (h (ocons true y) + h (ocons false y)) / 2
  set b : (α → Bool) → ℝ := fun y => (h (ocons true y) - h (ocons false y)) / 2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hA : E (fun x => (T σ a x ^ 2) ^ 2) ≤ E (fun x => a x ^ 2) ^ 2 := by
    rw [show (fun x => (T σ a x ^ 2) ^ 2) = (fun x => T σ a x ^ 4) from
      funext fun x => by ring]
    exact ih a
  have hB : E (fun x => (T σ b x ^ 2) ^ 2) ≤ E (fun x => b x ^ 2) ^ 2 := by
    rw [show (fun x => (T σ b x ^ 2) ^ 2) = (fun x => T σ b x ^ 4) from
      funext fun x => by ring]
    exact ih b
  calc _ ≤ E (fun x => (T σ a x ^ 2 + T σ b x ^ 2) ^ 2) := by
        -- two-point inequality: `A⁴ + 6σ²A²B² + σ⁴B⁴ ≤ (A² + B²)²`
        apply E_mono
        intro x
        have hA2 := sq_nonneg (T σ a x)
        have hB2 := sq_nonneg (T σ b x)
        nlinarith [mul_nonneg (mul_nonneg hA2 hB2) (by linarith : (0 : ℝ) ≤ 2 - 6 * σ ^ 2),
          mul_nonneg (pow_nonneg hB2 2) (by nlinarith : (0 : ℝ) ≤ 1 - (σ ^ 2) ^ 2)]
    _ ≤ _ := E_add_sq_le (E_nonneg_of fun x => sq_nonneg _) (E_nonneg_of fun x => sq_nonneg _)
          hA hB

lemma hc6_step {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5)
    (ih : ∀ g : (α → Bool) → ℝ, E (fun x => T σ g x ^ 6) ≤ E (fun x => g x ^ 2) ^ 3)
    (h : (Option α → Bool) → ℝ) :
    E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 := by
  rw [E_T_pow_option, E_sq_option]
  set a : (α → Bool) → ℝ := fun y => (h (ocons true y) + h (ocons false y)) / 2
  set b : (α → Bool) → ℝ := fun y => (h (ocons true y) - h (ocons false y)) / 2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hA : E (fun x => (T σ a x ^ 2) ^ 3) ≤ E (fun x => a x ^ 2) ^ 3 := by
    rw [show (fun x => (T σ a x ^ 2) ^ 3) = (fun x => T σ a x ^ 6) from
      funext fun x => by ring]
    exact ih a
  have hB : E (fun x => (T σ b x ^ 2) ^ 3) ≤ E (fun x => b x ^ 2) ^ 3 := by
    rw [show (fun x => (T σ b x ^ 2) ^ 3) = (fun x => T σ b x ^ 6) from
      funext fun x => by ring]
    exact ih b
  calc _ ≤ E (fun x => (T σ a x ^ 2 + T σ b x ^ 2) ^ 3) := by
        -- two-point inequality: `A⁶ + 15σ²A⁴B² + 15σ⁴A²B⁴ + σ⁶B⁶ ≤ (A² + B²)³`
        apply E_mono
        intro x
        have hA2 := sq_nonneg (T σ a x)
        have hB2 := sq_nonneg (T σ b x)
        have hs2 : (σ ^ 2) ^ 2 ≤ 1 / 25 := by nlinarith
        have hs3 : (σ ^ 2) ^ 3 ≤ 1 / 125 := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hA2 2) hB2)
            (by linarith : (0 : ℝ) ≤ 3 - 15 * σ ^ 2),
          mul_nonneg (mul_nonneg hA2 (pow_nonneg hB2 2))
            (by linarith : (0 : ℝ) ≤ 3 - 15 * (σ ^ 2) ^ 2),
          mul_nonneg (pow_nonneg hB2 3) (by linarith : (0 : ℝ) ≤ 1 - (σ ^ 2) ^ 3)]
    _ ≤ _ := E_add_cube_le (fun x => sq_nonneg _) (fun x => sq_nonneg _)
          (E_nonneg_of fun x => sq_nonneg _) (E_nonneg_of fun x => sq_nonneg _) hA hB

end Bonami

/-- Bonami's inequality `E (T_σ h)^4 ≤ (E h²)²` for `σ² ≤ 1/3`, on every finite index type. -/
theorem hc4_all {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3) (α : Type u) [Fintype α] [DecidableEq α]
    (h : (α → Bool) → ℝ) : E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 := by
  revert h
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ h : (α → Bool) → ℝ, E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα h
    have := hα (fun y => h (y ∘ e.symm))
    rw [show (fun x => T σ (fun y => h (y ∘ e.symm)) x ^ 4) = (fun x => T σ h (x ∘ e.symm) ^ 4)
      from funext fun x => by rw [T_comp_equiv e σ h x]] at this
    rwa [E_comp_equiv e (fun z => T σ h z ^ 4), E_comp_equiv e (fun z => h z ^ 2)] at this
  · intro α _ _ _ h
    rw [E_of_isEmpty _ (fun _ => true), E_of_isEmpty _ (fun _ => true), T_of_isEmpty]
    ring_nf
    exact le_refl _
  · intro α _ _ ih h
    exact hc4_step hσ ih h

/-- Bonami's inequality `E (T_σ h)^6 ≤ (E h²)³` for `σ² ≤ 1/5`, on every finite index type. -/
theorem hc6_all {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5) (α : Type u) [Fintype α] [DecidableEq α]
    (h : (α → Bool) → ℝ) : E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 := by
  revert h
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ h : (α → Bool) → ℝ, E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα h
    have := hα (fun y => h (y ∘ e.symm))
    rw [show (fun x => T σ (fun y => h (y ∘ e.symm)) x ^ 6) = (fun x => T σ h (x ∘ e.symm) ^ 6)
      from funext fun x => by rw [T_comp_equiv e σ h x]] at this
    rwa [E_comp_equiv e (fun z => T σ h z ^ 6), E_comp_equiv e (fun z => h z ^ 2)] at this
  · intro α _ _ _ h
    rw [E_of_isEmpty _ (fun _ => true), E_of_isEmpty _ (fun _ => true), T_of_isEmpty]
    ring_nf
    exact le_refl _
  · intro α _ _ ih h
    exact hc6_step hσ ih h

/-! ## Semigroup law and the level bound -/

section Semigroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The semigroup law `T_a ∘ T_b = T_{ab}`. -/
lemma T_T (a b : ℝ) (h : (ι → Bool) → ℝ) (x : ι → Bool) : T a (T b h) x = T (a * b) h x := by
  rw [fourier_expansion (T a (T b h)) x, fourier_expansion (T (a * b) h) x]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, fc_T, fc_T, mul_pow]
  ring

/-- `‖T_τ h‖₂² ≤ τ^{2d} ‖h‖₂²` for `h` supported on Fourier levels `≥ d` and `τ² ≤ 1`. -/
lemma E_T_sq_le_of_level {τ : ℝ} (hτ : τ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T τ h x ^ 2) ≤ (τ ^ 2) ^ d * E (fun x => h x ^ 2) := by
  rw [show (fun x => T τ h x ^ 2) = (fun x => T τ h x * T τ h x) from funext fun x => by ring,
    show (fun x => h x ^ 2) = (fun x => h x * h x) from funext fun x => by ring,
    plancherel, plancherel, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [fc_T]
  by_cases hS : S.card < d
  · rw [hd S hS]
    simp
  · have hp : (τ ^ 2) ^ S.card ≤ (τ ^ 2) ^ d :=
      pow_le_pow_of_le_one (sq_nonneg τ) hτ (not_lt.mp hS)
    calc τ ^ S.card * fc h S * (τ ^ S.card * fc h S) = (τ ^ 2) ^ S.card * (fc h S * fc h S) := by
          rw [← pow_mul, mul_comm 2 S.card, pow_mul]
          ring
      _ ≤ (τ ^ 2) ^ d * (fc h S * fc h S) := mul_le_mul_of_nonneg_right hp (mul_self_nonneg _)

end Semigroup

/-! ## Combinatorics for Rademacher moments -/

section Comb

lemma sum_range_even_odd (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ range (2 * k + 1), f m =
      ∑ j ∈ range (k + 1), f (2 * j) + ∑ j ∈ range k, f (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => f (2 * j)) (k + 1),
      Finset.sum_range_succ (fun j => f (2 * j + 1)) k,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    ring

/-- The even part of `(z + β)^{2k}`: `((z+β)^{2k} + (z-β)^{2k})/2 = Σ_j C(2k,2j) β^{2j} z^{2k-2j}`. -/
lemma even_part_pow (z β : ℝ) (k : ℕ) :
    ((z + β) ^ (2 * k) + (z - β) ^ (2 * k)) / 2 =
      ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) * β ^ (2 * j)) * z ^ (2 * (k - j)) := by
  have h1 : (z + β) ^ (2 * k) =
      ∑ m ∈ range (2 * k + 1), β ^ m * z ^ (2 * k - m) * ((2 * k).choose m : ℝ) := by
    rw [add_comm, add_pow]
  have h2 : (z - β) ^ (2 * k) =
      ∑ m ∈ range (2 * k + 1), (-β) ^ m * z ^ (2 * k - m) * ((2 * k).choose m : ℝ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_div, sum_range_even_odd]
  have hodd : ∀ j ∈ range k, (β ^ (2 * j + 1) * z ^ (2 * k - (2 * j + 1)) *
      ((2 * k).choose (2 * j + 1) : ℝ) + (-β) ^ (2 * j + 1) * z ^ (2 * k - (2 * j + 1)) *
      ((2 * k).choose (2 * j + 1) : ℝ)) / 2 = 0 := by
    intro j _
    rw [Odd.neg_pow ⟨j, rfl⟩]
    ring
  rw [Finset.sum_eq_zero hodd, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Even.neg_pow ⟨j, by ring⟩, show 2 * k - 2 * j = 2 * (k - j) by omega]
  ring

lemma factorial_two_mul_eq (n : ℕ) : (2 * n)! = 2 ^ n * n ! * (2 * n - 1)‼ := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, h, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      Nat.doubleFactorial_two_mul, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- `C(2k,2j) (2j-1)!! (2k-2j-1)!! = C(k,j) (2k-1)!!`. -/
lemma choose_mul_dfac_eq (k j : ℕ) (hj : j ≤ k) :
    (2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼ = k.choose j * (2 * k - 1)‼ := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 2 * k by omega)
  rw [show 2 * k - 2 * j = 2 * (k - j) by omega, factorial_two_mul_eq, factorial_two_mul_eq,
    factorial_two_mul_eq] at hfac
  have hk := Nat.choose_mul_factorial_mul_factorial hj
  have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add]
    congr 1
    omega
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ k * j ! * (k - j)! by positivity)
  calc 2 ^ k * j ! * (k - j)! * ((2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼)
      = (2 * k).choose (2 * j) * (2 ^ j * j ! * (2 * j - 1)‼) *
          (2 ^ (k - j) * (k - j)! * (2 * (k - j) - 1)‼) := by rw [hpow]; ring
    _ = 2 ^ k * k ! * (2 * k - 1)‼ := hfac
    _ = 2 ^ k * j ! * (k - j)! * (k.choose j * (2 * k - 1)‼) := by rw [← hk]; ring

/-- The coefficient comparison `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`. -/
lemma choose_mul_dfac_le (k j : ℕ) (hj : j ≤ k) :
    (2 * k).choose (2 * j) * (2 * (k - j) - 1)‼ ≤ k.choose j * (2 * k - 1)‼ := by
  rw [← choose_mul_dfac_eq k j hj]
  have h1 : 1 ≤ (2 * j - 1)‼ := Nat.doubleFactorial_pos _
  calc (2 * k).choose (2 * j) * (2 * (k - j) - 1)‼
      = (2 * k).choose (2 * j) * 1 * (2 * (k - j) - 1)‼ := by ring
    _ ≤ (2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼ := by gcongr

end Comb

section EvenPart

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- `E[((z+β)^{2k} + (z-β)^{2k})/2] = Σ_j C(2k,2j) β^{2j} E z^{2k-2j}`. -/
lemma E_even_part (z : (α → Bool) → ℝ) (β : ℝ) (k : ℕ) :
    E (fun x => ((z x + β) ^ (2 * k) + (z x - β) ^ (2 * k)) / 2) =
      ∑ j ∈ range (k + 1),
        ((2 * k).choose (2 * j) * β ^ (2 * j)) * E (fun x => z x ^ (2 * (k - j))) := by
  rw [show (fun x => ((z x + β) ^ (2 * k) + (z x - β) ^ (2 * k)) / 2) = (fun x =>
      ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) * β ^ (2 * j)) * z x ^ (2 * (k - j))) from
      funext fun x => even_part_pow (z x) β k, E_finset_sum]
  simp only [E_smul]

end EvenPart

end HC

end QStab

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# From Boolean to bounded inputs ((C) Lemma `hull`; blueprint A9)

A balanced `[-1,1]`-valued function on a nonempty cube is reduced to balanced Boolean functions: if `f` has two
coordinates with values in `(-1, 1)`, move along `e_x - e_y`; `t ↦ E D(T_ρ (f + t(e_x - e_y)))` is concave
(strictly if `ρ ≠ 0`, since `T_ρ` is injective and `D` strictly concave), so one endpoint, which has fewer
fractional values, is no larger. A balanced function with exactly one fractional value does not exist
(parity of `Σ_x f x` when `2^n` is even). Induction on the number of fractional values.
-/

namespace QStab

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
## Proof plan

* `Hull.fracPts f` is the finset of points `x` with `|f x| < 1`. A bounded `f` with no fractional point is
  Boolean (`Hull.isBoolean_of_fracPts_eq_empty`).
* Parity (`Hull.card_fracPts_ne_one`): if `x₀` is the only fractional point of a balanced bounded `f`, then all
  other `2^n - 1` values are `±1`, so `f x₀ = 2^n - 1 - 2c` (`c` = number of `+1` values) is an odd integer, which
  contradicts `|f x₀| < 1`.
* Splitting (`Hull.exists_split`): for two fractional points `x ≠ y`, `f_t = f + t (1_x - 1_y)` is balanced and
  bounded for `t ∈ [t₋, t₊]`, `t₋ = max(-1 - f x, f y - 1) < 0 < t₊ = min(1 - f x, 1 + f y)`; at each endpoint
  `x` or `y` takes a value `±1`, so `f_{t±}` have strictly fewer fractional points, and
  `f = a f_{t₋} + b f_{t₊}` with `a = t₊/(t₊ - t₋)`, `b = -t₋/(t₊ - t₋)`.
* Concavity (`Hull.E_D_comb`, `Hull.E_D_comb_strict`): `T_ρ` is linear and maps bounded functions to
  `[-1,1]`-valued ones, and `D` is (strictly) concave on `[-1,1]`; for `ρ ≠ 0` and `f₁ ≠ f₂`, `T_ρ f₁ ≠ T_ρ f₂`
  (`T_injective`), which gives a point of strict inequality.
* `hull_ineq` by induction on the number of fractional points; `hull_strict` by one splitting step, using
  `hull_ineq` at the two endpoints and strict concavity.
-/

namespace Hull

/-- The fractional points of `f`: those `x` with `|f x| < 1`. -/
noncomputable def fracPts (f : (ι → Bool) → ℝ) : Finset (ι → Bool) :=
  Finset.univ.filter (fun x => |f x| < 1)

theorem mem_fracPts {f : (ι → Bool) → ℝ} {x : ι → Bool} : x ∈ fracPts f ↔ |f x| < 1 := by
  simp [fracPts]

/-- A bounded function without fractional points is Boolean. -/
theorem isBoolean_of_fracPts_eq_empty {f : (ι → Bool) → ℝ} (hf : IsBounded f) (h : fracPts f = ∅) :
    IsBoolean f := by
  intro x
  have hx : x ∉ fracPts f := by rw [h]; exact Finset.notMem_empty x
  rw [mem_fracPts, not_lt] at hx
  exact (abs_eq zero_le_one).mp (le_antisymm (hf x) hx)

/-- `Σ_x f x = 0` for balanced `f`. -/
theorem sum_eq_zero_of_E_eq_zero {f : (ι → Bool) → ℝ} (hbal : E f = 0) : ∑ x, f x = 0 := by
  unfold E at hbal
  rcases div_eq_zero_iff.mp hbal with h | h
  · exact h
  · exact absurd h (by positivity)

/-- Parity: a balanced bounded function on a nonempty cube cannot have exactly one fractional point. -/
theorem card_fracPts_ne_one [Nonempty ι] {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) :
    (fracPts f).card ≠ 1 := by
  intro h1
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp h1
  have hx0f : |f x0| < 1 := mem_fracPts.mp (by rw [hx0]; exact Finset.mem_singleton_self x0)
  have hpm : ∀ z, z ≠ x0 → f z = 1 ∨ f z = -1 := by
    intro z hz
    have hz' : z ∉ fracPts f := by rw [hx0]; simpa using hz
    rw [mem_fracPts, not_lt] at hz'
    exact (abs_eq zero_le_one).mp (le_antisymm (hf z) hz')
  have hsum := sum_eq_zero_of_E_eq_zero hbal
  set s := (Finset.univ : Finset (ι → Bool)).erase x0 with hs_def
  -- every value off `x₀` is `2 [f z = 1] - 1`
  have hrest : ∑ z ∈ s, f z = ∑ z ∈ s, (2 * (if f z = 1 then (1 : ℝ) else 0) - 1) := by
    apply Finset.sum_congr rfl
    intro z hz
    rcases hpm z (Finset.ne_of_mem_erase hz) with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hrest
  have hcard : (s.card : ℝ) + 1 = 2 ^ Fintype.card ι := by
    have := Finset.card_erase_add_one (Finset.mem_univ x0) (s := (Finset.univ : Finset (ι → Bool)))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at this
    rw [hs_def]
    exact_mod_cast this
  have htot := Finset.add_sum_erase (Finset.univ : Finset (ι → Bool)) f (Finset.mem_univ x0)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  rw [hm, pow_succ] at hcard
  set c := (s.filter (fun z => f z = 1)).card
  -- `f x₀ = 2^{m+1} - 1 - 2c` is an odd integer
  have key : f x0 = 2 * 2 ^ m - 1 - 2 * (c : ℝ) := by linarith
  rcases Nat.lt_or_ge c (2 ^ m) with hc | hc
  · have : (c : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hc
    have := (abs_lt.mp hx0f).2
    linarith
  · have : (2 : ℝ) ^ m ≤ c := by exact_mod_cast hc
    have := (abs_lt.mp hx0f).1
    linarith

/-! ### The perturbation `f + t (1_x - 1_y)` -/

/-- The perturbation `f + t (1_x - 1_y)`. -/
noncomputable def pert (f : (ι → Bool) → ℝ) (x y : ι → Bool) (t : ℝ) (z : ι → Bool) : ℝ :=
  f z + t * ((if z = x then 1 else 0) - (if z = y then 1 else 0))

omit [DecidableEq ι] in
theorem pert_x {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : x ≠ y) (t : ℝ) :
    pert f x y t x = f x + t := by
  simp [pert, hxy]

omit [DecidableEq ι] in
theorem pert_y {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : x ≠ y) (t : ℝ) :
    pert f x y t y = f y - t := by
  simp [pert, hxy.symm]
  ring

omit [DecidableEq ι] in
theorem pert_of_ne {f : (ι → Bool) → ℝ} {x y z : ι → Bool} (hzx : z ≠ x) (hzy : z ≠ y) (t : ℝ) :
    pert f x y t z = f z := by
  simp [pert, hzx, hzy]

theorem E_pert (f : (ι → Bool) → ℝ) (x y : ι → Bool) (t : ℝ) : E (pert f x y t) = E f := by
  unfold E pert
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

omit [DecidableEq ι] in
theorem isBounded_pert {f : (ι → Bool) → ℝ} (hf : IsBounded f) {x y : ι → Bool} (hxy : x ≠ y) {t : ℝ}
    (hx : |f x + t| ≤ 1) (hy : |f y - t| ≤ 1) : IsBounded (pert f x y t) := by
  intro z
  by_cases hzx : z = x
  · subst hzx; rw [pert_x hxy]; exact hx
  by_cases hzy : z = y
  · subst hzy; rw [pert_y hxy]; exact hy
  rw [pert_of_ne hzx hzy]; exact hf z

theorem fracPts_pert_subset {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hx : x ∈ fracPts f)
    (hy : y ∈ fracPts f) (t : ℝ) : fracPts (pert f x y t) ⊆ fracPts f := by
  intro z hz
  by_cases hzx : z = x
  · rw [hzx]; exact hx
  by_cases hzy : z = y
  · rw [hzy]; exact hy
  rw [mem_fracPts, pert_of_ne hzx hzy] at hz
  exact mem_fracPts.mpr hz

theorem fracPts_pert_ssubset {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hx : x ∈ fracPts f)
    (hy : y ∈ fracPts f) {t : ℝ} (h : ¬ |pert f x y t x| < 1 ∨ ¬ |pert f x y t y| < 1) :
    fracPts (pert f x y t) ⊂ fracPts f := by
  rw [Finset.ssubset_iff_of_subset (fracPts_pert_subset hx hy t)]
  rcases h with h | h
  · exact ⟨x, hx, fun hm => h (mem_fracPts.mp hm)⟩
  · exact ⟨y, hy, fun hm => h (mem_fracPts.mp hm)⟩

/-- A balanced bounded function with at least two fractional points is a proper convex combination of two
distinct balanced bounded functions with fewer fractional points. -/
theorem exists_split {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0)
    (h2 : 1 < (fracPts f).card) :
    ∃ f₁ f₂ : (ι → Bool) → ℝ, IsBounded f₁ ∧ E f₁ = 0 ∧ fracPts f₁ ⊂ fracPts f ∧
      IsBounded f₂ ∧ E f₂ = 0 ∧ fracPts f₂ ⊂ fracPts f ∧ f₁ ≠ f₂ ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ ∀ z, f z = a * f₁ z + b * f₂ z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  have hfx := abs_lt.mp (mem_fracPts.mp hx)
  have hfy := abs_lt.mp (mem_fracPts.mp hy)
  set tp := min (1 - f x) (1 + f y) with htp
  set tm := max (-1 - f x) (f y - 1) with htm
  have htp0 : 0 < tp := lt_min (by linarith) (by linarith)
  have htm0 : tm < 0 := max_lt (by linarith) (by linarith)
  have htp1 : tp ≤ 1 - f x := min_le_left _ _
  have htp2 : tp ≤ 1 + f y := min_le_right _ _
  have htm1 : -1 - f x ≤ tm := le_max_left _ _
  have htm2 : f y - 1 ≤ tm := le_max_right _ _
  refine ⟨pert f x y tm, pert f x y tp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isBounded_pert hf hxy (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [E_pert]; exact hbal
  · apply fracPts_pert_ssubset hx hy
    rw [pert_x hxy, pert_y hxy]
    rcases max_choice (-1 - f x) (f y - 1) with h | h
    · left; rw [← htm] at h; rw [h, show f x + (-1 - f x) = -1 by ring]; norm_num
    · right; rw [← htm] at h; rw [h, show f y - (f y - 1) = 1 by ring]; norm_num
  · exact isBounded_pert hf hxy (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [E_pert]; exact hbal
  · apply fracPts_pert_ssubset hx hy
    rw [pert_x hxy, pert_y hxy]
    rcases min_choice (1 - f x) (1 + f y) with h | h
    · left; rw [← htp] at h; rw [h, show f x + (1 - f x) = 1 by ring]; norm_num
    · right; rw [← htp] at h; rw [h, show f y - (1 + f y) = -1 by ring]; norm_num
  · intro heq
    have := congrFun heq x
    rw [pert_x hxy, pert_x hxy] at this
    linarith
  · have hd : 0 < tp - tm := by linarith
    refine ⟨tp / (tp - tm), -tm / (tp - tm), div_pos htp0 hd, div_pos (by linarith) hd, ?_, ?_⟩
    · field_simp
      ring
    · intro z
      have hab : tp / (tp - tm) + -tm / (tp - tm) = 1 := by field_simp; ring
      have hab0 : tp / (tp - tm) * tm + -tm / (tp - tm) * tp = 0 := by field_simp; ring
      simp only [pert]
      linear_combination (-f z) * hab -
        ((if z = x then (1 : ℝ) else 0) - (if z = y then (1 : ℝ) else 0)) * hab0

/-! ### Concavity of `g ↦ E D(T_ρ g)` on bounded functions -/

theorem T_comb (ρ : ℝ) (f₁ f₂ : (ι → Bool) → ℝ) (a b : ℝ) (x : ι → Bool) :
    T ρ (fun y => a * f₁ y + b * f₂ y) x = a * T ρ f₁ x + b * T ρ f₂ x := by
  rw [T_add, T_smul, T_smul]

theorem E_D_comb {ρ : ℝ} (hρ : |ρ| ≤ 1) {f₁ f₂ : (ι → Bool) → ℝ} (h₁ : IsBounded f₁)
    (h₂ : IsBounded f₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) ≤
      E (fun x => Spec.D (T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  rw [← E_smul, ← E_smul, ← E_add]
  apply E_mono
  intro x
  rw [T_comb]
  have hx1 : T ρ f₁ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_T_le_one hρ h₁ x)
  have hx2 : T ρ f₂ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_T_le_one hρ h₂ x)
  simpa only [smul_eq_mul] using D_strictConcaveOn.concaveOn.2 hx1 hx2 ha hb hab

theorem E_D_comb_strict {ρ : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0) {f₁ f₂ : (ι → Bool) → ℝ}
    (h₁ : IsBounded f₁) (h₂ : IsBounded f₂) (hne : f₁ ≠ f₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) <
      E (fun x => Spec.D (T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, T ρ f₁ x ≠ T ρ f₂ x := by
    by_contra h
    exact hne (T_injective hρ0 fun x => not_not.mp (not_exists.mp h x))
  have hI : ∀ g : (ι → Bool) → ℝ, IsBounded g → ∀ x, T ρ g x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun g hg x => abs_le.mp (abs_T_le_one hρ hg x)
  rw [← E_smul, ← E_smul, ← E_add]
  refine E_lt_of_le_of_lt (fun x => ?_) x₀ ?_
  · rw [T_comb]
    simpa only [smul_eq_mul] using
      D_strictConcaveOn.concaveOn.2 (hI f₁ h₁ x) (hI f₂ h₂ x) ha.le hb.le hab
  · rw [T_comb]
    simpa only [smul_eq_mul] using D_strictConcaveOn.2 (hI f₁ h₁ x₀) (hI f₂ h₂ x₀) hx₀ ha hb hab

/-! ### Induction on the number of fractional points -/

theorem ineq_aux [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g x))) :
    ∀ n : ℕ, ∀ f : (ι → Bool) → ℝ, IsBounded f → E f = 0 → (fracPts f).card ≤ n →
      Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) := by
  intro n
  induction n with
  | zero =>
    intro f hf hbal hn
    exact hBool f (isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp (Nat.le_zero.mp hn))) hbal
  | succ n ih =>
    intro f hf hbal hn
    by_cases h1 : (fracPts f).card ≤ 1
    · have h0 : (fracPts f).card = 0 := by
        have := card_fracPts_ne_one hf hbal
        omega
      exact hBool f (isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp h0)) hbal
    · replace h1 : 1 < (fracPts f).card := not_le.mp h1
      obtain ⟨f₁, f₂, hf₁, hb₁, hs₁, hf₂, hb₂, hs₂, -, a, b, ha, hb, hab, hcomb⟩ :=
        exists_split hf hbal h1
      have e₁ := ih f₁ hf₁ hb₁ (by have := Finset.card_lt_card hs₁; omega)
      have e₂ := ih f₂ hf₂ hb₂ (by have := Finset.card_lt_card hs₂; omega)
      have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
      rw [hfeq]
      calc Spec.D |ρ| = a * Spec.D |ρ| + b * Spec.D |ρ| := by rw [← add_mul, hab, one_mul]
        _ ≤ a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) :=
          add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
        _ ≤ _ := E_D_comb hρ hf₁ hf₂ ha.le hb.le hab

end Hull

/-- (C) Lemma `hull`, inequality: a lower bound `D(|ρ|)` for all balanced Boolean inputs extends to balanced
bounded inputs (nonempty index type, `|ρ| ≤ 1`). -/
theorem hull_ineq [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g x)))
    {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) :=
  Hull.ineq_aux hρ hBool _ f hf hbal le_rfl

/-- (C) Lemma `hull`, strictness: for `ρ ≠ 0`, a non-Boolean balanced bounded input is strictly above the
bound. -/
theorem hull_strict [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g x)))
    {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) (hnb : ¬ IsBoolean f) :
    Spec.D |ρ| < E (fun x => Spec.D (T ρ f x)) := by
  have h1 : 1 < (Hull.fracPts f).card := by
    have hne : (Hull.fracPts f).card ≠ 0 := fun h0 =>
      hnb (Hull.isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp h0))
    have := Hull.card_fracPts_ne_one hf hbal
    omega
  obtain ⟨f₁, f₂, hf₁, hb₁, -, hf₂, hb₂, -, hne, a, b, ha, hb, hab, hcomb⟩ :=
    Hull.exists_split hf hbal h1
  have e₁ := hull_ineq hρ hBool hf₁ hb₁
  have e₂ := hull_ineq hρ hBool hf₂ hb₂
  have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
  rw [hfeq]
  calc Spec.D |ρ| = a * Spec.D |ρ| + b * Spec.D |ρ| := by rw [← add_mul, hab, one_mul]
    _ ≤ a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) :=
      add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
    _ < _ := Hull.E_D_comb_strict hρ hρ0 hf₁ hf₂ hne ha hb hab

end QStab

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Cert.Check2Eval`: Check 2 Pure-Core Verifier (Theorem 5.1 Two-Point Inequality)

Pure Lean 4 core (`YuHalf.Cert.KernelEval` only — zero Mathlib imports).
Implements the exact region-by-region domain partition and positivity evaluators for Check 2
across all 19 bands (`refs/adel_090_1_gm/cert_yu_gm_arb.py`, lines 766–1460):
* **Region 1 (`checkReg1`)**: Corner `0 ≤ p₀ ≤ p₁ ≤ 1/256`.
* **Region 2 (`checkReg2Leaf`)**: Polar quadrant `63/64 ≤ p₀ ≤ p₁ ≤ 1` (`r ∈ [0, 1]`, `t₀ ∈ [0, 1/8]`).
* **Region 3a/3b (`checkReg3aSmoothLeaf`, `checkReg3aQuadLeaf`, `checkReg3bQuadLeaf`)**:
  Top-left strip `p₀ ∈ [0, 1/2]`, `p₁ ∈ [255/256, 1]`.
* **Region 3c (`checkReg3cLeaf`)**: Top-right strip `p₀ ∈ [1/2, 63/64]`, `p₁ ∈ [255/256, 1]`.
* **Region 4a (`checkReg4aLeaf`)**: `(m, z)` zero-division-by-`z` diagonal strip (5 root boxes).
* **Region 4b (`checkReg4bLeaf`)**: Strictly off-diagonal compact body (3 root boxes).
-/

namespace YuHalf.Cert.Check2Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval

/-- Algebraic binary witness tree for 3D box `[a0, b0] × [a1, b1] × [a2, b2]`:
* `lf tag`: verify leaf box with method tag `0..3`
* `spX l r`: bisect coordinate 0 at `B.midPt a0 b0`
* `spY l r`: bisect coordinate 1 at `B.midPt a1 b1`
* `spZ l r`: bisect coordinate 2 at `B.midPt a2 b2`. -/
inductive C2Tree where
  | lf  : Nat → C2Tree
  | spX : C2Tree → C2Tree → C2Tree
  | spY : C2Tree → C2Tree → C2Tree
  | spZ : C2Tree → C2Tree → C2Tree
  deriving Repr, DecidableEq

/-- Replay a `C2Tree` over `[a0, b0] × [a1, b1] × [a2, b2]` with lambda-free `band` short-circuiting. -/
def evalC2Tree (leafFn : B → B → B → B → B → B → Nat → Bool)
    (a0 b0 a1 b1 a2 b2 : B) : C2Tree → Bool
  | .lf tag => leafFn a0 b0 a1 b1 a2 b2 tag
  | .spX l r =>
    let m0 := B.midPt a0 b0
    band (evalC2Tree leafFn a0 m0 a1 b1 a2 b2 l) (evalC2Tree leafFn m0 b0 a1 b1 a2 b2 r)
  | .spY l r =>
    let m1 := B.midPt a1 b1
    band (evalC2Tree leafFn a0 b0 a1 m1 a2 b2 l) (evalC2Tree leafFn a0 b0 m1 b1 a2 b2 r)
  | .spZ l r =>
    let m2 := B.midPt a2 b2
    band (evalC2Tree leafFn a0 b0 a1 b1 a2 m2 l) (evalC2Tree leafFn a0 b0 a1 b1 m2 b2 r)

/-- Compositional `Prop` certificate that `[a0, b0] × [a1, b1] × [a2, b2]` is covered by `leafFn`-verified leaves.
Allows large trees to be split into small (`≤ 128`-leaf) `decide +kernel` subtree lemmas with zero `.olean` data bloat! -/
inductive C2Cover (leafFn : B → B → B → B → B → B → Nat → Bool) :
    B → B → B → B → B → B → Prop where
  | tree {a0 b0 a1 b1 a2 b2 : B} (t : C2Tree)
      (h : evalC2Tree leafFn a0 b0 a1 b1 a2 b2 t = true) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2
  | spX {a0 b0 a1 b1 a2 b2 : B}
      (hL : C2Cover leafFn a0 (B.midPt a0 b0) a1 b1 a2 b2)
      (hR : C2Cover leafFn (B.midPt a0 b0) b0 a1 b1 a2 b2) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2
  | spY {a0 b0 a1 b1 a2 b2 : B}
      (hL : C2Cover leafFn a0 b0 a1 (B.midPt a1 b1) a2 b2)
      (hR : C2Cover leafFn a0 b0 (B.midPt a1 b1) b1 a2 b2) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2
  | spZ {a0 b0 a1 b1 a2 b2 : B}
      (hL : C2Cover leafFn a0 b0 a1 b1 a2 (B.midPt a2 b2))
      (hR : C2Cover leafFn a0 b0 a1 b1 (B.midPt a2 b2) b2) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2

/-! ## Global Check 2 Domain Constants & Precomputed Corner Enclosures -/

def delta0   : B := B.ofRat 1 256
def t1Corner : B := B.ofRat 1 16
def delta1   : B := B.ofRat 1 256
def pQuad    : B := B.ofRat 63 64
def tQuad    : B := B.ofRat 1 8
def pMid     : B := B.half

def cD0      : CornerConsts := precomputeCornerConsts t1Corner 8
def cT0Small : CornerConsts := precomputeCornerConsts (B.ofRat 1 64) 4
def cHalf    : CornerConsts :=
  precomputeCornerConsts (B.add (B.div B.one (B.sqrt B.two)) (B.ofRat 1 1000)).upperBall 16

/-- Pre-evaluated `CornerConsts` literals (verified equal to `cD0`, `cT0Small`, `cHalf` by `decide +kernel`),
preventing Lean's kernel WHNF from re-running 4–16 Taylor jet loops at every leaf! -/
def fastCD0 : CornerConsts :=
  { w0Lo   := ⟨6277101735386680763835789423340518148329505747590628870104, 8047090806471791980454942486, true⟩
    w0Hi   := ⟨6277101735386680763835789423419519805267240171711761990994, 7997364242541342444269814885, true⟩
    phi1Hi := ⟨6277101735386680763835789423638884367336078646346606571090, 7960991468612570037706097499, true⟩
    psiHi  := ⟨6277101735386680763835789423496411446332406975166102449538, 3982905399907132432498857120, true⟩
    cgHi   := ⟨6277101735386680763835789423300240147241167840978619198840, 290058921371855868885876931, true⟩
    cqLo   := ⟨6277101735386680763835789423276960069186240575374705020182, 898904287716508090025823773, true⟩ }

def fastCT0Small : CornerConsts :=
  { w0Lo   := ⟨6277101735386680763835789423401807012171354781239633422562, 3974823983966269031075859601, true⟩
    w0Hi   := ⟨6277101735386680763835789423423254754843880516353631442945, 3964068516587640796346638969, true⟩
    phi1Hi := ⟨6277101735386680763835789423642662832585969433660253153665, 3977402193099124179780095808, true⟩
    psiHi  := ⟨6277101735386680763835789423498304282546114305501969583997, 1996777943308950555319713980, true⟩
    cgHi   := ⟨6277101735386680763835789423300379985106788948656545545889, 143938557624946442636561086, true⟩
    cqLo   := ⟨6277101735386680763835789423284075493594191669641694783435, 431895202340009284074680980, true⟩ }

def fastCHalf : CornerConsts :=
  { w0Lo   := ⟨6277101735386680763835789423262979866857185312606805617654, 48744271970248565561123068280, true⟩
    w0Hi   := ⟨6277101735386680763835789423396154284609413838975873096924, 56090995757680452136471735832, true⟩
    phi1Hi := ⟨6277101735386680763835789423606824295499155430053347671556, 45586836747568473318659599109, true⟩
    psiHi  := ⟨6277101735386680763835789423480269511740360279186710739205, 22092851013437888622253876069, true⟩
    cgHi   := ⟨6277101735386680763835789423299023467573870453388238511646, 1762210601860887063514894398, true⟩
    cqLo   := ⟨6277101735386680763835789423253226358489085161559326984922, 15585319917564671725334272517, true⟩ }

theorem fastCD0_eq      : fastCD0 = cD0           := by decide +kernel
theorem fastCT0Small_eq : fastCT0Small = cT0Small := by decide +kernel
theorem fastCHalf_eq    : fastCHalf = cHalf       := by decide +kernel

/-! ## Region 1: Corner `0 ≤ p₀ ≤ p₁ ≤ 1/256` -/

def checkReg1 (al mu : B) : Bool :=
  let num := B.mul (B.mul (B.mul B.two fastCD0.w0Lo) (B.mul al (B.sq cL)))
               (B.sub fourL (B.mul t1Corner fastCD0.psiHi))
  let lb00 := B.div (B.div num (B.sq fastCD0.phi1Hi)) t1Corner
  B.lt mu lb00

/-! ## Region 2: Polar Quadrant `63/64 ≤ p₀ ≤ p₁ ≤ 1` (`r ∈ [0, 1]`, `t₀ ∈ [0, 1/8]`) -/

def checkReg2Leaf (al mu lam c11Amgm r0 r1 t0a t0b dlS dhS : B) (tag : Nat) : Bool :=
  let kloS := KOdeArb dlS
  if tag == 0 || tag == 1 then
    if B.le t0b (B.ofRat 1 64) then
      let r := B.hull r0 r1
      let t0 := B.hull t0a t0b
      let kd := KdRArb r dhS
      let onePlusR := B.add B.one r
      let oneMinusR := B.sub B.one r
      let oneMinusR2 := B.sub B.one (B.sq r)
      let lamBRaw :=
        if B.exactEq dlS B.zero then B.zero
        else
          B.sub
            (B.mul (B.mul (B.mul lam dlS) (B.sub B.one dlS))
              (B.mul (B.sq oneMinusR2) kd))
            (B.div
              (B.mul (B.mul (B.mul lam fastCT0Small.w0Hi) (B.mul dhS (B.sq t0)))
                (B.mul onePlusR (B.sq oneMinusR)))
              B.four)
      let lamB := if B.nonneg lamBRaw then lamBRaw else B.zero
      let shFac := B.sub B.one (B.mul (B.mul (B.div fastCT0Small.cqLo B.two) t0) onePlusR)
      let dFac1 := B.sub (B.mul (B.mul B.four (B.sq onePlusR)) kd)
        (B.div (B.mul (B.mul fastCT0Small.w0Hi (B.sq t0)) onePlusR) (B.sub B.one dhS))
      let alLin := B.add (B.mul al r) (B.sub B.one al)
      let cgFac := B.sub B.one (B.mul fastCT0Small.cgHi t0)
      if tag == 0 then
        let sFac1 := B.add (B.mul alLin cgFac) lamB
        let lb := B.div (B.mul (B.mul kloS (B.sq cL)) (B.mul dFac1 sFac1)) (B.sq shFac)
        band (B.pos shFac) (band (B.nonneg dFac1) (B.lt mu lb))
      else
        if B.pos r0 then
          let qHi := B.div (B.mul (B.mul dhS (B.sub B.one dhS))
            (B.sq (B.sub B.one (B.sq r0)))) (B.sq r0)
          let sq1q := B.sqrt (B.add B.one qHi)
          let f1 := B.div (B.add B.one sq1q) B.two
          let f2 := B.div (B.add B.one (B.sqrt (B.add B.one (B.div (B.sub sq1q B.one) B.two)))) B.two
          let prodLo := B.div B.one (B.mul f1 f2)
          let remD := B.div (B.mul (B.mul (B.mul fastCT0Small.w0Hi (B.sq t0)) onePlusR) alLin)
            (B.sub B.one dhS)
          let num2 := B.add (B.sub (B.mul (B.mul prodLo c11Amgm) cgFac) remD) (B.mul dFac1 lamB)
          let lb2 := B.div (B.mul (B.mul kloS (B.sq cL)) num2) (B.sq shFac)
          band (B.pos shFac) (band (B.nonneg dFac1) (B.lt mu lb2))
        else
          false
    else
      false
  else if tag == 2 then
    if band (B.pos t0a) (B.le t0b tQuad) then
      let r := B.hull r0 r1
      let kd := KdRArb r dhS
      let p0Iv := B.hull (B.sub B.one (B.sq t0b)) (B.sub B.one (B.sq t0a))
      let p1Iv := B.hull (B.sub B.one (B.sq (B.mul r1 t0b))) (B.sub B.one (B.sq (B.mul r0 t0a)))
      let kdPq := KdAbArb p0Iv p1Iv dhS
      let twIv := B.hull (B.mul r0 t0a) t0b
      let (pj0, pj1, pj2) := psiJet twIv
      let w0w := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twIv) pj1))
        (B.mul (B.sq twIv) pj2)) B.four
      let w0wHi := w0w.upperBall
      let rem1 := (B.div (B.mul w0wHi (B.sq t0b))
        (B.mul (B.sub B.one dhS) (B.add B.one r0))).upperBall
      let remUse :=
        if B.pos r0 then
          B.min rem1 (B.div (B.mul (B.mul t0b (B.sq t0b)) w0wHi)
            (B.mul B.two (B.mul r0 t0a))).upperBall
        else
          rem1
      let t0a3 := B.mul t0a (B.sq t0a)
      let dPol := B.sub (B.add (B.mul B.four kd.lowerBall) (B.mul (B.mul B.four t0a3) kdPq.lowerBall)) remUse
      if B.pos dPol then
        let gRtLo := (gtildeVal (B.mul r1 t0b)).lowerBall
        let gTLo := (gtildeVal t0b).lowerBall
        let sPol := B.add (B.mul (B.mul al r0) gRtLo) (B.mul (B.sub B.one al) gTLo)
        let lamPol :=
          if B.exactEq dlS B.zero then B.zero
          else
            B.mul (B.mul (B.mul lam dlS) (B.sub B.one dlS))
              (B.mul (B.sq (B.sub B.one (B.sq r1))) dPol)
        let denSqrt := B.add (B.sqrt (B.sub B.one (B.sq t0a)))
          (B.sqrt (B.sub B.one (B.sq (B.mul r0 t0a))))
        let shPolHi := B.add
          (B.sub (B.div B.one (B.mul cL (B.add B.one r0))) (B.div t0a (B.mul cL denSqrt)))
          (B.mul t0b (B.sub B.one (B.div (GDerivPt (B.sq t0b)).lowerBall fourL)))
        let lbB := B.div (B.mul (B.mul (B.div kloS B.four) dPol) (B.add sPol lamPol)) (B.sq shPolHi)
        band (B.pos shPolHi) (B.lt mu lbB)
      else
        false
    else
      false
  else
    false

/-! ## Region 3a Smooth (`d_lo ≥ 0.005`): Centered Form on `(s₀, s_v, d)` -/

def checkReg3aSmoothLeaf (al mu lam s0a s0b sva svb da db : B) (_tag : Nat) : Bool :=
  let s0Lo := s0a.lowerBall
  let s0Hi := s0b.upperBall
  let svLo := sva.lowerBall
  let svHi := svb.upperBall
  let daLo := da.lowerBall
  let dbHi := db.upperBall
  let s0m := B.midPt s0Lo s0Hi
  let svm := B.midPt svLo svHi
  let dm  := B.midPt daLo dbHi
  let hs0 := B.max (B.sub s0Hi s0m).upperBall (B.sub s0m s0Lo).upperBall
  let hsv := B.max (B.sub svHi svm).upperBall (B.sub svm svLo).upperBall
  let hd  := B.max (B.sub dbHi dm).upperBall (B.sub dm daLo).upperBall
  let p0m := B.sq s0m
  let p1m := B.sub B.one (B.sq svm)
  let zm  := B.sub p1m p0m
  let g0m := GArb p0m
  let g1m := GArb p1m
  let dmVal := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dm zm)))
    (GArb (B.sub p1m (B.mul dm zm)))) g0m) g1m) B.two
  let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
  let shm := B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))
  let sm  := sArb dm
  let pmVal := B.sub (B.mul dmVal (B.add spm (B.mul lam dmVal)))
    (B.mul mu (B.mul (B.sq sm) (B.sq shm)))
  let p0a := (B.sq s0Lo).lowerBall
  let p0b := (B.sq s0Hi).upperBall
  let va  := (B.sq svLo).lowerBall
  let vb  := (B.sq svHi).upperBall
  let p1a := (B.sub B.one vb).lowerBall
  let p1b := (B.sub B.one va).upperBall
  let zLoPt := B.sub p1a p0b
  let zHiPt := B.sub p1b p0a
  let dLoVal := (B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul daLo zLoPt)))
    (GArb (B.sub p1a (B.mul daLo zLoPt)))) (GArb p0b)) (GArb p1a)) B.two).lowerBall
  let dHiVal := (B.div (B.sub (B.sub (B.add (GArb (B.add p0a (B.mul dbHi zHiPt)))
    (GArb (B.sub p1b (B.mul dbHi zHiPt)))) (GArb p0a)) (GArb p1b)) B.two).upperBall
  if band (B.pos pmVal) (band (B.pos dLoVal) (B.lt p0b p1a)) then
    let s0Iv := B.hull s0Lo s0Hi
    let svIv := B.hull svLo svHi
    let dIv  := B.hull daLo dbHi
    let dBigIv := B.hull dLoVal dHiVal
    let pdLo := (B.add (B.mul (B.sub B.one daLo) p0a) (B.mul daLo p1a)).lowerBall
    let pdHi := (B.add (B.mul (B.sub B.one dbHi) p0b) (B.mul dbHi p1b)).upperBall
    let p1dLo := (B.add (B.mul dbHi p0a) (B.mul (B.sub B.one dbHi) p1a)).lowerBall
    let p1dHi := (B.add (B.mul daLo p0b) (B.mul (B.sub B.one daLo) p1b)).upperBall
    if band (B.pos pdLo) (B.lt p1dHi B.one) then
      let gpPd  := GDerivSafe pdLo pdHi
      let gpP1d := GDerivSafe p1dLo p1dHi
      let gp0   := GDerivSafe p0a p0b
      let gpv   := GDerivSafe va vb
      let dg0Ds0 := B.mul (B.mul B.two s0Iv) gp0
      let dg1Dsv := B.sub (B.mul B.four (B.sub B.one (B.div svIv (B.sqrt (B.sub B.one (B.sq svIv))))))
        (B.mul (B.mul B.two svIv) gpv)
      let dDDs0 := B.mul s0Iv (B.sub (B.add (B.mul (B.sub B.one dIv) gpPd) (B.mul dIv gpP1d)) gp0)
      let dDDsv := B.sub (B.mul (B.neg svIv) (B.add (B.mul dIv gpPd) (B.mul (B.sub B.one dIv) gpP1d)))
        (B.div dg1Dsv B.two)
      let zIv := B.hull zLoPt zHiPt
      let dDDd := B.div (B.mul zIv (B.sub gpPd gpP1d)) B.two
      let dSpDs0 := B.mul (B.sub B.one al) dg0Ds0
      let dSpDsv := B.mul al dg1Dsv
      let dshDs0 := B.mul (B.mul (B.neg B.two) s0Iv) (B.sub B.one (B.div gp0 fourL))
      let dshDsv := B.sub (B.mul (B.neg B.two) svIv) (B.div dg1Dsv fourL)
      let g0Iv := GValEncl p0a p0b
      let g1Iv := GValEncl p1a p1b
      let spIv := B.add (B.mul al g1Iv) (B.mul (B.sub B.one al) g0Iv)
      let shIv := shEnclNonneg p0a p0b p1a p1b
      let sIv  := B.hull (sArb daLo).lowerBall (sArb dbHi).upperBall
      let sPrimeIv := B.sub (B.div B.one (B.sqrt dIv)) (B.div B.one (B.sqrt (B.sub B.one dIv)))
      let dtFac := B.add spIv (B.mul (B.mul B.two lam) dBigIv)
      let twoMuS2Sh := B.mul (B.mul B.two mu) (B.mul (B.sq sIv) shIv)
      let dPDs0 := B.sub (B.add (B.mul dtFac dDDs0) (B.mul dBigIv dSpDs0)) (B.mul twoMuS2Sh dshDs0)
      let dPDsv := B.sub (B.add (B.mul dtFac dDDsv) (B.mul dBigIv dSpDsv)) (B.mul twoMuS2Sh dshDsv)
      let dPDd  := B.sub (B.mul dtFac dDDd)
        (B.mul (B.mul B.two mu) (B.mul (B.mul sIv sPrimeIv) (B.sq shIv)))
      let rad := B.add (B.mul dPDs0.absMax hs0) (B.add (B.mul dPDsv.absMax hsv) (B.mul dPDd.absMax hd))
      let pLo := B.sub pmVal.lowerBall rad
      B.pos pLo
    else
      false
  else
    false

/-! ## Region 3a/3b Quad (`d_lo < 0.005`): Quadratic Enclosures in `√d` and `√(1 - p₁)` -/

def checkReg3aQuadLeaf (al mu lam p0a p0b ta tb dlS dhS : B) (tag : Nat) : Bool :=
  if tag == 0 then
    B.lt delta1 (B.mul ta dlS)
  else if tag == 1 then
    let dhEff := if B.pos ta then (B.min dhS (B.div delta1 ta).upperBall).upperBall else dhS
    if B.lt dhEff dlS then
      true
    else
      let vLo := B.mul ta dlS
      let vHiRaw := B.mul tb dhEff
      let vHi := if B.lt delta1 vHiRaw then delta1 else vHiRaw
      if B.lt delta1 vLo then
        true
      else
        let p1Lo := B.sub B.one vHi
        let p1Hi := B.sub B.one vLo
        let zLo := B.sub p1Lo p0b
        let zHi := B.sub p1Hi p0a
        let sdLo := B.sqrtNonneg dlS
        let sdHi := B.sqrtNonneg dhEff
        let z0Lo := B.sub B.one p0b
        let aD := B.div (B.mul B.two z0Lo) (B.add (B.sqrt (B.add tb z0Lo)) (B.sqrtNonneg tb))
        let gpLo := (GDerivPt (B.add p0b (B.mul dhEff zHi))).lowerBall
        let cSqrtHi := (B.div B.four (B.add (B.sqrt p1Lo)
          (B.sqrt (B.sub p1Lo (B.mul dhEff zHi))))).upperBall
        let bD := B.add (B.mul (B.div zHi B.two) (B.sub (B.add fourL cSqrtHi) gpLo))
          (B.div (B.mul tb sdHi) (B.sqrt (B.add ta zLo)))
        let g0Lo := (GValEncl p0a p0b).lowerBall
        let g0OverSd := if band (B.pos g0Lo) (B.pos sdHi) then B.div g0Lo sdHi else B.zero
        let aS := B.add (B.mul (B.mul B.four al) (B.sqrtNonneg ta)) (B.mul (B.sub B.one al) g0OverSd)
        let bS := B.mul (B.mul B.four al) (B.mul fastCD0.cgHi ta)
        let aSh := B.sub B.one (B.sub p0a (B.div (GArb p0a) fourL))
        let bShRaw := B.mul (B.div (B.sqrtNonneg ta) cL)
          (B.sub B.one (B.mul fastCD0.cgHi (B.sqrtNonneg vHi)))
        let bSh := if B.nonneg bShRaw then bShRaw else B.zero
        let ds2Lo := dOverS2Arb dlS
        let okPos :=
          band (B.nonneg bD)
            (band (B.pos (B.sub aD (B.mul bD sdHi)))
              (band (B.nonneg (B.sub aS (B.mul bS sdHi)))
                (B.pos (B.sub aSh (B.mul bSh sdHi)))))
        let aT := B.add aS (B.mul lam aD)
        let bT := B.add bS (B.mul lam bD)
        let q0 := B.sub (B.mul ds2Lo (B.mul aD aT)) (B.mul mu (B.sq aSh))
        let q1 := B.add (B.neg (B.mul ds2Lo (B.add (B.mul aD bT) (B.mul bD aT))))
          (B.mul (B.mul B.two mu) (B.mul aSh bSh))
        let q2 := B.sub (B.mul ds2Lo (B.mul bD bT)) (B.mul mu (B.sq bSh))
        let pMin := quadMinInterval q0 q1 q2 sdLo sdHi
        band okPos (B.pos pMin)
  else
    false

def checkReg3bQuadLeaf (al mu p0a p0b va vb dLo dHi : B) (tag : Nat) : Bool :=
  if tag == 0 then
    B.lt vb (B.mul (B.ofInt 1024) dLo)
  else if tag == 1 then
    let sratHi := B.ofRat 1 1024
    let ds2Lo := dOverS2Arb dLo
    let p1Lo := B.sub B.one vb
    let p1Hi := B.sub B.one va
    let zHi := B.sub p1Hi p0a
    let svLo := B.sqrtNonneg va
    let svHi := B.sqrtNonneg vb
    let z0Lo := B.sub B.one p0b
    let aD := B.div (B.mul B.two z0Lo)
      (B.add (B.sqrt (B.add B.one (B.mul sratHi z0Lo))) B.one)
    let gpLo := (GDerivPt (B.add p0b (B.mul dHi zHi))).lowerBall
    let cSqrtHi := (B.div B.four (B.add (B.sqrt p1Lo)
      (B.sqrt (B.sub p1Lo (B.mul dHi zHi))))).upperBall
    let bD := B.add (B.mul (B.div zHi B.two) (B.sub (B.add fourL cSqrtHi) gpLo)) svHi
    let g0Lo := (GValEncl p0a p0b).lowerBall
    let g0OverSv := if band (B.pos g0Lo) (B.pos svHi) then B.div g0Lo svHi else B.zero
    let aS := B.add (B.mul B.four al) (B.mul (B.sub B.one al) g0OverSv)
    let bS := B.mul (B.mul B.four al) fastCD0.cgHi
    let aSh := B.sub B.one (B.sub p0a (B.div (GArb p0a) fourL))
    let bShRaw := B.mul (B.div B.one cL) (B.sub B.one (B.mul fastCD0.cgHi svHi))
    let bSh := if B.nonneg bShRaw then bShRaw else B.zero
    let okPos :=
      band (B.nonneg bD)
        (band (B.pos (B.sub aD (B.mul bD svHi)))
          (band (B.nonneg (B.sub aS (B.mul bS svHi)))
            (B.pos (B.sub aSh (B.mul bSh svHi)))))
    let q0 := B.sub (B.mul ds2Lo (B.mul aD aS)) (B.mul mu (B.sq aSh))
    let q1 := B.add (B.neg (B.mul ds2Lo (B.add (B.mul aD bS) (B.mul bD aS))))
      (B.mul (B.mul B.two mu) (B.mul aSh bSh))
    let q2 := B.sub (B.mul ds2Lo (B.mul bD bS)) (B.mul mu (B.sq bSh))
    let pMin := quadMinInterval q0 q1 q2 svLo svHi
    band okPos (B.pos pMin)
  else
    false

/-! ## Region 3c: Top-Right Strip `p₀ ∈ [1/2, 63/64]`, `p₁ ∈ [255/256, 1]` -/

def checkReg3cLeaf (al mu lam p0a p0b p1a p1b dlB dhB : B) (tag : Nat) : Bool :=
  if tag == 0 then
    if band (B.pos dlB) (B.lt p0b p1a) then
      let zPt := B.sub p1a p0b
      let dHiPt := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul dhB zPt)))
        (GArb (B.sub p1a (B.mul dhB zPt)))) (GArb p0b)) (GArb p1a)) B.two
      let dOverD := B.div dHiPt.lowerBall dhB
      let g0Lo := (GValEncl p0a p0b).lowerBall
      let g1Lo := (GValEncl p1a p1b).lowerBall
      let spLo := B.add (B.mul al g1Lo) (B.mul (B.sub B.one al) g0Lo)
      let dLoC := B.mul dlB dOverD
      let shHi := (shEnclNonneg p0a p0b p1a p1b).upperBall
      let lbDir := B.div (B.mul (B.mul (dOverS2Arb dlB) dOverD)
        (B.add spLo (B.mul lam dLoC))) (B.sq shHi)
      band (B.pos dOverD) (band (B.pos shHi) (B.lt mu lbDir))
    else
      false
  else if tag == 1 then
    if B.lt p0b p1a then
      let uLo := B.sub B.one p0b
      let uHi := B.sub B.one p0a
      let vLo := B.sub B.one p1b
      let vHi := B.sub B.one p1a
      let kdUv := KdAbArb (B.hull vLo vHi) (B.hull uLo uHi) dhB
      let kdPq := KdAbArb (B.hull p0a p0b) (B.hull p1a p1b) dhB
      let dOverDz2 := B.sub (B.add (B.mul B.four kdUv.lowerBall) (B.mul B.four kdPq.lowerBall))
        (B.div fastCHalf.w0Hi (B.mul (B.sub B.one dhB) (B.add (B.sqrtNonneg uLo) (B.sqrtNonneg vLo))))
      let g0Lo := (GValEncl p0a p0b).lowerBall
      let g1Lo := (GValEncl p1a p1b).lowerBall
      let spLo := B.add (B.mul al g1Lo) (B.mul (B.sub B.one al) g0Lo)
      let dLoC :=
        if B.exactEq dlB B.zero then B.zero
        else B.mul (B.mul dlB (B.sub B.one dlB)) (B.mul (B.sq (B.sub p1a p0b)) dOverDz2)
      let shZ1 := (B.div (shEnclNonneg p0a p0b p1a p1b).upperBall (B.sub p1a p0b)).upperBall
      let shZ2 := (B.add
        (B.sub (B.div B.one (B.mul cL (B.add (B.sqrtNonneg uLo) (B.sqrtNonneg vLo))))
               (B.div B.one (B.mul cL (B.add (B.sqrtNonneg p0b) (B.sqrtNonneg p1b)))))
        (B.sub B.one (B.div (GDerivPt uHi).lowerBall fourL))).upperBall
      let shZ := B.min shZ1 shZ2
      let lbK := B.div (B.mul (B.mul (B.div (KOdeArb dlB) B.four) dOverDz2)
        (B.add spLo (B.mul lam dLoC))) (B.sq shZ)
      band (B.pos dOverDz2) (band (B.pos shZ) (B.lt mu lbK))
    else
      false
  else
    false

/-! ## Region 4a: `(m, z)` Diagonal Strip -/

def checkReg4aLeaf (al mu ma mb za zb dlB dhB : B) (tag : Nat) : Bool :=
  let mm := B.midPt ma mb
  let zm := B.midPt za zb
  let hm := B.max (B.sub mb mm) (B.sub mm ma)
  let hz := B.max (B.sub zb zm) (B.sub zm za)
  let p0Lo := B.sub ma (B.div zb B.two)
  let p0Hi := B.sub mb (B.div za B.two)
  let p1Lo := B.add ma (B.div za B.two)
  let p1Hi := B.add mb (B.div zb B.two)
  let wIv  := B.hull p0Lo p1Hi
  if band (B.pos p0Lo) (band (B.lt p1Hi B.one) (band (B.pos zm) (B.pos dhB))) then
    if tag == 0 then
      let p0m := B.sub mm (B.div zm B.two)
      let p1m := B.add mm (B.div zm B.two)
      let g0m := GArb p0m
      let g1m := GArb p1m
      let fzm := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dhB zm)))
        (GArb (B.sub p1m (B.mul dhB zm)))) g0m) g1m) (B.mul (B.mul B.two dhB) (B.sq zm))
      let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
      let shzm := B.div (B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))) zm
      let ds2LoB := dOverS2Arb dlB
      let qm := B.sub (B.mul ds2LoB (B.mul fzm spm)) (B.mul mu (B.sq shzm))
      if B.pos qm then
        let tw := GTaylor4 wIv
        let gppIv := B.mul B.two tw.c2
        let g3Iv  := B.mul B.six tw.c3
        let g4Abs := (B.mul (B.ofInt 24) tw.c4).absMax
        let g3Abs := g3Iv.absMax
        let negGppHalf := B.div (B.neg gppIv) B.two
        let fzIv := B.hull (B.mul (B.sub B.one dhB) negGppHalf) negGppHalf
        let gpW  := GDerivSafe p0Lo p1Hi
        let shzIv := B.sub B.one (B.div gpW fourL)
        let spIv := B.add (B.mul al (GValEncl p1Lo p1Hi))
          (B.mul (B.sub B.one al) (GValEncl p0Lo p0Hi))
        let negG3Half := B.div (B.neg g3Iv) B.two
        let dFzDm := B.hull (B.mul (B.sub B.one dhB) negG3Half) negG3Half
        let dFzDzRad := B.mul (B.div zb (B.ofInt 24)) g4Abs
        let dFzDz := B.hull (B.neg dFzDzRad) dFzDzRad
        let dShzDm := B.div (B.neg gppIv) fourL
        let dShzDzRad := B.mul (B.div zb (B.mul (B.ofInt 48) cL)) g3Abs
        let dShzDz := B.hull (B.neg dShzDzRad) dShzDzRad
        let gp0 := GDerivSafe p0Lo p0Hi
        let gp1 := GDerivSafe p1Lo p1Hi
        let dSpDm := B.add (B.mul al gp1) (B.mul (B.sub B.one al) gp0)
        let dSpDz := B.div (B.sub (B.mul al gp1) (B.mul (B.sub B.one al) gp0)) B.two
        let dQDm := B.sub (B.mul ds2LoB (B.add (B.mul dFzDm spIv) (B.mul fzIv dSpDm)))
          (B.mul (B.mul B.two mu) (B.mul shzIv dShzDm))
        let dQDz := B.sub (B.mul ds2LoB (B.add (B.mul dFzDz spIv) (B.mul fzIv dSpDz)))
          (B.mul (B.mul B.two mu) (B.mul shzIv dShzDz))
        let rad := B.add (B.mul dQDm.absMax hm) (B.mul dQDz.absMax hz)
        B.pos (B.sub qm.lowerBall rad)
      else
        false
    else if tag == 1 then
      let m20 :=
        if B.le p1Hi (B.ofRat 1 16) then
          let twS := B.hull (B.sqrt p0Lo) (B.sqrt p1Hi)
          let (pj0, pj1, pj2) := psiJet twS
          let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
            (B.mul (B.sq twS) pj2)) B.four
          B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))
        else
          B.div (B.neg (GJet wIv).2.2).lowerBall B.two
      let sh0 := B.sub B.one (B.div (GDerivPt p1Hi).lowerBall fourL)
      let gWLo := (GValEncl p0Lo p1Hi).lowerBall
      let lb0 := B.div (B.mul (B.div (KOdeArb dlB) B.four) (B.mul m20 gWLo)) (B.sq sh0)
      band (B.pos m20) (band (B.pos sh0) (band (B.pos gWLo) (B.lt mu lb0)))
    else
      false
  else
    false

/-! ## Region 4b: Strictly Off-Diagonal Compact Body -/

def checkReg4bLeaf (al mu lam p0a p0b p1a p1b dlB dhB : B) (tag : Nat) : Bool :=
  if tag == 0 then
    B.le p1b p0a
  else if tag == 1 then
    let zMaxBox := B.sub p1b p0a
    let mMinBox := B.div (B.add p0a p1a) B.two
    let mMaxBox := B.div (B.add p0b p1b) B.two
    let inMid := band (B.le (B.ofRat 1 8) mMinBox)
      (band (B.le mMaxBox (B.ofRat 7 8)) (B.le zMaxBox (B.ofRat 1 16)))
    let inHi := band (B.le (B.ofRat 1 32) mMinBox)
      (band (B.le mMaxBox (B.ofRat 31 32)) (B.le zMaxBox (B.ofRat 1 128)))
    let inSm := band (B.le (B.ofRat 3 1024) mMinBox)
      (band (B.le mMaxBox (B.ofRat 1009 1024)) (B.le zMaxBox (B.ofRat 1 512)))
    bor inMid (bor inHi inSm)
  else if tag == 2 then
    if band (B.lt p0b p1a) (band (B.nonneg p0a) (band (B.le p1b B.one) (B.pos dhB))) then
      let zPt := B.sub p1a p0b
      let dHiPt := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul dhB zPt)))
        (GArb (B.sub p1a (B.mul dhB zPt)))) (GArb p0b)) (GArb p1a)) B.two
      let dOverD := B.div dHiPt.lowerBall dhB
      let g0Lo := (GValEncl p0a p0b).lowerBall
      let g1Lo := (GValEncl p1a p1b).lowerBall
      let spLo := B.add (B.mul al g1Lo) (B.mul (B.sub B.one al) g0Lo)
      let dLoVal := bsel (B.exactEq dlB B.zero) B.zero (B.mul dlB dOverD)
      let shHi := (shEnclNonneg p0a p0b p1a p1b).upperBall
      let lbOff := B.div (B.mul (B.mul (dOverS2Arb dlB) dOverD)
        (B.add spLo (B.mul lam dLoVal))) (B.sq shHi)
      band (B.pos dOverD) (band (B.pos shHi) (B.lt mu lbOff))
    else
      false
  else if tag == 3 then
    if band (B.lt p0b p1a) (band (B.pos p0a) (band (B.lt p1b B.one) (B.pos dhB))) then
      let p0m := B.midPt p0a p0b
      let p1m := B.midPt p1a p1b
      let h0 := B.max (B.sub p0b p0m) (B.sub p0m p0a)
      let h1 := B.max (B.sub p1b p1m) (B.sub p1m p1a)
      let zm := B.sub p1m p0m
      let g0m := GArb p0m
      let g1m := GArb p1m
      let fm := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dhB zm)))
        (GArb (B.sub p1m (B.mul dhB zm)))) g0m) g1m) (B.mul B.two dhB)
      let cLam := bsel (B.exactEq dlB B.zero) B.zero (B.mul lam dlB)
      let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
      let tm  := B.add spm (B.mul cLam fm)
      let shm := B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))
      let ds2LoB := dOverS2Arb dlB
      let pm := B.sub (B.mul ds2LoB (B.mul fm tm)) (B.mul mu (B.sq shm))
      if B.pos pm then
        let zPt := B.sub p1a p0b
        let dHiPt := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul dhB zPt)))
          (GArb (B.sub p1a (B.mul dhB zPt)))) (GArb p0b)) (GArb p1a)) B.two
        let dOverD := B.div dHiPt.lowerBall dhB
        let zHiB := B.sub p1b p0a
        let zIv  := B.hull zPt zHiB
        let fHi := B.div (B.sub (B.sub (B.add (GArb (B.add p0a (B.mul dhB zHiB)))
          (GArb (B.sub p1b (B.mul dhB zHiB)))) (GArb p0a)) (GArb p1b)) (B.mul B.two dhB)
        let fIv := B.hull dOverD fHi.upperBall
        let g0Iv := GValEncl p0a p0b
        let g1Iv := GValEncl p1a p1b
        let spIv := B.add (B.mul al g1Iv) (B.mul (B.sub B.one al) g0Iv)
        let shIv := shEnclNonneg p0a p0b p1a p1b
        let pdLo  := (B.add (B.mul (B.sub B.one dhB) p0a) (B.mul dhB p1a)).lowerBall
        let pdHi  := (B.add (B.mul (B.sub B.one dhB) p0b) (B.mul dhB p1b)).upperBall
        let p1dLo := (B.add (B.mul dhB p0a) (B.mul (B.sub B.one dhB) p1a)).lowerBall
        let p1dHi := (B.add (B.mul dhB p0b) (B.mul (B.sub B.one dhB) p1b)).upperBall
        let gpPd  := GDerivSafe pdLo pdHi
        let gpP1d := GDerivSafe p1dLo p1dHi
        let gp0   := GDerivSafe p0a p0b
        let gp1   := GDerivSafe p1a p1b
        let dF0Direct := B.div (B.sub (B.add (B.mul (B.sub B.one dhB) gpPd) (B.mul dhB gpP1d)) gp0)
          (B.mul B.two dhB)
        let dF1Direct := B.div (B.sub (B.add (B.mul dhB gpPd) (B.mul (B.sub B.one dhB) gpP1d)) gp1)
          (B.mul B.two dhB)
        let gpp0 := (GJet (B.hull p0a pdHi)).2.2
        let gpp1 := (GJet (B.hull p1dLo p1b)).2.2
        let dF0Mvt := B.div (B.sub (B.add (B.mul zIv gpp0) gpP1d) gpPd) B.two
        let dF1Mvt := B.div (B.sub (B.add (B.mul (B.neg zIv) gpp1) gpPd) gpP1d) B.two
        let dF0 := bsel (band dF0Mvt.ok (B.lt dF0Mvt.absMax dF0Direct.absMax)) dF0Mvt dF0Direct
        let dF1 := bsel (band dF1Mvt.ok (B.lt dF1Mvt.absMax dF1Direct.absMax)) dF1Mvt dF1Direct
        let ftFac := B.add spIv (B.mul (B.mul B.two cLam) fIv)
        let dP0 := B.add (B.mul ds2LoB (B.add (B.mul dF0 ftFac) (B.mul fIv (B.mul (B.sub B.one al) gp0))))
          (B.mul (B.mul B.two mu) (B.mul shIv (B.sub B.one (B.div gp0 fourL))))
        let dP1 := B.sub (B.mul ds2LoB (B.add (B.mul dF1 ftFac) (B.mul fIv (B.mul al gp1))))
          (B.mul (B.mul B.two mu) (B.mul shIv (B.sub B.one (B.div gp1 fourL))))
        let rad := B.add (B.mul dP0.absMax h0) (B.mul dP1.absMax h1)
        band (B.pos dOverD) (B.pos (B.sub pm.lowerBall rad))
      else
        false
    else
      false
  else
    false

/-! ## Master Band Witness Proposition (`C2BandHolds`) -/

/-- Complete compositional Check 2 certificate (`Prop`) across ALL `(p₀, p₁) ∈ [0, 1]²` (`p₀ < p₁`)
and `d ∈ [d_lo, d_hi]` for band `b`. -/
structure C2BandHolds (b : BandSpec) : Prop where
  ok1    : checkReg1 b.al.toB b.mu.toB = true
  reg2   : C2Cover
    (checkReg2Leaf b.al.toB b.mu.toB b.lam.toB
      (B.add B.one (B.mul B.two (B.sqrt (B.mul b.al.toB (B.sub B.one b.al.toB))))))
    B.zero B.one B.zero tQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg3ab :
    if decide (b.dLo.num * 1000 ≥ 5 * Int.ofNat b.dLo.den) then
      C2Cover (checkReg3aSmoothLeaf b.al.toB b.mu.toB b.lam.toB)
        B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall b.dHi.toB.upperBall
    else
      C2Cover (checkReg3aQuadLeaf b.al.toB b.mu.toB b.lam.toB)
        B.zero pMid B.zero (B.ofInt 1024) b.dLo.toB.lowerBall b.dHi.toB.upperBall ∧
      C2Cover (fun p0a p0b va vb _ _ tag =>
          checkReg3bQuadLeaf b.al.toB b.mu.toB p0a p0b va vb b.dLo.toB.lowerBall b.dHi.toB.upperBall tag)
        B.zero pMid B.zero delta1 b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg3c  : C2Cover (checkReg3cLeaf b.al.toB b.mu.toB b.lam.toB)
    pMid pQuad (B.sub B.one delta1) B.one b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a0 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 3 1024) (B.ofRat 1 32) B.zero (B.ofRat 1 512) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a1 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 1 32) (B.ofRat 1 8) B.zero (B.ofRat 1 128) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a2 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 1 8) (B.ofRat 7 8) B.zero (B.ofRat 1 16) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a3 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 7 8) (B.ofRat 31 32) B.zero (B.ofRat 1 128) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a4 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 31 32) (B.ofRat 1009 1024) B.zero (B.ofRat 1 512) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4b0 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
    B.zero delta0 delta0 (B.sub B.one delta1) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4b1 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
    delta0 pQuad pQuad (B.sub B.one delta1) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4b2 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
    delta0 pQuad delta0 pQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall

end YuHalf.Cert.Check2Eval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Kernel.Defs`: Real Asymmetric Kernel `G`, Corner Functions, and Evaluator Soundness

Defines the mathematical real functions from Section 3 of Adel's `[0.90, 1]` proof:
* Exact rational parameters `cL_real = 672/1000`, `cU_real = -174/1000`, `cV_real = 197/1000`.
* Symmetric excess kernel `b_kern p = 2 (√p + √(1 - p) - 1)` (`D(2p - 1) = 1 + b_kern p / 2`).
* Asymmetric kernel `G_kern p = b_kern p · (1 + (2p - 1) / (1 + b_kern p · λ(b_kern p)))`.
* Dictator normalization `s_real d = b_kern d`, `KOde_real d`, `dOverS2_real d`.
* Cancellation-free corner functions `psi_kern`, `phi1_kern`, `w0_kern`, `gtilde_kern`, `cg_kern`, `cq_kern`.
* Second-difference kernel `Kd_real`, shift `fSh_real`, and two-point functionals `D_twoPt`, `Spair_twoPt`, `sh_twoPt`.
* Soundness contracts connecting `YuHalf.Cert.KernelEval` to these real functions.
-/

namespace YuHalf.Kernel

open Classical
open YuHalf.Cert
open YuHalf.Cert.KernelEval

/-! ## Real Rational Parameters & Band Semantics -/

noncomputable def cL_real : ℝ := 672 / 1000
noncomputable def cU_real : ℝ := -174 / 1000
noncomputable def cV_real : ℝ := 197 / 1000

noncomputable def _root_.YuHalf.Cert.KernelEval.RatPair.toR (p : RatPair) : ℝ :=
  (p.num : ℝ) / (p.den : ℝ)

theorem Bmem_RatPair_toB (p : RatPair) : Bmem p.toB p.toR :=
  Bmem_ofRat p.num p.den

noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.dLoR (b : BandSpec) : ℝ := b.dLo.toR
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.dHiR (b : BandSpec) : ℝ := b.dHi.toR
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.alR  (b : BandSpec) : ℝ := b.al.toR
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.muR  (b : BandSpec) : ℝ := b.mu.toR
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.lamR (b : BandSpec) : ℝ := b.lam.toR

/-- Well-formedness of a band specification on `ℝ`. -/
structure _root_.YuHalf.Cert.KernelEval.BandSpec.Valid (b : BandSpec) : Prop where
  dLo_nonneg : 0 ≤ b.dLoR
  dLo_lt_dHi : b.dLoR < b.dHiR
  dHi_le_max : b.dHiR ≤ 1 / 20
  al_gt_half : 1 / 2 < b.alR
  al_lt_one  : b.alR < 1
  mu_pos     : 0 < b.muR
  mu_lt_lam  : b.muR < b.lamR

/-! ## Real Kernel & Auxiliary Functions -/

/-- `b(p) = 2 (√p + √(1 - p) - 1)` on `[0, 1]`. -/
noncomputable def b_kern (p : ℝ) : ℝ :=
  2 * (Real.sqrt p + Real.sqrt (1 - p) - 1)

/-- `λ(h) = L + U h + V h²`. -/
noncomputable def lam_poly (h : ℝ) : ℝ :=
  cL_real + cU_real * h + cV_real * h ^ 2

/-- Asymmetric rational-algebraic kernel `G(p) = h (1 + (2p - 1) / (1 + h λ(h)))` where `h = b(p)`. -/
noncomputable def G_kern (p : ℝ) : ℝ :=
  let h := b_kern p
  h * (1 + (2 * p - 1) / (1 + h * lam_poly h))

/-- Dictator normalization `s(d) = b(d) = 2 (√d + √(1 - d) - 1)` on `d ∈ [0, 1/2]`. -/
noncomputable def s_real (d : ℝ) : ℝ := b_kern d

/-- Scale-free ODE normalization `K_ode(d) = 4 d (1 - d) / s(d)²` for `d > 0`, extended by `1` at `d = 0`. -/
noncomputable def KOde_real (d : ℝ) : ℝ :=
  if d = 0 then 1
  else (1 - d) / (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2

/-- Ratio `d / s(d)²` extended continuously by `1/4` at `d = 0`. -/
noncomputable def dOverS2_real (d : ℝ) : ℝ :=
  1 / (4 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2)

/-- Cancellation-free corner function `ψ(t) = (4 L t² - G(t²)) / t³` on `t ∈ [0, 3/4]`. -/
noncomputable def psi_kern (t : ℝ) : ℝ :=
  let sq := Real.sqrt (1 - t ^ 2)
  let beta := 2 - 2 * t / (1 + sq)
  let h := t * beta
  let lam := cL_real + h * (cU_real + cV_real * h)
  (2 * cL_real * (2 + beta) / (1 + sq) - beta ^ 3 * (cU_real + cV_real * h)
    + 2 * beta * (2 * cL_real * lam - 1)) / (1 + h * lam)

noncomputable def phi1_kern (t : ℝ) : ℝ :=
  (3 * psi_kern t + t * deriv psi_kern t) / 2

noncomputable def w0_kern (t : ℝ) : ℝ :=
  (3 * psi_kern t + 5 * t * deriv psi_kern t + t ^ 2 * deriv (deriv psi_kern) t) / 4

/-- Cancellation-free `G̃(t) = G(1 - t²) / t` on `t ∈ [0, 3/4]`. -/
noncomputable def gtilde_kern (t : ℝ) : ℝ :=
  4 - 4 * t * (cL_real + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psi_kern t / 4)

noncomputable def cg_kern (t : ℝ) : ℝ :=
  cL_real + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psi_kern t / 4

noncomputable def cq_kern (t : ℝ) : ℝ :=
  1 / Real.sqrt (1 - t ^ 2) - t * phi1_kern t / 2

/-- Exact square-root second-difference kernel `K_d(a, b)`. -/
noncomputable def Kd_real (d a b : ℝ) : ℝ :=
  let m := a * b + d * (1 - d) * (b - a) ^ 2
  1 / ((Real.sqrt m + Real.sqrt (a * b)) *
       (Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b))

/-- Strictly increasing shift `f_sh(p) = p - G(p) / (4 L)`. -/
noncomputable def fSh_real (p : ℝ) : ℝ :=
  p - G_kern p / (4 * cL_real)

/-- First-order kernel derivative extended to `[0, 1)` with `G'_+(0) = 4 L`. -/
noncomputable def G_deriv1 (p : ℝ) : ℝ :=
  if p = 0 then 4 * cL_real else deriv G_kern p

/-! ## Two-Point Functionals (Theorem 5.1) -/

noncomputable def D_twoPt (p0 p1 d : ℝ) : ℝ :=
  (G_kern (p0 + d * (p1 - p0)) + G_kern (p1 - d * (p1 - p0)) - G_kern p0 - G_kern p1) / 2

noncomputable def Spair_twoPt (al p0 p1 : ℝ) : ℝ :=
  al * G_kern p1 + (1 - al) * G_kern p0

noncomputable def sh_twoPt (p0 p1 : ℝ) : ℝ :=
  fSh_real p1 - fSh_real p0

/-! ## Fundamental Algebraic & Analytic Identities (Lemma 3.1 & Corner Identities) -/

theorem b_kern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ b_kern p := by
  unfold b_kern
  have h1mp : 0 ≤ 1 - p := by linarith
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hsq : 0 ≤ Real.sqrt (1 - p) := Real.sqrt_nonneg (1 - p)
  have hmul : 0 ≤ Real.sqrt p * Real.sqrt (1 - p) := mul_nonneg hsp hsq
  have hsq1 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have hsq2 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt h1mp
  nlinarith [sq_nonneg (Real.sqrt p + Real.sqrt (1 - p) - 1)]

theorem b_kern_symm (p : ℝ) : b_kern (1 - p) = b_kern p := by
  unfold b_kern
  rw [sub_sub_cancel]
  ring

/-- Bridge to `YuHalf.Spec.D`: `D (2p - 1) = 1 + b(p) / 2` for all `p ∈ [0, 1]`. -/
theorem D_spec_eq_b_kern {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    YuHalf.Spec.D (2 * p - 1) = 1 + b_kern p / 2 := by
  unfold YuHalf.Spec.D b_kern
  have h1mp : 0 ≤ 1 - p := by linarith
  have hprod : 1 - (2 * p - 1) ^ 2 = (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt h1mp]; ring
  have hnn1 : 0 ≤ 2 * Real.sqrt p * Real.sqrt (1 - p) := by positivity
  rw [hprod, Real.sqrt_sq hnn1]
  have hsum : 1 + 2 * Real.sqrt p * Real.sqrt (1 - p) = (Real.sqrt p + Real.sqrt (1 - p)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hp0, Real.sq_sqrt h1mp]; ring
  have hnn2 : 0 ≤ Real.sqrt p + Real.sqrt (1 - p) := by positivity
  rw [hsum, Real.sqrt_sq hnn2]; ring

/-- Pole-freedom: `λ(h) > 633 / 1000 > 0` for all `h ∈ ℝ`, so `1 + b(p) λ(b(p)) ≥ 1` on `[0, 1]`. -/
theorem lam_poly_pos (h : ℝ) : (633 : ℝ) / 1000 < lam_poly h := by
  unfold lam_poly cL_real cU_real cV_real
  have hsq : 0 ≤ (h - 174 / 394) ^ 2 := sq_nonneg _
  nlinarith

theorem den_G_ge_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ 1 + b_kern p * lam_poly (b_kern p) := by
  have hb := b_kern_nonneg hp0 hp1
  have hl := lam_poly_pos (b_kern p)
  nlinarith

/-- Dual kernel sum identity (Lemma 3.1(2)): `G(p) + G(1 - p) = 2 b(p)`. -/
theorem G_kern_add_symm (p : ℝ) : G_kern p + G_kern (1 - p) = 2 * b_kern p := by
  unfold G_kern
  simp only [b_kern_symm]
  set d := 1 + b_kern p * lam_poly (b_kern p)
  by_cases hd : d = 0
  · simp [hd]; ring
  · field_simp [hd]; ring

theorem G_kern_zero : G_kern 0 = 0 := by
  unfold G_kern b_kern; simp

theorem G_kern_one : G_kern 1 = 0 := by
  unfold G_kern b_kern; simp

theorem s_real_pos {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) : 0 < s_real d := by
  unfold s_real b_kern
  have h1md : 0 < 1 - d := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsq : 0 < Real.sqrt (1 - d) := Real.sqrt_pos.mpr h1md
  have hmul : 0 < Real.sqrt d * Real.sqrt (1 - d) := mul_pos hsd hsq
  have hsq1 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
  have hsq2 : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt h1md.le
  nlinarith

theorem s_real_strictMonoOn : StrictMonoOn s_real (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  unfold s_real b_kern
  have h1mx : 0 ≤ 1 - x := by linarith
  have h1my : 0 ≤ 1 - y := by linarith
  have hprod_lt : x * (1 - x) < y * (1 - y) := by
    have : y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) := by ring
    have hpos : 0 < (y - x) * (1 - x - y) := mul_pos (by linarith) (by linarith)
    linarith
  have hsqrt_lt : Real.sqrt (x * (1 - x)) < Real.sqrt (y * (1 - y)) :=
    Real.sqrt_lt_sqrt (mul_nonneg hx0 h1mx) hprod_lt
  rw [Real.sqrt_mul hx0, Real.sqrt_mul hy0] at hsqrt_lt
  set A := Real.sqrt x + Real.sqrt (1 - x)
  set Bv := Real.sqrt y + Real.sqrt (1 - y)
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ Bv := by positivity
  have hA2 : A ^ 2 = 1 + 2 * (Real.sqrt x * Real.sqrt (1 - x)) := by
    dsimp [A]; rw [add_sq, Real.sq_sqrt hx0, Real.sq_sqrt h1mx]; ring
  have hB2 : Bv ^ 2 = 1 + 2 * (Real.sqrt y * Real.sqrt (1 - y)) := by
    dsimp [Bv]; rw [add_sq, Real.sq_sqrt hy0, Real.sq_sqrt h1my]; ring
  have hAB2 : A ^ 2 < Bv ^ 2 := by linarith
  have hAB : A < Bv := by nlinarith
  linarith

private theorem s_real_eq_sqrt_mul_den {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    s_real d = 2 * Real.sqrt d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) := by
  unfold s_real b_kern
  have h1md : 0 ≤ 1 - d := by linarith
  have hden : 1 + Real.sqrt (1 - d) ≠ 0 := by positivity
  have hsq1 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0
  have hsq2 : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt h1md
  field_simp [hden]
  linear_combination hsq1 + hsq2

theorem KOde_real_eq {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    KOde_real d = 4 * d * (1 - d) / (s_real d) ^ 2 := by
  unfold KOde_real
  rw [if_neg hd0.ne']
  have hs := s_real_eq_sqrt_mul_den hd0.le (by linarith)
  have hsq : (s_real d) ^ 2 = 4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by
    rw [hs]
    have : (2 * Real.sqrt d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d)))) ^ 2 =
        4 * Real.sqrt d ^ 2 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by ring
    rw [this, Real.sq_sqrt hd0.le]
  rw [hsq]
  have hd_ne : (4 : ℝ) * d ≠ 0 := by positivity
  have : 4 * d * (1 - d) / (4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2) =
      ((4 * d) * (1 - d)) / ((4 * d) * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2) := by ring
  rw [this, mul_div_mul_left _ _ hd_ne]

theorem dOverS2_real_eq {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    dOverS2_real d = d / (s_real d) ^ 2 := by
  unfold dOverS2_real
  have hs := s_real_eq_sqrt_mul_den hd0.le (by linarith)
  have hsq : (s_real d) ^ 2 = 4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by
    rw [hs]
    have : (2 * Real.sqrt d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d)))) ^ 2 =
        4 * Real.sqrt d ^ 2 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by ring
    rw [this, Real.sq_sqrt hd0.le]
  rw [hsq]
  have hd_ne : d ≠ 0 := hd0.ne'
  have : d / (4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2) =
      (d * 1) / (d * (4 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2)) := by ring
  rw [this, mul_div_mul_left _ _ hd_ne]

private theorem b_kern_sq_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    b_kern (t ^ 2) = t * (2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2))) := by
  unfold b_kern
  rw [Real.sqrt_sq ht0]
  have h1mt2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  set sq := Real.sqrt (1 - t ^ 2)
  have hden : 1 + sq ≠ 0 := by positivity
  have hsq2 : sq ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt2
  field_simp [hden]
  linear_combination hsq2

private theorem G_kern_corner_zero_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    G_kern (t ^ 2) = 4 * cL_real * t ^ 2 - t ^ 3 * psi_kern t := by
  have hb := b_kern_sq_eq ht0 ht1
  have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_1 : t ^ 2 ≤ 1 := by nlinarith
  have hdenG : 1 + b_kern (t ^ 2) * lam_poly (b_kern (t ^ 2)) ≠ 0 := by
    linarith [den_G_ge_one ht2_0 ht2_1]
  unfold G_kern psi_kern
  dsimp only
  set sq := Real.sqrt (1 - t ^ 2)
  generalize hbeta_def : 2 - 2 * t / (1 + sq) = beta
  have hb' : b_kern (t ^ 2) = t * beta := by rw [← hbeta_def]; exact hb
  have hlam : lam_poly (t * beta) = cL_real + t * beta * (cU_real + cV_real * (t * beta)) := by
    unfold lam_poly; ring
  rw [hb'] at hdenG ⊢
  rw [hlam] at hdenG ⊢
  set d := 1 + t * beta * (cL_real + t * beta * (cU_real + cV_real * (t * beta)))
  have hd_ne : d ≠ 0 := hdenG
  have hbeta_eq : 2 * t / (1 + sq) = 2 - beta := by rw [← hbeta_def]; ring
  have ht1_eq : t * (2 * cL_real * (2 + beta) / (1 + sq)) =
      cL_real * (2 + beta) * (2 - beta) := by
    calc t * (2 * cL_real * (2 + beta) / (1 + sq))
        = cL_real * (2 + beta) * (2 * t / (1 + sq)) := by ring
      _ = cL_real * (2 + beta) * (2 - beta) := by rw [hbeta_eq]
  apply mul_right_cancel₀ hd_ne
  have hlhs : t * beta * (1 + (2 * t ^ 2 - 1) / d) * d =
      t * beta * (d + (2 * t ^ 2 - 1)) := by
    rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hd_ne]
  set num := 2 * cL_real * (2 + beta) / (1 + sq) -
      beta ^ 3 * (cU_real + cV_real * (t * beta)) +
      2 * beta * (2 * cL_real * (cL_real + t * beta * (cU_real + cV_real * (t * beta))) - 1)
  have hrhs : (4 * cL_real * t ^ 2 - t ^ 3 * (num / d)) * d =
      4 * cL_real * t ^ 2 * d - t ^ 3 * num := by
    rw [sub_mul, mul_div_assoc', div_mul_cancel₀ _ hd_ne]
  rw [hlhs, hrhs]
  dsimp [d, num]
  linear_combination t ^ 2 * ht1_eq

/-- Corner expansion `4 L t² - G(t²) = t³ ψ(t)` for `t ∈ [0, 3/4]`. -/
theorem G_kern_corner_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    G_kern (t ^ 2) = 4 * cL_real * t ^ 2 - t ^ 3 * psi_kern t :=
  G_kern_corner_zero_lt_one ht0 (by linarith)

/-- Corner expansion `G(1 - t²) = t G̃(t)` for `t ∈ [0, 3/4]`. -/
theorem G_kern_corner_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    G_kern (1 - t ^ 2) = t * gtilde_kern t := by
  have hsym := G_kern_add_symm (t ^ 2)
  have hcz := G_kern_corner_zero ht0 ht1
  have hb := b_kern_sq_eq ht0 (by linarith)
  have h1 : G_kern (1 - t ^ 2) = 2 * b_kern (t ^ 2) - G_kern (t ^ 2) := by linarith
  rw [h1, hb, hcz]
  unfold gtilde_kern
  set sq := Real.sqrt (1 - t ^ 2)
  have hden : 1 + sq ≠ 0 := by positivity
  field_simp [hden]
  ring

/-! ### Private Jet Composition Helpers for `G_kern` and `psi_kern` -/

private theorem ej2_var {p : B} {x : ℝ} (hx : Bmem p x) :
    ExistsJet2At (fun y => y) x (Jet2.var p) :=
  ⟨_, _, HasJet2At.var hx⟩

private theorem ej2_add {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y + g y) x (Jet2.add ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.add hb⟩

private theorem ej2_neg {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => -f y) x (Jet2.neg ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.neg⟩

private theorem ej2_sub {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y - g y) x (Jet2.sub ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.sub hb⟩

private theorem ej2_scale {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv * f y) x (Jet2.scale s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.scale hs⟩

private theorem ej2_addConst {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv + f y) x (Jet2.addConst s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.addConst hs⟩

private theorem ej2_mul {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y * g y) x (Jet2.mul ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.mul hb⟩

private theorem ej2_div {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) (hg : g x ≠ 0) :
    ExistsJet2At (fun y => f y / g y) x (Jet2.div ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.div hb hg⟩

private theorem ej2_sqrt {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hf : 0 < f x) :
    ExistsJet2At (fun y => Real.sqrt (f y)) x (Jet2.sqrt ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.sqrt hf⟩

private theorem ej2_congr {f g : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hfg : ∀ y, f y = g y) :
    ExistsJet2At g x ja := by
  rwa [← funext hfg]

private theorem G_kern_existsJet2At {pB : B} {p : ℝ}
    (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1) :
    ExistsJet2At G_kern p (GTaylor2 pB) := by
  unfold GTaylor2
  have hcL : Bmem cL cL_real := by simpa [cL_real, cL] using Bmem_ofRat 672 1000
  have hcU : Bmem cU cU_real := by simpa [cU_real, cU, neg_div] using Bmem_ofRat (-174) 1000
  have hcV : Bmem cV cV_real := by simpa [cV_real, cV] using Bmem_ofRat 197 1000
  have hpj : ExistsJet2At (fun y => y) p (Jet2.var pB) := ej2_var hp
  have hom : ExistsJet2At (fun y => 1 - y) p ⟨B.sub B.one pB, B.neg B.one, B.zero⟩ :=
    ⟨fun _ => -1, fun _ => 0,
      Filter.Eventually.of_forall fun y => (hasDerivAt_id y).const_sub (1 : ℝ),
      hasDerivAt_const p (-1 : ℝ),
      Bmem_sub Bmem_one hp, Bmem_neg Bmem_one, by rw [zero_div]; exact Bmem_zero⟩
  have hsp := ej2_sqrt hpj hp0
  have hsom := ej2_sqrt hom (by linarith)
  have hh0 := ej2_scale Bmem_two (ej2_addConst (Bmem_neg Bmem_one) (ej2_add hsp hsom))
  have hh : ExistsJet2At b_kern p
      (Jet2.scale B.two (Jet2.addConst (B.neg B.one)
        (Jet2.add (Jet2.sqrt (Jet2.var pB))
          (Jet2.sqrt ⟨B.sub B.one pB, B.neg B.one, B.zero⟩)))) :=
    ej2_congr hh0 fun y => by unfold b_kern; ring
  have hh2 := ej2_mul hh hh
  have hlam0 := ej2_addConst hcL (ej2_add (ej2_scale hcU hh) (ej2_scale hcV hh2))
  have hlam : ExistsJet2At (fun y => lam_poly (b_kern y)) p _ :=
    ej2_congr hlam0 fun y => by unfold lam_poly; ring
  have hhlam := ej2_mul hh hlam
  have hden := ej2_addConst Bmem_one hhlam
  have hden_ne : 1 + b_kern p * lam_poly (b_kern p) ≠ 0 := by
    linarith [den_G_ge_one hp0.le hp1.le]
  have hnum : ExistsJet2At (fun y => 2 * y - 1) p
      ⟨B.sub (B.mul B.two pB) B.one, B.two, B.zero⟩ :=
    ⟨fun _ => 2, fun _ => 0,
      Filter.Eventually.of_forall fun y =>
        (((hasDerivAt_id y).const_mul (2 : ℝ)).sub_const 1).congr_deriv (by ring),
      hasDerivAt_const p (2 : ℝ),
      Bmem_sub (Bmem_mul Bmem_two hp) Bmem_one, Bmem_two,
      by rw [zero_div]; exact Bmem_zero⟩
  have hfrac := ej2_div hnum hden hden_ne
  have hfac := ej2_addConst Bmem_one hfrac
  exact ej2_congr (ej2_mul hh hfac) fun y => by unfold G_kern; rfl

private def psiJetRaw (t : B) : Jet2 :=
  let tj : Jet2 := Jet2.var t
  let om : Jet2 := ⟨B.sub B.one (B.sq t), B.neg (B.mul B.two t), B.neg B.one⟩
  let sq := Jet2.sqrt om
  let den1 := Jet2.addConst B.one sq
  let frac1 := Jet2.div ⟨B.mul B.two t, B.two, B.zero⟩ den1
  let beta := Jet2.addConst B.two (Jet2.neg frac1)
  let h := Jet2.mul tj beta
  let h2 := Jet2.mul h h
  let lam := Jet2.addConst cL (Jet2.add (Jet2.scale cU h) (Jet2.scale cV h2))
  let t1 := Jet2.div (Jet2.scale twoL (Jet2.addConst B.two beta)) den1
  let b2 := Jet2.mul beta beta
  let b3 := Jet2.mul b2 beta
  let t2 := Jet2.mul b3 (Jet2.addConst cU (Jet2.scale cV h))
  let t3 := Jet2.mul (Jet2.scale B.two beta) (Jet2.addConst (B.neg B.one) (Jet2.scale twoL lam))
  let num := Jet2.add (Jet2.sub t1 t2) t3
  let hl := Jet2.mul h lam
  Jet2.div num (Jet2.addConst B.one hl)

private theorem psi_kern_existsJet2At {tB : B} {t : ℝ}
    (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ExistsJet2At psi_kern t (psiJetRaw tB) := by
  unfold psiJetRaw
  have hcL : Bmem cL cL_real := by simpa [cL_real, cL] using Bmem_ofRat 672 1000
  have hcU : Bmem cU cU_real := by simpa [cU_real, cU, neg_div] using Bmem_ofRat (-174) 1000
  have hcV : Bmem cV cV_real := by simpa [cV_real, cV] using Bmem_ofRat 197 1000
  have htwoL : Bmem twoL (2 * cL_real) := Bmem_mul Bmem_two hcL
  have htj := ej2_var ht
  have hom : ExistsJet2At (fun y => 1 - y ^ 2) t
      ⟨B.sub B.one (B.sq tB), B.neg (B.mul B.two tB), B.neg B.one⟩ :=
    ⟨fun y => -(2 * y), fun _ => -2,
      Filter.Eventually.of_forall fun y =>
        ((hasDerivAt_pow 2 y).const_sub (1 : ℝ)).congr_deriv (by ring),
      (((hasDerivAt_id t).const_mul (2 : ℝ)).fun_neg).congr_deriv (by ring),
      Bmem_sub Bmem_one (Bmem_sq ht),
      Bmem_neg (Bmem_mul Bmem_two ht),
      by norm_num; exact Bmem_neg Bmem_one⟩
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq := ej2_sqrt hom h1mt2_pos
  have hden1 := ej2_addConst Bmem_one hsq
  have hden1_ne : 1 + Real.sqrt (1 - t ^ 2) ≠ 0 := by positivity
  have h2t : ExistsJet2At (fun y => 2 * y) t ⟨B.mul B.two tB, B.two, B.zero⟩ :=
    ⟨fun _ => 2, fun _ => 0,
      Filter.Eventually.of_forall fun y =>
        ((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring),
      hasDerivAt_const t (2 : ℝ),
      Bmem_mul Bmem_two ht, Bmem_two, by rw [zero_div]; exact Bmem_zero⟩
  have hfrac1 := ej2_div h2t hden1 hden1_ne
  have hbeta := ej2_addConst Bmem_two (ej2_neg hfrac1)
  have hh := ej2_mul htj hbeta
  have hh2 := ej2_mul hh hh
  have hlam := ej2_addConst hcL (ej2_add (ej2_scale hcU hh) (ej2_scale hcV hh2))
  have ht1 := ej2_div (ej2_scale htwoL (ej2_addConst Bmem_two hbeta)) hden1 hden1_ne
  have hb3 := ej2_mul (ej2_mul hbeta hbeta) hbeta
  have ht2 := ej2_mul hb3 (ej2_addConst hcU (ej2_scale hcV hh))
  have ht3 := ej2_mul (ej2_scale Bmem_two hbeta)
    (ej2_addConst (Bmem_neg Bmem_one) (ej2_scale htwoL hlam))
  have hnum := ej2_add (ej2_sub ht1 ht2) ht3
  have hhl := ej2_mul hh hlam
  have hden2_ne :
      1 + (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
        (cL_real + (cU_real * (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) +
          cV_real * ((t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
            (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2)))))))) ≠ 0 := by
    set hval := t * (2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)))
    have hbeta_nonneg : 0 ≤ 2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)) := by
      have hden_gt : 1 < 1 + Real.sqrt (1 - t ^ 2) := by
        linarith [Real.sqrt_pos.mpr h1mt2_pos]
      have hle : 2 * t ≤ 2 * (1 + Real.sqrt (1 - t ^ 2)) := by linarith
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      exact hle
    have hh_nonneg : 0 ≤ hval := mul_nonneg ht0 hbeta_nonneg
    have hrewrite :
        1 + (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
          (cL_real + (cU_real * (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) +
            cV_real * ((t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
              (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2)))))))) =
        1 + hval * lam_poly hval := by
      unfold lam_poly; dsimp [hval]; ring
    rw [hrewrite]
    have hl := lam_poly_pos hval
    nlinarith
  exact ej2_congr (ej2_div hnum (ej2_addConst Bmem_one hhl) hden2_ne) fun y => by
    unfold psi_kern
    dsimp only
    congr 1 <;> ring

/-- Exact corner derivative identities on `t ∈ (0, 3/4]`. -/
theorem G_deriv_corner_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 3 / 4) :
    deriv G_kern (t ^ 2) = 4 * cL_real - t * phi1_kern t ∧
    -deriv (deriv G_kern) (t ^ 2) = w0_kern t / t ∧
    -deriv (deriv G_kern) (1 - t ^ 2) =
      (1 - t ^ 2 * w0_kern t) / t ^ 3 + (1 - t ^ 2) ^ (-(3 : ℝ) / 2) := by
  have hdum : ∀ x : ℝ, Bmem ⟨0, 0, false⟩ x := fun _ h => Bool.noConfusion h
  have hG_jet : ∀ {p : ℝ}, 0 < p → p < 1 →
      HasJet2At G_kern (deriv G_kern) (deriv (deriv G_kern)) p (GTaylor2 ⟨0, 0, false⟩) :=
    fun hp0 hp1 => (G_kern_existsJet2At (hdum _) hp0 hp1).to_deriv
  have hPsi_jet : ∀ {y : ℝ}, 0 ≤ y → y < 1 →
      HasJet2At psi_kern (deriv psi_kern) (deriv (deriv psi_kern)) y (psiJetRaw ⟨0, 0, false⟩) :=
    fun hy0 hy1 => (psi_kern_existsJet2At (hdum _) hy0 hy1).to_deriv
  have hd1_all : ∀ y : ℝ, 0 < y → y < 1 →
      deriv G_kern (y ^ 2) = 4 * cL_real - y * phi1_kern y := by
    intro y hy0 hy1
    have hy2_0 : 0 < y ^ 2 := sq_pos_of_pos hy0
    have hy2_1 : y ^ 2 < 1 := by nlinarith
    have hg := (hG_jet hy2_0 hy2_1).deriv1.self_of_nhds
    have hp2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y :=
      (hasDerivAt_pow 2 y).congr_deriv (by ring)
    have hcomp1 := hg.comp_of_eq y hp2 rfl
    have heq : (G_kern ∘ fun z : ℝ => z ^ 2) =ᶠ[nhds y]
        (fun z : ℝ => 4 * cL_real * z ^ 2 - z ^ 3 * psi_kern z) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hy0, hy1⟩] with z hz
      exact G_kern_corner_zero_lt_one hz.1.le hz.2.le
    have hpPsi := (hPsi_jet hy0.le hy1).deriv1.self_of_nhds
    have hp3 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * y ^ 2) y :=
      (hasDerivAt_pow 3 y).congr_deriv (by ring)
    have hrhs := (hp2.const_mul (4 * cL_real)).fun_sub (hp3.fun_mul hpPsi)
    have huniq := hcomp1.unique (hrhs.congr_of_eventuallyEq heq)
    have hy_ne : y ≠ 0 := hy0.ne'
    unfold phi1_kern
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hy_ne)
    calc deriv G_kern (y ^ 2) * (2 * y)
        = 4 * cL_real * (2 * y) - (3 * y ^ 2 * psi_kern y + y ^ 3 * deriv psi_kern y) := by
          linarith [huniq]
      _ = (4 * cL_real - y * ((3 * psi_kern y + y * deriv psi_kern y) / 2)) * (2 * y) := by ring
  have ht_lt1 : t < 1 := by linarith
  have hpart1 : deriv G_kern (t ^ 2) = 4 * cL_real - t * phi1_kern t :=
    hd1_all t ht0 ht_lt1
  have hpart2 : -deriv (deriv G_kern) (t ^ 2) = w0_kern t / t := by
    have ht2_0 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have ht2_1 : t ^ 2 < 1 := by nlinarith
    have hg2 := (hG_jet ht2_0 ht2_1).deriv2
    have hp2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    have hcomp2 := hg2.comp_of_eq t hp2 rfl
    have heq2 : (deriv G_kern ∘ fun z : ℝ => z ^ 2) =ᶠ[nhds t]
        (fun z : ℝ => 4 * cL_real - (3 * z * psi_kern z + z ^ 2 * deriv psi_kern z) / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht_lt1⟩] with z hz
      dsimp only [Function.comp_apply]
      rw [hd1_all z hz.1 hz.2]
      unfold phi1_kern; ring
    have hpPsi1 := (hPsi_jet ht0.le ht_lt1).deriv1.self_of_nhds
    have hpPsi2 := (hPsi_jet ht0.le ht_lt1).deriv2
    have hlin : HasDerivAt (fun z : ℝ => 3 * z) 3 t :=
      ((hasDerivAt_id t).const_mul (3 : ℝ)).congr_deriv (by ring)
    have htermA := hlin.fun_mul hpPsi1
    have htermB := hp2.fun_mul hpPsi2
    have hrhs2 := (hasDerivAt_const t (4 * cL_real)).fun_sub ((htermA.fun_add htermB).div_const 2)
    have huniq2 := hcomp2.unique (hrhs2.congr_of_eventuallyEq heq2)
    have ht_ne : t ≠ 0 := ht0.ne'
    rw [eq_div_iff ht_ne]
    unfold w0_kern
    linarith
  have hpart3 : -deriv (deriv G_kern) (1 - t ^ 2) =
      (1 - t ^ 2 * w0_kern t) / t ^ 3 + (1 - t ^ 2) ^ (-(3 : ℝ) / 2) := by
    have ht2_0 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have ht2_1 : t ^ 2 < 1 := by nlinarith
    have hd_symm1 : ∀ p : ℝ, 0 < p → p < 1 →
        -deriv G_kern (1 - p) =
          2 * p ^ (-(1 : ℝ) / 2) - 2 * (1 - p) ^ (-(1 : ℝ) / 2) - deriv G_kern p := by
      intro p hp0 hp1
      have h1mp0 : 0 < 1 - p := by linarith
      have h1mp1 : 1 - p < 1 := by linarith
      have hg := (hG_jet h1mp0 h1mp1).deriv1.self_of_nhds
      have hm : HasDerivAt (fun q : ℝ => 1 - q) (-1) p :=
        (hasDerivAt_id p).const_sub (1 : ℝ)
      have hlhs1 := hg.comp_of_eq p hm rfl
      have heq_b : (G_kern ∘ fun q : ℝ => 1 - q) =ᶠ[nhds p]
          (fun q : ℝ => 4 * q ^ ((1 : ℝ) / 2) + 4 * ((fun x : ℝ => x ^ ((1 : ℝ) / 2)) ∘ fun r => 1 - r) q - 4 - G_kern q) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩] with q hq
        dsimp only [Function.comp_apply]
        have hsym := G_kern_add_symm q
        have h1 : G_kern (1 - q) = 2 * b_kern q - G_kern q := by linarith
        rw [h1]
        unfold b_kern
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        ring
      have hr1 : HasDerivAt (fun q : ℝ => q ^ ((1 : ℝ) / 2))
          (((1 : ℝ) / 2) * p ^ ((1 : ℝ) / 2 - 1)) p :=
        Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
      have hr2 := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl h1mp0.ne')).comp_of_eq p hm rfl
      have hg_p := (hG_jet hp0 hp1).deriv1.self_of_nhds
      have hrhs1 := (((hr1.const_mul 4).fun_add (hr2.const_mul 4)).sub_const 4).fun_sub hg_p
      have huniq1 := hlhs1.unique (hrhs1.congr_of_eventuallyEq heq_b)
      have hexp : ((1 : ℝ) / 2 - 1) = -(1 : ℝ) / 2 := by norm_num
      rw [hexp] at huniq1
      linarith
    have p0 := ht2_0
    have p1 := ht2_1
    have h1mp0 : 0 < 1 - t ^ 2 := by linarith
    have h1mp1 : 1 - t ^ 2 < 1 := by linarith
    have hg2 := (hG_jet h1mp0 h1mp1).deriv2
    have hm : HasDerivAt (fun q : ℝ => 1 - q) (-1) (t ^ 2) :=
      (hasDerivAt_id (t ^ 2)).const_sub (1 : ℝ)
    have hlhs2 := (hg2.comp_of_eq (t ^ 2) hm rfl).fun_neg
    have heq_d1 : (fun q : ℝ => -(deriv G_kern ∘ fun r => 1 - r) q) =ᶠ[nhds (t ^ 2)]
        (fun q : ℝ => 2 * q ^ (-(1 : ℝ) / 2) - 2 * ((fun x : ℝ => x ^ (-(1 : ℝ) / 2)) ∘ fun r => 1 - r) q - deriv G_kern q) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨p0, p1⟩] with q hq
      dsimp only [Function.comp_apply]
      exact hd_symm1 q hq.1 hq.2
    have hr1' : HasDerivAt (fun q : ℝ => q ^ (-(1 : ℝ) / 2))
        ((-(1 : ℝ) / 2) * (t ^ 2) ^ (-(1 : ℝ) / 2 - 1)) (t ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl p0.ne')
    have hr2' := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl h1mp0.ne')).comp_of_eq (t ^ 2) hm rfl
    have hg2_p := (hG_jet p0 p1).deriv2
    have hrhs2 := ((hr1'.const_mul 2).fun_sub (hr2'.const_mul 2)).fun_sub hg2_p
    have huniq2 := hlhs2.unique (hrhs2.congr_of_eventuallyEq heq_d1)
    have hexp2 : (-(1 : ℝ) / 2 - 1) = -(3 : ℝ) / 2 := by norm_num
    rw [hexp2] at huniq2
    have ht2_rpow : (t ^ 2) ^ (-(3 : ℝ) / 2) = 1 / t ^ 3 := by
      have hsq_eq : (t ^ 2 : ℝ) = t ^ (2 : ℝ) := (Real.rpow_two t).symm
      rw [hsq_eq, ← Real.rpow_mul ht0.le]
      have hm3 : (2 : ℝ) * (-(3 : ℝ) / 2) = -(3 : ℝ) := by norm_num
      rw [hm3, Real.rpow_neg ht0.le]
      have hp3 : t ^ (3 : ℝ) = t ^ (3 : ℕ) := Real.rpow_natCast t 3
      rw [hp3, one_div]
    rw [ht2_rpow] at huniq2
    have hsub : 1 / t ^ 3 - w0_kern t / t = (1 - t ^ 2 * w0_kern t) / t ^ 3 := by
      have ht_ne : t ≠ 0 := ht0.ne'
      field_simp [ht_ne]
    linarith [hpart2, huniq2, hsub]
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Square-root second-difference identity (eq. 11 in paper). -/
theorem sqrt_second_diff_eq {d a b : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hb0 : 0 < b) (had : 0 < a + d) :
    Real.sqrt (a + d * (b - a)) + Real.sqrt (b - d * (b - a)) - Real.sqrt a - Real.sqrt b =
      2 * d * (1 - d) * (b - a) ^ 2 * Kd_real d a b := by
  unfold Kd_real
  dsimp only
  set u := a + d * (b - a)
  set v := b - d * (b - a)
  set m := a * b + d * (1 - d) * (b - a) ^ 2
  have h1md : 0 ≤ 1 - d := by linarith
  have hba : 0 ≤ b - a := by linarith
  have hu0 : 0 ≤ u := by dsimp [u]; nlinarith
  have hv0 : 0 ≤ v := by dsimp [v]; nlinarith
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb0.le
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have huv_eq : u * v = m := by dsimp [u, v, m]; ring
  have hsqrt_uv : Real.sqrt u * Real.sqrt v = Real.sqrt m := by
    rw [← Real.sqrt_mul hu0, huv_eq]
  have hsum_sq : (Real.sqrt u + Real.sqrt v) ^ 2 = a + b + 2 * Real.sqrt m := by
    rw [add_sq, Real.sq_sqrt hu0, Real.sq_sqrt hv0, mul_assoc 2, hsqrt_uv]
    dsimp [u, v]; ring
  have hsqrt_sum : Real.sqrt (a + b + 2 * Real.sqrt m) = Real.sqrt u + Real.sqrt v := by
    rw [← hsum_sq, Real.sqrt_sq (by positivity)]
  have hab_sq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * Real.sqrt (a * b) := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb0.le, mul_assoc 2, ← Real.sqrt_mul ha]
    ring
  have hm_sub : (Real.sqrt m - Real.sqrt (a * b)) * (Real.sqrt m + Real.sqrt (a * b)) =
      d * (1 - d) * (b - a) ^ 2 := by
    have : (Real.sqrt m - Real.sqrt (a * b)) * (Real.sqrt m + Real.sqrt (a * b)) =
        Real.sqrt m ^ 2 - Real.sqrt (a * b) ^ 2 := by ring
    rw [this, Real.sq_sqrt hm0, Real.sq_sqrt hab0]
    dsimp [m]; ring
  have hd1_pos : 0 < Real.sqrt m + Real.sqrt (a * b) := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hd_pos : 0 < d := by linarith
      have h1md_pos : 0 < 1 - d := by linarith
      have hm_pos : 0 < m := by
        dsimp [m]; rw [sub_zero, zero_mul, zero_add]
        positivity
      exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
        (Real.sqrt_pos.mpr (mul_pos ha_pos hb0))
  have hd2_pos : 0 < Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b := by
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
    positivity
  have hprod_eq :
      (Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
        ((Real.sqrt m + Real.sqrt (a * b)) *
          (Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b)) =
        2 * d * (1 - d) * (b - a) ^ 2 := by
    rw [hsqrt_sum]
    have hdiff1 : (Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
        (Real.sqrt u + Real.sqrt v + Real.sqrt a + Real.sqrt b) =
        (Real.sqrt u + Real.sqrt v) ^ 2 - (Real.sqrt a + Real.sqrt b) ^ 2 := by ring
    have hdiff2 : (Real.sqrt u + Real.sqrt v) ^ 2 - (Real.sqrt a + Real.sqrt b) ^ 2 =
        2 * (Real.sqrt m - Real.sqrt (a * b)) := by
      rw [hsum_sq, hab_sq]; ring
    calc (Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
          ((Real.sqrt m + Real.sqrt (a * b)) *
            (Real.sqrt u + Real.sqrt v + Real.sqrt a + Real.sqrt b))
        = ((Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
            (Real.sqrt u + Real.sqrt v + Real.sqrt a + Real.sqrt b)) *
            (Real.sqrt m + Real.sqrt (a * b)) := by ring
      _ = 2 * ((Real.sqrt m - Real.sqrt (a * b)) * (Real.sqrt m + Real.sqrt (a * b))) := by
            rw [hdiff1, hdiff2]; ring
      _ = 2 * d * (1 - d) * (b - a) ^ 2 := by rw [hm_sub]; ring
  have hden_ne : (Real.sqrt m + Real.sqrt (a * b)) *
      (Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b) ≠ 0 :=
    (mul_pos hd1_pos hd2_pos).ne'
  have _ := hb1
  rw [mul_one_div, eq_div_iff hden_ne]
  exact hprod_eq

/-! ## Soundness of `YuHalf.Cert.KernelEval` Pure-Core Evaluators -/

theorem Bmem_cL : Bmem cL cL_real := by simpa [cL_real, cL] using Bmem_ofRat 672 1000
theorem Bmem_cU : Bmem cU cU_real := by simpa [cU_real, cU, neg_div] using Bmem_ofRat (-174) 1000
theorem Bmem_cV : Bmem cV cV_real := by simpa [cV_real, cV] using Bmem_ofRat 197 1000

theorem Bmem_bArb {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Bmem (bArb pB) (b_kern p) := by
  have _ := hp0; have _ := hp1
  unfold bArb b_kern
  exact Bmem_mul Bmem_two
    (Bmem_sub (Bmem_add (Bmem_sqrtNonneg hp) (Bmem_sqrtNonneg (Bmem_sub Bmem_one hp))) Bmem_one)

theorem Bmem_GArb {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Bmem (GArb pB) (G_kern p) := by
  unfold GArb G_kern
  have hb := Bmem_bArb hp hp0 hp1
  have hpoly : Bmem (B.add cL (B.add (B.mul cU (bArb pB)) (B.mul cV (B.sq (bArb pB)))))
      (lam_poly (b_kern p)) := by
    have h := Bmem_add Bmem_cL
      (Bmem_add (Bmem_mul Bmem_cU hb) (Bmem_mul Bmem_cV (Bmem_sq hb)))
    have heq : cL_real + (cU_real * b_kern p + cV_real * b_kern p ^ 2) =
        lam_poly (b_kern p) := by unfold lam_poly; ring
    rwa [heq] at h
  exact Bmem_mul hb
    (Bmem_add Bmem_one
      (Bmem_div (Bmem_sub (Bmem_mul Bmem_two hp) Bmem_one)
        (Bmem_add Bmem_one (Bmem_mul hb hpoly))))

theorem Bmem_sArb {dB : B} {d : ℝ} (hd : Bmem dB d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (sArb dB) (s_real d) := by
  unfold sArb eta0Arb
  by_cases heq : B.exactEq dB B.zero = true
  · rw [if_pos heq]
    have hd_zero : d = 0 := B.exactEq_sound heq hd Bmem_zero
    subst hd_zero
    have hs0 : s_real 0 = 2 * 0 := by unfold s_real b_kern; simp
    rw [hs0]
    exact Bmem_mul Bmem_two Bmem_zero
  · rw [if_neg heq]
    have h1md : 0 ≤ 1 - d := by linarith
    have hden_ne : 1 + Real.sqrt (1 - d) ≠ 0 := by positivity
    have hsq : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt h1md
    have heta_eq : 2 * (Real.sqrt d - d / (1 + Real.sqrt (1 - d))) = s_real d := by
      unfold s_real b_kern
      field_simp [hden_ne]
      linear_combination -hsq
    rw [← heta_eq]
    exact Bmem_mul Bmem_two
      (Bmem_sub (Bmem_sqrtNonneg hd)
        (Bmem_div hd (Bmem_add Bmem_one (Bmem_sqrtNonneg (Bmem_sub Bmem_one hd)))))

theorem Bmem_KOdeArb {dB : B} {d : ℝ} (hd : Bmem dB d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (KOdeArb dB) (KOde_real d) := by
  have _ := hd0; have _ := hd1
  have hk_eq : KOde_real d = (1 - d) / (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by
    unfold KOde_real
    by_cases h0 : d = 0
    · subst h0; simp
    · rw [if_neg h0]
  unfold KOdeArb
  by_cases heq : B.exactEq dB B.zero = true
  · rw [if_pos heq]
    have hd_zero : d = 0 := B.exactEq_sound heq hd Bmem_zero
    subst hd_zero
    have : KOde_real 0 = 1 := by unfold KOde_real; simp
    rw [this]; exact Bmem_one
  · rw [if_neg heq, hk_eq]
    exact Bmem_div (Bmem_sub Bmem_one hd)
      (Bmem_sq (Bmem_sub Bmem_one
        (Bmem_div (Bmem_sqrtNonneg hd)
          (Bmem_add Bmem_one (Bmem_sqrtNonneg (Bmem_sub Bmem_one hd))))))

theorem Bmem_dOverS2Arb {dB : B} {d : ℝ} (hd : Bmem dB d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (dOverS2Arb dB) (dOverS2_real d) := by
  have _ := hd0; have _ := hd1
  unfold dOverS2Arb dOverS2_real
  by_cases heq : B.exactEq dB B.zero = true
  · rw [if_pos heq]
    have hd_zero : d = 0 := B.exactEq_sound heq hd Bmem_zero
    subst hd_zero
    simpa using Bmem_ofRat 1 4
  · rw [if_neg heq]
    exact Bmem_div Bmem_one
      (Bmem_mul Bmem_four
        (Bmem_sq (Bmem_sub Bmem_one
          (Bmem_div (Bmem_sqrtNonneg hd)
            (Bmem_add Bmem_one (Bmem_sqrtNonneg (Bmem_sub Bmem_one hd)))))))

theorem Bmem_psiVal {tB : B} {t : ℝ} (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    Bmem (psiVal tB) (psi_kern t) := by
  have _ := ht0; have _ := ht1
  unfold psiVal psi_kern
  have htwoL : Bmem twoL (2 * cL_real) := Bmem_mul Bmem_two Bmem_cL
  set sq := Real.sqrt (1 - t ^ 2)
  set beta := 2 - 2 * t / (1 + sq)
  set h := t * beta
  set lam := cL_real + h * (cU_real + cV_real * h)
  have hsq : Bmem (B.sqrt (B.sub B.one (B.sq tB))) sq :=
    Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq ht))
  have hden1 : Bmem (B.add B.one (B.sqrt (B.sub B.one (B.sq tB)))) (1 + sq) :=
    Bmem_add Bmem_one hsq
  have hbeta : Bmem (B.sub B.two (B.div (B.mul B.two tB)
      (B.add B.one (B.sqrt (B.sub B.one (B.sq tB)))))) beta :=
    Bmem_sub Bmem_two (Bmem_div (Bmem_mul Bmem_two ht) hden1)
  have hh : Bmem (B.mul tB (B.sub B.two (B.div (B.mul B.two tB)
      (B.add B.one (B.sqrt (B.sub B.one (B.sq tB))))))) h :=
    Bmem_mul ht hbeta
  have hlam : Bmem (B.add cL (B.mul (B.mul tB (B.sub B.two (B.div (B.mul B.two tB)
      (B.add B.one (B.sqrt (B.sub B.one (B.sq tB)))))))
      (B.add cU (B.mul cV (B.mul tB (B.sub B.two (B.div (B.mul B.two tB)
        (B.add B.one (B.sqrt (B.sub B.one (B.sq tB))))))))))) lam :=
    Bmem_add Bmem_cL (Bmem_mul hh (Bmem_add Bmem_cU (Bmem_mul Bmem_cV hh)))
  have ht1B := Bmem_div (Bmem_mul htwoL (Bmem_add Bmem_two hbeta)) hden1
  have hb3B := Bmem_mul hbeta (Bmem_sq hbeta)
  have hb3_eq : beta * beta ^ 2 = beta ^ 3 := by ring
  rw [hb3_eq] at hb3B
  have ht2B := Bmem_mul hb3B (Bmem_add Bmem_cU (Bmem_mul Bmem_cV hh))
  have ht3B := Bmem_mul (Bmem_mul Bmem_two hbeta) (Bmem_sub (Bmem_mul htwoL hlam) Bmem_one)
  have hres := Bmem_div (Bmem_add (Bmem_sub ht1B ht2B) ht3B)
    (Bmem_add Bmem_one (Bmem_mul hh hlam))
  have heq : (((2 * cL_real) * (2 + beta)) / (1 + sq) - beta ^ 3 * (cU_real + cV_real * h) +
      (2 * beta) * ((2 * cL_real) * lam - 1)) / (1 + h * lam) =
      (2 * cL_real * (2 + beta) / (1 + sq) - beta ^ 3 * (cU_real + cV_real * h) +
        2 * beta * (2 * cL_real * lam - 1)) / (1 + h * lam) := by ring
  rwa [heq] at hres

theorem Bmem_gtildeVal {tB : B} {t : ℝ} (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    Bmem (gtildeVal tB) (gtilde_kern t) := by
  unfold gtildeVal gtilde_kern
  have hpsi := Bmem_psiVal ht ht0 ht1
  have hsq := Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq ht))
  have hinner := Bmem_sub
    (Bmem_add Bmem_cL (Bmem_div Bmem_one (Bmem_add Bmem_one hsq)))
    (Bmem_div (Bmem_mul ht hpsi) Bmem_four)
  have hres := Bmem_sub Bmem_four (Bmem_mul (Bmem_mul Bmem_four ht) hinner)
  have heq : 4 - (4 * t) * (cL_real + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psi_kern t / 4) =
      4 - 4 * t * (cL_real + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psi_kern t / 4) := by ring
  rwa [heq] at hres

theorem Bmem_KdRArb {rB dB : B} {r d : ℝ} (hr : Bmem rB r) (hd : Bmem dB d)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (KdRArb rB dB) (Kd_real d (r ^ 2) 1) := by
  have _ := hr1; have _ := hd0; have _ := hd1
  unfold KdRArb Kd_real
  dsimp only
  rw [mul_one, Real.sqrt_sq hr0, Real.sqrt_one]
  have hm := Bmem_add (Bmem_sq hr)
    (Bmem_mul (Bmem_mul hd (Bmem_sub Bmem_one hd)) (Bmem_sq (Bmem_sub Bmem_one (Bmem_sq hr))))
  have hsm := Bmem_sqrt hm
  have hd1 := Bmem_add hsm hr
  have hd2 := Bmem_add
    (Bmem_add (Bmem_sqrt (Bmem_add (Bmem_add (Bmem_sq hr) Bmem_one) (Bmem_mul Bmem_two hsm))) hr)
    Bmem_one
  exact Bmem_div Bmem_one (Bmem_mul hd1 hd2)

theorem Bmem_KdAbArb {aB bB dB : B} {a b d : ℝ}
    (ha : Bmem aB a) (hb : Bmem bB b) (hd : Bmem dB d)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (KdAbArb aB bB dB) (Kd_real d a b) := by
  have _ := hab; have _ := hb1; have _ := hd0; have _ := hd1
  unfold KdAbArb Kd_real
  dsimp only
  rw [Real.sqrt_mul ha0]
  have hm := Bmem_add (Bmem_mul ha hb)
    (Bmem_mul (Bmem_mul hd (Bmem_sub Bmem_one hd)) (Bmem_sq (Bmem_sub hb ha)))
  have hsm := Bmem_sqrtNonneg hm
  have hsa := Bmem_sqrtNonneg ha
  have hsb := Bmem_sqrtNonneg hb
  have hd1 := Bmem_add hsm (Bmem_mul hsa hsb)
  have hd2 := Bmem_add
    (Bmem_add (Bmem_sqrtNonneg (Bmem_add (Bmem_add ha hb) (Bmem_mul Bmem_two hsm))) hsa)
    hsb
  exact Bmem_div Bmem_one (Bmem_mul hd1 hd2)

theorem GTaylor2_sound {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1) :
    HasJet2At G_kern (deriv G_kern) (deriv (deriv G_kern)) p (GTaylor2 pB) :=
  (G_kern_existsJet2At hp hp0 hp1).to_deriv

/-! ### Private Order-4 Jet Composition Helpers for `GTaylor4_sound` -/

private theorem ej4_var {p : B} {x : ℝ} (hx : Bmem p x) :
    ExistsJet4At (fun y => y) x (Jet4.var p) :=
  ⟨_, _, _, _, HasJet4At.var hx⟩

private theorem ej4_add {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : ExistsJet4At f x ja) (hb : ExistsJet4At g x jb) :
    ExistsJet4At (fun y => f y + g y) x (Jet4.add ja jb) := by
  rcases ha with ⟨_, _, _, _, ha⟩; rcases hb with ⟨_, _, _, _, hb⟩
  exact ⟨_, _, _, _, ha.add hb⟩

private theorem ej4_scale {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (hs : Bmem s sv) (ha : ExistsJet4At f x ja) :
    ExistsJet4At (fun y => sv * f y) x (Jet4.scale s ja) := by
  rcases ha with ⟨_, _, _, _, ha⟩; exact ⟨_, _, _, _, ha.scale hs⟩

private theorem ej4_addConst {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (hs : Bmem s sv) (ha : ExistsJet4At f x ja) :
    ExistsJet4At (fun y => sv + f y) x (Jet4.addConst s ja) := by
  rcases ha with ⟨_, _, _, _, ha⟩; exact ⟨_, _, _, _, ha.addConst hs⟩

private theorem ej4_mul {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : ExistsJet4At f x ja) (hb : ExistsJet4At g x jb) :
    ExistsJet4At (fun y => f y * g y) x (Jet4.mul ja jb) := by
  rcases ha with ⟨_, _, _, _, ha⟩; rcases hb with ⟨_, _, _, _, hb⟩
  exact ⟨_, _, _, _, ha.mul hb⟩

private theorem ej4_div {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : ExistsJet4At f x ja) (hb : ExistsJet4At g x jb) (hg : g x ≠ 0) :
    ExistsJet4At (fun y => f y / g y) x (Jet4.div ja jb) := by
  rcases ha with ⟨_, _, _, _, ha⟩; rcases hb with ⟨_, _, _, _, hb⟩
  exact ⟨_, _, _, _, ha.div hb hg⟩

private theorem ej4_sqrt {f : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (ha : ExistsJet4At f x ja) (hf : 0 < f x) :
    ExistsJet4At (fun y => Real.sqrt (f y)) x (Jet4.sqrt ja) := by
  rcases ha with ⟨_, _, _, _, ha⟩; exact ⟨_, _, _, _, ha.sqrt hf⟩

private theorem ej4_congr {f g : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (ha : ExistsJet4At f x ja) (hfg : ∀ y, f y = g y) :
    ExistsJet4At g x ja := by
  rwa [← funext hfg]

theorem GTaylor4_sound {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1) :
    HasJet4At G_kern (deriv G_kern) (deriv^[2] G_kern) (deriv^[3] G_kern) (deriv^[4] G_kern)
      p (GTaylor4 pB) := by
  apply ExistsJet4At.to_deriv
  unfold GTaylor4
  have hpj := ej4_var hp
  have hom_jet : HasJet4At (fun y => 1 - y) (fun _ => -1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      p ⟨B.sub B.one pB, B.neg B.one, B.zero, B.zero, B.zero⟩ :=
    ⟨Filter.Eventually.of_forall fun y => (hasDerivAt_id y).const_sub (1 : ℝ),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (-1 : ℝ),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (0 : ℝ),
      hasDerivAt_const p (0 : ℝ),
      Bmem_sub Bmem_one hp, Bmem_neg Bmem_one,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero⟩
  have hom : ExistsJet4At (fun y => 1 - y) p
      ⟨B.sub B.one pB, B.neg B.one, B.zero, B.zero, B.zero⟩ :=
    ⟨_, _, _, _, hom_jet⟩
  have hsp := ej4_sqrt hpj hp0
  have hsom := ej4_sqrt hom (by linarith)
  have hh : ExistsJet4At b_kern p _ := ej4_congr
    (ej4_scale Bmem_two (ej4_addConst (Bmem_neg Bmem_one) (ej4_add hsp hsom)))
    fun y => by unfold b_kern; ring
  have hh2 := ej4_mul hh hh
  have hlam : ExistsJet4At (fun y => lam_poly (b_kern y)) p _ := ej4_congr
    (ej4_addConst Bmem_cL (ej4_add (ej4_scale Bmem_cU hh) (ej4_scale Bmem_cV hh2)))
    fun y => by unfold lam_poly; ring
  have hden := ej4_addConst Bmem_one (ej4_mul hh hlam)
  have hden_ne : 1 + b_kern p * lam_poly (b_kern p) ≠ 0 := by
    linarith [den_G_ge_one hp0.le hp1.le]
  have hnum_jet : HasJet4At (fun y => 2 * y - 1) (fun _ => 2) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      p ⟨B.sub (B.mul B.two pB) B.one, B.two, B.zero, B.zero, B.zero⟩ :=
    ⟨Filter.Eventually.of_forall fun y =>
        (((hasDerivAt_id y).const_mul (2 : ℝ)).sub_const 1).congr_deriv (by ring),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (2 : ℝ),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (0 : ℝ),
      hasDerivAt_const p (0 : ℝ),
      Bmem_sub (Bmem_mul Bmem_two hp) Bmem_one, Bmem_two,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero⟩
  have hnum : ExistsJet4At (fun y => 2 * y - 1) p
      ⟨B.sub (B.mul B.two pB) B.one, B.two, B.zero, B.zero, B.zero⟩ :=
    ⟨_, _, _, _, hnum_jet⟩
  have hfrac := ej4_div hnum hden hden_ne
  have hfac := ej4_addConst Bmem_one hfrac
  exact ej4_congr (ej4_mul hh hfac) fun y => by unfold G_kern; rfl

theorem psiJet_sound {tB : B} {t : ℝ} (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    let (pj0, pj1, pj2) := psiJet tB
    Bmem pj0 (psi_kern t) ∧ Bmem pj1 (deriv psi_kern t) ∧
    Bmem pj2 (deriv (deriv psi_kern) t) := by
  have hj := (psi_kern_existsJet2At ht ht0 (by linarith)).to_deriv
  have heq : psiJet tB =
      ((psiJetRaw tB).c0, (psiJetRaw tB).c1, B.mul B.two (psiJetRaw tB).c2) := rfl
  rw [heq]
  refine ⟨hj.mem0, hj.mem1, ?_⟩
  have h2 := Bmem_mul Bmem_two hj.mem2
  have hmul : 2 * (deriv (deriv psi_kern) t / 2) = deriv (deriv psi_kern) t := by ring
  rwa [hmul] at h2

theorem quadMinInterval_sound {q0B q1B q2B xLoB xHiB : B} {q0 q1 q2 xLo xHi x : ℝ}
    (hq0 : Bmem q0B q0) (hq1 : Bmem q1B q1) (hq2 : Bmem q2B q2)
    (hlo : Bmem xLoB xLo) (hhi : Bmem xHiB xHi)
    (hx : xLo ≤ x ∧ x ≤ xHi) :
    ∃ y : ℝ, Bmem (quadMinInterval q0B q1B q2B xLoB xHiB) y ∧
      y ≤ q0 + q1 * x + q2 * x ^ 2 := by
  unfold quadMinInterval
  set P := fun u : ℝ => q0 + u * (q1 + q2 * u)
  have hP_eq : ∀ u : ℝ, P u = q0 + q1 * u + q2 * u ^ 2 := fun u => by dsimp [P]; ring
  rw [← hP_eq x]
  have hvLo : Bmem (B.add q0B (B.mul xLoB (B.add q1B (B.mul q2B xLoB)))) (P xLo) :=
    Bmem_add hq0 (Bmem_mul hlo (Bmem_add hq1 (Bmem_mul hq2 hlo)))
  have hvHi : Bmem (B.add q0B (B.mul xHiB (B.add q1B (B.mul q2B xHiB)))) (P xHi) :=
    Bmem_add hq0 (Bmem_mul hhi (Bmem_add hq1 (Bmem_mul hq2 hhi)))
  set bestB := B.min (B.add q0B (B.mul xLoB (B.add q1B (B.mul q2B xLoB))))
                     (B.add q0B (B.mul xHiB (B.add q1B (B.mul q2B xHiB))))
  have hbest : Bmem bestB (min (P xLo) (P xHi)) := Bmem_min hvLo hvHi
  by_cases hpos : B.pos q2B = true
  · rw [if_pos hpos]
    have hq2_pos : 0 < q2 := B.pos_sound hpos hq2
    set xvB := B.div (B.neg q1B) (B.mul B.two q2B)
    set xv := -q1 / (2 * q2)
    have hxv : Bmem xvB xv := Bmem_div (Bmem_neg hq1) (Bmem_mul Bmem_two hq2)
    have hvert : ∀ u : ℝ, P u = (q0 - q1 ^ 2 / (4 * q2)) + q2 * (u - xv) ^ 2 := by
      intro u; dsimp [P, xv]; have : q2 ≠ 0 := hq2_pos.ne'; field_simp; ring
    by_cases hbor : bor (B.lt xvB xLoB) (B.lt xHiB xvB) = true
    · rw [if_pos hbor]
      refine ⟨min (P xLo) (P xHi), hbest, ?_⟩
      rcases bor_eq_true_iff.mp hbor with hlt1 | hlt2
      · have hxv_lt : xv < xLo := B.lt_sound hlt1 hxv hlo
        have hsq_le : (xLo - xv) ^ 2 ≤ (x - xv) ^ 2 := by nlinarith [hx.1]
        have hPle : P xLo ≤ P x := by rw [hvert xLo, hvert x]; nlinarith
        exact le_trans (min_le_left _ _) hPle
      · have hxv_gt : xHi < xv := B.lt_sound hlt2 hhi hxv
        have hsq_le : (xHi - xv) ^ 2 ≤ (x - xv) ^ 2 := by nlinarith [hx.2]
        have hPle : P xHi ≤ P x := by rw [hvert xHi, hvert x]; nlinarith
        exact le_trans (min_le_right _ _) hPle
    · rw [if_neg hbor]
      have hvtxB : Bmem (B.sub q0B (B.div (B.sq q1B) (B.mul B.four q2B)))
          (q0 - q1 ^ 2 / (4 * q2)) :=
        Bmem_sub hq0 (Bmem_div (Bmem_sq hq1) (Bmem_mul Bmem_four hq2))
      refine ⟨min (min (P xLo) (P xHi)) (q0 - q1 ^ 2 / (4 * q2)), Bmem_min hbest hvtxB, ?_⟩
      have hle : q0 - q1 ^ 2 / (4 * q2) ≤ P x := by
        rw [hvert x]; nlinarith [sq_nonneg (x - xv)]
      exact le_trans (min_le_right _ _) hle
  · rw [if_neg hpos]
    by_cases hnp : B.nonpos q2B = true
    · rw [if_pos hnp]
      have hq2_np : q2 ≤ 0 := B.nonpos_sound hnp hq2
      refine ⟨min (P xLo) (P xHi), hbest, ?_⟩
      rcases hx.1.eq_or_lt with rfl | hlt_lo
      · exact min_le_left _ _
      · rcases hx.2.eq_or_lt with rfl | hlt_hi
        · exact min_le_right _ _
        · by_contra hlt
          rw [not_le] at hlt
          have h1 : P x < P xLo := lt_of_lt_of_le hlt (min_le_left _ _)
          have h2 : P x < P xHi := lt_of_lt_of_le hlt (min_le_right _ _)
          have hid : (P x - P xLo) * (xHi - x) + (P x - P xHi) * (x - xLo) =
              (-q2) * (x - xLo) * (xHi - x) * (xHi - xLo) := by
            dsimp [P]; ring
          have hrhs_nn : 0 ≤ (-q2) * (x - xLo) * (xHi - x) * (xHi - xLo) := by
            have : 0 ≤ -q2 := by linarith
            have : 0 ≤ x - xLo := by linarith
            have : 0 ≤ xHi - x := by linarith
            have : 0 ≤ xHi - xLo := by linarith
            positivity
          have hlhs_neg : (P x - P xLo) * (xHi - x) + (P x - P xHi) * (x - xLo) < 0 := by
            nlinarith
          linarith
    · rw [if_neg hnp]
      have hxIv : Bmem (B.hull xLoB xHiB) x :=
        Bmem_hull hlo hhi
          ⟨le_trans (min_le_left _ _) hx.1, le_trans hx.2 (le_max_right _ _)⟩
      have hvIv : Bmem (B.add q0B (B.mul (B.hull xLoB xHiB)
          (B.add q1B (B.mul q2B (B.hull xLoB xHiB))))) (P x) :=
        Bmem_add hq0 (Bmem_mul hxIv (Bmem_add hq1 (Bmem_mul hq2 hxIv)))
      exact ⟨min (min (P xLo) (P xHi)) (P x), Bmem_min hbest hvIv, min_le_right _ _⟩

end YuHalf.Kernel

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Cert.Check0Eval`: Check 0 Pure-Core Verifier (Kernel Concavity & Monotonicity)

Pure Lean 4 core (`YuHalf.Cert.KernelEval` only — zero Mathlib imports, zero external data).
Implements `check0All : Bool`, matching `run_check0()` in `refs/adel_090_1_gm/cert_yu_gm_arb.py`
(lines 561–654):
* **0a (`checkBands`)**: Contiguous rational band partition of `(0, 1/20]` across all 19 bands,
  with `1/2 < α < 1` and `0 < μ < Λ`.
* **0b (`checkConcavity`)**:
  - `w₀(t) > 0` and `1 - t² w₀(t) > 0` across 16 uniform subintervals of `[0, 1/4]`
    (certifying `-G''(p) > 0` on `(0, 1/16]` and `[15/16, 1)`).
  - `-G''(p) > 0` across `[1/16, 15/16]` via bounded-depth dyadic bisection (`B.midPt`).
* **0c (`checkGtildeDeriv`)**: `gtilde'(t) < 0` on `[0, 1/8]` (8 subintervals) and `gtilde(1/8) > 0`.
* **0d (`checkKOdeMono`)**: `f(t) > 0`, `f'(t) < 0`, and `d/dt [K_ode(t²)] > 0` on `[0, 1/4]`
  (16 subintervals), certifying strict monotonicity of `K_ode(d)` and `d / s(d)²` on `[0, 1/16]`.
* **0e (`checkCornerBounds`)**: Corner-constant sign conditions for Check 2 (`c_d0`, `c_t0_small`).
-/

namespace YuHalf.Cert.Check0Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval

/-! ## 0a. Exact Rational Band Partition Check -/

def checkBandWellFormed (b : BandSpec) : Bool :=
  band (Nat.blt 0 b.dLo.den)
    (band (Nat.blt 0 b.dHi.den)
      (band (Nat.blt 0 b.al.den)
        (band (Nat.blt 0 b.mu.den)
          (band (Nat.blt 0 b.lam.den)
            (band (decide (0 ≤ b.dLo.num))
              (band (decide (0 < b.mu.num))
                (band (decide (b.dLo.num * Int.ofNat b.dHi.den < b.dHi.num * Int.ofNat b.dLo.den))
                  (band (decide (Int.ofNat b.al.den < b.al.num * 2))
                    (band (decide (b.al.num < Int.ofNat b.al.den))
                      (decide (b.mu.num * Int.ofNat b.lam.den < b.lam.num * Int.ofNat b.mu.den)))))))))))

def checkBandChain : List BandSpec → Bool
  | [] => false
  | [b] =>
    band (checkBandWellFormed b)
      (decide (b.dHi.num * 20 = Int.ofNat b.dHi.den))
  | b1 :: b2 :: rest =>
    band (checkBandWellFormed b1)
      (band (decide (b1.dHi.num * Int.ofNat b2.dLo.den = b2.dLo.num * Int.ofNat b1.dHi.den))
        (checkBandChain (b2 :: rest)))

def checkBands : Bool :=
  match allBands with
  | [] => false
  | b0 :: _ =>
    band (decide (b0.dLo.num = 0)) (checkBandChain allBands)

/-! ## 0b. Global Strict Concavity `G''(p) < 0` on `(0, 1)` -/

def checkW0Loop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
    let (pj0, pj1, pj2) := psiJet tk
    let w0 := B.div
      (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five tk) pj1))
        (B.mul (B.sq tk) pj2))
      B.four
    let rem := B.sub B.one (B.mul (B.sq tk) w0)
    band (band (B.pos w0) (B.pos rem)) (checkW0Loop k)

def checkNegGppRec : Nat → B → B → Bool
  | 0, pa, pb => B.pos (B.neg (GJet (B.hull pa pb)).2.2)
  | fuel + 1, pa, pb =>
    let negGpp := B.neg (GJet (B.hull pa pb)).2.2
    bsel (B.pos negGpp) true
      (let pm := B.midPt pa pb
       band (checkNegGppRec fuel pa pm) (checkNegGppRec fuel pm pb))

def checkNegGppInteriorLoop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let pa := B.ofRat (Int.ofNat (Nat.add 4 k)) 64
    let pb := B.ofRat (Int.ofNat (Nat.add 5 k)) 64
    band (checkNegGppRec 6 pa pb) (checkNegGppInteriorLoop k)

def checkConcavity : Bool :=
  band (checkW0Loop 16) (checkNegGppInteriorLoop 56)

/-! ## 0c. Strict Monotonicity `gtilde'(t) < 0` on `[0, 1/8]` and `gtilde(1/8) > 0` -/

def checkGtildeDerivLoop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
    let (pj0, pj1, _) := psiJet tk
    let sq := B.sqrt (B.sub B.one (B.sq tk))
    let gtp := B.add
      (B.sub (B.neg fourL) (B.div B.four (B.mul sq (B.add B.one sq))))
      (B.add (B.mul (B.mul B.two tk) pj0) (B.mul (B.sq tk) pj1))
    band (B.negPred gtp) (checkGtildeDerivLoop k)

def checkGtilde : Bool :=
  band (checkGtildeDerivLoop 8) (B.pos (gtildeVal (B.ofRat 1 8)))

/-! ## 0d. Strict Monotonicity of `K_ode(t²)` and `d / s(d)²` on `t ∈ [0, 1/4]` -/

def j1Sqrt (a : B × B) : B × B :=
  let s := B.sqrt a.1
  (s, B.div a.2 (B.mul B.two s))

def j1Mul (a b : B × B) : B × B :=
  (B.mul a.1 b.1, B.add (B.mul a.2 b.1) (B.mul a.1 b.2))

def j1Div (a b : B × B) : B × B :=
  (B.div a.1 b.1, B.div (B.sub (B.mul a.2 b.1) (B.mul a.1 b.2)) (B.sq b.1))

def checkKOdeLoop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
    let om : B × B := (B.sub B.one (B.sq tk), B.neg (B.mul B.two tk))
    let sq := j1Sqrt om
    let den1 : B × B := (B.add B.one sq.1, sq.2)
    let frac := j1Div (tk, B.one) den1
    let f : B × B := (B.sub B.one frac.1, B.neg frac.2)
    let kodeJ := j1Div om (j1Mul f f)
    band (band (B.pos f.1) (band (B.negPred f.2) (B.pos kodeJ.2))) (checkKOdeLoop k)

/-! ## 0e. Corner-Constant Sign Conditions -/

def checkCornerBounds : Bool :=
  let cD0 := precomputeCornerConsts (B.ofRat 1 16) 8
  let cT0Small := precomputeCornerConsts (B.ofRat 1 64) 4
  band (B.pos cD0.w0Lo)
    (band (B.nonneg cD0.psiHi)
      (band (B.pos cD0.phi1Hi)
        (band (B.lt (B.mul B.two (B.mul cD0.cgHi (B.ofRat 1 16))) B.one)
          (B.pos (B.sub B.one (B.div cT0Small.cgHi (B.ofInt 64)))))))

/-- Master Check 0 certificate predicate. -/
def check0All : Bool :=
  band checkBands
    (band checkConcavity
      (band checkGtilde
        (band (checkKOdeLoop 16) checkCornerBounds)))

theorem check0All_true : check0All = true := by decide +kernel

end YuHalf.Cert.Check0Eval


