-- Prove2me | Definitions.hex_44.hex_3c.Def_YuHalf_ChainBundle06
-- name    : YuHalf_ChainBundle06
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T01:42:51.841137+00:00
-- url     : https://prove2.me/theorems/443c3acb-3b27-5727-8e23-82215d09bc18

import Mathlib.Data.Real.Basic

import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Tactic.Ring

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.GCongr

import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.CategoryTheory.Preadditive.Basic

import Mathlib.Data.Nat.Cast.Order.Ring

import Mathlib.Geometry.Manifold.PartitionOfUnity

import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Data.Fin.Basic

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.LinearCombination

import Mathlib.Algebra.AddConstMap.Basic

import Mathlib.Algebra.Order.GroupWithZero.Canonical

import Mathlib.Computability.Primrec.Basic

import Mathlib.Data.PFunctor.Multivariate.M

import Mathlib.Data.Set.Basic

import Mathlib.Logic.Denumerable

import Mathlib.Order.Interval.Set.Defs

import Mathlib.Order.SuccPred.Basic

import Mathlib.Algebra.SkewMonoidAlgebra.Single

import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Defs

import Mathlib.Data.Finset.Erase

import Mathlib.Data.Finset.Filter

import Mathlib.Data.Finset.Max

import Mathlib.Data.Fintype.Defs

import Mathlib.Logic.Function.Basic

import Mathlib.MeasureTheory.Measure.MeasureSpace

import Definitions.hex_16.hex_71.Def_YuHalf_ChainBundle03

import Definitions.hex_02.hex_f2.Def_YuHalf_ChainBundle05

import Definitions.hex_a7.hex_cb.Def_YuHalf_ChainBundle02

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Hypercontractivity for `p = 4, 6` and Rademacher moments (blueprint F4, F5)

Contracts:
* Bonami's hypercontractive inequality `‖T_σ h‖_p ≤ ‖h‖_2` for `(p, σ²) = (4, 1/3), (6, 1/5)`, stated without
  `rpow` as `E (T_σ h)^4 ≤ (E h²)²` and `E (T_σ h)^6 ≤ (E h²)³` ((M) (7.1), [17, Ch. 9]); suggested proof:
  induction over coordinates, the two-point coefficient comparison, Minkowski in `L²`/`L³`.
* The consequence (7.2) for functions supported on Fourier levels `≥ d`.
* Moments of Rademacher sums `Z = Σ_i b_i x_i`: exact `E Z^{2m}` for `m ≤ 5` in power sums
  `σ_p = Σ_i b_i^p` ((M) Lemma 7.5 proof), and `E Z^{2m} ≤ (2m-1)!! (Σ b_i²)^m` ((M) Lemma 7.4).

Proofs (worker W3; helpers in `QStab/Fourier/HCAux.lean`, namespace `QStab.HC`):
* Bonami: induction over the coordinates (`HC.cube_induction`); writing `h = a + x_new b`, one has
  `T_σ h = T_σ a + σ x_new T_σ b`, the two-point inequality bounds the average over `x_new` of
  `(T_σ h)^{2k}` by `((T_σ a)² + (T_σ b)²)^k`, and Minkowski in `L^k` (`k = 2, 3`, polynomial forms
  of Cauchy–Schwarz/Hölder) plus the induction hypothesis give `(E a² + E b²)^k = (E h²)^k`.
* (7.2): `T_ρ = T_σ T_{ρ/σ}` with `σ² = 1/(p-1)` (semigroup law `HC.T_T`, from the Walsh expansion), and
  `E (T_τ h)² = Σ_S τ^{2|S|} ĥ(S)² ≤ τ^{2d} E h²` (`HC.E_T_sq_le_of_level`); `ρ = 0` needs no special case.
* Rademacher moments: induction over the coordinates (`HC.radSum_induction`); adding a coordinate with
  weight `β` gives `E Z^{2k} = Σ_j C(2k,2j) β^{2j} E Z'^{2k-2j}` (odd powers cancel). The exact moments
  follow by `ring`; the Gaussian domination uses `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`
  (`HC.choose_mul_dfac_le`) and the binomial theorem.
-/

namespace QStab

open Finset

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Hypercontractivity -/

theorem hypercontractive_four {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3) (h : (ι → Bool) → ℝ) :
    E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 :=
  HC.hc4_all hσ ι h

theorem hypercontractive_six {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5) (h : (ι → Bool) → ℝ) :
    E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 :=
  HC.hc6_all hσ ι h

/-- (M) (7.2) for `p = 4`: if `ĥ(S) = 0` for `|S| < d` and `3ρ² ≤ 1`, then
`E (T_ρ h)^4 ≤ (3ρ²)^{2d} (E h²)²`. -/
theorem hypercontractive_four_level {ρ : ℝ} (hρ : 3 * ρ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T ρ h x ^ 4) ≤ (3 * ρ ^ 2) ^ (2 * d) * E (fun x => h x ^ 2) ^ 2 := by
  -- `T_ρ = T_σ T_τ` with `σ = √3/3 = 3^{-1/2}` and `τ = √3 ρ`.
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 3 / 3) ^ 2 ≤ 1 / 3 := by
    rw [div_pow, hs3]
    norm_num
  have hτ : (Real.sqrt 3 * ρ) ^ 2 = 3 * ρ ^ 2 := by rw [mul_pow, hs3]
  have hστ : Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = ρ := by
    rw [show Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = Real.sqrt 3 ^ 2 / 3 * ρ by ring, hs3]
    ring
  have hT : (fun x => T ρ h x ^ 4) =
      (fun x => T (Real.sqrt 3 / 3) (T (Real.sqrt 3 * ρ) h) x ^ 4) := by
    funext x
    rw [HC.T_T, hστ]
  have h1 := hypercontractive_four hσ (T (Real.sqrt 3 * ρ) h)
  have h2 := HC.E_T_sq_le_of_level (τ := Real.sqrt 3 * ρ) (by rw [hτ]; exact hρ) d h hd
  rw [hτ] at h2
  have h0 : 0 ≤ E (fun x => T (Real.sqrt 3 * ρ) h x ^ 2) := HC.E_nonneg_of fun x => sq_nonneg _
  rw [hT]
  calc _ ≤ E (fun x => T (Real.sqrt 3 * ρ) h x ^ 2) ^ 2 := h1
    _ ≤ ((3 * ρ ^ 2) ^ d * E (fun x => h x ^ 2)) ^ 2 := by gcongr
    _ = (3 * ρ ^ 2) ^ (2 * d) * E (fun x => h x ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm d 2]

/-- (M) (7.2) for `p = 6`: if `ĥ(S) = 0` for `|S| < d` and `5ρ² ≤ 1`, then
`E (T_ρ h)^6 ≤ (5ρ²)^{3d} (E h²)³`. -/
theorem hypercontractive_six_level {ρ : ℝ} (hρ : 5 * ρ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T ρ h x ^ 6) ≤ (5 * ρ ^ 2) ^ (3 * d) * E (fun x => h x ^ 2) ^ 3 := by
  -- `T_ρ = T_σ T_τ` with `σ = √5/5 = 5^{-1/2}` and `τ = √5 ρ`.
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 5 / 5) ^ 2 ≤ 1 / 5 := by
    rw [div_pow, hs5]
    norm_num
  have hτ : (Real.sqrt 5 * ρ) ^ 2 = 5 * ρ ^ 2 := by rw [mul_pow, hs5]
  have hστ : Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = ρ := by
    rw [show Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = Real.sqrt 5 ^ 2 / 5 * ρ by ring, hs5]
    ring
  have hT : (fun x => T ρ h x ^ 6) =
      (fun x => T (Real.sqrt 5 / 5) (T (Real.sqrt 5 * ρ) h) x ^ 6) := by
    funext x
    rw [HC.T_T, hστ]
  have h1 := hypercontractive_six hσ (T (Real.sqrt 5 * ρ) h)
  have h2 := HC.E_T_sq_le_of_level (τ := Real.sqrt 5 * ρ) (by rw [hτ]; exact hρ) d h hd
  rw [hτ] at h2
  have h0 : 0 ≤ E (fun x => T (Real.sqrt 5 * ρ) h x ^ 2) := HC.E_nonneg_of fun x => sq_nonneg _
  rw [hT]
  calc _ ≤ E (fun x => T (Real.sqrt 5 * ρ) h x ^ 2) ^ 3 := h1
    _ ≤ ((5 * ρ ^ 2) ^ d * E (fun x => h x ^ 2)) ^ 3 := by gcongr
    _ = (5 * ρ ^ 2) ^ (3 * d) * E (fun x => h x ^ 2) ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm d 3]

/-! ## Rademacher sums -/

/-- The Rademacher sum `Z(x) = Σ_i b_i x_i`. -/
def radSum (b : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ i, b i * sgn (x i)

/-- Power sums `σ_p = Σ_i b_i^p`. -/
def pow_sum (b : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ i, b i ^ p

namespace HC

section Rad

variable {α : Type u} [Fintype α]

lemma radSum_ocons (b : Option α → ℝ) (c : Bool) (x : α → Bool) :
    radSum b (ocons c x) = radSum (fun i => b (some i)) x + b none * sgn c := by
  simp only [radSum, Fintype.sum_option, ocons_none, ocons_some]
  ring

lemma pow_sum_option (b : Option α → ℝ) (p : ℕ) :
    pow_sum b p = b none ^ p + pow_sum (fun i => b (some i)) p := by
  simp only [pow_sum, Fintype.sum_option]

lemma pow_sum_two_nonneg (b : α → ℝ) : 0 ≤ pow_sum b 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (b i)

/-- Adding a coordinate of weight `β = b none`: `E Z^k = E[((Z' + β)^k + (Z' - β)^k)/2]`. -/
lemma E_radSum_pow_option [DecidableEq α] (b : Option α → ℝ) (k : ℕ) :
    E (fun x => radSum b x ^ k) = E (fun x => ((radSum (fun i => b (some i)) x + b none) ^ k +
      (radSum (fun i => b (some i)) x - b none) ^ k) / 2) := by
  rw [E_option, E_half_add]
  congr 1
  funext x
  simp only [radSum_ocons, sgn, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg,
    ← sub_eq_add_neg]

variable {β : Type*} [Fintype β]

lemma radSum_comp_equiv (e : α ≃ β) (b : β → ℝ) (x : α → Bool) :
    radSum (b ∘ e) x = radSum b (x ∘ e.symm) := by
  unfold radSum
  rw [← Equiv.sum_comp e (fun j => b j * sgn ((x ∘ e.symm) j))]
  simp

lemma pow_sum_comp_equiv (e : α ≃ β) (b : β → ℝ) (p : ℕ) : pow_sum (b ∘ e) p = pow_sum b p := by
  unfold pow_sum
  exact Equiv.sum_comp e (fun j => b j ^ p)

end Rad

/-- Induction principle for statements about the moments `k ↦ E Z^k` and power sums `p ↦ σ_p` of a
Rademacher sum, over all finite index types. -/
theorem radSum_induction {Φ : (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    (h_empty : Φ (fun k => (0 : ℝ) ^ k) (fun _ => 0))
    (h_option : ∀ (α : Type u) [Fintype α] [DecidableEq α] (b : Option α → ℝ),
      Φ (fun k => E (fun x => radSum (fun i => b (some i)) x ^ k))
        (pow_sum (fun i => b (some i))) →
      Φ (fun k => E (fun x => radSum b x ^ k)) (pow_sum b))
    (α : Type u) [Fintype α] [DecidableEq α] (b : α → ℝ) :
    Φ (fun k => E (fun x => radSum b x ^ k)) (pow_sum b) := by
  revert b
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ b : α → ℝ, Φ (fun k => E (fun x => radSum b x ^ k)) (pow_sum b)) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα b
    have h1 := hα (b ∘ e)
    have hm : (fun k => E (fun x => radSum (b ∘ e) x ^ k)) =
        (fun k => E (fun x => radSum b x ^ k)) := by
      funext k
      rw [← E_comp_equiv e (fun z => radSum b z ^ k)]
      congr 1
      funext x
      rw [radSum_comp_equiv]
    have hp : pow_sum (b ∘ e) = pow_sum b := funext fun p => pow_sum_comp_equiv e b p
    rwa [hm, hp] at h1
  · intro α _ _ _ b
    have hm : (fun k => E (fun x => radSum b x ^ k)) = fun k => (0 : ℝ) ^ k := by
      funext k
      rw [E_of_isEmpty _ (fun _ => true)]
      simp [radSum]
    have hp : pow_sum b = fun _ => 0 := by
      funext p
      simp [pow_sum]
    rw [hm, hp]
    exact h_empty
  · intro α _ _ ih b
    exact h_option α b (ih _)

end HC

theorem E_radSum_pow_two (b : ι → ℝ) : E (fun x => radSum b x ^ 2) = pow_sum b 2 := by
  refine HC.radSum_induction (Φ := fun M s => M 2 = s 2) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  rw [HC.E_radSum_pow_option, HC.pow_sum_option, ← ih]
  generalize radSum (fun i => b (some i)) = z
  rw [show (fun x => ((z x + b none) ^ 2 + (z x - b none) ^ 2) / 2) =
    (fun x => z x ^ 2 + b none ^ 2) from funext fun x => by ring, E_add, E_const]
  ring

theorem E_radSum_pow_four (b : ι → ℝ) :
    E (fun x => radSum b x ^ 4) = 3 * pow_sum b 2 ^ 2 - 2 * pow_sum b 4 := by
  refine HC.radSum_induction (Φ := fun M s => M 4 = 3 * s 2 ^ 2 - 2 * s 4) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 ⊢
  rw [show (fun x => ((z x + b none) ^ 4 + (z x - b none) ^ 4) / 2) =
    (fun x => z x ^ 4 + 6 * b none ^ 2 * z x ^ 2 + b none ^ 4) from funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2]
  ring

theorem E_radSum_pow_six (b : ι → ℝ) :
    E (fun x => radSum b x ^ 6) =
      15 * pow_sum b 2 ^ 3 - 30 * pow_sum b 2 * pow_sum b 4 + 16 * pow_sum b 6 := by
  refine HC.radSum_induction (Φ := fun M s => M 6 = 15 * s 2 ^ 3 - 30 * s 2 * s 4 + 16 * s 6)
    (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 ⊢
  rw [show (fun x => ((z x + b none) ^ 6 + (z x - b none) ^ 6) / 2) =
    (fun x => z x ^ 6 + 15 * b none ^ 2 * z x ^ 4 + 15 * b none ^ 4 * z x ^ 2 + b none ^ 6) from
    funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4]
  ring

theorem E_radSum_pow_eight (b : ι → ℝ) :
    E (fun x => radSum b x ^ 8) =
      105 * pow_sum b 2 ^ 4 - 420 * pow_sum b 2 ^ 2 * pow_sum b 4 + 140 * pow_sum b 4 ^ 2 +
        448 * pow_sum b 2 * pow_sum b 6 - 272 * pow_sum b 8 := by
  refine HC.radSum_induction (Φ := fun M s => M 8 = 105 * s 2 ^ 4 - 420 * s 2 ^ 2 * s 4 +
    140 * s 4 ^ 2 + 448 * s 2 * s 6 - 272 * s 8) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  have h6 := E_radSum_pow_six (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 h6 ⊢
  rw [show (fun x => ((z x + b none) ^ 8 + (z x - b none) ^ 8) / 2) =
    (fun x => z x ^ 8 + 28 * b none ^ 2 * z x ^ 6 + 70 * b none ^ 4 * z x ^ 4 +
      28 * b none ^ 6 * z x ^ 2 + b none ^ 8) from funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4, h6]
  ring

theorem E_radSum_pow_ten (b : ι → ℝ) :
    E (fun x => radSum b x ^ 10) =
      945 * pow_sum b 2 ^ 5 - 6300 * pow_sum b 2 ^ 3 * pow_sum b 4 +
        6300 * pow_sum b 2 * pow_sum b 4 ^ 2 + 10080 * pow_sum b 2 ^ 2 * pow_sum b 6 -
        6720 * pow_sum b 4 * pow_sum b 6 - 12240 * pow_sum b 2 * pow_sum b 8 + 7936 * pow_sum b 10 := by
  refine HC.radSum_induction (Φ := fun M s => M 10 = 945 * s 2 ^ 5 - 6300 * s 2 ^ 3 * s 4 +
    6300 * s 2 * s 4 ^ 2 + 10080 * s 2 ^ 2 * s 6 - 6720 * s 4 * s 6 - 12240 * s 2 * s 8 +
    7936 * s 10) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  have h6 := E_radSum_pow_six (fun i => b (some i))
  have h8 := E_radSum_pow_eight (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 h6 h8 ⊢
  rw [show (fun x => ((z x + b none) ^ 10 + (z x - b none) ^ 10) / 2) =
    (fun x => z x ^ 10 + 45 * b none ^ 2 * z x ^ 8 + 210 * b none ^ 4 * z x ^ 6 +
      210 * b none ^ 6 * z x ^ 4 + 45 * b none ^ 8 * z x ^ 2 + b none ^ 10) from
    funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4, h6, h8]
  ring

/-- Gaussian domination of even moments: `E Z^{2m} ≤ (2m-1)!! (Σ b_i²)^m`. -/
theorem E_radSum_pow_le (b : ι → ℝ) (m : ℕ) :
    E (fun x => radSum b x ^ (2 * m)) ≤ ((2 * m - 1).doubleFactorial : ℝ) * pow_sum b 2 ^ m := by
  refine HC.radSum_induction
    (Φ := fun M s => ∀ k : ℕ, M (2 * k) ≤ ((2 * k - 1).doubleFactorial : ℝ) * s 2 ^ k)
    ?_ ?_ ι b m
  · intro k
    rcases k with _ | k
    · simp
    · simp
  · intro α _ _ b ih k
    simp only at ih ⊢
    rw [HC.E_radSum_pow_option, HC.E_even_part, HC.pow_sum_option, add_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcoef : ((2 * k).choose (2 * j) : ℝ) * ((2 * (k - j) - 1).doubleFactorial : ℝ) ≤
        (k.choose j : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) := by
      exact_mod_cast HC.choose_mul_dfac_le k j hjk
    have hs := HC.pow_sum_two_nonneg (fun i => b (some i))
    have hβ : 0 ≤ b none ^ (2 * j) := by
      rw [pow_mul]
      positivity
    have hprod : 0 ≤ b none ^ (2 * j) * pow_sum (fun i => b (some i)) 2 ^ (k - j) :=
      mul_nonneg hβ (pow_nonneg hs _)
    calc ((2 * k).choose (2 * j) * b none ^ (2 * j)) *
          E (fun x => radSum (fun i => b (some i)) x ^ (2 * (k - j)))
        ≤ ((2 * k).choose (2 * j) * b none ^ (2 * j)) *
          (((2 * (k - j) - 1).doubleFactorial : ℝ) *
            pow_sum (fun i => b (some i)) 2 ^ (k - j)) :=
          mul_le_mul_of_nonneg_left (ih (k - j)) (mul_nonneg (Nat.cast_nonneg _) hβ)
      _ = ((2 * k).choose (2 * j) * ((2 * (k - j) - 1).doubleFactorial : ℝ)) *
          (b none ^ (2 * j) * pow_sum (fun i => b (some i)) 2 ^ (k - j)) := by ring
      _ ≤ ((k.choose j : ℝ) * ((2 * k - 1).doubleFactorial : ℝ)) *
          (b none ^ (2 * j) * pow_sum (fun i => b (some i)) 2 ^ (k - j)) :=
          mul_le_mul_of_nonneg_right hcoef hprod
      _ = ((2 * k - 1).doubleFactorial : ℝ) * ((b none ^ 2) ^ j *
          pow_sum (fun i => b (some i)) 2 ^ (k - j) * (k.choose j : ℝ)) := by
        rw [← pow_mul]
        ring

end QStab

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Kernel.Check0`: Analytical Consequences of `check0All_true` (Proposition 3.2)

Connects the pure-core kernel certificate `YuHalf.Cert.Check0Eval.check0All_true` to `ℝ`:
1. Exact 19-band rational partition covering `d ∈ (0, 1/20]` (`ρ ∈ [9/10, 1)`).
2. Global strict concavity `G''(p) < 0` on `(0, 1)`, strict concavity of `G_kern` on `[0, 1]`,
   positivity `G_kern p > 0` on `(0, 1)`, strict decrease of `G_deriv1` on `[0, 1)`, and strict
   increase of `fSh_real` on `[0, 1]`.
3. Positivity and strict decrease of `gtilde_kern` on `[0, 1/8]`.
4. Strict increase of `KOde_real` and `dOverS2_real` on `[0, 1/16]` (`⊇ [0, 1/20]`).
5. Soundness of `GDerivPt`, `GDerivSafe`, `GValEncl`, `shEnclNonneg`, and `precomputeCornerConsts`.
-/

namespace YuHalf.Kernel

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check0Eval

/-! ## Unpacking `check0All_true` and Grid / Loop Helpers -/

private theorem check0_parts :
    checkBands = true ∧
    checkW0Loop 16 = true ∧
    checkNegGppInteriorLoop 56 = true ∧
    checkGtildeDerivLoop 8 = true ∧
    B.pos (gtildeVal (B.ofRat 1 8)) = true ∧
    checkKOdeLoop 16 = true ∧
    checkCornerBounds = true := by
  obtain ⟨h1, r1⟩ := band_eq_true_iff.mp check0All_true
  obtain ⟨h2, r2⟩ := band_eq_true_iff.mp r1
  obtain ⟨h2a, h2b⟩ := band_eq_true_iff.mp h2
  obtain ⟨h3, r3⟩ := band_eq_true_iff.mp r2
  obtain ⟨h3a, h3b⟩ := band_eq_true_iff.mp h3
  obtain ⟨h4, h5⟩ := band_eq_true_iff.mp r3
  exact ⟨h1, h2a, h2b, h3a, h3b, h4, h5⟩

private theorem nat_grid_cover (P : ℝ → Prop) (e : Nat → ℝ) {n : Nat} (hn : 0 < n)
    (hstep : ∀ k < n, ∀ x, e k ≤ x → x ≤ e (k + 1) → P x)
    {x : ℝ} (h0 : e 0 ≤ x) (hnx : x ≤ e n) : P x := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · exact hstep 0 Nat.zero_lt_one x h0 hnx
    · rcases le_total x (e (m + 1)) with hle | hge
      · exact ih (Nat.succ_pos m) (fun k hk => hstep k (Nat.lt_succ_of_lt hk)) hle
      · exact hstep (m + 1) (Nat.lt_succ_self _) x hge hnx

private theorem Bmem_hull_rat64 (k : Nat) {t : ℝ}
    (hlo : (k : ℝ) / 64 ≤ t) (hhi : t ≤ ((k + 1 : Nat) : ℝ) / 64) :
    Bmem (B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)) t := by
  have ha : Bmem (B.ofRat (Int.ofNat k) 64) ((k : ℝ) / 64) := by
    simpa using Bmem_ofRat (Int.ofNat k) 64
  have hb : Bmem (B.ofRat (Int.ofNat (k + 1)) 64) (((k + 1 : Nat) : ℝ) / 64) := by
    simpa using Bmem_ofRat (Int.ofNat (k + 1)) 64
  exact Bmem_hull ha hb ⟨le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_right _ _)⟩

private theorem psiJet_sound_proj {tB : B} {t : ℝ}
    (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    Bmem (psiJet tB).1 (psi_kern t) ∧
    Bmem (psiJet tB).2.1 (deriv psi_kern t) ∧
    Bmem (psiJet tB).2.2 (deriv (deriv psi_kern) t) := by
  rcases hpj : psiJet tB with ⟨pj0, pj1, pj2⟩
  have h := psiJet_sound ht ht0 ht1
  rw [hpj] at h
  exact h

/-! ## 0a. Exact 19-Band Partition of `(0, 1/20]` -/

theorem allBands_length : allBands.length = 19 := rfl

private theorem checkBandWellFormed_unpack {b : BandSpec} (h : checkBandWellFormed b = true) :
    0 < b.dLo.den ∧ 0 < b.dHi.den ∧
    0 ≤ b.dLoR ∧ b.dLoR < b.dHiR ∧
    1 / 2 < b.alR ∧ b.alR < 1 ∧
    0 < b.muR ∧ b.muR < b.lamR := by
  unfold checkBandWellFormed at h
  obtain ⟨c1, r⟩ := band_eq_true_iff.mp h
  obtain ⟨c2, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c3, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c4, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c5, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c6, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c7, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c8, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c9, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c10, c11⟩ := band_eq_true_iff.mp r
  have hdLo_den : 0 < b.dLo.den := Eq.mp Nat.blt_eq c1
  have hdHi_den : 0 < b.dHi.den := Eq.mp Nat.blt_eq c2
  have hal_den  : 0 < b.al.den  := Eq.mp Nat.blt_eq c3
  have hmu_den  : 0 < b.mu.den  := Eq.mp Nat.blt_eq c4
  have hlam_den : 0 < b.lam.den := Eq.mp Nat.blt_eq c5
  have hdLo_num : 0 ≤ b.dLo.num := of_decide_eq_true c6
  have hmu_num  : 0 < b.mu.num  := of_decide_eq_true c7
  have hd_lt    : b.dLo.num * Int.ofNat b.dHi.den < b.dHi.num * Int.ofNat b.dLo.den :=
    of_decide_eq_true c8
  have hal_gt   : Int.ofNat b.al.den < b.al.num * 2 := of_decide_eq_true c9
  have hal_lt   : b.al.num < Int.ofNat b.al.den := of_decide_eq_true c10
  have hmu_lt   : b.mu.num * Int.ofNat b.lam.den < b.lam.num * Int.ofNat b.mu.den :=
    of_decide_eq_true c11
  have hdLo_denR : (0 : ℝ) < b.dLo.den := Nat.cast_pos.mpr hdLo_den
  have hdHi_denR : (0 : ℝ) < b.dHi.den := Nat.cast_pos.mpr hdHi_den
  have hal_denR  : (0 : ℝ) < b.al.den  := Nat.cast_pos.mpr hal_den
  have hmu_denR  : (0 : ℝ) < b.mu.den  := Nat.cast_pos.mpr hmu_den
  have hlam_denR : (0 : ℝ) < b.lam.den := Nat.cast_pos.mpr hlam_den
  refine ⟨hdLo_den, hdHi_den, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold BandSpec.dLoR RatPair.toR
    exact div_nonneg (by exact_mod_cast hdLo_num) hdLo_denR.le
  · unfold BandSpec.dLoR BandSpec.dHiR RatPair.toR
    rw [div_lt_div_iff₀ hdLo_denR hdHi_denR]
    exact_mod_cast hd_lt
  · unfold BandSpec.alR RatPair.toR
    rw [div_lt_div_iff₀ (by positivity) hal_denR]
    have hal_gtR : (b.al.den : ℝ) < (b.al.num : ℝ) * 2 := by exact_mod_cast hal_gt
    linarith
  · unfold BandSpec.alR RatPair.toR
    rw [div_lt_one hal_denR]
    exact_mod_cast hal_lt
  · unfold BandSpec.muR RatPair.toR
    exact div_pos (by exact_mod_cast hmu_num) hmu_denR
  · unfold BandSpec.muR BandSpec.lamR RatPair.toR
    rw [div_lt_div_iff₀ hmu_denR hlam_denR]
    exact_mod_cast hmu_lt

private theorem checkBandChain_head_wf {b : BandSpec} {rest : List BandSpec}
    (h : checkBandChain (b :: rest) = true) : checkBandWellFormed b = true := by
  cases rest with
  | nil => exact (band_eq_true_iff.mp h).1
  | cons b2 rest' => exact (band_eq_true_iff.mp h).1

private theorem checkBandChain_valid :
    ∀ (l : List BandSpec), checkBandChain l = true → ∀ (i : Fin l.length), (l.get i).Valid
  | [], h, _ => Bool.noConfusion h
  | [b], h, ⟨0, _⟩ => by
    obtain ⟨hwf, hhi⟩ := band_eq_true_iff.mp h
    obtain ⟨_, hdHi_den, h1, h2, h3, h4, h5, h6⟩ := checkBandWellFormed_unpack hwf
    have hhi_eq : (b.dHi.num : ℝ) * 20 = (b.dHi.den : ℝ) := by
      exact_mod_cast of_decide_eq_true hhi
    have hdHi_denR : (0 : ℝ) < b.dHi.den := Nat.cast_pos.mpr hdHi_den
    have hdHi_le : b.dHiR ≤ 1 / 20 := by
      unfold BandSpec.dHiR RatPair.toR
      have : (b.dHi.num : ℝ) / (b.dHi.den : ℝ) = 1 / 20 := by
        rw [div_eq_div_iff hdHi_denR.ne' (by norm_num)]; linarith
      linarith
    exact ⟨h1, h2, hdHi_le, h3, h4, h5, h6⟩
  | [b], _, ⟨n + 1, hi⟩ => absurd hi (by simp)
  | b1 :: b2 :: rest, h, i => by
    obtain ⟨hwf1, r1⟩ := band_eq_true_iff.mp h
    obtain ⟨hjoin, hchain⟩ := band_eq_true_iff.mp r1
    have ih := checkBandChain_valid (b2 :: rest) hchain
    rcases i with ⟨_ | k, hk⟩
    · obtain ⟨_, hdHi1_den, h1, h2, h3, h4, h5, h6⟩ := checkBandWellFormed_unpack hwf1
      have hwf2 := checkBandChain_head_wf hchain
      obtain ⟨hdLo2_den, _, _, _, _, _, _, _⟩ := checkBandWellFormed_unpack hwf2
      have hb2_valid : b2.Valid := ih ⟨0, Nat.succ_pos _⟩
      have hjoinR : (b1.dHi.num : ℝ) * (b2.dLo.den : ℝ) =
          (b2.dLo.num : ℝ) * (b1.dHi.den : ℝ) := by
        exact_mod_cast of_decide_eq_true hjoin
      have hdHi1_eq : b1.dHiR = b2.dLoR := by
        unfold BandSpec.dHiR BandSpec.dLoR RatPair.toR
        rw [div_eq_div_iff (Nat.cast_pos.mpr hdHi1_den).ne' (Nat.cast_pos.mpr hdLo2_den).ne']
        exact hjoinR
      have hdHi1_le : b1.dHiR ≤ 1 / 20 := by
        linarith [hb2_valid.dLo_lt_dHi, hb2_valid.dHi_le_max, hdHi1_eq]
      exact ⟨h1, h2, hdHi1_le, h3, h4, h5, h6⟩
    · exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem band_valid (i : Fin 19) : (allBands.get (i.cast allBands_length.symm)).Valid := by
  have hb := check0_parts.1
  unfold checkBands at hb
  exact checkBandChain_valid allBands (band_eq_true_iff.mp hb).2 (i.cast allBands_length.symm)

private theorem checkBandChain_cover :
    ∀ (b1 : BandSpec) (rest : List BandSpec),
      checkBandChain (b1 :: rest) = true →
      ∀ {d : ℝ}, b1.dLoR ≤ d → d ≤ 1 / 20 →
        ∃ i : Fin (b1 :: rest).length,
          ((b1 :: rest).get i).dLoR ≤ d ∧ d ≤ ((b1 :: rest).get i).dHiR
  | b, [], h, d, hdLo, hdHi => by
    obtain ⟨hwf, hhi⟩ := band_eq_true_iff.mp h
    obtain ⟨_, hdHi_den, _, _, _, _, _, _⟩ := checkBandWellFormed_unpack hwf
    have hhi_eq : (b.dHi.num : ℝ) * 20 = (b.dHi.den : ℝ) := by
      exact_mod_cast of_decide_eq_true hhi
    have hdHi_eq : b.dHiR = 1 / 20 := by
      unfold BandSpec.dHiR RatPair.toR
      rw [div_eq_div_iff (Nat.cast_pos.mpr hdHi_den).ne' (by norm_num)]
      linarith
    exact ⟨⟨0, Nat.zero_lt_one⟩, hdLo, hdHi_eq ▸ hdHi⟩
  | b1, b2 :: rest, h, d, hdLo, hdHi => by
    obtain ⟨hwf1, r1⟩ := band_eq_true_iff.mp h
    obtain ⟨hjoin, hchain⟩ := band_eq_true_iff.mp r1
    obtain ⟨_, hdHi1_den, _, _, _, _, _, _⟩ := checkBandWellFormed_unpack hwf1
    obtain ⟨hdLo2_den, _, _, _, _, _, _, _⟩ :=
      checkBandWellFormed_unpack (checkBandChain_head_wf hchain)
    have hjoinR : (b1.dHi.num : ℝ) * (b2.dLo.den : ℝ) =
        (b2.dLo.num : ℝ) * (b1.dHi.den : ℝ) := by
      exact_mod_cast of_decide_eq_true hjoin
    have hdHi1_eq : b1.dHiR = b2.dLoR := by
      unfold BandSpec.dHiR BandSpec.dLoR RatPair.toR
      rw [div_eq_div_iff (Nat.cast_pos.mpr hdHi1_den).ne' (Nat.cast_pos.mpr hdLo2_den).ne']
      exact hjoinR
    rcases le_total d b1.dHiR with hle | hge
    · exact ⟨⟨0, Nat.succ_pos _⟩, hdLo, hle⟩
    · obtain ⟨j, hj1, hj2⟩ := checkBandChain_cover b2 rest hchain (hdHi1_eq ▸ hge) hdHi
      exact ⟨j.succ, hj1, hj2⟩

private theorem checkBands_list_cover (l : List BandSpec)
    (h : (match l with
      | [] => false
      | b0 :: _ => band (decide (b0.dLo.num = 0)) (checkBandChain l)) = true)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 20) :
    ∃ i : Fin l.length, (l.get i).dLoR ≤ d ∧ d ≤ (l.get i).dHiR := by
  cases l with
  | nil => exact Bool.noConfusion h
  | cons b0 rest =>
    obtain ⟨hd0_eq, hchain⟩ := band_eq_true_iff.mp h
    have hnum0 : b0.dLo.num = 0 := of_decide_eq_true hd0_eq
    have hdLo0 : b0.dLoR = 0 := by unfold BandSpec.dLoR RatPair.toR; simp [hnum0]
    exact checkBandChain_cover b0 rest hchain (hdLo0 ▸ hd0) hd1

theorem allBands_cover {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20) :
    ∃ i : Fin 19,
      let b := allBands.get (i.cast allBands_length.symm)
      b.dLoR ≤ d ∧ d ≤ b.dHiR := by
  obtain ⟨j, hj1, hj2⟩ := checkBands_list_cover allBands check0_parts.1 hd0.le hd1
  refine ⟨j.cast allBands_length, ?_⟩
  have hcast : (j.cast allBands_length).cast allBands_length.symm = j := Fin.ext rfl
  rw [hcast]
  exact ⟨hj1, hj2⟩

/-! ## 0b. Global Strict Concavity of `G_kern` -/

private theorem checkW0Loop_step (n : Nat) (h : checkW0Loop n = true) :
    ∀ k < n,
      let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
      let pj := psiJet tk
      let w0 := B.div
        (B.add (B.add (B.mul B.three pj.1) (B.mul (B.mul B.five tk) pj.2.1))
          (B.mul (B.sq tk) pj.2.2))
        B.four
      let rem := B.sub B.one (B.mul (B.sq tk) w0)
      B.pos w0 = true ∧ B.pos rem = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkW0Loop] at h
    dsimp only at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · exact band_eq_true_iff.mp hstep

theorem w0_pos_and_rem_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    0 < w0_kern t ∧ 0 < 1 - t ^ 2 * w0_kern t := by
  have hloop := checkW0Loop_step 16 check0_parts.2.1
  refine nat_grid_cover (fun x => 0 < w0_kern x ∧ 0 < 1 - x ^ 2 * w0_kern x)
    (fun k => (k : ℝ) / 64) (n := 16) (by omega) ?_
    (by push_cast; linarith) (by push_cast; linarith)
  intro k hk x hx0 hx1
  have hx_nonneg : 0 ≤ x := le_trans (by positivity) hx0
  have hx_le34 : x ≤ 3 / 4 := by
    have hk1 : ((k + 1 : Nat) : ℝ) ≤ 16 := by exact_mod_cast hk
    linarith
  let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
  have htk : Bmem tk x := Bmem_hull_rat64 k hx0 hx1
  obtain ⟨hpj0, hpj1, hpj2⟩ := psiJet_sound_proj htk hx_nonneg hx_le34
  have hw0B : Bmem (B.div
      (B.add (B.add (B.mul B.three (psiJet tk).1)
        (B.mul (B.mul B.five tk) (psiJet tk).2.1))
        (B.mul (B.sq tk) (psiJet tk).2.2)) B.four) (w0_kern x) := by
    unfold w0_kern
    exact Bmem_div
      (Bmem_add
        (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul (Bmem_mul Bmem_five htk) hpj1))
        (Bmem_mul (Bmem_sq htk) hpj2))
      Bmem_four
  have hremB := Bmem_sub Bmem_one (Bmem_mul (Bmem_sq htk) hw0B)
  obtain ⟨hw0_pos, hrem_pos⟩ := hloop k hk
  exact ⟨B.pos_sound hw0_pos hw0B, B.pos_sound hrem_pos hremB⟩

private theorem mem2_mul_two {f f₁ f₂ : ℝ → ℝ} {p : ℝ} {j : Jet2}
    (hj : HasJet2At f f₁ f₂ p j) :
    Bmem (B.mul B.two j.c2) (f₂ p) := by
  have heq : f₂ p = 2 * (f₂ p / 2) := by ring
  rw [heq]
  exact Bmem_mul Bmem_two hj.mem2

private theorem GJet_def (p : B) :
    GJet p = (let j := GTaylor2 p; (j.c0, j.c1, B.mul B.two j.c2)) := by
  delta GJet; rfl

private theorem GJet_snd_snd (p : B) :
    (GJet p).2.2 = B.mul B.two (GTaylor2 p).c2 := by
  rcases h : GTaylor2 p with ⟨c0, c1, c2⟩
  rw [GJet_def, h]

private theorem GJet_d2_mem {qB : B} {p : ℝ}
    (hpB : Bmem qB p) (hp0 : 0 < p) (hp1 : p < 1) :
    Bmem (GJet qB).2.2 (deriv (deriv G_kern) p) := by
  have hm := mem2_mul_two (GTaylor2_sound hpB hp0 hp1)
  rw [GJet_snd_snd]
  exact hm

private theorem brecOn2_succ_apply {α β γ : Type} (k : Nat)
    (F : (t : Nat) → Nat.below (motive := fun _ => α → β → γ) t → α → β → γ)
    (a : α) (b : β) :
    Nat.brecOn (motive := fun _ => α → β → γ) (k + 1) F a b =
      F k.succ (Nat.brecOn.go k F) a b := rfl

private theorem negGpp_def (fuel : Nat) (pa pb : B) :
    checkNegGppRec fuel pa pb =
      Nat.brecOn (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f pa pb := by
  delta checkNegGppRec; rfl

private theorem negGpp_go_fst (fuel : Nat) (pa pb : B) :
    (Nat.brecOn.go (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f).1 pa pb =
      checkNegGppRec fuel pa pb := by
  delta checkNegGppRec; rfl

private theorem checkNegGppRec_zero_of_eq (pa pb : B) (b : Bool)
    (hb : B.pos (B.neg (GJet (B.hull pa pb)).2.2) = b) :
    checkNegGppRec 0 pa pb = b := by
  rw [negGpp_def]
  exact hb

private theorem checkNegGppRec_succ_of_eq (fuel : Nat) (pa pb : B) (b : Bool)
    (hb : B.pos (B.neg (GJet (B.hull pa pb)).2.2) = b) :
    checkNegGppRec (fuel + 1) pa pb =
      bsel b true
        (let pm := B.midPt pa pb
         band (checkNegGppRec fuel pa pm) (checkNegGppRec fuel pm pb)) := by
  rw [negGpp_def, brecOn2_succ_apply]
  change (let negGpp := B.neg (GJet (B.hull pa pb)).2.2
          bsel (B.pos negGpp) true
            (let pm := B.midPt pa pb
             band ((Nat.brecOn.go (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f).1 pa pm)
                  ((Nat.brecOn.go (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f).1 pm pb))) = _
  dsimp only
  rw [hb, negGpp_go_fst, negGpp_go_fst]

private theorem checkNegGppRec_sound (fuel : Nat) :
    ∀ (pa pb : B) {p : ℝ},
      0 < p → p < 1 → pa.lbOf ≤ p → p ≤ pb.ubOf →
      checkNegGppRec fuel pa pb = true → deriv (deriv G_kern) p < 0 := by
  induction fuel with
  | zero =>
    intro pa pb p hp0 hp1 hlo hhi h
    cases hpos : B.pos (B.neg (GJet (B.hull pa pb)).2.2)
    · rw [checkNegGppRec_zero_of_eq pa pb false hpos] at h
      exact Bool.noConfusion h
    · have hm := GJet_d2_mem (Bmem_hull_Icc hlo hhi) hp0 hp1
      exact neg_pos.mp (B.pos_sound hpos (Bmem_neg hm))
  | succ f ih =>
    intro pa pb p hp0 hp1 hlo hhi h
    cases hpos : B.pos (B.neg (GJet (B.hull pa pb)).2.2)
    · rw [checkNegGppRec_succ_of_eq f pa pb false hpos, bsel_false] at h
      obtain ⟨hl, hr⟩ := band_eq_true_iff.mp h
      rcases B.midPt_split hlo hhi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ih pa (B.midPt pa pb) hp0 hp1 h1 h2 hl
      · exact ih (B.midPt pa pb) pb hp0 hp1 h1 h2 hr
    · have hm := GJet_d2_mem (Bmem_hull_Icc hlo hhi) hp0 hp1
      exact neg_pos.mp (B.pos_sound hpos (Bmem_neg hm))

private theorem checkNegGppInteriorLoop_step (n : Nat) (h : checkNegGppInteriorLoop n = true) :
    ∀ k < n,
      checkNegGppRec 6
        (B.ofRat (Int.ofNat (Nat.add 4 k)) 64)
        (B.ofRat (Int.ofNat (Nat.add 5 k)) 64) = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkNegGppInteriorLoop] at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · exact hstep

theorem G_kern_d2_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv (deriv G_kern) p < 0 := by
  rcases le_or_gt p (1 / 16) with hle_lo | hgt_lo
  · set t := Real.sqrt p
    have ht0 : 0 < t := Real.sqrt_pos.mpr hp0
    have htsq : t ^ 2 = p := Real.sq_sqrt hp0.le
    have ht1 : t ≤ 1 / 4 := by nlinarith
    have hd := (G_deriv_corner_zero ht0 (by linarith)).2.1
    rw [htsq] at hd
    have hw0 := (w0_pos_and_rem_pos ht0.le ht1).1
    have hpos : 0 < w0_kern t / t := div_pos hw0 ht0
    linarith
  · rcases le_or_gt (15 / 16) p with hge_hi | hlt_hi
    · set t := Real.sqrt (1 - p)
      have h1mp0 : 0 < 1 - p := by linarith
      have ht0 : 0 < t := Real.sqrt_pos.mpr h1mp0
      have htsq : t ^ 2 = 1 - p := Real.sq_sqrt h1mp0.le
      have ht1 : t ≤ 1 / 4 := by nlinarith
      have hd := (G_deriv_corner_zero ht0 (by linarith)).2.2
      have hp_eq : 1 - t ^ 2 = p := by linarith
      have hrem := (w0_pos_and_rem_pos ht0.le ht1).2
      have hterm1 : 0 < (1 - t ^ 2 * w0_kern t) / t ^ 3 := div_pos hrem (pow_pos ht0 3)
      have hterm2 : 0 < p ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos hp0 _
      rw [hp_eq] at hd
      linarith
    · have hloop := checkNegGppInteriorLoop_step 56 check0_parts.2.2.1
      refine nat_grid_cover (fun x => deriv (deriv G_kern) x < 0)
        (fun k => ((4 + k : Nat) : ℝ) / 64) (n := 56) (by omega) ?_
        (by push_cast; linarith) (by push_cast; linarith)
      intro k hk x hx0 hx1
      have hx_pos : 0 < x := by
        have : (0 : ℝ) < ((4 + k : Nat) : ℝ) / 64 := by positivity
        linarith
      have hx_lt1 : x < 1 := by
        have hk1 : ((4 + (k + 1) : Nat) : ℝ) ≤ 60 := by exact_mod_cast (by omega : 4 + (k + 1) ≤ 60)
        linarith
      set pa := B.ofRat (Int.ofNat (Nat.add 4 k)) 64
      set pb := B.ofRat (Int.ofNat (Nat.add 5 k)) 64
      have hpa_mem := (Bmem_iff_Icc pa (((4 + k : Nat) : ℝ) / 64)).mp
        (by simpa [pa] using Bmem_ofRat (Int.ofNat (4 + k)) 64) (B.ofRat_ok _ _)
      have hk_eq : 4 + (k + 1) = 5 + k := by omega
      have hpb_mem := (Bmem_iff_Icc pb (((4 + (k + 1) : Nat) : ℝ) / 64)).mp
        (by rw [hk_eq]; simpa [pb] using Bmem_ofRat (Int.ofNat (5 + k)) 64) (B.ofRat_ok _ _)
      exact checkNegGppRec_sound 6 pa pb hx_pos hx_lt1
        (le_trans hpa_mem.1 hx0) (le_trans hx1 hpb_mem.2) (hloop k hk)

theorem G_kern_continuousOn : ContinuousOn G_kern (Set.Icc 0 1) := by
  have hb_cont : Continuous b_kern := by
    unfold b_kern
    exact continuous_const.mul
      ((Real.continuous_sqrt.add
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).sub continuous_const)
  have hlam_cont : Continuous (fun p => lam_poly (b_kern p)) := by
    unfold lam_poly
    exact (continuous_const.add (continuous_const.mul hb_cont)).add
      (continuous_const.mul (hb_cont.pow 2))
  have hden_cont : Continuous (fun p => 1 + b_kern p * lam_poly (b_kern p)) :=
    continuous_const.add (hb_cont.mul hlam_cont)
  have hnum_cont : Continuous (fun p : ℝ => 2 * p - 1) :=
    (continuous_const.mul continuous_id).sub continuous_const
  unfold G_kern
  refine hb_cont.continuousOn.mul (continuousOn_const.add ?_)
  refine hnum_cont.continuousOn.div hden_cont.continuousOn ?_
  intro p hp
  linarith [den_G_ge_one hp.1 hp.2]

theorem G_kern_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) G_kern := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) G_kern_continuousOn
  intro p hp
  rw [interior_Icc] at hp
  exact G_kern_d2_neg hp.1 hp.2

theorem G_kern_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < G_kern p := by
  have h := G_kern_strictConcaveOn.2
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    zero_ne_one (sub_pos.mpr hp1) hp0 (by ring)
  simpa [smul_eq_mul, G_kern_zero, G_kern_one] using h

theorem G_kern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ G_kern p := by
  rcases hp0.eq_or_lt with rfl | h0
  · simp [G_kern_zero]
  · rcases hp1.eq_or_lt with rfl | h1
    · simp [G_kern_one]
    · exact (G_kern_pos h0 h1).le

/-! ### Smoothness of `psi_kern` on `[0, 1)` for `G_deriv1` and `gtilde_kern` -/

private theorem c0_ej2_var {p : B} {x : ℝ} (hx : Bmem p x) :
    ExistsJet2At (fun y => y) x (Jet2.var p) :=
  ⟨_, _, HasJet2At.var hx⟩

private theorem c0_ej2_add {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y + g y) x (Jet2.add ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.add hb⟩

private theorem c0_ej2_neg {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => -f y) x (Jet2.neg ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.neg⟩

private theorem c0_ej2_sub {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y - g y) x (Jet2.sub ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.sub hb⟩

private theorem c0_ej2_scale {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv * f y) x (Jet2.scale s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.scale hs⟩

private theorem c0_ej2_addConst {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv + f y) x (Jet2.addConst s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.addConst hs⟩

private theorem c0_ej2_mul {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y * g y) x (Jet2.mul ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.mul hb⟩

private theorem c0_ej2_div {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) (hg : g x ≠ 0) :
    ExistsJet2At (fun y => f y / g y) x (Jet2.div ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.div hb hg⟩

private theorem c0_ej2_sqrt {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hf : 0 < f x) :
    ExistsJet2At (fun y => Real.sqrt (f y)) x (Jet2.sqrt ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.sqrt hf⟩

private theorem c0_ej2_congr {f g : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hfg : ∀ y, f y = g y) :
    ExistsJet2At g x ja := by
  rwa [← funext hfg]

private theorem psi_kern_derivs {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt psi_kern (deriv psi_kern t) t ∧
    HasDerivAt (deriv psi_kern) (deriv (deriv psi_kern) t) t := by
  set tB : B := ⟨0, 0, false⟩
  have ht : Bmem tB t := fun h => Bool.noConfusion h
  have htwoL : Bmem twoL (2 * cL_real) := Bmem_mul Bmem_two Bmem_cL
  have htj := c0_ej2_var ht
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
  have hsq := c0_ej2_sqrt hom h1mt2_pos
  have hden1 := c0_ej2_addConst Bmem_one hsq
  have hden1_ne : 1 + Real.sqrt (1 - t ^ 2) ≠ 0 := by positivity
  have h2t : ExistsJet2At (fun y => 2 * y) t ⟨B.mul B.two tB, B.two, B.zero⟩ :=
    ⟨fun _ => 2, fun _ => 0,
      Filter.Eventually.of_forall fun y =>
        ((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring),
      hasDerivAt_const t (2 : ℝ),
      Bmem_mul Bmem_two ht, Bmem_two, by rw [zero_div]; exact Bmem_zero⟩
  have hfrac1 := c0_ej2_div h2t hden1 hden1_ne
  have hbeta := c0_ej2_addConst Bmem_two (c0_ej2_neg hfrac1)
  have hh := c0_ej2_mul htj hbeta
  have hh2 := c0_ej2_mul hh hh
  have hlam := c0_ej2_addConst Bmem_cL (c0_ej2_add (c0_ej2_scale Bmem_cU hh) (c0_ej2_scale Bmem_cV hh2))
  have ht1' := c0_ej2_div (c0_ej2_scale htwoL (c0_ej2_addConst Bmem_two hbeta)) hden1 hden1_ne
  have hb3 := c0_ej2_mul (c0_ej2_mul hbeta hbeta) hbeta
  have ht2 := c0_ej2_mul hb3 (c0_ej2_addConst Bmem_cU (c0_ej2_scale Bmem_cV hh))
  have ht3 := c0_ej2_mul (c0_ej2_scale Bmem_two hbeta)
    (c0_ej2_addConst (Bmem_neg Bmem_one) (c0_ej2_scale htwoL hlam))
  have hnum := c0_ej2_add (c0_ej2_sub ht1' ht2) ht3
  have hhl := c0_ej2_mul hh hlam
  have hden2_ne :
      1 + (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
        (cL_real + (cU_real * (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) +
          cV_real * ((t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
            (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2)))))))) ≠ 0 := by
    set hval := t * (2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)))
    have hbeta_nonneg : 0 ≤ 2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)) := by
      have hden_gt : 1 < 1 + Real.sqrt (1 - t ^ 2) := by
        linarith [Real.sqrt_pos.mpr h1mt2_pos]
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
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
  have hex : ExistsJet2At psi_kern t _ :=
    c0_ej2_congr (c0_ej2_div hnum (c0_ej2_addConst Bmem_one hhl) hden2_ne) fun y => by
      unfold psi_kern
      dsimp only
      congr 1 <;> ring
  have hj := hex.to_deriv
  exact ⟨hj.deriv1.self_of_nhds, hj.deriv2⟩

private theorem deriv_G_strictAntiOn_Ioo : StrictAntiOn (deriv G_kern) (Set.Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro p hp
    have hj := GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) hp.1 hp.2
    exact hj.deriv2.continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioo] at hp
    exact G_kern_d2_neg hp.1 hp.2

private theorem deriv_G_lt_fourL {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv G_kern p < 4 * cL_real := by
  have hsmall : ∀ {q : ℝ}, 0 < q → q ≤ 1 / 16 → deriv G_kern q < 4 * cL_real := by
    intro q hq0 hq1
    set F := fun z : ℝ => (3 * z * psi_kern z + z ^ 2 * deriv psi_kern z) / 2
    have hF_deriv : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt F (2 * w0_kern z) z := by
      intro z hz
      obtain ⟨hd1, hd2⟩ := psi_kern_derivs hz.1 (by linarith [hz.2])
      have hlin : HasDerivAt (fun u : ℝ => 3 * u) 3 z :=
        ((hasDerivAt_id z).const_mul (3 : ℝ)).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * z) z :=
        (hasDerivAt_pow 2 z).congr_deriv (by ring)
      exact (((hlin.fun_mul hd1).fun_add (hp2.fun_mul hd2)).div_const 2).congr_deriv (by
        unfold w0_kern; ring)
    have hF_mono : StrictMonoOn F (Set.Icc 0 (1 / 4)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 4))
      · exact fun z hz => (hF_deriv z hz).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hF_deriv z ⟨hz.1.le, hz.2.le⟩).deriv]
        have hw0 := (w0_pos_and_rem_pos hz.1.le hz.2.le).1
        linarith
    set t := Real.sqrt q
    have ht0 : 0 < t := Real.sqrt_pos.mpr hq0
    have htsq : t ^ 2 = q := Real.sq_sqrt hq0.le
    have ht1 : t ≤ 1 / 4 := by nlinarith
    have hFt_pos : 0 < F t := by
      have hF0 : F 0 = 0 := by dsimp [F]; ring
      rw [← hF0]
      exact hF_mono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0
    have hd := (G_deriv_corner_zero ht0 (by linarith)).1
    rw [htsq] at hd
    have hF_eq : t * phi1_kern t = F t := by unfold phi1_kern; dsimp [F]; ring
    linarith
  rcases le_or_gt p (1 / 16) with hle | hgt
  · exact hsmall hp0 hle
  · have h1 : deriv G_kern p < deriv G_kern (1 / 16) :=
      deriv_G_strictAntiOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨hp0, hp1⟩ hgt
    have h2 : deriv G_kern (1 / 16) < 4 * cL_real :=
      hsmall (by norm_num) le_rfl
    linarith

theorem G_deriv1_strictAntiOn : StrictAntiOn G_deriv1 (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hxy
  unfold G_deriv1
  rw [if_neg hy_pos.ne']
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rw [if_pos rfl]
    exact deriv_G_lt_fourL hy_pos hy.2
  · rw [if_neg hx_pos.ne']
    exact deriv_G_strictAntiOn_Ioo ⟨hx_pos, hx.2⟩ ⟨hy_pos, hy.2⟩ hxy

theorem fSh_real_strictMonoOn : StrictMonoOn fSh_real (Set.Icc 0 1) := by
  have hcL_pos : (0 : ℝ) < 4 * cL_real := by unfold cL_real; norm_num
  have hcont : ContinuousOn fSh_real (Set.Icc 0 1) := by
    unfold fSh_real
    exact continuousOn_id.sub (G_kern_continuousOn.div_const (4 * cL_real))
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont
  intro p hp
  rw [interior_Icc] at hp
  have hj := GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) hp.1 hp.2
  have hd : HasDerivAt fSh_real (1 - deriv G_kern p / (4 * cL_real)) p :=
    (hasDerivAt_id p).fun_sub (hj.deriv1.self_of_nhds.div_const (4 * cL_real))
  rw [hd.deriv]
  have hlt : deriv G_kern p < 4 * cL_real := deriv_G_lt_fourL hp.1 hp.2
  have hdiv : deriv G_kern p / (4 * cL_real) < 1 := (div_lt_one hcL_pos).mpr hlt
  linarith

/-! ## 0c & 0d. Monotonicity of `gtilde_kern`, `KOde_real`, and `dOverS2_real` -/

private theorem checkGtildeDerivLoop_step (n : Nat) (h : checkGtildeDerivLoop n = true) :
    ∀ k < n,
      let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
      let pj := psiJet tk
      let sq := B.sqrt (B.sub B.one (B.sq tk))
      let gtp := B.add
        (B.sub (B.neg fourL) (B.div B.four (B.mul sq (B.add B.one sq))))
        (B.add (B.mul (B.mul B.two tk) pj.1) (B.mul (B.sq tk) pj.2.1))
      B.negPred gtp = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkGtildeDerivLoop] at h
    dsimp only at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · exact hstep

private theorem gtilde_hasDerivAt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 8) :
    let sq := Real.sqrt (1 - t ^ 2)
    HasDerivAt gtilde_kern
      ((-(4 * cL_real) - 4 / (sq * (1 + sq))) +
        ((2 * t) * psi_kern t + t ^ 2 * deriv psi_kern t)) t := by
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  set sq := Real.sqrt (1 - t ^ 2)
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr h1mt2_pos
  have hsq_ne : sq ≠ 0 := hsq_pos.ne'
  have hden_ne : 1 + sq ≠ 0 := by positivity
  have hsq2 : sq ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt2_pos.le
  obtain ⟨hdPsi, _⟩ := psi_kern_derivs ht0 (by linarith)
  have hom : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * t)) t :=
    ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hd_sq : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2)) (-(2 * t) / (2 * sq)) t :=
    hom.sqrt h1mt2_pos.ne'
  have hd_den : HasDerivAt (fun y : ℝ => 1 + Real.sqrt (1 - y ^ 2)) (-(2 * t) / (2 * sq)) t :=
    hd_sq.const_add (1 : ℝ)
  have hd_4t : HasDerivAt (fun y : ℝ => 4 * y) 4 t :=
    ((hasDerivAt_id t).const_mul (4 : ℝ)).congr_deriv (by ring)
  have hd_frac : HasDerivAt (fun y : ℝ => 4 * y / (1 + Real.sqrt (1 - y ^ 2)))
      (4 / (sq * (1 + sq))) t := by
    have hraw := hd_4t.fun_div hd_den hden_ne
    have heq : (4 * (1 + sq) - 4 * t * (-(2 * t) / (2 * sq))) / (1 + sq) ^ 2 =
        4 / (sq * (1 + sq)) := by
      field_simp [hsq_ne, hden_ne]
      linear_combination hsq2
    exact hraw.congr_deriv heq
  have hd_lin : HasDerivAt (fun y : ℝ => 4 - 4 * cL_real * y) (-(4 * cL_real)) t :=
    (((hasDerivAt_id t).const_mul (4 * cL_real)).const_sub (4 : ℝ)).congr_deriv (by ring)
  have hd_prod : HasDerivAt (fun y : ℝ => y ^ 2 * psi_kern y)
      ((2 * t) * psi_kern t + t ^ 2 * deriv psi_kern t) t := by
    have hp2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    exact hp2.fun_mul hdPsi
  have hsum := (hd_lin.fun_sub hd_frac).fun_add hd_prod
  have hfun_eq : (fun y : ℝ => (4 - 4 * cL_real * y - 4 * y / (1 + Real.sqrt (1 - y ^ 2))) +
      y ^ 2 * psi_kern y) = gtilde_kern := by
    funext y; unfold gtilde_kern; ring
  dsimp only
  rwa [hfun_eq] at hsum

private theorem gtilde_strictAntiOn_aux : StrictAntiOn gtilde_kern (Set.Icc 0 (1 / 8)) := by
  have hloop := checkGtildeDerivLoop_step 8 check0_parts.2.2.2.1
  have hfourL : Bmem fourL (4 * cL_real) := Bmem_mul Bmem_four Bmem_cL
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 8))
  · exact fun t ht => (gtilde_hasDerivAt ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(gtilde_hasDerivAt ht.1.le ht.2.le).deriv]
    refine nat_grid_cover
      (fun x => (-(4 * cL_real) - 4 / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)))) +
        ((2 * x) * psi_kern x + x ^ 2 * deriv psi_kern x) < 0)
      (fun k => (k : ℝ) / 64) (n := 8) (by omega) ?_
      (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])
    intro k hk x hx0 hx1
    have hx_nn : 0 ≤ x := le_trans (by positivity) hx0
    have hx_le34 : x ≤ 3 / 4 := by
      have hk1 : ((k + 1 : Nat) : ℝ) ≤ 8 := by exact_mod_cast hk
      linarith
    have htk := Bmem_hull_rat64 k hx0 hx1
    obtain ⟨hpj0, hpj1, _⟩ := psiJet_sound_proj htk hx_nn hx_le34
    have hsq := Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq htk))
    have hgtp := Bmem_add
      (Bmem_sub (Bmem_neg hfourL) (Bmem_div Bmem_four (Bmem_mul hsq (Bmem_add Bmem_one hsq))))
      (Bmem_add (Bmem_mul (Bmem_mul Bmem_two htk) hpj0) (Bmem_mul (Bmem_sq htk) hpj1))
    exact B.negPred_sound (hloop k hk) hgtp

theorem gtilde_pos_on {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 8) : 0 < gtilde_kern t := by
  have hpos_end : 0 < gtilde_kern (1 / 8) := by
    have hb18 : Bmem (B.ofRat 1 8) ((1 : ℝ) / 8) := by simpa using Bmem_ofRat 1 8
    exact B.pos_sound check0_parts.2.2.2.2.1
      (Bmem_gtildeVal hb18 (by norm_num) (by norm_num))
  rcases ht1.eq_or_lt with rfl | hlt
  · exact hpos_end
  · exact lt_trans hpos_end (gtilde_strictAntiOn_aux ⟨ht0, ht1⟩ ⟨by norm_num, le_rfl⟩ hlt)

theorem gtilde_strictAntiOn : StrictAntiOn gtilde_kern (Set.Icc 0 (1 / 8)) :=
  gtilde_strictAntiOn_aux

/-! ### 1-Jet Helpers for `checkKOdeLoop` -/

private structure HasJet1At (f : ℝ → ℝ) (f' : ℝ) (t : ℝ) (j : B × B) : Prop where
  deriv1 : HasDerivAt f f' t
  mem0   : Bmem j.1 (f t)
  mem1   : Bmem j.2 f'

private theorem j1Sqrt_sound {f : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (ha : HasJet1At f f' t a) (hf : 0 < f t) :
    HasJet1At (fun y => Real.sqrt (f y)) (f' / (2 * Real.sqrt (f t))) t (j1Sqrt a) :=
  ⟨ha.deriv1.sqrt hf.ne', Bmem_sqrt ha.mem0,
    Bmem_div ha.mem1 (Bmem_mul Bmem_two (Bmem_sqrt ha.mem0))⟩

private theorem j1Mul_sound {f g : ℝ → ℝ} {f' g' t : ℝ} {a b : B × B}
    (ha : HasJet1At f f' t a) (hb : HasJet1At g g' t b) :
    HasJet1At (fun y => f y * g y) (f' * g t + f t * g') t (j1Mul a b) :=
  ⟨ha.deriv1.fun_mul hb.deriv1, Bmem_mul ha.mem0 hb.mem0,
    Bmem_add (Bmem_mul ha.mem1 hb.mem0) (Bmem_mul ha.mem0 hb.mem1)⟩

private theorem j1Div_sound {f g : ℝ → ℝ} {f' g' t : ℝ} {a b : B × B}
    (ha : HasJet1At f f' t a) (hb : HasJet1At g g' t b) (hg : g t ≠ 0) :
    HasJet1At (fun y => f y / g y) ((f' * g t - f t * g') / (g t) ^ 2) t (j1Div a b) :=
  ⟨ha.deriv1.fun_div hb.deriv1 hg, Bmem_div ha.mem0 hb.mem0,
    Bmem_div (Bmem_sub (Bmem_mul ha.mem1 hb.mem0) (Bmem_mul ha.mem0 hb.mem1))
      (Bmem_sq hb.mem0)⟩

private theorem j1ConstAdd_sound {c : ℝ} {cB : B} {f : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (hc : Bmem cB c) (ha : HasJet1At f f' t a) :
    HasJet1At (fun y => c + f y) f' t (B.add cB a.1, a.2) :=
  ⟨ha.deriv1.const_add c, Bmem_add hc ha.mem0, ha.mem1⟩

private theorem j1ConstSub_sound {c : ℝ} {cB : B} {f : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (hc : Bmem cB c) (ha : HasJet1At f f' t a) :
    HasJet1At (fun y => c - f y) (-f') t (B.sub cB a.1, B.neg a.2) :=
  ⟨ha.deriv1.const_sub c, Bmem_sub hc ha.mem0, Bmem_neg ha.mem1⟩

private theorem j1Congr_fun {f₁ f₂ : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (ha : HasJet1At f₁ f' t a) (h : f₁ = f₂) :
    HasJet1At f₂ f' t a :=
  h ▸ ha

private theorem checkKOdeLoop_step (n : Nat) (h : checkKOdeLoop n = true) :
    ∀ k < n,
      let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
      let om : B × B := (B.sub B.one (B.sq tk), B.neg (B.mul B.two tk))
      let sq := j1Sqrt om
      let den1 : B × B := (B.add B.one sq.1, sq.2)
      let frac := j1Div (tk, B.one) den1
      let f : B × B := (B.sub B.one frac.1, B.neg frac.2)
      let kodeJ := j1Div om (j1Mul f f)
      B.pos f.1 = true ∧ B.negPred f.2 = true ∧ B.pos kodeJ.2 = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkKOdeLoop] at h
    dsimp only at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · obtain ⟨hf1, hrest'⟩ := band_eq_true_iff.mp hstep
      obtain ⟨hf2, hkode⟩ := band_eq_true_iff.mp hrest'
      exact ⟨hf1, hf2, hkode⟩

private noncomputable def f_kode (t : ℝ) : ℝ :=
  1 - t / (1 + Real.sqrt (1 - t ^ 2))

private noncomputable def K_kode_t (t : ℝ) : ℝ :=
  (1 - t ^ 2) / (f_kode t * f_kode t)

private theorem kode_aux_props :
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), 0 < f_kode t) ∧
    StrictAntiOn f_kode (Set.Icc 0 (1 / 4)) ∧
    StrictMonoOn K_kode_t (Set.Icc 0 (1 / 4)) := by
  have hf_pos : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), 0 < f_kode t := by
    intro t ht
    unfold f_kode
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hden_gt1 : 1 < 1 + Real.sqrt (1 - t ^ 2) := by linarith [Real.sqrt_pos.mpr h1mt2]
    have hlt : t / (1 + Real.sqrt (1 - t ^ 2)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [ht.2])
    linarith
  have hjet_all : ∀ {tB : B} {t : ℝ}, Bmem tB t → 0 ≤ t → t ≤ 1 / 4 →
      let om : B × B := (B.sub B.one (B.sq tB), B.neg (B.mul B.two tB))
      let sq := j1Sqrt om
      let den1 : B × B := (B.add B.one sq.1, sq.2)
      let frac := j1Div (tB, B.one) den1
      let f : B × B := (B.sub B.one frac.1, B.neg frac.2)
      let kodeJ := j1Div om (j1Mul f f)
      ∃ f' k', HasJet1At f_kode f' t f ∧ HasJet1At K_kode_t k' t kodeJ := by
    intro tB t ht ht0 ht1 om sq den1 frac f kodeJ
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have hom : HasJet1At (fun y => 1 - y ^ 2) (-(2 * t)) t om :=
      ⟨((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring),
        Bmem_sub Bmem_one (Bmem_sq ht), Bmem_neg (Bmem_mul Bmem_two ht)⟩
    have hsq := j1Sqrt_sound hom h1mt2
    have hden1 := j1ConstAdd_sound Bmem_one hsq
    have hvar : HasJet1At (fun y => y) 1 t (tB, B.one) :=
      ⟨hasDerivAt_id t, ht, Bmem_one⟩
    have hfrac := j1Div_sound hvar hden1 (by positivity)
    have hf := j1Congr_fun (j1ConstSub_sound Bmem_one hfrac) (rfl : _ = f_kode)
    have hff := j1Mul_sound hf hf
    have hff_ne : f_kode t * f_kode t ≠ 0 :=
      (mul_pos (hf_pos t ⟨ht0, ht1⟩) (hf_pos t ⟨ht0, ht1⟩)).ne'
    have hkode := j1Congr_fun (j1Div_sound hom hff hff_ne) (rfl : _ = K_kode_t)
    exact ⟨_, _, hf, hkode⟩
  have hloop := checkKOdeLoop_step 16 check0_parts.2.2.2.2.2.1
  have hsign : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 4 →
      deriv f_kode x < 0 ∧ 0 < deriv K_kode_t x := by
    intro x hx0 hx1
    refine nat_grid_cover (fun u => deriv f_kode u < 0 ∧ 0 < deriv K_kode_t u)
      (fun k => (k : ℝ) / 64) (n := 16) (by omega) ?_
      (by push_cast; linarith) (by push_cast; linarith)
    intro k hk u hu0 hu1
    have hu_nn : 0 ≤ u := le_trans (by positivity) hu0
    have hu_le14 : u ≤ 1 / 4 := by
      have hk1 : ((k + 1 : Nat) : ℝ) ≤ 16 := by exact_mod_cast hk
      linarith
    have htk := Bmem_hull_rat64 k hu0 hu1
    obtain ⟨f', k', hfJ, hkJ⟩ := hjet_all htk hu_nn hu_le14
    obtain ⟨_, hneg_f, hpos_k⟩ := hloop k hk
    rw [hfJ.deriv1.deriv, hkJ.deriv1.deriv]
    exact ⟨B.negPred_sound hneg_f hfJ.mem1, B.pos_sound hpos_k hkJ.mem1⟩
  have hf_cont : ContinuousOn f_kode (Set.Icc 0 (1 / 4)) := by
    intro t ht
    obtain ⟨_, _, hfJ, _⟩ :=
      hjet_all (tB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) ht.1 ht.2
    exact hfJ.deriv1.continuousAt.continuousWithinAt
  have hk_cont : ContinuousOn K_kode_t (Set.Icc 0 (1 / 4)) := by
    intro t ht
    obtain ⟨_, _, _, hkJ⟩ :=
      hjet_all (tB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) ht.1 ht.2
    exact hkJ.deriv1.continuousAt.continuousWithinAt
  refine ⟨hf_pos, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 4)) hf_cont
    intro t ht; rw [interior_Icc] at ht; exact (hsign t ht.1.le ht.2.le).1
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 4)) hk_cont
    intro t ht; rw [interior_Icc] at ht; exact (hsign t ht.1.le ht.2.le).2

theorem KOde_strictMonoOn : StrictMonoOn KOde_real (Set.Icc 0 (1 / 16)) := by
  intro d1 hd1 d2 hd2 hlt
  have hk_eq : ∀ {d : ℝ}, 0 ≤ d → KOde_real d = K_kode_t (Real.sqrt d) := by
    intro d hd0
    unfold KOde_real K_kode_t f_kode
    rw [Real.sq_sqrt hd0, sq]
    by_cases h0 : d = 0
    · subst h0; simp
    · rw [if_neg h0]
  rw [hk_eq hd1.1, hk_eq hd2.1]
  have ht1_0 : 0 ≤ Real.sqrt d1 := Real.sqrt_nonneg d1
  have ht2_0 : 0 ≤ Real.sqrt d2 := Real.sqrt_nonneg d2
  have ht1_1 : Real.sqrt d1 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd1.1; nlinarith [hd1.2]
  have ht2_1 : Real.sqrt d2 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd2.1; nlinarith [hd2.2]
  exact kode_aux_props.2.2 ⟨ht1_0, ht1_1⟩ ⟨ht2_0, ht2_1⟩ (Real.sqrt_lt_sqrt hd1.1 hlt)

theorem KOde_ge_one {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 16) : 1 ≤ KOde_real d := by
  rcases hd0.eq_or_lt with rfl | hpos
  · simp [KOde_real]
  · have h0 : KOde_real 0 = 1 := by simp [KOde_real]
    rw [← h0]
    exact (KOde_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hd0, hd1⟩ hpos).le

theorem dOverS2_strictMonoOn : StrictMonoOn dOverS2_real (Set.Icc 0 (1 / 16)) := by
  intro d1 hd1 d2 hd2 hlt
  have hd_eq : ∀ {d : ℝ}, 0 ≤ d → dOverS2_real d = 1 / (4 * (f_kode (Real.sqrt d)) ^ 2) := by
    intro d hd0
    unfold dOverS2_real f_kode
    rw [Real.sq_sqrt hd0]
  rw [hd_eq hd1.1, hd_eq hd2.1]
  have ht1_0 : 0 ≤ Real.sqrt d1 := Real.sqrt_nonneg d1
  have ht2_0 : 0 ≤ Real.sqrt d2 := Real.sqrt_nonneg d2
  have ht1_1 : Real.sqrt d1 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd1.1; nlinarith [hd1.2]
  have ht2_1 : Real.sqrt d2 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd2.1; nlinarith [hd2.2]
  have hf_lt : f_kode (Real.sqrt d2) < f_kode (Real.sqrt d1) :=
    kode_aux_props.2.1 ⟨ht1_0, ht1_1⟩ ⟨ht2_0, ht2_1⟩ (Real.sqrt_lt_sqrt hd1.1 hlt)
  have hf2_pos : 0 < f_kode (Real.sqrt d2) := kode_aux_props.1 _ ⟨ht2_0, ht2_1⟩
  have hden_pos : 0 < 4 * (f_kode (Real.sqrt d2)) ^ 2 := by positivity
  have hden_lt : 4 * (f_kode (Real.sqrt d2)) ^ 2 < 4 * (f_kode (Real.sqrt d1)) ^ 2 := by nlinarith
  exact one_div_lt_one_div_of_lt hden_pos hden_lt

/-! ## Soundness of Concave/Monotone Kernel Enclosures & Corner Dictionaries -/

private theorem ok_of_add_left {a b : B} (h : (B.add a b).ok = true) : a.ok = true :=
  (band_eq_true_iff.mp h).1

private theorem ok_of_add_right {a b : B} (h : (B.add a b).ok = true) : b.ok = true :=
  (band_eq_true_iff.mp h).2

private theorem ok_of_mul_left {a b : B} (h : (B.mul a b).ok = true) : a.ok = true := by
  unfold B.mul at h; dsimp only at h
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [hnn, bsel_false] at h; exact (band_eq_true_iff.mp h).1
  · rw [hnn, bsel_true] at h
    unfold B.mulNonnegR at h; dsimp only at h
    cases hz : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [hz, bsel_false] at h; exact (band_eq_true_iff.mp h).1
    · rw [hz, bsel_true] at h; exact (band_eq_true_iff.mp h).1

private theorem ok_of_mul_right {a b : B} (h : (B.mul a b).ok = true) : b.ok = true := by
  unfold B.mul at h; dsimp only at h
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [hnn, bsel_false] at h; exact (band_eq_true_iff.mp h).2
  · rw [hnn, bsel_true] at h
    unfold B.mulNonnegR at h; dsimp only at h
    cases hz : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [hz, bsel_false] at h; exact (band_eq_true_iff.mp h).2
    · rw [hz, bsel_true] at h; exact (band_eq_true_iff.mp h).2

theorem Bmem_GDerivPt {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Bmem (GDerivPt pB) (G_deriv1 p) := by
  unfold GDerivPt
  have hfourL : Bmem fourL (4 * cL_real) := Bmem_mul Bmem_four Bmem_cL
  by_cases heq : B.exactEq pB B.zero = true
  · rw [if_pos heq]
    have hp_zero : p = 0 := B.exactEq_sound heq hp Bmem_zero
    subst hp_zero
    unfold G_deriv1; rw [if_pos rfl]
    exact hfourL
  · rw [if_neg heq]
    by_cases hle : B.le pB (B.ofRat 1 16) = true
    · rw [if_pos hle]
      have hp_le : p ≤ (1 : ℝ) / 16 :=
        B.le_sound hle hp (by simpa using Bmem_ofRat 1 16)
      set t := Real.sqrt p
      have ht0 : 0 ≤ t := Real.sqrt_nonneg p
      have htsq : t ^ 2 = p := Real.sq_sqrt hp0
      have ht1 : t ≤ 1 / 4 := by nlinarith
      have htB : Bmem (B.sqrtNonneg pB) t := Bmem_sqrtNonneg hp
      obtain ⟨hpj0, hpj1, _⟩ := psiJet_sound htB ht0 (by linarith)
      have hval_eq : G_deriv1 p =
          4 * cL_real - (t * (3 * psi_kern t + t * deriv psi_kern t)) / 2 := by
        unfold G_deriv1
        rcases hp0.eq_or_lt with rfl | hp_pos
        · rw [if_pos rfl]; simp [t]
        · rw [if_neg hp_pos.ne']
          have ht_pos : 0 < t := Real.sqrt_pos.mpr hp_pos
          have hd := (G_deriv_corner_zero ht_pos (by linarith)).1
          rw [htsq] at hd; rw [hd]; unfold phi1_kern; ring
      rw [hval_eq]
      exact Bmem_sub hfourL
        (Bmem_div
          (Bmem_mul htB (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul htB hpj1)))
          Bmem_two)
    · rw [if_neg hle]
      rcases hp0.eq_or_lt with rfl | hp_pos
      · intro hok
        unfold GJet GTaylor2 Jet2.mul Jet2.scale Jet2.addConst Jet2.add Jet2.sqrt Jet2.var at hok
        dsimp only at hok
        have h1 := ok_of_mul_left (ok_of_add_left hok)
        have h2 := ok_of_add_left (ok_of_add_right (ok_of_mul_right h1))
        unfold B.sqrt B.sqrtR B.sqrtNonnegR B.fromNonnegBounds at h2
        dsimp only at h2
        obtain ⟨hpB_ok, hsqrtV⟩ := band_eq_true_iff.mp h2
        exact absurd (pos_of_sqrtV hsqrtV (hp hpB_ok)) (lt_irrefl 0)
      · unfold G_deriv1 GJet
        rw [if_neg hp_pos.ne']
        exact (GTaylor2_sound hp hp_pos hp1).mem1

theorem Bmem_GDerivSafe {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi < 1) (hp : pLo ≤ p ∧ p ≤ pHi) :
    Bmem (GDerivSafe pLoB pHiB) (G_deriv1 p) := by
  unfold GDerivSafe
  have hdHi := Bmem_GDerivPt hhi (by linarith [hp.1, hp.2]) h1
  have hdLo := Bmem_GDerivPt hlo h0 (by linarith [hp.1, hp.2])
  have hanti := G_deriv1_strictAntiOn.antitoneOn
  have hle1 : G_deriv1 pHi ≤ G_deriv1 p :=
    hanti ⟨by linarith [hp.1], by linarith [hp.2]⟩ ⟨by linarith [hp.1, hp.2], h1⟩ hp.2
  have hle2 : G_deriv1 p ≤ G_deriv1 pLo :=
    hanti ⟨h0, by linarith [hp.1, hp.2]⟩ ⟨by linarith [hp.1], by linarith [hp.2]⟩ hp.1
  exact Bmem_hull hdHi hdLo
    ⟨le_trans (min_le_left _ _) hle1, le_trans hle2 (le_max_right _ _)⟩

private theorem G_kern_le_tangent {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    G_kern p ≤ G_kern q + G_deriv1 q * (p - q) := by
  have hdiff_Ioo : DifferentiableOn ℝ G_kern (Set.Ioo 0 1) := fun z hz =>
    (GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h)
      hz.1 hz.2).deriv1.self_of_nhds.differentiableAt.differentiableWithinAt
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · have hcont : ContinuousOn G_kern (Set.Icc p q) :=
      G_kern_continuousOn.mono (fun z hz => ⟨le_trans hp0 hz.1, le_trans hz.2 hq1.le⟩)
    have hdiff : DifferentiableOn ℝ G_kern (Set.Ioo p q) :=
      hdiff_Ioo.mono (fun z hz => ⟨lt_of_le_of_lt hp0 hz.1, lt_trans hz.2 hq1⟩)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope G_kern hlt hcont hdiff
    have hc_pos : 0 < c := lt_of_le_of_lt hp0 hc.1
    have hd_gt : G_deriv1 q < deriv G_kern c := by
      have := G_deriv1_strictAntiOn ⟨hc_pos.le, lt_trans hc.2 hq1⟩ ⟨hq0, hq1⟩ hc.2
      unfold G_deriv1 at this
      rwa [if_neg hc_pos.ne'] at this
    have hqp_pos : 0 < q - p := sub_pos.mpr hlt
    have hdiff_eq : G_kern q - G_kern p = deriv G_kern c * (q - p) := by
      rw [hslope, div_mul_cancel₀ _ hqp_pos.ne']
    nlinarith
  · simp
  · have hcont : ContinuousOn G_kern (Set.Icc q p) :=
      G_kern_continuousOn.mono (fun z hz => ⟨le_trans hq0 hz.1, le_trans hz.2 hp1⟩)
    have hdiff : DifferentiableOn ℝ G_kern (Set.Ioo q p) :=
      hdiff_Ioo.mono (fun z hz => ⟨lt_of_le_of_lt hq0 hz.1, lt_of_lt_of_le hz.2 hp1⟩)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope G_kern hgt hcont hdiff
    have hc_pos : 0 < c := lt_of_le_of_lt hq0 hc.1
    have hd_lt : deriv G_kern c < G_deriv1 q := by
      have := G_deriv1_strictAntiOn ⟨hq0, hq1⟩ ⟨hc_pos.le, lt_of_lt_of_le hc.2 hp1⟩ hc.1
      unfold G_deriv1 at this
      rwa [if_neg hc_pos.ne'] at this
    have hpq_pos : 0 < p - q := sub_pos.mpr hgt
    have hdiff_eq : G_kern p - G_kern q = deriv G_kern c * (p - q) := by
      rw [hslope, div_mul_cancel₀ _ hpq_pos.ne']
    nlinarith

private theorem G_kern_min_le {pLo pHi p : ℝ} (h0 : 0 ≤ pLo) (h1 : pHi ≤ 1)
    (hp : pLo ≤ p ∧ p ≤ pHi) :
    min (G_kern pLo) (G_kern pHi) ≤ G_kern p := by
  have hpLo_le_pHi : pLo ≤ pHi := le_trans hp.1 hp.2
  rcases hpLo_le_pHi.eq_or_lt with rfl | hlt
  · have : p = pLo := le_antisymm hp.2 hp.1
    subst this; exact min_le_left _ _
  · set θ := (p - pLo) / (pHi - pLo)
    have hden_pos : 0 < pHi - pLo := sub_pos.mpr hlt
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hp.1) hden_pos.le
    have h1mθ0 : 0 ≤ 1 - θ := by
      have : 1 - θ = (pHi - p) / (pHi - pLo) := by
        dsimp [θ]; field_simp [hden_pos.ne']; ring
      rw [this]; exact div_nonneg (sub_nonneg.mpr hp.2) hden_pos.le
    have hcomb : (1 - θ) * pLo + θ * pHi = p := by
      dsimp [θ]; field_simp [hden_pos.ne']; ring
    have hconc := G_kern_strictConcaveOn.concaveOn.2
      ⟨h0, le_trans hpLo_le_pHi h1⟩ ⟨le_trans h0 hpLo_le_pHi, h1⟩
      h1mθ0 hθ0 (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hcomb] at hconc
    have hm1 : min (G_kern pLo) (G_kern pHi) ≤ G_kern pLo := min_le_left _ _
    have hm2 : min (G_kern pLo) (G_kern pHi) ≤ G_kern pHi := min_le_right _ _
    nlinarith

theorem Bmem_GValEncl {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi ≤ 1) (hp : pLo ≤ p ∧ p ≤ pHi) :
    Bmem (GValEncl pLoB pHiB) (G_kern p) := by
  unfold GValEncl
  by_cases hboth1 : band (B.exactEq pLoB B.one) (B.exactEq pHiB B.one) = true
  · rw [if_pos hboth1]
    obtain ⟨he1, he2⟩ := band_eq_true_iff.mp hboth1
    have hpLo1 : pLo = 1 := B.exactEq_sound he1 hlo Bmem_one
    have hpHi1 : pHi = 1 := B.exactEq_sound he2 hhi Bmem_one
    have hp_eq1 : p = 1 := by linarith [hp.1, hp.2]
    rw [hp_eq1, G_kern_one]
    exact Bmem_zero
  · rw [if_neg hboth1]
    by_cases hlt1 : B.lt pLoB B.one = true
    · rw [if_pos hlt1]
      have hpLo_lt1 : pLo < 1 := B.lt_sound hlt1 hlo Bmem_one
      have hp0 : 0 ≤ p := le_trans h0 hp.1
      have hp1 : p ≤ 1 := le_trans hp.2 h1
      have hpHi0 : 0 ≤ pHi := le_trans hp0 hp.2
      have hga : Bmem (GArb pLoB) (G_kern pLo) := Bmem_GArb hlo h0 hpLo_lt1.le
      have hgb : Bmem (GArb pHiB) (G_kern pHi) := Bmem_GArb hhi hpHi0 h1
      have hglo : Bmem (B.min (GArb pLoB) (GArb pHiB)) (min (G_kern pLo) (G_kern pHi)) :=
        Bmem_min hga hgb
      have hmin_le : min (G_kern pLo) (G_kern pHi) ≤ G_kern p := G_kern_min_le h0 h1 hp
      have hgpLo : Bmem (GDerivPt pLoB) (G_deriv1 pLo) := Bmem_GDerivPt hlo h0 hpLo_lt1
      have htanLo : G_kern p ≤ G_kern pLo + G_deriv1 pLo * (p - pLo) :=
        G_kern_le_tangent h0 hpLo_lt1 hp0 hp1
      have hgiv : Bmem (GArb (B.hull pLoB pHiB)) (G_kern p) :=
        Bmem_GArb
          (Bmem_hull hlo hhi ⟨le_trans (min_le_left _ _) hp.1, le_trans hp.2 (le_max_right _ _)⟩)
          hp0 hp1
      have hfallback :
          ∃ hi_val : ℝ,
            Bmem (B.add (GArb pLoB) (B.mul (B.max B.zero (GDerivPt pLoB)) (B.sub pHiB pLoB)))
              hi_val ∧ G_kern p ≤ hi_val := by
        refine ⟨G_kern pLo + max 0 (G_deriv1 pLo) * (pHi - pLo),
          Bmem_add hga (Bmem_mul (Bmem_max Bmem_zero hgpLo) (Bmem_sub hhi hlo)), ?_⟩
        have hm0 : 0 ≤ max (0 : ℝ) (G_deriv1 pLo) := le_max_left _ _
        have hm1 : G_deriv1 pLo ≤ max (0 : ℝ) (G_deriv1 pLo) := le_max_right _ _
        nlinarith [hp.1, hp.2]
      suffices hghi : ∃ hi_val : ℝ,
          Bmem (if B.nonpos (GDerivPt pLoB) then GArb pLoB
            else if B.lt pHiB B.one then
              let gpHi := GDerivPt pHiB
              if B.nonneg gpHi then GArb pHiB
              else if band (B.pos (GDerivPt pLoB)) (B.negPred gpHi) then
                let num := B.add (B.sub (B.mul (GDerivPt pLoB) (GArb pHiB))
                                        (B.mul gpHi (GArb pLoB)))
                              (B.mul (B.mul (GDerivPt pLoB) (B.neg gpHi)) (B.sub pHiB pLoB))
                B.div num (B.sub (GDerivPt pLoB) gpHi)
              else
                B.add (GArb pLoB) (B.mul (B.max B.zero (GDerivPt pLoB)) (B.sub pHiB pLoB))
            else
              B.add (GArb pLoB) (B.mul (B.max B.zero (GDerivPt pLoB)) (B.sub pHiB pLoB)))
            hi_val ∧ G_kern p ≤ hi_val by
        obtain ⟨hi_val, hhi_mem, hle_hi⟩ := hghi
        refine Bmem_interOpt ?_ hgiv
        exact Bmem_hull hglo hhi_mem
          ⟨le_trans (min_le_left _ _) hmin_le, le_trans hle_hi (le_max_right _ _)⟩
      by_cases hnpLo : B.nonpos (GDerivPt pLoB) = true
      · rw [if_pos hnpLo]
        have hdLo_np : G_deriv1 pLo ≤ 0 := B.nonpos_sound hnpLo hgpLo
        exact ⟨G_kern pLo, hga, by nlinarith [hp.1]⟩
      · rw [if_neg hnpLo]
        by_cases hltHi : B.lt pHiB B.one = true
        · rw [if_pos hltHi]
          have hpHi_lt1 : pHi < 1 := B.lt_sound hltHi hhi Bmem_one
          have hgpHi : Bmem (GDerivPt pHiB) (G_deriv1 pHi) := Bmem_GDerivPt hhi hpHi0 hpHi_lt1
          have htanHi : G_kern p ≤ G_kern pHi + G_deriv1 pHi * (p - pHi) :=
            G_kern_le_tangent hpHi0 hpHi_lt1 hp0 hp1
          dsimp only
          by_cases hnnHi : B.nonneg (GDerivPt pHiB) = true
          · rw [if_pos hnnHi]
            have hdHi_nn : 0 ≤ G_deriv1 pHi := B.nonneg_sound hnnHi hgpHi
            exact ⟨G_kern pHi, hgb, by nlinarith [hp.2]⟩
          · rw [if_neg hnnHi]
            by_cases hsec : band (B.pos (GDerivPt pLoB)) (B.negPred (GDerivPt pHiB)) = true
            · rw [if_pos hsec]
              obtain ⟨hposLo, hnegHi⟩ := band_eq_true_iff.mp hsec
              have hdLo_pos : 0 < G_deriv1 pLo := B.pos_sound hposLo hgpLo
              have hdHi_neg : G_deriv1 pHi < 0 := B.negPred_sound hnegHi hgpHi
              set dLo := G_deriv1 pLo
              set dHi := G_deriv1 pHi
              have hnum_mem := Bmem_add
                (Bmem_sub (Bmem_mul hgpLo hgb) (Bmem_mul hgpHi hga))
                (Bmem_mul (Bmem_mul hgpLo (Bmem_neg hgpHi)) (Bmem_sub hhi hlo))
              have hdiv_mem := Bmem_div hnum_mem (Bmem_sub hgpLo hgpHi)
              refine ⟨((dLo * G_kern pHi - dHi * G_kern pLo) +
                  (dLo * (-dHi)) * (pHi - pLo)) / (dLo - dHi), hdiv_mem, ?_⟩
              have hden_pos : 0 < dLo - dHi := by linarith
              rw [le_div_iff₀ hden_pos]
              have hcomb_le :
                  G_kern p * (dLo - dHi) ≤
                    (-dHi) * (G_kern pLo + dLo * (p - pLo)) +
                      dLo * (G_kern pHi + dHi * (p - pHi)) := by
                nlinarith [htanLo, htanHi]
              linarith
            · rw [if_neg hsec]
              exact hfallback
        · rw [if_neg hltHi]
          exact hfallback
    · rw [if_neg hlt1]
      exact fun h => Bool.noConfusion h

theorem Bmem_shEnclNonneg {p0LoB p0HiB p1LoB p1HiB : B} {p0Lo p0Hi p1Lo p1Hi p0 p1 : ℝ}
    (hp0l : Bmem p0LoB p0Lo) (hp0h : Bmem p0HiB p0Hi)
    (hp1l : Bmem p1LoB p1Lo) (hp1h : Bmem p1HiB p1Hi)
    (hdom : 0 ≤ p0Lo ∧ p0Hi ≤ 1 ∧ 0 ≤ p1Lo ∧ p1Hi ≤ 1)
    (hp0 : p0Lo ≤ p0 ∧ p0 ≤ p0Hi) (hp1 : p1Lo ≤ p1 ∧ p1 ≤ p1Hi) :
    Bmem (shEnclNonneg p0LoB p0HiB p1LoB p1HiB) (sh_twoPt p0 p1) := by
  unfold shEnclNonneg sh_twoPt
  have hfSh_mem : ∀ {qB : B} {q : ℝ}, Bmem qB q → 0 ≤ q → q ≤ 1 →
      Bmem (fSh qB) (fSh_real q) := fun hq hq0 hq1 =>
    Bmem_sub hq (Bmem_div (Bmem_GArb hq hq0 hq1) (Bmem_mul Bmem_four Bmem_cL))
  obtain ⟨hd0l, hd0h, hd1l, hd1h⟩ := hdom
  have hm0l := hfSh_mem hp0l hd0l (by linarith [hp0.1, hp0.2])
  have hm0h := hfSh_mem hp0h (by linarith [hp0.1, hp0.2]) hd0h
  have hm1l := hfSh_mem hp1l hd1l (by linarith [hp1.1, hp1.2])
  have hm1h := hfSh_mem hp1h (by linarith [hp1.1, hp1.2]) hd1h
  have hmono := fSh_real_strictMonoOn.monotoneOn
  have hf1_lo : fSh_real p1Lo ≤ fSh_real p1 :=
    hmono ⟨hd1l, by linarith [hp1.1, hp1.2]⟩ ⟨by linarith [hp1.1], by linarith [hp1.2]⟩ hp1.1
  have hf1_hi : fSh_real p1 ≤ fSh_real p1Hi :=
    hmono ⟨by linarith [hp1.1], by linarith [hp1.2]⟩ ⟨by linarith [hp1.1, hp1.2], hd1h⟩ hp1.2
  have hf0_lo : fSh_real p0Lo ≤ fSh_real p0 :=
    hmono ⟨hd0l, by linarith [hp0.1, hp0.2]⟩ ⟨by linarith [hp0.1], by linarith [hp0.2]⟩ hp0.1
  have hf0_hi : fSh_real p0 ≤ fSh_real p0Hi :=
    hmono ⟨by linarith [hp0.1], by linarith [hp0.2]⟩ ⟨by linarith [hp0.1, hp0.2], hd0h⟩ hp0.2
  exact Bmem_hull (Bmem_sub hm1l hm0h) (Bmem_sub hm1h hm0l)
    ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩

/-- Certified outer bounds on `[0, tMax]` returned by `precomputeCornerConsts`. -/
structure CornerConstsSound (cc : CornerConsts) (tMax : ℝ) : Prop where
  w0Lo_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.w0Lo v ∧ v ≤ w0_kern t
  w0Hi_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.w0Hi v ∧ w0_kern t ≤ v
  phi1Hi_bound : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.phi1Hi v ∧ phi1_kern t ≤ v
  psiHi_bound  : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.psiHi v ∧ psi_kern t ≤ v
  cgHi_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.cgHi v ∧ cg_kern t ≤ v
  cqLo_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.cqLo v ∧ v ≤ cq_kern t

private structure CornerAccValid (S : Set ℝ) (cc : CornerConsts) : Prop where
  inh_w0Lo : ∃ v, Bmem cc.w0Lo v
  inh_w0Hi : ∃ v, Bmem cc.w0Hi v
  inh_phi1 : ∃ v, Bmem cc.phi1Hi v
  inh_psi  : ∃ v, Bmem cc.psiHi v
  inh_cg   : ∃ v, Bmem cc.cgHi v
  inh_cq   : ∃ v, Bmem cc.cqLo v
  w0Lo_b   : ∀ t ∈ S, ∃ v, Bmem cc.w0Lo v ∧ v ≤ w0_kern t
  w0Hi_b   : ∀ t ∈ S, ∃ v, Bmem cc.w0Hi v ∧ w0_kern t ≤ v
  phi1Hi_b : ∀ t ∈ S, ∃ v, Bmem cc.phi1Hi v ∧ phi1_kern t ≤ v
  psiHi_b  : ∀ t ∈ S, ∃ v, Bmem cc.psiHi v ∧ psi_kern t ≤ v
  cgHi_b   : ∀ t ∈ S, ∃ v, Bmem cc.cgHi v ∧ cg_kern t ≤ v
  cqLo_b   : ∀ t ∈ S, ∃ v, Bmem cc.cqLo v ∧ v ≤ cq_kern t

private theorem brecOn_succ_apply {α : Type} (k : Nat)
    (F : (t : Nat) → Nat.below (motive := fun _ => α → α) t → α → α) (acc : α) :
    Nat.brecOn (motive := fun _ => α → α) (k + 1) F acc =
      F k.succ (Nat.brecOn.go k F) acc := rfl

private theorem loop_def (tMax : B) (nSub m : Nat) (acc : CornerConsts) :
    precomputeCornerLoop tMax nSub m acc =
      Nat.brecOn (motive := fun _ => CornerConsts → CornerConsts) m
        (precomputeCornerLoop._f tMax nSub) acc := by
  delta precomputeCornerLoop; rfl

private theorem loop_go_fst (tMax : B) (nSub k : Nat) (acc : CornerConsts) :
    (Nat.brecOn.go (motive := fun _ => CornerConsts → CornerConsts) k
      (precomputeCornerLoop._f tMax nSub)).1 acc =
      precomputeCornerLoop tMax nSub k acc := by
  delta precomputeCornerLoop; rfl

private theorem precomputeCornerLoop_zero (tMax : B) (nSub : Nat) (acc : CornerConsts) :
    precomputeCornerLoop tMax nSub 0 acc = acc := by
  rw [loop_def]; rfl

private theorem precomputeCornerLoop_succ_of_eq (tMax : B) (nSub k : Nat) (acc : CornerConsts)
    (pj0 pj1 pj2 : B)
    (hpj : psiJet (B.hull
      (B.div (B.mul tMax (B.ofInt (Int.ofNat k))) (B.ofInt (Int.ofNat nSub)))
      (B.div (B.mul tMax (B.ofInt (Int.ofNat (k + 1)))) (B.ofInt (Int.ofNat nSub)))) =
        (pj0, pj1, pj2)) :
    precomputeCornerLoop tMax nSub (k + 1) acc =
      (let bN := B.ofInt (Int.ofNat nSub)
       let tk := B.hull
         (B.div (B.mul tMax (B.ofInt (Int.ofNat k))) bN)
         (B.div (B.mul tMax (B.ofInt (Int.ofNat (k + 1)))) bN)
       let w0 := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five tk) pj1))
                         (B.mul (B.sq tk) pj2)) B.four
       let phi1 := B.div (B.add (B.mul B.three pj0) (B.mul tk pj1)) B.two
       let sq := B.sqrt (B.sub B.one (B.sq tk))
       let cg := B.sub (B.add cL (B.div B.one (B.add B.one sq))) (B.div (B.mul tk pj0) B.four)
       let cq := B.sub (B.div B.one sq) (B.div (B.mul tk phi1) B.two)
       precomputeCornerLoop tMax nSub k
         { w0Lo   := B.min acc.w0Lo w0
           w0Hi   := B.max acc.w0Hi w0
           phi1Hi := B.max acc.phi1Hi phi1
           psiHi  := B.max acc.psiHi pj0
           cgHi   := B.max acc.cgHi cg
           cqLo   := B.min acc.cqLo cq }) := by
  rw [loop_def, brecOn_succ_apply]
  change (let bN := B.ofInt (Int.ofNat nSub)
          let tk := B.hull
            (B.div (B.mul tMax (B.ofInt (Int.ofNat k))) bN)
            (B.div (B.mul tMax (B.ofInt (Int.ofNat (k + 1)))) bN)
          let (pj0', pj1', pj2') := psiJet tk
          let w0 := B.div (B.add (B.add (B.mul B.three pj0') (B.mul (B.mul B.five tk) pj1'))
                            (B.mul (B.sq tk) pj2')) B.four
          let phi1 := B.div (B.add (B.mul B.three pj0') (B.mul tk pj1')) B.two
          let sq := B.sqrt (B.sub B.one (B.sq tk))
          let cg := B.sub (B.add cL (B.div B.one (B.add B.one sq))) (B.div (B.mul tk pj0') B.four)
          let cq := B.sub (B.div B.one sq) (B.div (B.mul tk phi1) B.two)
          (Nat.brecOn.go (motive := fun _ => CornerConsts → CornerConsts) k
            (precomputeCornerLoop._f tMax nSub)).1
            { w0Lo   := B.min acc.w0Lo w0
              w0Hi   := B.max acc.w0Hi w0
              phi1Hi := B.max acc.phi1Hi phi1
              psiHi  := B.max acc.psiHi pj0'
              cgHi   := B.max acc.cgHi cg
              cqLo   := B.min acc.cqLo cq }) = _
  dsimp only
  rw [hpj]
  dsimp only
  rw [loop_go_fst]

private theorem precomputeCornerLoop_sound {tMaxB : B} {tMax : ℝ} {nSub : Nat}
    (ht : Bmem tMaxB tMax) (ht0 : 0 < tMax) (ht1 : tMax ≤ 3 / 4) (hn : 0 < nSub) :
    ∀ (m : Nat), m ≤ nSub → ∀ (S : Set ℝ) (acc : CornerConsts),
      CornerAccValid S acc →
      CornerAccValid
        (S ∪ {t | ∃ k < m, tMax * (k : ℝ) / (nSub : ℝ) ≤ t ∧
                            t ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)})
        (precomputeCornerLoop tMaxB nSub m acc) := by
  intro m
  induction m with
  | zero =>
    intro _ S acc hacc
    rw [precomputeCornerLoop_zero]
    have hempty : {t : ℝ | ∃ k < (0 : Nat), tMax * (k : ℝ) / (nSub : ℝ) ≤ t ∧
        t ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)} = ∅ := by
      ext t; simp
    rw [hempty, Set.union_empty]
    exact hacc
  | succ k ih =>
    intro hk_le S acc hacc
    have hnR : (0 : ℝ) < (nSub : ℝ) := Nat.cast_pos.mpr hn
    let bN := B.ofInt (Int.ofNat nSub)
    have hbN : Bmem bN (nSub : ℝ) := by simpa [bN] using Bmem_ofInt (Int.ofNat nSub)
    let tk := B.hull
      (B.div (B.mul tMaxB (B.ofInt (Int.ofNat k))) bN)
      (B.div (B.mul tMaxB (B.ofInt (Int.ofNat (k + 1)))) bN)
    rcases hpj_eq : psiJet tk with ⟨pj0, pj1, pj2⟩
    let w0B := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five tk) pj1))
                      (B.mul (B.sq tk) pj2)) B.four
    let phi1B := B.div (B.add (B.mul B.three pj0) (B.mul tk pj1)) B.two
    let sqB := B.sqrt (B.sub B.one (B.sq tk))
    let cgB := B.sub (B.add cL (B.div B.one (B.add B.one sqB))) (B.div (B.mul tk pj0) B.four)
    let cqB := B.sub (B.div B.one sqB) (B.div (B.mul tk phi1B) B.two)
    have hloop_eq : precomputeCornerLoop tMaxB nSub (k + 1) acc =
        precomputeCornerLoop tMaxB nSub k
          { w0Lo   := B.min acc.w0Lo w0B
            w0Hi   := B.max acc.w0Hi w0B
            phi1Hi := B.max acc.phi1Hi phi1B
            psiHi  := B.max acc.psiHi pj0
            cgHi   := B.max acc.cgHi cgB
            cqLo   := B.min acc.cqLo cqB } :=
      precomputeCornerLoop_succ_of_eq tMaxB nSub k acc pj0 pj1 pj2 hpj_eq
    rw [hloop_eq]
    set Ik : Set ℝ :=
      {t | tMax * (k : ℝ) / (nSub : ℝ) ≤ t ∧ t ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)}
    have hstep_mem : ∀ t ∈ Ik,
        Bmem w0B (w0_kern t) ∧ Bmem phi1B (phi1_kern t) ∧ Bmem pj0 (psi_kern t) ∧
        Bmem cgB (cg_kern t) ∧ Bmem cqB (cq_kern t) := by
      intro t ⟨ht_lo, ht_hi⟩
      have hloB : Bmem (B.div (B.mul tMaxB (B.ofInt (Int.ofNat k))) bN)
          (tMax * (k : ℝ) / (nSub : ℝ)) :=
        Bmem_div (Bmem_mul ht (by simpa using Bmem_ofInt (Int.ofNat k))) hbN
      have hhiB : Bmem (B.div (B.mul tMaxB (B.ofInt (Int.ofNat (k + 1)))) bN)
          (tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)) :=
        Bmem_div (Bmem_mul ht (by simpa using Bmem_ofInt (Int.ofNat (k + 1)))) hbN
      have htk : Bmem tk t :=
        Bmem_hull hloB hhiB ⟨le_trans (min_le_left _ _) ht_lo, le_trans ht_hi (le_max_right _ _)⟩
      have ht_nn : 0 ≤ t := le_trans (by positivity) ht_lo
      have ht_le_tMax : t ≤ tMax := by
        have hk1_le : ((k + 1 : Nat) : ℝ) ≤ (nSub : ℝ) := Nat.cast_le.mpr hk_le
        have hdiv_le : ((k + 1 : Nat) : ℝ) / (nSub : ℝ) ≤ 1 := (div_le_one hnR).mpr hk1_le
        have : tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ) =
            tMax * (((k + 1 : Nat) : ℝ) / (nSub : ℝ)) := by ring
        nlinarith
      have hpj_raw := psiJet_sound htk ht_nn (le_trans ht_le_tMax ht1)
      rw [hpj_eq] at hpj_raw
      obtain ⟨hpj0, hpj1, hpj2⟩ := hpj_raw
      have hw0 : Bmem w0B (w0_kern t) := by
        unfold w0_kern
        exact Bmem_div
          (Bmem_add
            (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul (Bmem_mul Bmem_five htk) hpj1))
            (Bmem_mul (Bmem_sq htk) hpj2))
          Bmem_four
      have hphi1 : Bmem phi1B (phi1_kern t) := by
        unfold phi1_kern
        exact Bmem_div (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul htk hpj1)) Bmem_two
      have hsq : Bmem sqB (Real.sqrt (1 - t ^ 2)) :=
        Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq htk))
      have hcg : Bmem cgB (cg_kern t) := by
        unfold cg_kern
        exact Bmem_sub
          (Bmem_add Bmem_cL (Bmem_div Bmem_one (Bmem_add Bmem_one hsq)))
          (Bmem_div (Bmem_mul htk hpj0) Bmem_four)
      have hcq : Bmem cqB (cq_kern t) := by
        unfold cq_kern
        exact Bmem_sub (Bmem_div Bmem_one hsq) (Bmem_div (Bmem_mul htk hphi1) Bmem_two)
      exact ⟨hw0, hphi1, hpj0, hcg, hcq⟩
    set ts := tMax * (k : ℝ) / (nSub : ℝ)
    have hts_mem : ts ∈ Ik := by
      refine ⟨le_rfl, ?_⟩
      dsimp [ts]
      have hk_lt : (k : ℝ) ≤ ((k + 1 : Nat) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_lt ht0.le) hnR.le
    obtain ⟨hw0_s, hphi1_s, hpj0_s, hcg_s, hcq_s⟩ := hstep_mem ts hts_mem
    obtain ⟨v_w0l, hv_w0l⟩ := hacc.inh_w0Lo
    obtain ⟨v_w0h, hv_w0h⟩ := hacc.inh_w0Hi
    obtain ⟨v_phi, hv_phi⟩ := hacc.inh_phi1
    obtain ⟨v_psi, hv_psi⟩ := hacc.inh_psi
    obtain ⟨v_cg,  hv_cg⟩  := hacc.inh_cg
    obtain ⟨v_cq,  hv_cq⟩  := hacc.inh_cq
    have hacc' : CornerAccValid (S ∪ Ik)
        { w0Lo   := B.min acc.w0Lo w0B
          w0Hi   := B.max acc.w0Hi w0B
          phi1Hi := B.max acc.phi1Hi phi1B
          psiHi  := B.max acc.psiHi pj0
          cgHi   := B.max acc.cgHi cgB
          cqLo   := B.min acc.cqLo cqB } := by
      refine ⟨
        ⟨_, Bmem_min hv_w0l hw0_s⟩,
        ⟨_, Bmem_max hv_w0h hw0_s⟩,
        ⟨_, Bmem_max hv_phi hphi1_s⟩,
        ⟨_, Bmem_max hv_psi hpj0_s⟩,
        ⟨_, Bmem_max hv_cg hcg_s⟩,
        ⟨_, Bmem_min hv_cq hcq_s⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hle⟩ := hacc.w0Lo_b t htS
          exact ⟨_, Bmem_min hv hw0_s, le_trans (min_le_left _ _) hle⟩
        · exact ⟨_, Bmem_min hv_w0l (hstep_mem t htI).1, min_le_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.w0Hi_b t htS
          exact ⟨_, Bmem_max hv hw0_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_w0h (hstep_mem t htI).1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.phi1Hi_b t htS
          exact ⟨_, Bmem_max hv hphi1_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_phi (hstep_mem t htI).2.1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.psiHi_b t htS
          exact ⟨_, Bmem_max hv hpj0_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_psi (hstep_mem t htI).2.2.1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.cgHi_b t htS
          exact ⟨_, Bmem_max hv hcg_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_cg (hstep_mem t htI).2.2.2.1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hle⟩ := hacc.cqLo_b t htS
          exact ⟨_, Bmem_min hv hcq_s, le_trans (min_le_left _ _) hle⟩
        · exact ⟨_, Bmem_min hv_cq (hstep_mem t htI).2.2.2.2, min_le_right _ _⟩
    have hset_eq :
        (S ∪ Ik) ∪ {t | ∃ j < k, tMax * (j : ℝ) / (nSub : ℝ) ≤ t ∧
                                  t ≤ tMax * ((j + 1 : Nat) : ℝ) / (nSub : ℝ)} =
        S ∪ {t | ∃ j < k + 1, tMax * (j : ℝ) / (nSub : ℝ) ≤ t ∧
                               t ≤ tMax * ((j + 1 : Nat) : ℝ) / (nSub : ℝ)} := by
      ext t
      simp only [Set.mem_union]
      constructor
      · rintro ((htS | htIk) | ⟨j, hj, h1, h2⟩)
        · exact Or.inl htS
        · exact Or.inr ⟨k, Nat.lt_succ_self k, htIk.1, htIk.2⟩
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · rintro (htS | ⟨j, hj, h1, h2⟩)
        · exact Or.inl (Or.inl htS)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inr ⟨j, hlt, h1, h2⟩
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
    rw [← hset_eq]
    exact ih (Nat.le_of_succ_le hk_le) (S ∪ Ik) _ hacc'

theorem precomputeCornerConsts_sound {tMaxB : B} {tMax : ℝ} {nSub : Nat}
    (ht : Bmem tMaxB tMax) (ht0 : 0 < tMax) (ht1 : tMax ≤ 3 / 4) (hn : 0 < nSub) :
    CornerConstsSound (precomputeCornerConsts tMaxB nSub) tMax := by
  unfold precomputeCornerConsts
  have hinit : CornerAccValid ∅
      { w0Lo   := B.ofInt 100
        w0Hi   := B.ofInt (-100)
        phi1Hi := B.zero
        psiHi  := B.ofInt (-100)
        cgHi   := B.zero
        cqLo   := B.ofInt 100 } :=
    ⟨⟨_, Bmem_ofInt 100⟩, ⟨_, Bmem_ofInt (-100)⟩, ⟨_, Bmem_zero⟩,
     ⟨_, Bmem_ofInt (-100)⟩, ⟨_, Bmem_zero⟩, ⟨_, Bmem_ofInt 100⟩,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h⟩
  have hres := precomputeCornerLoop_sound ht ht0 ht1 hn nSub le_rfl ∅ _ hinit
  have hcover : ∀ t ∈ Set.Icc 0 tMax,
      t ∈ (∅ : Set ℝ) ∪ {u | ∃ k < nSub, tMax * (k : ℝ) / (nSub : ℝ) ≤ u ∧
                                          u ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)} := by
    intro t ht_mem
    right
    have hnR : (0 : ℝ) < (nSub : ℝ) := Nat.cast_pos.mpr hn
    refine nat_grid_cover
      (fun u => ∃ k < nSub, tMax * (k : ℝ) / (nSub : ℝ) ≤ u ∧
                             u ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ))
      (fun k => tMax * (k : ℝ) / (nSub : ℝ)) hn
      (fun k hk u hu0 hu1 => ⟨k, hk, hu0, hu1⟩) ?_ ?_
    · simp [ht_mem.1]
    · rw [mul_div_cancel_right₀ tMax hnR.ne']
      exact ht_mem.2
  exact ⟨
    fun t ht_m => hres.w0Lo_b t (hcover t ht_m),
    fun t ht_m => hres.w0Hi_b t (hcover t ht_m),
    fun t ht_m => hres.phi1Hi_b t (hcover t ht_m),
    fun t ht_m => hres.psiHi_b t (hcover t ht_m),
    fun t ht_m => hres.cgHi_b t (hcover t ht_m),
    fun t ht_m => hres.cqLo_b t (hcover t ht_m)⟩

end YuHalf.Kernel

namespace YuHalf.Cert.YTable

open YuHalf.Cert
open YuHalf.Cert.ProfileEval

def yc2_270 : YCell := ⟨⟨6277101735386680763835789423230800420586500988351211892736, 0, true⟩, ⟨6277101735386680763835789423230839106212728656484802498560, 0, true⟩, ⟨6277101735386680763835789423230819763399614822418007195648, 0, true⟩, ⟨6277101735386680763835789423275890803863545585372883737324, 14054347012538241, true⟩, ⟨6277101735386680763835789423316271033653259123996241506932, 63859380106180680, true⟩, ⟨6277101735386680763835789422918618799189266253718070089161, 59544331227259317, true⟩, ⟨6277101735386680763835789423361042535868949941045503726163, 318535286718094825936573863, true⟩, ⟨6277101735386680763835789423667794775402138934208442152722, 955605860154284477809721519, true⟩⟩
def yc2_271 : YCell := ⟨⟨6277101735386680763835789423230839106212728656484802490368, 0, true⟩, ⟨6277101735386680763835789423230877791838956324618393096192, 0, true⟩, ⟨6277101735386680763835789423230858449025842490551597793280, 0, true⟩, ⟨6277101735386680763835789423275943764565473760809333981519, 14017478268996441, true⟩, ⟨6277101735386680763835789423315988870141046356222005221589, 63859380105956141, true⟩, ⟨6277101735386680763835789422918843004801038840904106519698, 59296033223464640, true⟩, ⟨6277101735386680763835789423360406823181690370719772681894, 317177400847611198054027904, true⟩, ⟨6277101735386680763835789423665887637340360223231249019913, 951532202542833594162083641, true⟩⟩
def yc2_272 : YCell := ⟨⟨6277101735386680763835789423230877791838956324618393088000, 0, true⟩, ⟨6277101735386680763835789423230916477465183992751983693824, 0, true⟩, ⟨6277101735386680763835789423230897134652070158685188390912, 0, true⟩, ⟨6277101735386680763835789423275996587545630344493352348050, 13980645049330602, true⟩, ⟨6277101735386680763835789423315706925125577226516615760431, 63859380105731776, true⟩, ⟨6277101735386680763835789422919066281181028486176280770420, 59048821240834340, true⟩, ⟨6277101735386680763835789423359773817116935775016752262048, 315828664211893329431126070, true⟩, ⟨6277101735386680763835789423663988619146096436122187760376, 947485992635679988293378140, true⟩⟩
def yc2_273 : YCell := ⟨⟨6277101735386680763835789423230916477465183992751983685632, 0, true⟩, ⟨6277101735386680763835789423230955163091411660885574291456, 0, true⟩, ⟨6277101735386680763835789423230935820278297826818778988544, 0, true⟩, ⟨6277101735386680763835789423276049272910481967988988596068, 13943847164552794, true⟩, ⟨6277101735386680763835789423315425197701330381963450245381, 63859380105507585, true⟩, ⟨6277101735386680763835789422919288632280620905316944095325, 58802687725242269, true⟩, ⟨6277101735386680763835789423359143499448757580740512527534, 314489004269991239641055581, true⟩, ⟨6277101735386680763835789423662097666141561853293468556834, 943467012809973718923166673, true⟩⟩
def yc2_274 : YCell := ⟨⟨6277101735386680763835789423230955163091411660885574283264, 0, true⟩, ⟨6277101735386680763835789423230993848717639329019164889088, 0, true⟩, ⟨6277101735386680763835789423230974505904525494952369586176, 0, true⟩, ⟨6277101735386680763835789423276101820766054053654901058544, 13907084426819182, true⟩, ⟨6277101735386680763835789423315143686966630243585423401078, 63859380105283565, true⟩, ⟨6277101735386680763835789422919510062024609850509474232540, 58557625184831305, true⟩, ⟨6277101735386680763835789423358515852095597312106923589511, 313158349192757429941484335, true⟩, ⟨6277101735386680763835789423660214724082081047392701742762, 939475047578272289824452935, true⟩⟩
def yc2_275 : YCell := ⟨⟨6277101735386680763835789423230993848717639329019164880896, 0, true⟩, ⟨6277101735386680763835789423231032534343866997152755486720, 0, true⟩, ⟨6277101735386680763835789423231013191530753163085960183808, 0, true⟩, ⟨6277101735386680763835789423276154231217932686295865586816, 13870356649420736, true⟩, ⟨6277101735386680763835789423314862392023621139719969863323, 63859380105059718, true⟩, ⟨6277101735386680763835789422919730574311407548934199171256, 58313626189380004, true⟩, ⟨6277101735386680763835789423357890857118851054633450982709, 311836627854778030786883717, true⟩, ⟨6277101735386680763835789423658339739151842274972283922356, 935509883564334092360651080, true⟩⟩
def yc2_276 : YCell := ⟨⟨6277101735386680763835789423231032534343866997152755478528, 0, true⟩, ⟨6277101735386680763835789423231071219970094665286346084352, 0, true⟩, ⟨6277101735386680763835789423231051877156980831219550781440, 0, true⟩, ⟨6277101735386680763835789423276206504371266471982259405558, 13833663646774036, true⟩, ⟨6277101735386680763835789423314581311978241645239577469772, 63859380104836042, true⟩, ⟨6277101735386680763835789422919950173013253078566327495409, 58070683369676725, true⟩, ⟨6277101735386680763835789423357268496721469951939498988700, 310523769826408743760382353, true⟩, ⟨6277101735386680763835789423656472657959698966890427940329, 931571309479226231281146990, true⟩⟩
def yc2_277 : YCell := ⟨⟨6277101735386680763835789423231071219970094665286346076160, 0, true⟩, ⟨6277101735386680763835789423231109905596322333419936681984, 0, true⟩, ⟨6277101735386680763835789423231090562783208499353141379072, 0, true⟩, ⟨6277101735386680763835789423276258640330768384446525907180, 13797005234412161, true⟩, ⟨6277101735386680763835789423314300445940199122963808497705, 63859380104612536, true⟩, ⟨6277101735386680763835789422920168861976418705822490137876, 57828789416901082, true⟩, ⟨6277101735386680763835789423356648753246576530854348675528, 309219705365910592039427852, true⟩, ⟨6277101735386680763835789423654613427535018703634977000812, 927659116097731776118283486, true⟩⟩
def yc2_278 : YCell := ⟨⟨6277101735386680763835789423231109905596322333419936673792, 0, true⟩, ⟨6277101735386680763835789423231148591222550001553527279616, 0, true⟩, ⟨6277101735386680763835789423231129248409436167486731976704, 0, true⟩, ⟨6277101735386680763835789423276310639200717599238815078483, 13760381228975672, true⟩, ⟨6277101735386680763835789423314019793022944464826766825421, 63859380104389199, true⟩, ⟨6277101735386680763835789422920386645021414208437750771047, 57587937082012681, true⟩, ⟨6277101735386680763835789423356031609176096650995119195405, 307924365411689699899202528, true⟩, ⟨6277101735386680763835789423652761995323579064057288560444, 923773096235069099697607515, true⟩⟩
def yc2_279 : YCell := ⟨⟨6277101735386680763835789423231148591222550001553527271424, 0, true⟩, ⟨6277101735386680763835789423231187276848777669687117877248, 0, true⟩, ⟨6277101735386680763835789423231167934035663835620322574336, 0, true⟩, ⟨6277101735386680763835789423276362501084961315510831380797, 13723791448203663, true⟩, ⟨6277101735386680763835789423313739352343647032069198410192, 63859380104166031, true⟩, ⟨6277101735386680763835789422920603525943189205346934159659, 57348119175146926, true⟩, ⟨6277101735386680763835789423355417047129406872008079883442, 306637681574639849850844385, true⟩, ⟨6277101735386680763835789423650918309183509727096170624555, 919913044723919549552533086, true⟩⟩
def yc2_280 : YCell := ⟨⟨6277101735386680763835789423231187276848777669687117869056, 0, true⟩, ⟨6277101735386680763835789423231225962475005337820708474880, 0, true⟩, ⟨6277101735386680763835789423231206619661891503753913171968, 0, true⟩, ⟨6277101735386680763835789423276414226086916565303449522495, 13687235710924917, true⟩, ⟨6277101735386680763835789423313459123023169793724412475767, 63859380103943032, true⟩, ⟨6277101735386680763835789422920819508511333515092085008982, 57109328565017976, true⟩, ⟨6277101735386680763835789423354805049861997039455105326639, 305359586130581280352794306, true⟩, ⟨6277101735386680763835789423649082317381280229437246954146, 916078758391743841058382848, true⟩⟩
def yc2_281 : YCell := ⟨⟨6277101735386680763835789423231225962475005337820708466688, 0, true⟩, ⟨6277101735386680763835789423231264648101233005954299072512, 0, true⟩, ⟨6277101735386680763835789423231245305288119171887503769600, 0, true⟩, ⟨6277101735386680763835789423276465814309572011520376893635, 13650713837049131, true⟩, ⟨6277101735386680763835789423313179104186044655602688934342, 63859380103720200, true⟩, ⟨6277101735386680763835789422921034596470275569446252918662, 56871558178328595, true⟩, ⟨6277101735386680763835789423354195600264147895296777811527, 304090012012797291444707688, true⟩, ⟨6277101735386680763835789423647253968587732796962264408812, 912270036038391874334122998, true⟩⟩
def yc2_282 : YCell := ⟨⟨6277101735386680763835789423231264648101233005954299064320, 0, true⟩, ⟨6277101735386680763835789423231303333727460674087889670144, 0, true⟩, ⟨6277101735386680763835789423231283990914346840021094367232, 0, true⟩, ⟨6277101735386680763835789423276517265855489733161105582798, 13614225647558229, true⟩, ⟨6277101735386680763835789423312899294960447986107881303992, 63859380103497535, true⟩, ⟨6277101735386680763835789422921248793539478897753438031790, 56634800999186884, true⟩, ⟨6277101735386680763835789423353588681359623516384172599840, 302828892804669630423450085, true⟩, ⟨6277101735386680763835789423645433211874159660224448773749, 908486678414008891270350186, true⟩⟩
def yc2_283 : YCell := ⟨⟨6277101735386680763835789423231303333727460674087889661952, 0, true⟩, ⟨6277101735386680763835789423231342019353688342221480267776, 0, true⟩, ⟨6277101735386680763835789423231322676540574508154684964864, 0, true⟩, ⟨6277101735386680763835789423276568580826806998601036111354, 13577770964497755, true⟩, ⟨6277101735386680763835789423312619694478176333283318467616, 63859380103275036, true⟩, ⟨6277101735386680763835789422921462103413636706481345456449, 56399050068529803, true⟩, ⟨6277101735386680763835789423352984276304378388250342317492, 301576162732407806460819573, true⟩, ⟨6277101735386680763835789423643619996708424275822957926706, 904728488197223419382458653, true⟩⟩
def yc2_284 : YCell := ⟨⟨6277101735386680763835789423231342019353688342221480259584, 0, true⟩, ⟨6277101735386680763835789423231380704979916010355070865408, 0, true⟩, ⟨6277101735386680763835789423231361362166802176288275562496, 0, true⟩, ⟨6277101735386680763835789423276619759325238028011201504538, 13541349610968345, true⟩, ⟨6277101735386680763835789423312340301874622325778879203015, 63859380103052703, true⟩, ⟨6277101735386680763835789422921674529762864579437556132244, 56164298483553340, true⟩, ⟨6277101735386680763835789423352382368385278931590669877819, 300331756657867087110216412, true⟩, ⟨6277101735386680763835789423641814272951125905843940607686, 900995269973601261330649169, true⟩⟩
def yc2_285 : YCell := ⟨⟨6277101735386680763835789423231380704979916010355070857216, 0, true⟩, ⟨6277101735386680763835789423231419390606143678488661463040, 0, true⟩, ⟨6277101735386680763835789423231400047793029844421866160128, 0, true⟩, ⟨6277101735386680763835789423276670801452075742971899997339, 13504961411117288, true⟩, ⟨6277101735386680763835789423312061116288750766996199173233, 63859380102830534, true⟩, ⟨6277101735386680763835789422921886076232891311197972098108, 55930539397149341, true⟩, ⟨6277101735386680763835789423351782941018839288846444926222, 299095610071470398569471515, true⟩, ⟨6277101735386680763835789423640015990851806977611265752895, 897286830214411195708414478, true⟩⟩
def yc2_286 : YCell := ⟨⟨6277101735386680763835789423231419390606143678488661454848, 0, true⟩, ⟨6277101735386680763835789423231458076232371346622252060672, 0, true⟩, ⟨6277101735386680763835789423231438733419257512555456757760, 0, true⟩, ⟨6277101735386680763835789423276721707308193504921263295387, 13468606190130149, true⟩, ⟨6277101735386680763835789423311782136863074912180633878664, 63859380102608529, true⟩, ⟨6277101735386680763835789422922096746445247900962691907623, 55697766017348762, true⟩, ⟨6277101735386680763835789423351185977749971190422728297108, 297867659085206791123117282, true⟩, ⟨6277101735386680763835789423638225101045202682340115865553, 893602977255620373369351781, true⟩⟩
def yc2_287 : YCell := ⟨⟨6277101735386680763835789423231458076232371346622252052480, 0, true⟩, ⟨6277101735386680763835789423231496761858599014755842658304, 0, true⟩, ⟨6277101735386680763835789423231477419045485180689047355392, 0, true⟩, ⟨6277101735386680763835789423276772476994046842241631307740, 13432283774222485, true⟩, ⟨6277101735386680763835789423311503362743632928216373368551, 63859380102386688, true⟩, ⟨6277101735386680763835789422922306543997454726125356937811, 55465971606771407, true⟩, ⟨6277101735386680763835789423350591462250747724237449671396, 296647840425729642460118340, true⟩, ⟨6277101735386680763835789423636441554547532283784279988418, 889943521277188927380354954, true⟩⟩
def yc2_288 : YCell := ⟨⟨6277101735386680763835789423231496761858599014755842650112, 0, true⟩, ⟨6277101735386680763835789423231535447484826682889433255936, 0, true⟩, ⟨6277101735386680763835789423231516104671712848822637953024, 0, true⟩, ⟨6277101735386680763835789423276823110609675165528275077762, 13395993990631632, true⟩, ⟨6277101735386680763835789423311224793079964537342729723618, 63859380102165009, true⟩, ⟨6277101735386680763835789422922515472463206913532334513680, 55235149482081979, true⟩, ⟨6277101735386680763835789423349999378319180823823326564822, 295436091427539901528101566, true⟩, ⟨6277101735386680763835789423634665302752831582541910668694, 886308274282619704584304632, true⟩⟩
def yc2_289 : YCell := ⟨⟨6277101735386680763835789423231535447484826682889433247744, 0, true⟩, ⟨6277101735386680763835789423231574133111054351023023853568, 0, true⟩, ⟨6277101735386680763835789423231554790297940516956228550656, 0, true⟩, ⟨6277101735386680763835789423276873608254703471655748581484, 13359736667608572, true⟩, ⟨6277101735386680763835789423310946427025087840163117465266, 63859380101943492, true⟩, ⟨6277101735386680763835789422922723535392557930587884805257, 55005293013452398, true⟩, ⟨6277101735386680763835789423349409709878012302975715193758, 294232350026256298740627949, true⟩, ⟨6277101735386680763835789423632896297429326019999076555502, 882697050078768896221883780, true⟩⟩
def yc2_290 : YCell := ⟨⟨6277101735386680763835789423231574133111054351023023845376, 0, true⟩, ⟨6277101735386680763835789423231612818737282019156614451200, 0, true⟩, ⟨6277101735386680763835789423231593475924168185089819148288, 0, true⟩, ⟨6277101735386680763835789423276923970028344036766956614235, 13323511634409861, true⟩, ⟨6277101735386680763835789423310668263735476315997893272562, 63859380101722137, true⟩, ⟨6277101735386680763835789422922930736312101416069210726774, 54776395624030240, true⟩, ⟨6277101735386680763835789423348822440973518266289246157341, 293036554751969246978570601, true⟩, ⟨6277101735386680763835789423631134490715843909939669446250, 879109664255907740935711737, true⟩⟩
def yc2_291 : YCell := ⟨⟨6277101735386680763835789423231612818737282019156614443008, 0, true⟩, ⟨6277101735386680763835789423231651504363509687290205048832, 0, true⟩, ⟨6277101735386680763835789423231632161550395853223409745920, 0, true⟩, ⟨6277101735386680763835789423276974196029398097784303413680, 13287318721289656, true⟩, ⟨6277101735386680763835789423310390302371036001555471816401, 63859380101500942, true⟩, ⟨6277101735386680763835789422923137078725151268107588185031, 54548450789413331, true⟩, ⟨6277101735386680763835789423348237555774326722200942588850, 291848644722684434099819011, true⟩, ⟨6277101735386680763835789423629379835118269277674758740779, 875545934168053302299456969, true⟩⟩
def yc2_292 : YCell := ⟨⟨6277101735386680763835789423231651504363509687290205040640, 0, true⟩, ⟨6277101735386680763835789423231690189989737355423795646464, 0, true⟩, ⟨6277101735386680763835789423231670847176623521357000343552, 0, true⟩, ⟨6277101735386680763835789423277024286356257522754720234831, 13251157759491797, true⟩, ⟨6277101735386680763835789423310112542095082844998467282702, 63859380101279908, true⟩, ⟨6277101735386680763835789422923342566111920009491331254496, 54321452037130325, true⟩, ⟨6277101735386680763835789423347655038570248230155699406121, 290668559637845108062111464, true⟩, ⟨6277101735386680763835789423627632283506033801539029192590, 872005678913535324186334327, true⟩⟩
def yc2_293 : YCell := ⟨⟨6277101735386680763835789423231690189989737355423795638272, 0, true⟩, ⟨6277101735386680763835789423231728875615965023557386244096, 0, true⟩, ⟨6277101735386680763835789423231709532802851189490590941184, 0, true⟩, ⟨6277101735386680763835789423277074241106906470602196817601, 13215028581241964, true⟩, ⟨6277101735386680763835789423309834982074320231019984942397, 63859380101059032, true⟩, ⟨6277101735386680763835789422923547201929695451266480530435, 54095392946127166, true⟩, ⟨6277101735386680763835789423347074873771119421241324562663, 289496239771936322231920518, true⟩, ⟨6277101735386680763835789423625891789108647374795904662218, 868488719315808966695761491, true⟩⟩
def yc2_294 : YCell := ⟨⟨6277101735386680763835789423231728875615965023557386235904, 0, true⟩, ⟨6277101735386680763835789423231767561242192691690976841728, 0, true⟩, ⟨6277101735386680763835789423231748218429078857624181538816, 0, true⟩, ⟨6277101735386680763835789423277124060378923039719625594644, 13178931019739914, true⟩, ⟨6277101735386680763835789423309557621478816678878896386996, 63859380100838316, true⟩, ⟨6277101735386680763835789422923750989613015670683503151318, 53870267146259473, true⟩, ⟨6277101735386680763835789423346497045905659222942359301759, 288331625968176571290364871, true⟩, ⟨6277101735386680763835789423624158305512266779899008879505, 864994877904529713871094548, true⟩⟩
def yc2_295 : YCell := ⟨⟨6277101735386680763835789423231767561242192691690976833536, 0, true⟩, ⟨6277101735386680763835789423231806246868420359824567439360, 0, true⟩, ⟨6277101735386680763835789423231786904055306525757772136448, 0, true⟩, ⟨6277101735386680763835789423277173744269480905411671415002, 13142864909151784, true⟩, ⟨6277101735386680763835789423309280459481983712176077417981, 63859380100617757, true⟩, ⟨6277101735386680763835789422923953932573842321702225440698, 53646068317790670, true⟩, ⟨6277101735386680763835789423345921539620337630161456866334, 287174659632279887762722541, true⟩, ⟨6277101735386680763835789423622431786656302001556301573229, 861523978896839663288167558, true⟩⟩
def yc2_296 : YCell := ⟨⟨6277101735386680763835789423231806246868420359824567431168, 0, true⟩, ⟨6277101735386680763835789423231844932494648027958158036992, 0, true⟩, ⟨6277101735386680763835789423231825589681534193891362734080, 0, true⟩, ⟨6277101735386680763835789423277223292875350947074755706971, 13106830084602467, true⟩, ⟨6277101735386680763835789423309003495260553894281503531406, 63859380100397356, true⟩, ⟨6277101735386680763835789422924156034201732299603687049247, 53422790190895797, true⟩, ⟨6277101735386680763835789423345348339678256868134120843285, 286025282726301852123243390, true⟩, ⟨6277101735386680763835789423620712186830059715474293504083, 858075848178905556369730107, true⟩⟩
def yc2_297 : YCell := ⟨⟨6277101735386680763835789423231844932494648027958158028800, 0, true⟩, ⟨6277101735386680763835789423231883618120875696091748634624, 0, true⟩, ⟨6277101735386680763835789423231864275307761862024953331712, 0, true⟩, ⟨6277101735386680763835789423277272706292902864469021329299, 13070826382168049, true⟩, ⟨6277101735386680763835789423308726727994559031848245021132, 63859380100177112, true⟩, ⟨6277101735386680763835789422924357297864007774760534689829, 53200426545170951, true⟩, ⟨6277101735386680763835789423344777430958044782646314845988, 284883437762566279813036789, true⟩, ⟨6277101735386680763835789423618999460669423459010875512192, 854650313287698839439110303, true⟩⟩
def yc2_298 : YCell := ⟨⟨6277101735386680763835789423231883618120875696091748626432, 0, true⟩, ⟨6277101735386680763835789423231922303747103364225339232256, 0, true⟩, ⟨6277101735386680763835789423231902960933989530158543929344, 0, true⟩, ⟨6277101735386680763835789423277321984618106783231608026518, 13034853638868335, true⟩, ⟨6277101735386680763835789423308450156867308544464528081953, 63859380099957024, true⟩, ⟨6277101735386680763835789422924557726905924613656383218449, 52978971209148350, true⟩, ⟨6277101735386680763835789423344208798452760307096270437415, 283749067797661690018058736, true⟩, ⟨6277101735386680763835789423617293563153570032360742286472, 851247203392985070054176143, true⟩⟩
def yc2_299 : YCell := ⟨⟨6277101735386680763835789423231922303747103364225339224064, 0, true⟩, ⟨6277101735386680763835789423231960989373331032358929829888, 0, true⟩, ⟨6277101735386680763835789423231941646560217198292134526976, 0, true⟩, ⟨6277101735386680763835789423277371127946534850214549610617, 12998911692659415, true⟩, ⟨6277101735386680763835789423308173781065367996058986270385, 63859380099737090, true⟩, ⟨6277101735386680763835789422924757324650839206781737566260, 52758418059816726, true⟩, ⟨6277101735386680763835789423343642427268810860260945905627, 282622116426514132234463656, true⟩, ⟨6277101735386680763835789423615594449601721691854768691110, 847866349279542396703390907, true⟩⟩
def yc2_300 : YCell := ⟨⟨6277101735386680763835789423231960989373331032358929821696, 0, true⟩, ⟨6277101735386680763835789423231999674999558700492520427520, 0, true⟩, ⟨6277101735386680763835789423231980332186444866425725124608, 0, true⟩, ⟨6277101735386680763835789423277420136373362818145102347178, 12963000382426330, true⟩, ⟨6277101735386680763835789423307897599778537789764331739525, 63859380099517312, true⟩, ⟨6277101735386680763835789422924956094400373718393696418225, 52538761022147319, true⟩, ⟨6277101735386680763835789423343078302624881516426467036608, 281502527776541995715521485, true⟩, ⟨6277101735386680763835789423613902075669933660351332084052, 844507583329625987146564392, true⟩⟩
def yc2_301 : YCell := ⟨⟨6277101735386680763835789423231999674999558700492520419328, 0, true⟩, ⟨6277101735386680763835789423232038360625786368626111025152, 0, true⟩, ⟨6277101735386680763835789423232019017812672534559315722240, 0, true⟩, ⟨6277101735386680763835789423277469009993371619764405172580, 12927119547975768, true⟩, ⟨6277101735386680763835789423307621612199832024290612629227, 63859380099297689, true⟩, ⟨6277101735386680763835789422925154039434579775602108773443, 52319994068624996, true⟩, ⟨6277101735386680763835789423342516409850875802446842064928, 280390246501874271744862579, true⟩, ⟨6277101735386680763835789423612216397347916518412457169012, 841170739505622815234587676, true⟩⟩
def yc2_302 : YCell := ⟨⟨6277101735386680763835789423232038360625786368626111016960, 0, true⟩, ⟨6277101735386680763835789423232077046252014036759701622784, 0, true⟩, ⟨6277101735386680763835789423232057703438900202692906319872, 0, true⟩, ⟨6277101735386680763835789423277517748900948932203452471741, 12891269030028869, true⟩, ⟨6277101735386680763835789423307345817525457506448764159977, 63859380099078218, true⟩, ⟨6277101735386680763835789422925351163012100616466941633420, 52102111218784875, true⟩, ⟨6277101735386680763835789423341956734386867981786848452007, 279285217777645307185817887, true⟩, ⟨6277101735386680763835789423610537370955893056432476330248, 837855653332935921557453599, true⟩⟩
def yc2_303 : YCell := ⟨⟨6277101735386680763835789423232077046252014036759701614592, 0, true⟩, ⟨6277101735386680763835789423232115731878241704893292220416, 0, true⟩, ⟨6277101735386680763835789423232096389065127870826496917504, 0, true⟩, ⟨6277101735386680763835789423277566353190090730672543490297, 12855448670214052, true⟩, ⟨6277101735386680763835789423307070214954792923965724870361, 63859380098858901, true⟩, ⟨6277101735386680763835789422925547468370331709760261607722, 51885106538753919, true⟩, ⟨6277101735386680763835789423341399261782066675146410041604, 278187387294363469436185692, true⟩, ⟨6277101735386680763835789423608864953141489136511161099040, 834562161883090408308557015, true⟩⟩
def yc2_304 : YCell := ⟨⟨6277101735386680763835789423232115731878241704893292212224, 0, true⟩, ⟨6277101735386680763835789423232154417504469373026882818048, 0, true⟩, ⟨6277101735386680763835789423232135074691355538960087515136, 0, true⟩, ⟨6277101735386680763835789423277614822954402832057925932846, 12819658311059939, true⟩, ⟨6277101735386680763835789423306794803690368174206242355874, 63859380098639735, true⟩, ⟨6277101735386680763835789422925742958725579865002059391338, 51668974140797842, true⟩, ⟨6277101735386680763835789423340843977693789678482451073522, 277096701252345083991161563, true⟩, ⟨6277101735386680763835789423607199100876658146519284194793, 831290103757035251973484628, true⟩⟩
def yc2_305 : YCell := ⟨⟨6277101735386680763835789423232154417504469373026882809856, 0, true⟩, ⟨6277101735386680763835789423232193103130697041160473415680, 0, true⟩, ⟨6277101735386680763835789423232173760317583207093678112768, 0, true⟩, ⟨6277101735386680763835789423277663158287102428756544377006, 12783897795988326, true⟩, ⟨6277101735386680763835789423306519582937843845878118080950, 63859380098420721, true⟩, ⟨6277101735386680763835789422925937637273220850095102137532, 51453708182872974, true⟩, ⟨6277101735386680763835789423340290867886449841645611282854, 276013106356219882013947229, true⟩, ⟨6277101735386680763835789423605539771454638636008764822790, 828039319068659646041841625, true⟩⟩
def yc2_306 : YCell := ⟨⟨6277101735386680763835789423232193103130697041160473407488, 0, true⟩, ⟨6277101735386680763835789423232231788756924709294064013312, 0, true⟩, ⟨6277101735386680763835789423232212445943810875227268710400, 0, true⟩, ⟨6277101735386680763835789423277711359281019612437846353087, 12748166969307223, true⟩, ⟨6277101735386680763835789423306244551905990854451703871230, 63859380098201859, true⟩, ⟨6277101735386680763835789422926131507187855531092431115801, 51239302868183182, true⟩, ⟨6277101735386680763835789423339739918230551865620639572529, 274936549809506949081261467, true⟩, ⟨6277101735386680763835789423603886922486944707933849691813, 824809649428520847243784339, true⟩⟩
def yc2_307 : YCell := ⟨⟨6277101735386680763835789423232231788756924709294064005120, 0, true⟩, ⟨6277101735386680763835789423232270474383152377427654610944, 0, true⟩, ⟨6277101735386680763835789423232251131570038543360859308032, 0, true⟩, ⟨6277101735386680763835789423277759426028598887515137467585, 12712465676203961, true⟩, ⟨6277101735386680763835789423305969709806670231537254288417, 63859380097983146, true⟩, ⟨6277101735386680763835789422926324571623464548826566827517, 51025752444741734, true⟩, ⟨6277101735386680763835789423339191114701699885634143310540, 273866979309252909076965135, true⟩, ⟨6277101735386680763835789423602240511900388767974360905847, 821600937927758727230895345, true⟩⟩
def yc2_308 : YCell := ⟨⟨6277101735386680763835789423232270474383152377427654602752, 0, true⟩, ⟨6277101735386680763835789423232309160009380045561245208576, 0, true⟩, ⟨6277101735386680763835789423232289817196266211494449905664, 0, true⟩, ⟨6277101735386680763835789423277807358621900675305061903588, 12676793762738344, true⟩, ⟨6277101735386680763835789423305695055854813061642821424393, 63859380097764584, true⟩, ⟨6277101735386680763835789422926516833713561551742055463289, 50813051204937961, true⟩, ⟨6277101735386680763835789423338644443379615706542910512374, 272804343040741459720378248, true⟩, ⟨6277101735386680763835789423600600497934136230700662511349, 818413029122224379161134683, true⟩⟩
def yc2_309 : YCell := ⟨⟨6277101735386680763835789423232309160009380045561245200384, 0, true⟩, ⟨6277101735386680763835789423232347845635607713694835806208, 0, true⟩, ⟨6277101735386680763835789423232328502822493879628040503296, 0, true⟩, ⟨6277101735386680763835789423277855157152602808314898592584, 12641151075835888, true⟩, ⟨6277101735386680763835789423305420589268400568505129935687, 63859380097546170, true⟩, ⟨6277101735386680763835789422926708296571344997881416892574, 50601193485108867, true⟩, ⟨6277101735386680763835789423338099890447167556300680711271, 271748589672265758584168013, true⟩, ⟨6277101735386680763835789423598966839136791779973973108038, 815245769016797275752503977, true⟩⟩
def yc2_310 : YCell := ⟨⟨6277101735386680763835789423232347845635607713694835798016, 0, true⟩, ⟨6277101735386680763835789423232386531261835381828426403840, 0, true⟩, ⟨6277101735386680763835789423232367188448721547761631100928, 0, true⟩, ⟨6277101735386680763835789423277902821712002014321336668681, 12605537463281095, true⟩, ⟨6277101735386680763835789423305146309268444351967849127702, 63859380097327905, true⟩, ⟨6277101735386680763835789422926898963289848539708670832496, 50390173665115345, true⟩, ⟨6277101735386680763835789423337557442189409229027348331030, 270699668349966434638916005, true⟩, ⟨6277101735386680763835789423597339494363516798153975967317, 812099005049899303916747955, true⟩⟩
def yc2_311 : YCell := ⟨⟨6277101735386680763835789423232386531261835381828426395648, 0, true⟩, ⟨6277101735386680763835789423232425216888063049962017001472, 0, true⟩, ⟨6277101735386680763835789423232405874074949215895221698560, 0, true⟩, ⟨6277101735386680763835789423277950352391015391685645224460, 12569952773710805, true⟩, ⟨6277101735386680763835789423304872215078966766150302399541, 63859380097109788, true⟩, ⟨6277101735386680763835789422927088836942090012396578791228, 50179986167923192, true⟩, ⟨6277101735386680763835789423337017084992629491405154482895, 269657528692730249715148456, true⟩, ⟨6277101735386680763835789423595718422773177585287394422911, 808972586078190749145445307, true⟩⟩
def yc2_312 : YCell := ⟨⟨6277101735386680763835789423232425216888063049962016993280, 0, true⟩, ⟨6277101735386680763835789423232463902514290718095607599104, 0, true⟩, ⟨6277101735386680763835789423232444559701176884028812296192, 0, true⟩, ⟨6277101735386680763835789423277997749280181874549536061976, 12534396856607603, true⟩, ⟨6277101735386680763835789423304598305926981445727531715124, 63859380096891818, true⟩, ⟨6277101735386680763835789422927277920581219034795208831352, 49970625459188707, true⟩, ⟨6277101735386680763835789423336478805343411620915834977658, 268622120787159596080175277, true⟩, ⟨6277101735386680763835789423594103583825523973819435907201, 805866362361478788240525772, true⟩⟩
def yc2_313 : YCell := ⟨⟨6277101735386680763835789423232463902514290718095607590912, 0, true⟩, ⟨6277101735386680763835789423232502588140518386229198196736, 0, true⟩, ⟨6277101735386680763835789423232483245327404552162402893824, 0, true⟩, ⟨6277101735386680763835789423278045012469663688472897053160, 12498869562293271, true⟩, ⟨6277101735386680763835789423304324581042473976180445660715, 63859380096673995, true⟩, ⟨6277101735386680763835789422927466217240663239811519441337, 49762086046848838, true⟩, ⟨6277101735386680763835789423335942589827702954330285632331, 267593395182592746339102981, true⟩, ⟨6277101735386680763835789423592494937278397974062787871220, 802780185547778239017308884, true⟩⟩
def yc2_314 : YCell := ⟨⟨6277101735386680763835789423232502588140518386229198188544, 0, true⟩, ⟨6277101735386680763835789423232541273766746054362788794368, 0, true⟩, ⟨6277101735386680763835789423232521930953632220295993491456, 0, true⟩, ⟨6277101735386680763835789423278092142049247797277734411076, 12463370741922327, true⟩, ⟨6277101735386680763835789423304051039658382702656758637248, 63859380096456317, true⟩, ⟨6277101735386680763835789422927653729934273151537247847917, 49554362480715933, true⟩, ⟨6277101735386680763835789423335408425129894326536474067056, 266571302886193265282539267, true⟩, ⟨6277101735386680763835789423590892443184972090681353175394, 799713908658579795847617741, true⟩⟩
def yc2_315 : YCell := ⟨⟨6277101735386680763835789423232541273766746054362788786176, 0, true⟩, ⟨6277101735386680763835789423232579959392973722496379392000, 0, true⟩, ⟨6277101735386680763835789423232560616579859888429584089088, 0, true⟩, ⟨6277101735386680763835789423278139138108347339969833419636, 12427900247475589, true⟩, ⟨6277101735386680763835789423303777681010579683045617841410, 63859380096238785, true⟩, ⟨6277101735386680763835789422927840461656465718740644540164, 49347449352076832, true⟩, ⟨6277101735386680763835789423334876298031909271392982793191, 265555795358098572402865199, true⟩, ⟨6277101735386680763835789423589296061891016925250879353798, 796667386074295717208595537, true⟩⟩
def yc2_316 : YCell := ⟨⟨6277101735386680763835789423232579959392973722496379383808, 0, true⟩, ⟨6277101735386680763835789423232618645019201390629969989632, 0, true⟩, ⟨6277101735386680763835789423232599302206087556563174686720, 0, true⟩, ⟨6277101735386680763835789423278186000736003058385300730011, 12392457931753818, true⟩, ⟨6277101735386680763835789423303504504337851780637438190902, 63859380096021398, true⟩, ⟨6277101735386680763835789422928026415382366521255854803537, 49141341293296428, true⟩, ⟨6277101735386680763835789423334346195412302869214556673651, 264546824506624747368918283, true⟩, ⟨6277101735386680763835789423587705754032197718715600995179, 793640473519874242106754790, true⟩⟩
def yc2_317 : YCell := ⟨⟨6277101735386680763835789423232618645019201390629969981440, 0, true⟩, ⟨6277101735386680763835789423232657330645429058763560587264, 0, true⟩, ⟨6277101735386680763835789423232637987832315224696765284352, 0, true⟩, ⟨6277101735386680763835789423278232730020884716242618427294, 12357043648371409, true⟩, ⟨6277101735386680763835789423303231508881881891496861146978, 63859380095804155, true⟩, ⟨6277101735386680763835789422928211594067950665740008799174, 48936032977425573, true⟩, ⟨6277101735386680763835789423333818104245370123724175616962, 263544342683532258021461650, true⟩, ⟨6277101735386680763835789423586121480531399482244457825113, 790633028050596774064384893, true⟩⟩
def yc2_318 : YCell := ⟨⟨6277101735386680763835789423232657330645429058763560579072, 0, true⟩, ⟨6277101735386680763835789423232696016271656726897151184896, 0, true⟩, ⟨6277101735386680763835789423232676673458542892830355881984, 0, true⟩, ⟨6277101735386680763835789423278279326051292508526207665990, 12321657251750141, true⟩, ⟨6277101735386680763835789423302958693887230311908129885849, 63859380095587056, true⟩, ⟨6277101735386680763835789422928396000650182380133793362407, 48731519117813256, true⟩, ⟨6277101735386680763835789423333292011600263750049741947286, 262548302679349187758482829, true⟩, ⟨6277101735386680763835789423584543202596080361221156816083, 787644908038047563275448428, true⟩⟩
def yc2_319 : YCell := ⟨⟨6277101735386680763835789423232696016271656726897151176704, 0, true⟩, ⟨6277101735386680763835789423232734701897884395030741782528, 0, true⟩, ⟨6277101735386680763835789423232715359084770560963946479616, 0, true⟩, ⟨6277101735386680763835789423278325788915158461724916957118, 12286298597112973, true⟩, ⟨6277101735386680763835789423302686058601316241995213581428, 63859380095370100, true⟩, ⟨6277101735386680763835789422928579638047153322351706533581, 48527794467722998, true⟩, ⟨6277101735386680763835789423332767904640121258603174560699, 261558657718752125738609468, true⟩, ⟨6277101735386680763835789423582970881715652886881454656323, 784675973156256377215828345, true⟩⟩
def yc2_320 : YCell := ⟨⟨6277101735386680763835789423232734701897884395030741774336, 0, true⟩, ⟨6277101735386680763835789423232773387524112063164332380160, 0, true⟩, ⟨6277101735386680763835789423232754044710998229097537077248, 0, true⟩, ⟨6277101735386680763835789423278372118700047825566740134049, 12250967540477912, true⟩, ⟨6277101735386680763835789423302413602274399420888200954857, 63859380095153286, true⟩, ⟨6277101735386680763835789422928762509158219619009349794953, 48324853819953484, true⟩, ⟨6277101735386680763835789423332245770621201223556101080281, 260575361456000680075251838, true⟩, ⟨6277101735386680763835789423581404479658892781740234215070, 781726084368002040225755457, true⟩⟩
def yc2_321 : YCell := ⟨⟨6277101735386680763835789423232773387524112063164332371968, 0, true⟩, ⟨6277101735386680763835789423232812073150339731297922977792, 0, true⟩, ⟨6277101735386680763835789423232792730337225897231127674880, 0, true⟩, ⟨6277101735386680763835789423278418315493160455478775633585, 12215663938651913, true⟩, ⟨6277101735386680763835789423302141324159561897090026125979, 63859380094936614, true⟩, ⟨6277101735386680763835789422928944616864137644245403547826, 48122692006463257, true⟩, ⟨6277101735386680763835789423331725596892028623556463796002, 259598367970430723724287836, true⟩, ⟨6277101735386680763835789423579843958471374981741322362233, 778795103911292171172863452, true⟩⟩
def yc2_322 : YCell := ⟨⟨6277101735386680763835789423232812073150339731297922969600, 0, true⟩, ⟨6277101735386680763835789423232850758776567399431513575424, 0, true⟩, ⟨6277101735386680763835789423232831415963453565364718272512, 0, true⟩, ⟨6277101735386680763835789423278464379381332186171193750877, 12180387649224854, true⟩, ⟨6277101735386680763835789423301869223512689930876672136279, 63859380094720083, true⟩, ⟨6277101735386680763835789422929125964027198553172620998101, 47921303897999563, true⟩, ⟨6277101735386680763835789423331207370892549142669228717065, 258627631762000924488932611, true⟩, ⟨6277101735386680763835789423578289280472936539079617125422, 775882895286002773466797777, true⟩⟩
def yc2_323 : YCell := ⟨⟨6277101735386680763835789423232850758776567399431513567232, 0, true⟩, ⟨6277101735386680763835789423232889444402795067565104173056, 0, true⟩, ⟨6277101735386680763835789423232870101589681233498308870144, 0, true⟩, ⟨6277101735386680763835789423278510310451036196451982616791, 12145138530563544, true⟩, ⟨6277101735386680763835789423301597299592456027269226929208, 63859380094503693, true⟩, ⟨6277101735386680763835789422929306553491361583173071768975, 47720684403731129, true⟩, ⟨6277101735386680763835789423330691080153292326130531118955, 257663107746891401574094965, true⟩, ⟨6277101735386680763835789423576740408255166089463524331091, 772989323240674204722284836, true⟩⟩
def yc2_324 : YCell := ⟨⟨6277101735386680763835789423232889444402795067565104164864, 0, true⟩, ⟨6277101735386680763835789423232928130029022735698694770688, 0, true⟩, ⟨6277101735386680763835789423232908787215908901631899467776, 0, true⟩, ⟨6277101735386680763835789423278556108788384365667087274544, 12109916441805800, true⟩, ⟨6277101735386680763835789423301325551660301096410937157398, 63859380094287443, true⟩, ⟨6277101735386680763835789422929486388082386137224889032628, 47520828470885039, true⟩, ⟨6277101735386680763835789423330176712294543481131731169538, 256704751253160039117715967, true⟩, ⟨6277101735386680763835789423575197304678919554467124482840, 770114253759480117353147845, true⟩⟩
def yc2_325 : YCell := ⟨⟨6277101735386680763835789423232928130029022735698694762496, 0, true⟩, ⟨6277101735386680763835789423232966815655250403832285368320, 0, true⟩, ⟨6277101735386680763835789423232947472842136569765490065408, 0, true⟩, ⟨6277101735386680763835789423278601774479128620519428014981, 12074721242854563, true⟩, ⟨6277101735386680763835789423301053978980416747926573280112, 63859380094071332, true⟩, ⟨6277101735386680763835789422929665470607962656849059482767, 47321731084387404, true⟩, ⟨6277101735386680763835789423329664255025524217760987200584, 255752518016446015137611102, true⟩, ⟨6277101735386680763835789423573659932871861764354892575978, 767257554049338045412833248, true⟩⟩
def yc2_326 : YCell := ⟨⟨6277101735386680763835789423232966815655250403832285360128, 0, true⟩, ⟨6277101735386680763835789423233005501281478071965875965952, 0, true⟩, ⟨6277101735386680763835789423232986158468364237899080663040, 0, true⟩, ⟨6277101735386680763835789423278647307608662274556214101824, 12039552794372074, true⟩, ⟨6277101735386680763835789423300782580819727704891458012503, 63859380093855360, true⟩, ⟨6277101735386680763835789422929843803857842306005928648366, 47123387266508025, true⟩, ⟨6277101735386680763835789423329153696143581527103572845973, 254806364175729113836639483, true⟩, ⟨6277101735386680763835789423572128256226033692382649512144, 764419092527187341509918393, true⟩⟩
def yc2_327 : YCell := ⟨⟨6277101735386680763835789423233005501281478071965875957760, 0, true⟩, ⟨6277101735386680763835789423233044186907705740099466563584, 0, true⟩, ⟨6277101735386680763835789423233024844094591906032671260672, 0, true⟩, ⟨6277101735386680763835789423278692708262021358054157487636, 12004410957774097, true⟩, ⟨6277101735386680763835789423300511356447874350077576648695, 63859380093639527, true⟩, ⟨6277101735386680763835789422930021390603965469207301374524, 46925792076508813, true⟩, ⟨6277101735386680763835789423328645023533385289591057589462, 253866246269140164430053901, true⟩, ⟨6277101735386680763835789423570602238395444979845103742612, 761598738807420493290161646, true⟩⟩
def yc2_328 : YCell := ⟨⟨6277101735386680763835789423233044186907705740099466555392, 0, true⟩, ⟨6277101735386680763835789423233082872533933408233057161216, 0, true⟩, ⟨6277101735386680763835789423233063529720819574166261858304, 0, true⟩, ⟨6277101735386680763835789423278737976523885939692512709599, 11969295595224187, true⟩, ⟨6277101735386680763835789423300240305137195395463413771864, 63859380093423831, true⟩, ⟨6277101735386680763835789422930198233600589081346416393265, 46728940610296004, true⟩, ⟨6277101735386680763835789423328138225166134117246969806739, 252932121229816705831635562, true⟩, ⟨6277101735386680763835789423569081843293691462812840394443, 758796363689450117494906631, true⟩⟩
def yc2_329 : YCell := ⟨⟨6277101735386680763835789423233082872533933408233057153024, 0, true⟩, ⟨6277101735386680763835789423233121558160161076366647758848, 0, true⟩, ⟨6277101735386680763835789423233102215347047242299852455936, 0, true⟩, ⟨6277101735386680763835789423278783112478581440246086834209, 11934206569628021, true⟩, ⟨6277101735386680763835789423299969426162710672815078530224, 63859380093208272, true⟩, ⟨6277101735386680763835789422930374335584412802034879404358, 46532828000076146, true⟩, ⟨6277101735386680763835789423327633289098769427922230123050, 252003946381815332193272434, true⟩, ⟨6277101735386680763835789423567567035091597394838621343377, 756011839145445996579817246, true⟩⟩
def yc2_330 : YCell := ⟨⟨6277101735386680763835789423233121558160161076366647750656, 0, true⟩, ⟨6277101735386680763835789423233160243786388744500238356480, 0, true⟩, ⟨6277101735386680763835789423233140900973274910433443053568, 0, true⟩, ⟨6277101735386680763835789423278828116210079937314961518514, 11899143744627760, true⟩, ⟨6277101735386680763835789423299698718802104050454406728166, 63859380092992850, true⟩, ⟨6277101735386680763835789422930549699274704042352530294532, 46337449414015710, true⟩, ⟨6277101735386680763835789423327130203473197649139630849231, 251081679436069738315379880, true⟩, ⟨6277101735386680763835789423566057778214882058490823521919, 753245038308209214946139584, true⟩⟩
def yc2_331 : YCell := ⟨⟨6277101735386680763835789423233160243786388744500238348288, 0, true⟩, ⟨6277101735386680763835789423233198929412616412633828954112, 0, true⟩, ⟨6277101735386680763835789423233179586599502578567033651200, 0, true⟩, ⟨6277101735386680763835789423278872987802001461903902862574, 11864106984596479, true⟩, ⟨6277101735386680763835789423299428182335706470611143078612, 63859380092777564, true⟩, ⟨6277101735386680763835789422930724327373421858801920671705, 46142800055904419, true⟩, ⟨6277101735386680763835789423326628956515520458914454571923, 250165278486395698093451473, true⟩, ⟨6277101735386680763835789423564554037341850487815294689995, 750495835459187094280354364, true⟩⟩
def yc2_332 : YCell := ⟨⟨6277101735386680763835789423233198929412616412633828945920, 0, true⟩, ⟨6277101735386680763835789423233237615038844080767419551744, 0, true⟩, ⟨6277101735386680763835789423233218272225730246700624248832, 0, true⟩, ⟨6277101735386680763835789423278917727337615287128614347697, 11829096154632626, true⟩, ⟨6277101735386680763835789423299157816046479104923161593109, 63859380092562414, true⟩, ⟨6277101735386680763835789422930898222565339727008216367300, 45948875164822096, true⟩, ⟨6277101735386680763835789423326129536535272966250194407462, 249254702005546410966017668, true⟩, ⟨6277101735386680763835789423563055777401108009822514196612, 747764106016639232898052950, true⟩⟩
def yc2_333 : YCell := ⟨⟨6277101735386680763835789423233237615038844080767419543552, 0, true⟩, ⟨6277101735386680763835789423233276300665071748901010149376, 0, true⟩, ⟨6277101735386680763835789423233256957851957914834214846464, 0, true⟩, ⟨6277101735386680763835789423278962334899841208077915822360, 11794111120554547, true⟩, ⟨6277101735386680763835789423298887619219996633200412358935, 63859380092347398, true⟩, ⟨6277101735386680763835789422931071387518167202717203529066, 45755670014809143, true⟩, ⟨6277101735386680763835789423325631931924669734395632619382, 248349908841314394104543439, true⟩, ⟨6277101735386680763835789423561562963569298314258828832372, 745049726523943182313630261, true⟩⟩
def yc2_334 : YCell := ⟨⟨6277101735386680763835789423233276300665071748901010141184, 0, true⟩, ⟨6277101735386680763835789423233314986291299417034600747008, 0, true⟩, ⟨6277101735386680763835789423233295643478185582967805444096, 0, true⟩, ⟨6277101735386680763835789423279006810571250814085556203524, 11759151748895041, true⟩, ⟨6277101735386680763835789423298617591144430637170051823460, 63859380092132516, true⟩, ⟨6277101735386680763835789422931243824882670486167925974217, 45563179914540460, true⟩, ⟨6277101735386680763835789423325136131157858554377384779757, 247450858212679314754252999, true⟩, ⟨6277101735386680763835789423560075561268864774204085313497, 742352574638037944262758942, true⟩⟩
def yc2_335 : YCell := ⟨⟨6277101735386680763835789423233314986291299417034600738816, 0, true⟩, ⟨6277101735386680763835789423233353671917527085168191344640, 0, true⟩, ⟨6277101735386680763835789423233334329104413251101396041728, 0, true⟩, ⟨6277101735386680763835789423279051154434068752645353981636, 11724217906895971, true⟩, ⟨6277101735386680763835789423298347731110533113100423823287, 63859380091917768, true⟩, ⟨6277101735386680763835789422931415537292791897918639361715, 45371400207002875, true⟩, ⟨6277101735386680763835789423324642122790181878858392271133, 246557509705999831941276265, true⟩, ⟨6277101735386680763835789423558593536165834747647107787623, 739672529117999495823828740, true⟩⟩
def yc2_336 : YCell := ⟨⟨6277101735386680763835789423233353671917527085168191336448, 0, true⟩, ⟨6277101735386680763835789423233392357543754753301781942272, 0, true⟩, ⟨6277101735386680763835789423233373014730640919234986639360, 0, true⟩, ⟨6277101735386680763835789423279095366570173985576140372284, 11689309462502922, true⟩, ⟨6277101735386680763835789423298078038411620098919015715952, 63859380091703154, true⟩, ⟨6277101735386680763835789422931586527365768279410254322179, 45180326269175977, true⟩, ⟨6277101735386680763835789423324149895457445820659500003302, 245669823271257091676644216, true⟩, ⟨6277101735386680763835789423557116854167626573050430984131, 737009469813771275029932594, true⟩⟩
def yc2_337 : YCell := ⟨⟨6277101735386680763835789423233392357543754753301781934080, 0, true⟩, ⟨6277101735386680763835789423233431043169982421435372539904, 0, true⟩, ⟨6277101735386680763835789423233411700356868587368577236992, 0, true⟩, ⟨6277101735386680763835789423279139447061101036521783602126, 11654426284359903, true⟩, ⟨6277101735386680763835789423297808512343555420696473661104, 63859380091488671, true⟩, ⟨6277101735386680763835789422931756797702248325527386593665, 44989953511716363, true⟩, ⟨6277101735386680763835789423323659437875196627966126924993, 244787759218334546655899733, true⟩, ⟨6277101735386680763835789423555645481420878994970311749203, 734363277655003639967699143, true⟩⟩
def yc2_338 : YCell := ⟨⟨6277101735386680763835789423233431043169982421435372531712, 0, true⟩, ⟨6277101735386680763835789423233469728796210089568963137536, 0, true⟩, ⟨6277101735386680763835789423233450385983096255502167834624, 0, true⟩, ⟨6277101735386680763835789423279183395988041231590700588989, 11619568241804087, true⟩, ⟨6277101735386680763835789423297539152204734546803675338560, 63859380091274322, true⟩, ⟨6277101735386680763835789422931926350886408866809138814005, 44800277378645165, true⟩, ⟨6277101735386680763835789423323170738838004551838798339563, 243911278213345832694127505, true⟩, ⟨6277101735386680763835789423554179384309302766588325992915, 731733834640037498082382461, true⟩⟩
def yc2_339 : YCell := ⟨⟨6277101735386680763835789423233469728796210089568963129344, 0, true⟩, ⟨6277101735386680763835789423233508414422437757702553735168, 0, true⟩, ⟨6277101735386680763835789423233489071609323923635758432256, 0, true⟩, ⟨6277101735386680763835789423279227213431843931422208842962, 11584735204860608, true⟩, ⟨6277101735386680763835789423297269957296068559486028197061, 63859380091060103, true⟩, ⟨6277101735386680763835789422932095189486070105224410172417, 44611293347038930, true⟩, ⟨6277101735386680763835789423322683787218755010583045686984, 243040341275010032919945800, true⟩, ⟨6277101735386680763835789423552718529451554142821068035176, 729121023825030098759837345, true⟩⟩
def yc2_340 : YCell := ⟨⟨6277101735386680763835789423233508414422437757702553726976, 0, true⟩, ⟨6277101735386680763835789423233547100048665425836144332800, 0, true⟩, ⟨6277101735386680763835789423233527757235551591769349029888, 0, true⟩, ⟨6277101735386680763835789423279270899473017755332768082956, 11549927044237391, true⟩, ⟨6277101735386680763835789423297000926920968239226513389182, 63859380090846016, true⟩, ⟨6277101735386680763835789422932263316052809816467065225867, 44422996926723735, true⟩, ⟨6277101735386680763835789423322198571967946969565271473099, 242174909771060967612897865, true⟩, ⟨6277101735386680763835789423551262883699130019767745393522, 726524729313182902838693543, true⟩⟩
def yc2_341 : YCell := ⟨⟨6277101735386680763835789423233547100048665425836144324608, 0, true⟩, ⟨6277101735386680763835789423233585785674893093969734930432, 0, true⟩, ⟨6277101735386680763835789423233566442861779259902939627520, 0, true⟩, ⟨6277101735386680763835789423279314454191731798382215252068, 11515143631320036, true⟩, ⟨6277101735386680763835789423296732060385328256050974536059, 63859380090632059, true⟩, ⟨6277101735386680763835789422932430733122076532298242566731, 44235383659972535, true⟩, ⟨6277101735386680763835789423321715082112998452393384127434, 241314945414706539592704496, true⟩, ⟨6277101735386680763835789423549812414134284468252083356526, 723944836244119618778113435, true⟩⟩
def yc2_342 : YCell := ⟨⟨6277101735386680763835789423233585785674893093969734922240, 0, true⟩, ⟨6277101735386680763835789423233624471301120762103325528064, 0, true⟩, ⟨6277101735386680763835789423233605128488006928036530225152, 0, true⟩, ⟨6277101735386680763835789423279357877667816840338113633056, 11480384838166734, true⟩, ⟨6277101735386680763835789423296463356997511473378547975928, 63859380090418231, true⟩, ⟨6277101735386680763835789422932597443213301709167478408457, 44048449121205676, true⟩, ⟨6277101735386680763835789423321233306757559094315717237749, 240460410261127170542248582, true⟩, ⟨6277101735386680763835789423548367088067966394019082687471, 721381230783381511626745692, true⟩⟩
def yc2_343 : YCell := ⟨⟨6277101735386680763835789423233624471301120762103325519872, 0, true⟩, ⟨6277101735386680763835789423233663156927348430236916125696, 0, true⟩, ⟨6277101735386680763835789423233643814114234596170120822784, 0, true⟩, ⟨6277101735386680763835789423279401169980766546714776895545, 11445650537503238, true⟩, ⟨6277101735386680763835789423296194816068333362712005080021, 63859380090204533, true⟩, ⟨6277101735386680763835789422932763448830010893856729978715, 43862188916694552, true⟩, ⟨6277101735386680763835789423320753235080829659266617250841, 239611266704013718012779057, true⟩, ⟨6277101735386680763835789423546926873037778088871782726748, 718833800112041154038337118, true⟩⟩
def yc2_344 : YCell := ⟨⟨6277101735386680763835789423233663156927348430236916117504, 0, true⟩, ⟨6277101735386680763835789423233701842553576098370506723328, 0, true⟩, ⟨6277101735386680763835789423233682499740462264303711420416, 0, true⟩, ⟨6277101735386680763835789423279444331209738662884144022938, 11410940602717867, true⟩, ⟨6277101735386680763835789423295926436911046522347088970153, 63859380089990964, true⟩, ⟨6277101735386680763835789422932928752459933899908634783668, 43676598684268388, true⟩, ⟨6277101735386680763835789423320274856336888438193555513614, 238767477472148276891061671, true⟩, ⟨6277101735386680763835789423545491736805954425652597515067, 716302432416444830673184960, true⟩⟩
def yc2_345 : YCell := ⟨⟨6277101735386680763835789423233701842553576098370506715136, 0, true⟩, ⟨6277101735386680763835789423233740528179803766504097320960, 0, true⟩, ⟨6277101735386680763835789423233721185366689932437302018048, 0, true⟩, ⟨6277101735386680763835789423279487361433556200364855819289, 11376254907856552, true⟩, ⟨6277101735386680763835789423295658218841325304972929684917, 63859380089777522, true⟩, ⟨6277101735386680763835789422933093356575114001219485790680, 43491674093024033, true⟩, ⟨6277101735386680763835789423319798159854024444552946302162, 237929005626026209222975068, true⟩, ⟨6277101735386680763835789423544061647357362444730769880711, 713787016878078627668925153, true⟩⟩
def yc2_346 : YCell := ⟨⟨6277101735386680763835789423233740528179803766504097312768, 0, true⟩, ⟨6277101735386680763835789423233779213806031434637687918592, 0, true⟩, ⟨6277101735386680763835789423233759870992917600570892615680, 0, true⟩, ⟨6277101735386680763835789423279530260730708615038245454018, 11341593327617934, true⟩, ⟨6277101735386680763835789423295390161177250555137954603861, 63859380089564209, true⟩, ⟨6277101735386680763835789422933257263632016151549350416577, 43307410843038859, true⟩, ⟨6277101735386680763835789423319323135034077330656680210779, 237095814554513263671328778, true⟩, ⟨6277101735386680763835789423542636572897521103041971606562, 711287443663539791013986282, true⟩⟩
def yc2_347 : YCell := ⟨⟨6277101735386680763835789423233779213806031434637687910400, 0, true⟩, ⟨6277101735386680763835789423233817899432259102771278516224, 0, true⟩, ⟨6277101735386680763835789423233798556619145268704483213312, 0, true⟩, ⟨6277101735386680763835789423279573029179352979299966711387, 11306955737348493, true⟩, ⟨6277101735386680763835789423295122263239294443426667202978, 63859380089351023, true⟩, ⟨6277101735386680763835789422933420476071634247217788210515, 43123804665086599, true⟩, ⟨6277101735386680763835789423318849771351783946297153016389, 236267867971546177559382463, true⟩, ⟨6277101735386680763835789423541216481850640949963390023392, 708803603914638532678147337, true⟩⟩
def yc2_348 : YCell := ⟨⟨6277101735386680763835789423233817899432259102771278508032, 0, true⟩, ⟨6277101735386680763835789423233856585058486770904869113856, 0, true⟩, ⟨6277101735386680763835789423233837242245372936838073810944, 0, true⟩, ⟨6277101735386680763835789423279615666857315145391582643242, 11272342013037718, true⟩, ⟨6277101735386680763835789423294854524350305413912379901024, 63859380089137962, true⟩, ⟨6277101735386680763835789422933582996319597431920188556614, 42940851320356136, true⟩, ⟨6277101735386680763835789423318378058354131457783133333449, 235445129912871663985387156, true⟩, ⟨6277101735386680763835789423539801342857683484421330974572, 706335389738614991956161417, true⟩⟩
def yc2_349 : YCell := ⟨⟨6277101735386680763835789423233856585058486770904869105664, 0, true⟩, ⟨6277101735386680763835789423233895270684714439038459711488, 0, true⟩, ⟨6277101735386680763835789423233875927871600604971664408576, 0, true⟩, ⟨6277101735386680763835789423279658173842090902237074280279, 11237752031313321, true⟩, ⟨6277101735386680763835789423294586943835493229782440451228, 63859380088925029, true⟩, ⟨6277101735386680763835789422933744826786275461921562302544, 42758546600173234, true⟩, ⟨6277101735386680763835789423317907985659716954734290321622, 234627564732819666044879768, true⟩, ⟨6277101735386680763835789423538391124774439975274801939091, 703882694198458998134639253, true⟩⟩
def yc2_350 : YCell := ⟨⟨6277101735386680763835789423233895270684714439038459703296, 0, true⟩, ⟨6277101735386680763835789423233933956310942107172050309120, 0, true⟩, ⟨6277101735386680763835789423233914613497828273105255006208, 0, true⟩, ⟨6277101735386680763835789423279700550210847124865614170617, 11203185669436496, true⟩, ⟨6277101735386680763835789423294319521022414122251640127639, 63859380088712221, true⟩, ⟨6277101735386680763835789422933905969866883137365316090369, 42576886325725181, true⟩, ⟨6277101735386680763835789423317439542958113469905627243880, 233815137101117072699463865, true⟩, ⟨6277101735386680763835789423536985796669629520788812705864, 701445411303351218098391544, true⟩⟩
def yc2_351 : YCell := ⟨⟨6277101735386680763835789423233933956310942107172050300928, 0, true⟩, ⟨6277101735386680763835789423233972641937169775305640906752, 0, true⟩, ⟨6277101735386680763835789423233953299124055941238845603840, 0, true⟩, ⟨6277101735386680763835789423279742796040422916560311247394, 11168642805297201, true⟩, ⟨6277101735386680763835789423294052255240956041302178492061, 63859380088499537, true⟩, ⟨6277101735386680763835789422934066427941583809378639395476, 42395866347788196, true⟩, ⟨6277101735386680763835789423316972720009242332301934278114, 233007811999740712885737818, true⟩, ⟨6277101735386680763835789423535585327823016107977733808566, 699023435999222138657213404, true⟩⟩
def yc2_352 : YCell := ⟨⟨6277101735386680763835789423233972641937169775305640898560, 0, true⟩, ⟨6277101735386680763835789423234011327563397443439231504384, 0, true⟩, ⟨6277101735386680763835789423233991984750283609372436201472, 0, true⟩, ⟨6277101735386680763835789423279784911407330743526626796495, 11134123317409498, true⟩, ⟨6277101735386680763835789423293785145823324008980997348591, 63859380088286978, true⟩, ⟨6277101735386680763835789422934226203375591971233937522323, 42215482546457752, true⟩, ⟨6277101735386680763835789423316507506642751782741846142007, 232205554719801911798551873, true⟩, ⟨6277101735386680763835789423534189687723544459297469400246, 696616664159405735395655568, true⟩⟩
def yc2_353 : YCell := ⟨⟨6277101735386680763835789423234011327563397443439231496192, 0, true⟩, ⟨6277101735386680763835789423234050013189625111572822102016, 0, true⟩, ⟨6277101735386680763835789423234030670376511277506026799104, 0, true⟩, ⟨6277101735386680763835789423279826896387757563143030185522, 11099627084906920, true⟩, ⟨6277101735386680763835789423293518192104025567946357815392, 63859380088074543, true⟩, ⟨6277101735386680763835789422934385298519274946534475074949, 42035730830881614, true⟩, ⟨6277101735386680763835789423316043892757401782349597941248, 231408330858469006906562065, true⟩, ⟨6277101735386680763835789423532798846067494458120724797969, 694224992575407020719686146, true⟩⟩
def yc2_354 : YCell := ⟨⟨6277101735386680763835789423234050013189625111572822093824, 0, true⟩, ⟨6277101735386680763835789423234088698815852779706412699648, 0, true⟩, ⟨6277101735386680763835789423234069356002738945639617396736, 0, true⟩, ⟨6277101735386680763835789423279868751057565944394320795605, 11065153987537879, true⟩, ⟨6277101735386680763835789423293251393419856333546203393462, 63859380087862232, true⟩, ⟨6277101735386680763835789422934543715708253677938714433663, 41856607138995638, true⟩, ⟨6277101735386680763835789423315581868320454936243245523303, 230616106315929635469240203, true⟩, ⟨6277101735386680763835789423531412772756653919801667544133, 691848318947788906407720560, true⟩⟩
def yc2_355 : YCell := ⟨⟨6277101735386680763835789423234088698815852779706412691456, 0, true⟩, ⟨6277101735386680763835789423234127384442080447840003297280, 0, true⟩, ⟨6277101735386680763835789423234108041628966613773207994368, 0, true⟩, ⟨6277101735386680763835789423279910475492295181706880190253, 11030703905661116, true⟩, ⟨6277101735386680763835789423292984749109885641145766152643, 63859380087650043, true⟩, ⟨6277101735386680763835789422934701457263502629780899470836, 41678107437262334, true⟩, ⟨6277101735386680763835789423315121423367073463280581150468, 229828847292382389321648824, true⟩, ⟨6277101735386680763835789423530031437896509500913674425629, 689486541877147167964946422, true⟩⟩
def yc2_356 : YCell := ⟨⟨6277101735386680763835789423234127384442080447840003289088, 0, true⟩, ⟨6277101735386680763835789423234166070068308115973593894912, 0, true⟩, ⟨6277101735386680763835789423234146727255194281906798592000, 0, true⟩, ⟨6277101735386680763835789423279952069767162401673682578842, 10996276720241177, true⟩, ⟨6277101735386680763835789423292718258515442291384062260665, 63859380087437976, true⟩, ⟨6277101735386680763835789422934858525491448811268211130406, 41500227720412009, true⟩, ⟨6277101735386680763835789423314662547999722146123534555205, 229046520285064841601422504, true⟩, ⟨6277101735386680763835789423528654811794455549442534639840, 687139560855194524804267462, true⟩⟩
def yc2_357 : YCell := ⟨⟨6277101735386680763835789423234166070068308115973593886720, 0, true⟩, ⟨6277101735386680763835789423234204755694535784107184492544, 0, true⟩, ⟨6277101735386680763835789423234185412881421950040389189632, 0, true⟩, ⟨6277101735386680763835789423279993533957063662888716970145, 10961872312843943, true⟩, ⟨6277101735386680763835789423292451920980100391410443236464, 63859380087226032, true⟩, ⟨6277101735386680763835789422935014922684069929612957574093, 41322964011186691, true⟩, ⟨6277101735386680763835789423314205232387577187477493401839, 228269092085319345099552565, true⟩, ⟨6277101735386680763835789423527282864958020673504411179740, 684807276255958035298657643, true⟩⟩
def yc2_358 : YCell := ⟨⟨6277101735386680763835789423234204755694535784107184484352, 0, true⟩, ⟨6277101735386680763835789423234243441320763452240775090176, 0, true⟩, ⟨6277101735386680763835789423234224098507649618173979787264, 0, true⟩, ⟨6277101735386680763835789423280034868136575048616755687777, 10927490565632185, true⟩, ⟨6277101735386680763835789423292185735849665293319223939499, 63859380087014208, true⟩, ⟨6277101735386680763835789422935170651118991680494241728503, 41146312360086571, true⟩, ⟨6277101735386680763835789423313749466765940904961408254535, 227496529775688603122301833, true⟩, ⟨6277101735386680763835789423525915568093111825956155737828, 682489589327065809366905449, true⟩⟩
def yc2_359 : YCell := ⟨⟨6277101735386680763835789423234243441320763452240775081984, 0, true⟩, ⟨6277101735386680763835789423234282126946991120374365687808, 0, true⟩, ⟨6277101735386680763835789423234262784133877286307570384896, 0, true⟩, ⟨6277101735386680763835789423280076072379953753200015212550, 10893131361361157, true⟩, ⟨6277101735386680763835789423291919702472159623448678034088, 63859380086802506, true⟩, ⟨6277101735386680763835789422935325713059584187578493269321, 40970268845119077, true⟩, ⟨6277101735386680763835789423313295241435662200837752127205, 226728800727045238771946679, true⟩, ⟨6277101735386680763835789423524552892102275713585187355839, 680186402181135716315839988, true⟩⟩
def yc2_360 : YCell := ⟨⟨6277101735386680763835789423234282126946991120374365679616, 0, true⟩, ⟨6277101735386680763835789423234320812573218788507956285440, 0, true⟩, ⟨6277101735386680763835789423234301469760104954441160982528, 0, true⟩, ⟨6277101735386680763835789423280117146761139161169749180280, 10858794583374225, true⟩, ⟨6277101735386680763835789423291653820197809408634505987391, 63859380086590923, true⟩, ⟨6277101735386680763835789422935480110755057595438613912640, 40794829571550500, true⟩, ⟨6277101735386680763835789423312842546762562736145080575195, 225965872595757823062764458, true⟩, ⟨6277101735386680763835789423523194808082977319507172699808, 677897617787273469188293324, true⟩⟩
def yc2_361 : YCell := ⟨⟨6277101735386680763835789423234320812573218788507956277248, 0, true⟩, ⟨6277101735386680763835789423234359498199446456641546883072, 0, true⟩, ⟨6277101735386680763835789423234340155386332622574751580160, 0, true⟩, ⟨6277101735386680763835789423280158091353753919628239594072, 10824480115598541, true⟩, ⟨6277101735386680763835789423291388088379030295276504161173, 63859380086379460, true⟩, ⟨6277101735386680763835789422935633846440556826147733255669, 40619990671660160, true⟩, ⟨6277101735386680763835789423312391373176868745263912812089, 225207713320884413481324245, true⟩, ⟨6277101735386680763835789423521841287325895346863669410491, 675623139962653240443972685, true⟩⟩
def yc2_362 : YCell := ⟨⟨6277101735386680763835789423234359498199446456641546874880, 0, true⟩, ⟨6277101735386680763835789423234398183825674124775137480704, 0, true⟩, ⟨6277101735386680763835789423234378841012560290708342177792, 0, true⟩, ⟨6277101735386680763835789423280198906231105004195150237809, 10790187842540732, true⟩, ⟨6277101735386680763835789423291122506370413858782392973888, 63859380086168117, true⟩, ⟨6277101735386680763835789422935786922337255508694068708205, 40445748304497023, true⟩, ⟨6277101735386680763835789423311941711172648427966372700433, 224454291121401531663657242, true⟩, ⟨6277101735386680763835789423520492301313234394971049075520, 673362873364204594990971676, true⟩⟩
def yc2_363 : YCell := ⟨⟨6277101735386680763835789423234398183825674124775137472512, 0, true⟩, ⟨6277101735386680763835789423234436869451901792908728078336, 0, true⟩, ⟨6277101735386680763835789423234417526638787958841932775424, 0, true⟩, ⟨6277101735386680763835789423280239591466184778248450364542, 10755917649282649, true⟩, ⟨6277101735386680763835789423290857073528714004606825144804, 63859380085956892, true⟩, ⟨6277101735386680763835789422935939340652449088151474166925, 40272098655638870, true⟩, ⟨6277101735386680763835789423311493551307254851009268064953, 223705574493465642277130092, true⟩, ⟨6277101735386680763835789423519147821717053664099735169082, 671116723480396926831390227, true⟩⟩
def yc2_364 : YCell := ⟨⟨6277101735386680763835789423234436869451901792908728070144, 0, true⟩, ⟨6277101735386680763835789423234475555078129461042318675968, 0, true⟩, ⟨6277101735386680763835789423234456212265015626975523373056, 0, true⟩, ⟨6277101735386680763835789423280280147131672045123037703848, 10721669421477131, true⟩, ⟨6277101735386680763835789423290591789212833462590803436603, 63859380085745786, true⟩, ⟨6277101735386680763835789422936091103579647121208496271085, 40099037936953815, true⟩, ⟨6277101735386680763835789423311046884200774298773557680210, 222961532207702627748294238, true⟩, ⟨6277101735386680763835789423517807820397612007392604014852, 668884596623107883244882666, true⟩⟩
def yc2_365 : YCell := ⟨⟨6277101735386680763835789423234475555078129461042318667776, 0, true⟩, ⟨6277101735386680763835789423234514240704357129175909273600, 0, true⟩, ⟨6277101735386680763835789423234494897891243295109113970688, 0, true⟩, ⟨6277101735386680763835789423280320573299933094459920166516, 10687443045343812, true⟩, ⟨6277101735386680763835789423290326652783810366318965016681, 63859380085534797, true⟩, ⟨6277101735386680763835789422936242213298664770295851060285, 39926562386364287, true⟩, ⟨6277101735386680763835789423310601700535480011974706086832, 222222133306530242644635615, true⟩, ⟨6277101735386680763835789423516472269401729146996049234717, 666666399919590727933906796, true⟩⟩
def yc2_366 : YCell := ⟨⟨6277101735386680763835789423234514240704357129175909265408, 0, true⟩, ⟨6277101735386680763835789423234552926330584797309499871232, 0, true⟩, ⟨6277101735386680763835789423234533583517470963242704568320, 0, true⟩, ⟨6277101735386680763835789423280360870043022741248745974393, 10653238407664959, true⟩, ⟨6277101735386680763835789423290061663604804926508087923968, 63859380085323925, true⟩, ⟨6277101735386680763835789422936392671975713498535434576196, 39754668267613374, true⟩, ⟨6277101735386680763835789423310157991055291249933497009354, 221487347101512098831680866, true⟩, ⟨6277101735386680763835789423515141140961162860872422002285, 664462041304536296495042550, true⟩⟩
def yc2_367 : YCell := ⟨⟨6277101735386680763835789423234552926330584797309499863040, 0, true⟩, ⟨6277101735386680763835789423234591611956812465443090468864, 0, true⟩, ⟨6277101735386680763835789423234572269143698631376295165952, 0, true⟩, ⟨6277101735386680763835789423280401037432685359053732185389, 10619055395781352, true⟩, ⟨6277101735386680763835789423289796821041086188195443142712, 63859380085113170, true⟩, ⟨6277101735386680763835789422936542481763490978681899927618, 39583351870033557, true⟩, ⟨6277101735386680763835789423309715746565237616791380880143, 220757143170739735779272351, true⟩, ⟨6277101735386680763835789423513814407491001961446073614652, 662271429512219207337817006, true⟩⟩
def yc2_368 : YCell := ⟨⟨6277101735386680763835789423234591611956812465443090460672, 0, true⟩, ⟨6277101735386680763835789423234630297583040133576681066496, 0, true⟩, ⟨6277101735386680763835789423234610954769926299509885763584, 0, true⟩, ⟨6277101735386680763835789423280441075540355906344150534183, 10584893897588180, true⟩, ⟨6277101735386680763835789423289532124460018878304305746592, 63859380084902531, true⟩, ⟨6277101735386680763835789422936691644801270219527744662399, 39412609508317697, true⟩, ⟨6277101735386680763835789423309274957930928592594408516179, 220031491356245681666656823, true⟩, ⟨6277101735386680763835789423512492041588074888855156522760, 660094474068737044999970423, true⟩⟩
def yc2_369 : YCell := ⟨⟨6277101735386680763835789423234630297583040133576681058304, 0, true⟩, ⟨6277101735386680763835789423234668983209267801710271664128, 0, true⟩, ⟨6277101735386680763835789423234649640396153967643476361216, 0, true⟩, ⟨6277101735386680763835789423280480984437160946710015490877, 10550753801530987, true⟩, ⟨6277101735386680763835789423289267573231050337983728459186, 63859380084692008, true⟩, ⟨6277101735386680763835789422936840163214987920110133429488, 39242437522292393, true⟩, ⟨6277101735386680763835789423308835616078028208871817914051, 219310361761445897621823942, true⟩, ⟨6277101735386680763835789423511174016029373737687384716376, 657931085284337692865471777, true⟩⟩
def yc2_370 : YCell := ⟨⟨6277101735386680763835789423234668983209267801710271655936, 0, true⟩, ⟨6277101735386680763835789423234707668835495469843862261760, 0, true⟩, ⟨6277101735386680763835789423234688326022381635777066958848, 0, true⟩, ⟨6277101735386680763835789423280520764193919662337840948368, 10516634996601643, true⟩, ⟨6277101735386680763835789423289003166725697543376640665999, 63859380084481600, true⟩, ⟨6277101735386680763835789422936988039117332056725722291360, 39072832276693574, true⟩, ⟨6277101735386680763835789423308397711991734810911748424143, 218593724748610636352362527, true⟩, ⟨6277101735386680763835789423509860303770493543807176246651, 655781174245831909057087532, true⟩⟩
def yc2_371 : YCell := ⟨⟨6277101735386680763835789423234707668835495469843862253568, 0, true⟩, ⟨6277101735386680763835789423234746354461723137977452859392, 0, true⟩, ⟨6277101735386680763835789423234727011648609303910657556480, 0, true⟩, ⟨6277101735386680763835789423280560414881144861705926325386, 10482537372334348, true⟩, ⟨6277101735386680763835789423288738904317534207995355212349, 63859380084271307, true⟩, ⟨6277101735386680763835789422937135274607828713578664816112, 38903790160944354, true⟩, ⟨6277101735386680763835789423307961236716265849449867332224, 217881550936364170599798997, true⟩, ⟨6277101735386680763835789423508550877944086659421532970893, 653644652809092511799396943, true⟩⟩
def yc2_372 : YCell := ⟨⟨6277101735386680763835789423234746354461723137977452851200, 0, true⟩, ⟨6277101735386680763835789423234785040087950806111043457024, 0, true⟩, ⟨6277101735386680763835789423234765697274836972044248154112, 0, true⟩, ⟨6277101735386680763835789423280599936569043980692277377228, 10448460818801666, true⟩, ⟨6277101735386680763835789423288474785382177971576567034037, 63859380084061128, true⟩, ⟨6277101735386680763835789422937281871772928161226230234561, 38735307588935084, true⟩, ⟨6277101735386680763835789423307526181354347643790821470912, 217173811197213631857858904, true⟩, ⟨6277101735386680763835789423507245711858332042444395386958, 651521433591640895573576663, true⟩⟩
def yc2_373 : YCell := ⟨⟨6277101735386680763835789423234785040087950806111043448832, 0, true⟩, ⟨6277101735386680763835789423234823725714178474244634054656, 0, true⟩, ⟨6277101735386680763835789423234804382901064640177838751744, 0, true⟩, ⟨6277101735386680763835789423280639329327520077178483123551, 10414405226610599, true⟩, ⟨6277101735386680763835789423288210809297277674441426811430, 63859380083851062, true⟩, ⟨6277101735386680763835789422937427832686090190229018881312, 38567380998805633, true⟩, ⟨6277101735386680763835789423307092537066710059707062688525, 216470476655105394278005366, true⟩, ⟨6277101735386680763835789423505944778995419290193119039798, 649411429965316182834016051, true⟩⟩
def yc2_374 : YCell := ⟨⟨6277101735386680763835789423234823725714178474244634046464, 0, true⟩, ⟨6277101735386680763835789423234862411340406142378224652288, 0, true⟩, ⟨6277101735386680763835789423234843068527292308311429349376, 0, true⟩, ⟨6277101735386680763835789423280678593226172820137881876033, 10380370486898677, true⟩, ⟨6277101735386680763835789423287946975442500710296167778899, 63859380083641110, true⟩, ⟨6277101735386680763835789422937573159407868710678562353763, 38400006852729785, true⟩, ⟨6277101735386680763835789423306660295071586048953561878904, 215771518683007074873023984, true⟩, ⟨6277101735386680763835789423504648053010047257932616610933, 647314556049021224619071905, true⟩⟩
def yc2_375 : YCell := ⟨⟨6277101735386680763835789423234862411340406142378224644096, 0, true⟩, ⟨6277101735386680763835789423234901096966633810511815249920, 0, true⟩, ⟨6277101735386680763835789423234881754153519976445019947008, 0, true⟩, ⟨6277101735386680763835789423280717728334299472046181726384, 10346356491330098, true⟩, ⟨6277101735386680763835789423287683283199520464781411760010, 63859380083431270, true⟩, ⟨6277101735386680763835789422937717853985995620219769289498, 38233181636701844, true⟩, ⟨6277101735386680763835789423306229446644215993112606876315, 215076908900521203227284010, true⟩, ⟨6277101735386680763835789423503355507727937090409751603168, 645230726701563609681851983, true⟩⟩
def yc2_376 : YCell := ⟨⟨6277101735386680763835789423234901096966633810511815241728, 0, true⟩, ⟨6277101735386680763835789423234939782592861478645405847552, 0, true⟩, ⟨6277101735386680763835789423234920439779747644578610544640, 0, true⟩, ⟨6277101735386680763835789423280756734720895865027759476845, 10312363132091884, true⟩, ⟨6277101735386680763835789423287419731952003836603299797965, 63859380083221543, true⟩, ⟨6277101735386680763835789422937861918455463948959553078755, 38066901860325294, true⟩, ⟨6277101735386680763835789423305799983116356797767701341750, 214386619171521222683223194, true⟩, ⟨6277101735386680763835789423502067117144359504375034999473, 643159857514563668049669537, true⟩⟩
def yc2_377 : YCell := ⟨⟨6277101735386680763835789423234939782592861478645405839360, 0, true⟩, ⟨6277101735386680763835789423234978468219089146778996445184, 0, true⟩, ⟨6277101735386680763835789423234959125405975312712201142272, 0, true⟩, ⟨6277101735386680763835789423280795612454657371789793136601, 10278390301890074, true⟩, ⟨6277101735386680763835789423287156321085598833694717108572, 63859380083011927, true⟩, ⟨6277101735386680763835789422938005354838610291919433341373, 37901164056603600, true⟩, ⟨6277101735386680763835789423305371895875795686457021424671, 213700621601815709594851065, true⟩, ⟨6277101735386680763835789423500782855422676170442995248235, 641101864805447128784553150, true⟩⟩
def yc2_378 : YCell := ⟨⟨6277101735386680763835789423234978468219089146778996436992, 0, true⟩, ⟨6277101735386680763835789423235017153845316814912587042816, 0, true⟩, ⟨6277101735386680763835789423234997811032202980845791739904, 0, true⟩, ⟨6277101735386680763835789423280834361603979869546004166047, 10244437893945942, true⟩, ⟨6277101735386680763835789423286893049987922256099614068345, 63859380082802423, true⟩, ⟨6277101735386680763835789422938148165145196529082058589386, 37735964781733025, true⟩, ⟨6277101735386680763835789423304945176365868637347311087679, 213018888536841433633371962, true⟩, ⟨6277101735386680763835789423499502696892895023113864237259, 639056665610524300900115839, true⟩⟩
def yc2_379 : YCell := ⟨⟨6277101735386680763835789423235017153845316814912587034624, 0, true⟩, ⟨6277101735386680763835789423235055839471544483046177640448, 0, true⟩, ⟨6277101735386680763835789423235036496658430648979382337536, 0, true⟩, ⟨6277101735386680763835789423280872982236960698279339701000, 10210505801992256, true⟩, ⟨6277101735386680763835789423286629918048547456079859346239, 63859380082593029, true⟩, ⟨6277101735386680763835789422938290351372490844645496074267, 37571300614897564, true⟩, ⟨6277101735386680763835789423304519816084983411999884806596, 212341392559378205372001170, true⟩, ⟨6277101735386680763835789423498226616050239347071585394009, 637024177678134616116003464, true⟩⟩
def yc2_380 : YCell := ⟨⟨6277101735386680763835789423235055839471544483046177632256, 0, true⟩, ⟨6277101735386680763835789423235094525097772151179768238080, 0, true⟩, ⟨6277101735386680763835789423235075182284658317112972935168, 0, true⟩, ⟨6277101735386680763835789423280911474421399613525313029702, 10176593920269554, true⟩, ⟨6277101735386680763835789423286366924658992173739395762612, 63859380082383745, true⟩, ⟨6277101735386680763835789422938431915505348052691467298829, 37407168158065842, true⟩, ⟨6277101735386680763835789423304095806586147127792085471397, 211668106487290373243787661, true⟩, ⟨6277101735386680763835789423496954587553730494448187388413, 635004319461871119731362938, true⟩⟩
def yc2_381 : YCell := ⟨⟨6277101735386680763835789423235094525097772151179768229888, 0, true⟩, ⟨6277101735386680763835789423235133210723999819313358835712, 0, true⟩, ⟨6277101735386680763835789423235113867910885985246563532800, 0, true⟩, ⟨6277101735386680763835789423280949838224799732470280828240, 10142702143522455, true⟩, ⟨6277101735386680763835789423286104069212706455961033350476, 63859380082174572, true⟩, ⟨6277101735386680763835789422938572859516289231301097129027, 37243564035790013, true⟩, ⟨6277101735386680763835789423303673139476498318491382858908, 210999003371297173941083965, true⟩, ⟨6277101735386680763835789423495686586224784066546079550947, 632997010113891521823251850, true⟩⟩
def yc2_382 : YCell := ⟨⟨6277101735386680763835789423235133210723999819313358827520, 0, true⟩, ⟨6277101735386680763835789423235171896350227487446949433344, 0, true⟩, ⟨6277101735386680763835789423235152553537113653380154130432, 0, true⟩, ⟨6277101735386680763835789423280988073714368474594874179089, 10108830366996000, true⟩, ⟨6277101735386680763835789423285841351105060649886128334572, 63859380081965507, true⟩, ⟨6277101735386680763835789422938713185365580676052587986426, 37080484895006675, true⟩, ⟨6277101735386680763835789423303251806416843434036652763547, 210334056492763174833307101, true⟩, ⟨6277101735386680763835789423494422587045819413181889264864, 631002169478289524499921258, true⟩⟩
def yc2_383 : YCell := ⟨⟨6277101735386680763835789423235171896350227487446949425152, 0, true⟩, ⟨6277101735386680763835789423235210581976455155580540030976, 0, true⟩, ⟨6277101735386680763835789423235191239163341321513744728064, 0, true⟩, ⟨6277101735386680763835789423281026180957018496548691122729, 10074978486432019, true⟩, ⟨6277101735386680763835789423285578769733333472642377444721, 63859380081756552, true⟩, ⟨6277101735386680763835789422938852895001312178068438602262, 36917927404839683, true⟩, ⟨6277101735386680763835789423302831799121197733909734259675, 209673239361514241268958987, true⟩, ⟨6277101735386680763835789423493162565158882312801133753246, 629019718084542723806876915, true⟩⟩
def yc2_384 : YCell := ⟨⟨6277101735386680763835789423235210581976455155580540022784, 0, true⟩, ⟨6277101735386680763835789423235249267602682823714130628608, 0, true⟩, ⟨6277101735386680763835789423235229924789568989647335325696, 0, true⟩, ⟨6277101735386680763835789423281064160019368620950734528822, 10041146398065529, true⟩, ⟨6277101735386680763835789423285316324496700159024956979833, 63859380081547704, true⟩, ⟨6277101735386680763835789422938991990359474631750327693437, 36755888256404940, true⟩, ⟨6277101735386680763835789423302413109356330518520752116744, 209016525713683555506389990, true⟩, ⟨6277101735386680763835789423491906495864280666634187324455, 627049577141050666519169926, true⟩⟩
def yc2_385 : YCell := ⟨⟨6277101735386680763835789423235249267602682823714130620416, 0, true⟩, ⟨6277101735386680763835789423235287953228910491847721226240, 0, true⟩, ⟨6277101735386680763835789423235268610415796657780925923328, 0, true⟩, ⟨6277101735386680763835789423281102010967744759520495005295, 10007333998621159, true⟩, ⟨6277101735386680763835789423285054014796220683964151992117, 63859380081338965, true⟩, ⟨6277101735386680763835789422939130473364036979877820168675, 36594364162617068, true⟩, ⟨6277101735386680763835789423301995728941314653996473848884, 208363889509572194746361219, true⟩, ⟨6277101735386680763835789423490654354619233073061352520873, 625091668528716584239083611, true⟩⟩
def yc2_386 : YCell := ⟨⟨6277101735386680763835789423235287953228910491847721218048, 0, true⟩, ⟨6277101735386680763835789423235326638855138159981311823872, 0, true⟩, ⟨6277101735386680763835789423235307296042024325914516520960, 0, true⟩, ⟨6277101735386680763835789423281139733868180830621825316280, 9973541185309596, true⟩, ⟨6277101735386680763835789423284791840034828058805058782079, 63859380081130333, true⟩, ⟨6277101735386680763835789422939268345927022502487551521620, 36433351857997945, true⟩, ⟨6277101735386680763835789423301579649747080345152918482437, 207715304931540368845747727, true⟩, ⟨6277101735386680763835789423489406117036530146530686421533, 623145914794621106537243138, true⟩⟩
def yc2_387 : YCell := ⟨⟨6277101735386680763835789423235326638855138159981311815680, 0, true⟩, ⟨6277101735386680763835789423235365324481365828114902421504, 0, true⟩, ⟨6277101735386680763835789423235345981668251994048107118592, 0, true⟩, ⟨6277101735386680763835789423281177328786419670882412728610, 9939767855824079, true⟩, ⟨6277101735386680763835789423284529799617316703348194323086, 63859380080921808, true⟩, ⟨6277101735386680763835789422939405609948584454349518457253, 36272848098487187, true⟩, ⟨6277101735386680763835789423301164863695973102302241085394, 207070746381922348326079808, true⟩, ⟨6277101735386680763835789423488161758883208417978654230404, 621212239145767044978239382, true⟩⟩
def yc2_388 : YCell := ⟨⟨6277101735386680763835789423235365324481365828114902413312, 0, true⟩, ⟨6277101735386680763835789423235404010107593496248493019136, 0, true⟩, ⟨6277101735386680763835789423235384667294479662181697716224, 0, true⟩, ⟨6277101735386680763835789423281214795787913941256749363712, 9906013908336893, true⟩, ⟨6277101735386680763835789423284267892950330890727762187349, 63859380080713389, true⟩, ⟨6277101735386680763835789422939542267317081058371147315981, 36112849661254357, true⟩, ⟨6277101735386680763835789423300751362761315860939738730563, 206430188480958656241596993, true⟩, ⟨6277101735386680763835789423486921256079236693891147165912, 619290565442875968724790936, true⟩⟩
def yc2_389 : YCell := ⟨⟨6277101735386680763835789423235404010107593496248493010944, 0, true⟩, ⟨6277101735386680763835789423235442695733821164382083616768, 0, true⟩, ⟨6277101735386680763835789423235423352920707330315288313856, 0, true⟩, ⟨6277101735386680763835789423281252134937827027615864518178, 9872279241495913, true⟩, ⟨6277101735386680763835789423284006119442353264153158163938, 63859380080505076, true⟩, ⟨6277101735386680763835789422939678319909149861146514259268, 35953353344513101, true⟩, ⟨6277101735386680763835789423300339138966975208271581109842, 205793606064757035584594290, true⟩, ⟨6277101735386680763835789423485684584696214735886674303748, 617380818194271106753782827, true⟩⟩
def yc2_390 : YCell := ⟨⟨6277101735386680763835789423235442695733821164382083608576, 0, true⟩, ⟨6277101735386680763835789423235481381360048832515674214400, 0, true⟩, ⟨6277101735386680763835789423235462038546934998448878911488, 0, true⟩, ⟨6277101735386680763835789423281289346301033935462107736012, 9838563754421159, true⟩, ⟨6277101735386680763835789423283744478503693427949757592284, 63859380080296869, true⟩, ⟨6277101735386680763835789422939813769589781455036387365717, 35794355967337005, true⟩, ⟨6277101735386680763835789423299928184386931667443841436197, 205160974183273780577861665, true⟩, ⟨6277101735386680763835789423484451720956084113403455282811, 615482922549821341733584951, true⟩⟩
def yc2_391 : YCell := ⟨⟨6277101735386680763835789423235481381360048832515674206208, 0, true⟩, ⟨6277101735386680763835789423235520066986276500649264812032, 0, true⟩, ⟨6277101735386680763835789423235500724173162666582469509120, 0, true⟩, ⟨6277101735386680763835789423281326429942122179136835622462, 9804867346701388, true⟩, ⟨6277101735386680763835789423283482969546476609975733983020, 63859380080088767, true⟩, ⟨6277101735386680763835789422939948618212392573909506050097, 35635854369477279, true⟩, ⟨6277101735386680763835789423299518491144853996497154059727, 204532268098317679753625681, true⟩, ⟨6277101735386680763835789423483222641229851100563393153404, 613596804294953039260877001, true⟩⟩
def yc2_392 : YCell := ⟨⟨6277101735386680763835789423235520066986276500649264803840, 0, true⟩, ⟨6277101735386680763835789423235558752612504168782855409664, 0, true⟩, ⟨6277101735386680763835789423235539409799390334716060106752, 0, true⟩, ⟨6277101735386680763835789423281363385925392665881687031654, 9771189918390712, true⟩, ⟨6277101735386680763835789423283221591984632392491658498020, 63859380079880769, true⟩, ⟨6277101735386680763835789422940082867618898569575314562288, 35477845411182220, true⟩, ⟨6277101735386680763835789423299110051413677459755688593234, 203907463281573638556215061, true⟩, ⟨6277101735386680763835789423481997322036321490338996753925, 611722389844720915668645140, true⟩⟩
def yc2_393 : YCell := ⟨⟨6277101735386680763835789423235558752612504168782855401472, 0, true⟩, ⟨6277101735386680763835789423235597438238731836916446007296, 0, true⟩, ⟨6277101735386680763835789423235578095425618002849650704384, 0, true⟩, ⟨6277101735386680763835789423281400214314860573941021258514, 9737531370005228, true⟩, ⟨6277101735386680763835789423282960345233883516842172741227, 63859380079672876, true⟩, ⟨6277101735386680763835789422940216519639785271610253775228, 35320325973018323, true⟩, ⟨6277101735386680763835789423298702857415186024554682367553, 203286535412653718179203319, true⟩, ⟨6277101735386680763835789423480775740040847184735978076881, 609859606237961154537609914, true⟩⟩
def yc2_394 : YCell := ⟨⟨6277101735386680763835789423235597438238731836916445999104, 0, true⟩, ⟨6277101735386680763835789423235636123864959505050036604928, 0, true⟩, ⟨6277101735386680763835789423235616781051845670983241302016, 0, true⟩, ⟨6277101735386680763835789423281436915174256225383612389774, 9703891602519692, true⟩, ⟨6277101735386680763835789423282699228711734756834046611022, 63859380079465086, true⟩, ⟨6277101735386680763835789422940349576094180238642676702037, 35163292955693206, true⟩, ⟨6277101735386680763835789423298296901419598439616032675350, 202669460377164448666636608, true⟩, ⟨6277101735386680763835789423479557872054084429920029000270, 608008381131493345999909780, true⟩⟩
def yc2_395 : YCell := ⟨⟨6277101735386680763835789423235636123864959505050036596736, 0, true⟩, ⟨6277101735386680763835789423235674809491187173183627202560, 0, true⟩, ⟨6277101735386680763835789423235655466678073339116831899648, 0, true⟩, ⟨6277101735386680763835789423281473488567025953659444849843, 9670270517364214, true⟩, ⟨6277101735386680763835789423282438241837461860323412809434, 63859380079257399, true⟩, ⟨6277101735386680763835789422940482038789923406683366419132, 35006743279880224, true⟩, ⟨6277101735386680763835789423297892175745158157776362638126, 202056214264795163336362301, true⟩, ⟨6277101735386680763835789423478343695030763584401018888599, 606168642794385490009086860, true⟩⟩
def yc2_396 : YCell := ⟨⟨6277101735386680763835789423235674809491187173183627194368, 0, true⟩, ⟨6277101735386680763835789423235713495117414841317217800192, 0, true⟩, ⟨6277101735386680763835789423235694152304301007250422497280, 0, true⟩, ⟨6277101735386680763835789423281509934556332965602410902844, 9636668016420966, true⟩, ⟨6277101735386680763835789423282177384032100560717407424619, 63859380079049815, true⟩, ⟨6277101735386680763835789422940613909523637138924820672490, 34850673886044695, true⟩, ⟨6277101735386680763835789423297488672757727054132983741274, 201446773367434246458232460, true⟩, ⟨6277101735386680763835789423477133186068470273470882198043, 604340320102302739374697337, true⟩⟩
def yc2_397 : YCell := ⟨⟨6277101735386680763835789423235713495117414841317217792000, 0, true⟩, ⟨6277101735386680763835789423235752180743642509450808397824, 0, true⟩, ⟨6277101735386680763835789423235732837930528675384013094912, 0, true⟩, ⟨6277101735386680763835789423281546253205058197970566089617, 9603084002020930, true⟩, ⟨6277101735386680763835789423281916654718435657415799777214, 63859380078842333, true⟩, ⟨6277101735386680763835789422940745190080795682757231179506, 34695081734271863, true⟩, ⟨6277101735386680763835789423297086384870382900292537931578, 200841114177296782894558276, true⟩, ⟨6277101735386680763835789423475926322406437811949544768954, 602523342531890348683674785, true⟩⟩
def yc2_398 : YCell := ⟨⟨6277101735386680763835789423235752180743642509450808389632, 0, true⟩, ⟨6277101735386680763835789423235790866369870177584398995456, 0, true⟩, ⟨6277101735386680763835789423235771523556756343517603692544, 0, true⟩, ⟨6277101735386680763835789423281582444575801169189009774365, 9569518376940664, true⟩, ⟨6277101735386680763835789423281656053320990160076923281315, 63859380078634953, true⟩, ⟨6277101735386680763835789422940875882235794041757253425103, 34539963804096473, true⟩, ⟨6277101735386680763835789423296685304543020556645104223924, 200239213385078882993386609, true⟩, ⟨6277101735386680763835789423474723081424350781007243645994, 600717640155236648980159787, true⟩⟩
def yc2_399 : YCell := ⟨⟨6277101735386680763835789423235790866369870177584398987264, 0, true⟩, ⟨6277101735386680763835789423235829551996097845717989593088, 0, true⟩, ⟨6277101735386680763835789423235810209182984011651194290176, 0, true⟩, ⟨6277101735386680763835789423281618508730880825093398774188, 9535971044399094, true⟩, ⟨6277101735386680763835789423281395579266014504990450199828, 63859380078427674, true⟩, ⟨6277101735386680763835789422941005987752016263596444233954, 34385317094333975, true⟩, ⟨6277101735386680763835789423296285424281956836955266774249, 199641047878131040732017236, true⟩, ⟨6277101735386680763835789423473523440641159621937731296968, 598923143634393122196051665, true⟩⟩
def yc2_400 : YCell := ⟨⟨6277101735386680763835789423235829551996097845717989584896, 0, true⟩, ⟨6277101735386680763835789423235868237622325513851580190720, 0, true⟩, ⟨6277101735386680763835789423235848894809211679784784887808, 0, true⟩, ⟨6277101735386680763835789423281654445732336379886125483638, 9502441908054330, true⟩, ⟨6277101735386680763835789423281135231981475834543654807404, 63859380078220496, true⟩, ⟨6277101735386680763835789422941135508381903153488944691967, 34231138622913338, true⟩, ⟨6277101735386680763835789423295886736639539007606110566647, 199046594738650122644150855, true⟩, ⟨6277101735386680763835789423472327377713906133890262674163, 597139784215950367932452525, true⟩⟩
def yc2_401 : YCell := ⟨⟨6277101735386680763835789423235868237622325513851580182528, 0, true⟩, ⟨6277101735386680763835789423235906923248553181985170788352, 0, true⟩, ⟨6277101735386680763835789423235887580435439347918375485440, 0, true⟩, ⟨6277101735386680763835789423281690255641928151916023922494, 9468930872000506, true⟩, ⟨6277101735386680763835789423280875010897047342217206984413, 63859380078013419, true⟩, ⟨6277101735386680763835789422941264445867019416944759678420, 34077425426711441, true⟩, ⟨6277101735386680763835789423295489234213756882403131720775, 198455831241891818976419420, true⟩, ⟨6277101735386680763835789423471134870436559758281326136546, 595367493725675456929258219, true⟩⟩
def yc2_402 : YCell := ⟨⟨6277101735386680763835789423235906923248553181985170780160, 0, true⟩, ⟨6277101735386680763835789423235945608874780850118761385984, 0, true⟩, ⟨6277101735386680763835789423235926266061667016051966083072, 0, true⟩, ⟨6277101735386680763835789423281725938521138393902973993524, 9435437840764644, true⟩, ⟨6277101735386680763835789423280614915444097685546538265410, 63859380077806441, true⟩, ⟨6277101735386680763835789422941392801938120235587769643160, 33924174561389056, true⟩, ⟨6277101735386680763835789423295092909647858471706257083772, 197868734854403864420888957, true⟩, ⟨6277101735386680763835789423469945896738864526190702225538, 593606204563211593262666831, true⟩⟩
def yc2_403 : YCell := ⟨⟨6277101735386680763835789423235945608874780850118761377792, 0, true⟩, ⟨6277101735386680763835789423235984294501008518252351983616, 0, true⟩, ⟨6277101735386680763835789423235964951687894684185556680704, 0, true⟩, ⟨6277101735386680763835789423281761494431172118403618618431, 9401962719303538, true⟩, ⟨6277101735386680763835789423280354945055680460958675283463, 63859380077599564, true⟩, ⟨6277101735386680763835789422941520578315217283972725287993, 33771383101228338, true⟩, ⟨6277101735386680763835789423294697755629969147376628202972, 197285283232277002616512282, true⟩, ⟨6277101735386680763835789423468760434685196553201815583137, 591855849696831007849536806, true⟩⟩
def yc2_404 : YCell := ⟨⟨6277101735386680763835789423235984294501008518252351975424, 0, true⟩, ⟨6277101735386680763835789423236022980127236186385942581248, 0, true⟩, ⟨6277101735386680763835789423236003637314122352319147278336, 0, true⟩, ⟨6277101735386680763835789423281796923432957917836937971261, 9368505413000676, true⟩, ⟨6277101735386680763835789423280095099166523745113020454891, 63859380077392785, true⟩, ⟨6277101735386680763835789422941647776707644189956832883733, 33619048138971939, true⟩, ⟨6277101735386680763835789423294303764892714287879587514457, 196705454219413865443815417, true⟩, ⟨6277101735386680763835789423467578462473431974710693517593, 590116362658241596331446211, true⟩⟩
def yc2_405 : YCell := ⟨⟨6277101735386680763835789423236022980127236186385942573056, 0, true⟩, ⟨6277101735386680763835789423236061665753463854519533178880, 0, true⟩, ⟨6277101735386680763835789423236042322940350020452737875968, 0, true⟩, ⟨6277101735386680763835789423281832225587148779761778635190, 9335065827663162, true⟩, ⟨6277101735386680763835789423279835377213019697386787452826, 63859380077186105, true⟩, ⟨6277101735386680763835789422941774398814121446069942637688, 33467166785663540, true⟩, ⟨6277101735386680763835789423293910930212845362587182981230, 196129225845820894210134702, true⟩, ⟨6277101735386680763835789423466399958433825198833479917910, 588387677537462682630404064, true⟩⟩
def yc2_406 : YCell := ⟨⟨6277101735386680763835789423236061665753463854519533170688, 0, true⟩, ⟨6277101735386680763835789423236100351379691522653123776512, 0, true⟩, ⟨6277101735386680763835789423236081008566577688586328473600, 0, true⟩, ⟨6277101735386680763835789423281867400954122896566521924726, 9301643869518679, true⟩, ⟨6277101735386680763835789423279575778633214229351592325884, 63859380076979523, true⟩, ⟨6277101735386680763835789422941900446322820773768157867952, 33315736170489936, true⟩, ⟨6277101735386680763835789423293519244410869417566975742718, 195556576325914932159759596, true⟩, ⟨6277101735386680763835789423465224901027897363772858202374, 586669728977744796479278746, true⟩⟩
def yc2_407 : YCell := ⟨⟨6277101735386680763835789423236100351379691522653123768320, 0, true⟩, ⟨6277101735386680763835789423236139037005919190786714374144, 0, true⟩, ⟨6277101735386680763835789423236119694192805356719919071232, 0, true⟩, ⟨6277101735386680763835789423281902449593984470855707089861, 9268239445212470, true⟩, ⟨6277101735386680763835789423279316302866796731497032168117, 63859380076773038, true⟩, ⟨6277101735386680763835789422942025920911428950028455599356, 33164753440624615, true⟩, ⟨6277101735386680763835789423293128700350681929998920418631, 194987484056848003889544688, true⟩, ⟨6277101735386680763835789423464053268847334901068692230114, 584962452170544011668634023, true⟩⟩
def yc2_408 : YCell := ⟨⟨6277101735386680763835789423236139037005919190786714365952, 0, true⟩, ⟨6277101735386680763835789423236177722632146858920304971776, 0, true⟩, ⟨6277101735386680763835789423236158379819033024853509668864, 0, true⟩, ⟨6277101735386680763835789423281937371566564515134826277151, 9234852461804338, true⟩, ⟨6277101735386680763835789423279056949355089867189023636424, 63859380076566651, true⟩, ⟨6277101735386680763835789422942150824247211096061228578781, 33014215761072773, true⟩, ⟨6277101735386680763835789423292739290939202989585517974024, 194421927616855542659163175, true⟩, ⟨6277101735386680763835789423462885040612898079828484896294, 583265782850566627977489486, true⟩⟩
def yc2_409 : YCell := ⟨⟨6277101735386680763835789423236177722632146858920304963584, 0, true⟩, ⟨6277101735386680763835789423236216408258374527053895569408, 0, true⟩, ⟨6277101735386680763835789423236197065445260692987100266496, 0, true⟩, ⟨6277101735386680763835789423281972166931421646846399187416, 9201482826765674, true⟩, ⟨6277101735386680763835789423278797717541039425823962638010, 63859380076360361, true⟩, ⟨6277101735386680763835789422942275157987073436661190829984, 32864120314517811, true⟩, ⟨6277101735386680763835789423292351009126016773114449125634, 193859885763615010598756278, true⟩, ⟨6277101735386680763835789423461720195173339430415278351121, 581579657290845031796268793, true⟩⟩
def yc2_410 : YCell := ⟨⟨6277101735386680763835789423236216408258374527053895561216, 0, true⟩, ⟨6277101735386680763835789423236255093884602195187486167040, 0, true⟩, ⟨6277101735386680763835789423236235751071488361120690864128, 0, true⟩, ⟨6277101735386680763835789423282006835747842878646286711764, 9168130447976504, true⟩, ⟨6277101735386680763835789423278538606869204235665913592583, 63859380076154168, true⟩, ⟨6277101735386680763835789422942398923777625534483829285827, 32714464301169244, true⟩, ⟨6277101735386680763835789423291963847903014279287747924860, 193301337432627011959568507, true⟩, ⟨6277101735386680763835789423460558711504331948935174748799, 579904012297881035878705481, true⟩⟩
def yc2_411 : YCell := ⟨⟨6277101735386680763835789423236255093884602195187486158848, 0, true⟩, ⟨6277101735386680763835789423236293779510829863321076764672, 0, true⟩, ⟨6277101735386680763835789423236274436697716029254281461760, 0, true⟩, ⟨6277101735386680763835789423282041378074844403488579888123, 9134795233722553, true⟩, ⟨6277101735386680763835789423278279616785746139290078697437, 63859380075948070, true⟩, ⟨6277101735386680763835789422942522123255242002344416288890, 32565244938612029, true⟩, ⟨6277101735386680763835789423291577800304039282752845362329, 192746261735614977991769186, true⟩, ⟨6277101735386680763835789423459400568707406959330467061206, 578238785206844933975307516, true⟩⟩
def yc2_412 : YCell := ⟨⟨6277101735386680763835789423236293779510829863321076756480, 0, true⟩, ⟨6277101735386680763835789423236332465137057531454667362304, 0, true⟩, ⟨6277101735386680763835789423236313122323943697387872059392, 0, true⟩, ⟨6277101735386680763835789423282075793971172374649156454899, 9101477092692340, true⟩, ⟨6277101735386680763835789423278020746738420030414526183703, 63859380075742068, true⟩, ⟨6277101735386680763835789422942644758046123698599201246532, 32416459461657317, true⟩, ⟨6277101735386680763835789423291192859404537476560094586116, 192194637958937055583512383, true⟩, ⟨6277101735386680763835789423458245746008901540752214732567, 576583913876811166750537110, true⟩⟩
def yc2_413 : YCell := ⟨⟨6277101735386680763835789423236332465137057531454667354112, 0, true⟩, ⟨6277101735386680763835789423236371150763285199588257959936, 0, true⟩, ⟨6277101735386680763835789423236351807950171365521462657024, 0, true⟩, ⟨6277101735386680763835789423282110083495303681621705986788, 9068175933974295, true⟩, ⟨6277101735386680763835789423277761996176563944812051493370, 63859380075536161, true⟩, ⟨6277101735386680763835789422942766829766358413475696778210, 32268105122194596, true⟩, ⟨6277101735386680763835789423290809018321208768829248121697, 191646445562020009668386967, true⟩, ⟨6277101735386680763835789423457094222758915417559675339311, 574939336686060029005160860, true⟩⟩
def yc2_414 : YCell := ⟨⟨6277101735386680763835789423236371150763285199588257951744, 0, true⟩, ⟨6277101735386680763835789423236409836389512867721848557568, 0, true⟩, ⟨6277101735386680763835789423236390493576399033655053254656, 0, true⟩, ⟨6277101735386680763835789423282144246705446720419774369991, 9034891667053882, true⟩, ⟨6277101735386680763835789423277503364551089216020756280318, 63859380075330348, true⟩, ⟨6277101735386680763835789422942888340021981045612833194306, 32120179189045157, true⟩, ⟨6277101735386680763835789423290426270211662696903167402621, 191101664175807833584183892, true⟩, ⟨6277101735386680763835789423455945978430277201781433182084, 573304992527423500752551637, true⟩⟩
def yc2_415 : YCell := ⟨⟨6277101735386680763835789423236409836389512867721848549376, 0, true⟩, ⟨6277101735386680763835789423236448522015740535855439155200, 0, true⟩, ⟨6277101735386680763835789423236429179202626701788643852288, 0, true⟩, ⟨6277101735386680763835789423282178283659542159354770473640, 9001624201810761, true⟩, ⟨6277101735386680763835789423277244851314470687570802355590, 63859380075124630, true⟩, ⟨6277101735386680763835789422943009290409033277071233080882, 31972678947816985, true⟩, ⟨6277101735386680763835789423290044608274076927215825794168, 190560273601227424419180246, true⟩, ⟨6277101735386680763835789423454800992617519892719408356725, 571680820803682273257540701, true⟩⟩
def yc2_416 : YCell := ⟨⟨6277101735386680763835789423236448522015740535855439147008, 0, true⟩, ⟨6277101735386680763835789423236487207641968203989029752832, 0, true⟩, ⟨6277101735386680763835789423236467864828854369922234449920, 0, true⟩, ⟨6277101735386680763835789423282212194415263700344142361800, 8968373448515964, true⟩, ⟨6277101735386680763835789423276986455920736980996527969865, 63859380074919005, true⟩, ⟨6277101735386680763835789422943129682513622751394014690075, 31825601700760942, true⟩, ⟨6277101735386680763835789423289664025746858808376982668552, 190022253807669690993363879, true⟩, ⟨6277101735386680763835789423453659245035865536202878979875, 570066761423009072980091599, true⟩⟩
def yc2_417 : YCell := ⟨⟨6277101735386680763835789423236487207641968203989029744640, 0, true⟩, ⟨6277101735386680763835789423236525893268195872122620350464, 0, true⟩, ⟨6277101735386680763835789423236506550455082038055825047552, 0, true⟩, ⟨6277101735386680763835789423282245979030018835071709755916, 8935139317829088, true⟩, ⟨6277101735386680763835789423276728177825460824506010480060, 63859380074713474, true⟩, ⟨6277101735386680763835789422943249517911981756654438595675, 31678944766628305, true⟩, ⟨6277101735386680763835789423289284515908309943208090578427, 189487584931489494642686529, true⟩, ⟨6277101735386680763835789423452520715520218940696202709502, 568462754794468483928059549, true⟩⟩
def yc2_418 : YCell := ⟨⟨6277101735386680763835789423236525893268195872122620342272, 0, true⟩, ⟨6277101735386680763835789423236564578894423540256210948096, 0, true⟩, ⟨6277101735386680763835789423236545236081309706189415645184, 0, true⟩, ⟨6277101735386680763835789423282279637560949596545755205273, 8901921720795511, true⟩, ⟨6277101735386680763835789423276470016485749437923199757819, 63859380074508036, true⟩, ⟨6277101735386680763835789422943368798170525419732294838546, 31532705480529598, true⟩, ⟨6277101735386680763835789423288906072076293746396900819939, 188956247274520089735012844, true⟩, ⟨6277101735386680763835789423451385384024170350262633434036, 566868741823560269205038493, true⟩⟩
def yc2_419 : YCell := ⟨⟨6277101735386680763835789423236564578894423540256210939904, 0, true⟩, ⟨6277101735386680763835789423236603264520651208389801545728, 0, true⟩, ⟨6277101735386680763835789423236583921707537374323006242816, 0, true⟩, ⟨6277101735386680763835789423282313170064933306144956165713, 8868720568843635, true⟩, ⟨6277101735386680763835789423276211971360234972928205530521, 63859380074302690, true⟩, ⟨6277101735386680763835789422943487524845909416389050743338, 31386881193794745, true⟩, ⟨6277101735386680763835789423288528687607905959282346768386, 188428221302601552875005772, true⟩, ⟨6277101735386680763835789423450253230619006988918971279379, 565284663907804658625017278, true⟩⟩
def yc2_420 : YCell := ⟨⟨6277101735386680763835789423236603264520651208389801537536, 0, true⟩, ⟨6277101735386680763835789423236641950146878876523392143360, 0, true⟩, ⟨6277101735386680763835789423236622607333765042456596840448, 0, true⟩, ⟨6277101735386680763835789423282346576598583315894342308506, 8835535773782140, true⟩, ⟨6277101735386680763835789423275954041909065010300968071221, 63859380074097436, true⟩, ⟨6277101735386680763835789422943605699485087200434265442804, 31241469273834488, true⟩, ⟨6277101735386680763835789423288152355899148086493066245310, 187903487644130500058832112, true⟩, ⟨6277101735386680763835789423449124235492733370551129710149, 563710462932391500176496298, true⟩⟩
def yc2_421 : YCell := ⟨⟨6277101735386680763835789423236641950146878876523392135168, 0, true⟩, ⟨6277101735386680763835789423236680635773106544656982740992, 0, true⟩, ⟨6277101735386680763835789423236661292959992710590187438080, 0, true⟩, ⟨6277101735386680763835789423282379857218249745878225992139, 8802367247797257, true⟩, ⟨6277101735386680763835789423275696227593893114655520642216, 63859380073892274, true⟩, ⟨6277101735386680763835789422943723323625366755819791989033, 31096467104003067, true⟩, ⟨6277101735386680763835789423287777070384603723999608037044, 187382027088618955833942811, true⟩, ⟨6277101735386680763835789423447998378949100283070755085352, 562146081265856867501828396, true⟩⟩
def yc2_422 : YCell := ⟨⟨6277101735386680763835789423236680635773106544656982732800, 0, true⟩, ⟨6277101735386680763835789423236719321399334212790573338624, 0, true⟩, ⟨6277101735386680763835789423236699978586220378723778035712, 0, true⟩, ⟨6277101735386680763835789423282413011980020217670612234281, 8769214903450076, true⟩, ⟨6277101735386680763835789423275438527877869439600321824201, 63859380073687203, true⟩, ⟨6277101735386680763835789422943840398794466878892743140367, 30951872083462207, true⟩, ⟨6277101735386680763835789423287402824537117750629729338921, 186863820585272021047019271, true⟩, ⟨6277101735386680763835789423446875641406642362961118990981, 560591461755816063141057775, true⟩⟩
def yc2_423 : YCell := ⟨⟨6277101735386680763835789423236719321399334212790573330432, 0, true⟩, ⟨6277101735386680763835789423236758007025561880924163936256, 0, true⟩, ⟨6277101735386680763835789423236738664212448046857368633344, 0, true⟩, ⟨6277101735386680763835789423282446040939720582520635322685, 8736078653673848, true⟩, ⟨6277101735386680763835789423275180942225631392825221622519, 63859380073482223, true⟩, ⟨6277101735386680763835789422943956926510572990415425263458, 30807681627046258, true⟩, ⟨6277101735386680763835789423287029611867478347274072522830, 186348849241582514715370580, true⟩, ⟨6277101735386680763835789423445756003397724152894148542709, 559046547724747544146111703, true⟩⟩
def yc2_424 : YCell := ⟨⟨6277101735386680763835789423236758007025561880924163928064, 0, true⟩, ⟨6277101735386680763835789423236796692651789549057754533888, 0, true⟩, ⟨6277101735386680763835789423236777349838675714990959230976, 0, true⟩, ⟨6277101735386680763835789423282478944152915645365027796851, 8702958411771335, true⟩, ⟨6277101735386680763835789423274923470103294352588914268381, 63859380073277333, true⟩, ⟨6277101735386680763835789422944072908282392485174167247621, 30663893165128663, true⟩, ⟨6277101735386680763835789423286657425924101816891613249223, 185837094321935532382873307, true⟩, ⟨6277101735386680763835789423444639445567594561746770721887, 557511282965806597148619882, true⟩⟩
def yc2_425 : YCell := ⟨⟨6277101735386680763835789423236796692651789549057754525696, 0, true⟩, ⟨6277101735386680763835789423236835378278017217191345131520, 0, true⟩, ⟨6277101735386680763835789423236816035464903383124549828608, 0, true⟩, ⟨6277101735386680763835789423282511721674909884256321674368, 8669854091412157, true⟩, ⟨6277101735386680763835789423274666110978442438530128143220, 63859380073072533, true⟩, ⟨6277101735386680763835789422944188345609209621707950161617, 30520504143489569, true⟩, ⟨6277101735386680763835789423286286260292720176621491312364, 185328537246231781379994217, true⟩, ⟨6277101735386680763835789423443525948673449640936404911310, 555985611738695344139982613, true⟩⟩
def yc2_426 : YCell := ⟨⟨6277101735386680763835789423236835378278017217191345123328, 0, true⟩, ⟨6277101735386680763835789423236874063904244885324935729152, 0, true⟩, ⟨6277101735386680763835789423236854721091131051258140426240, 0, true⟩, ⟨6277101735386680763835789423282544373560748165301296381272, 8636765606630169, true⟩, ⟨6277101735386680763835789423274408864320119335828136016789, 63859380072867823, true⟩, ⟨6277101735386680763835789422944303239980939956434997000016, 30377512023184664, true⟩, ⟨6277101735386680763835789423285916108596071489060539787015, 184823159588525079864176092, true⟩, ⟨6277101735386680763835789423442415493583503578253550335264, 554469478765575239592528239, true⟩⟩
def yc2_427 : YCell := ⟨⟨6277101735386680763835789423236874063904244885324935720960, 0, true⟩, ⟨6277101735386680763835789423236912749530472553458526326784, 0, true⟩, ⟨6277101735386680763835789423236893406717358719391731023872, 0, true⟩, ⟨6277101735386680763835789423282576899865216452987309156051, 8603692871820852, true⟩, ⟨6277101735386680763835789423274151729598819173443398206039, 63859380072663202, true⟩, ⟨6277101735386680763835789422944417592878184325649402084880, 30234914280415212, true⟩, ⟨6277101735386680763835789423285546964493592904536838148621, 184320943075673861754202341, true⟩, ⟨6277101735386680763835789423441308061276067824682445420081, 552962829227021585262606984, true⟩⟩
def yc2_428 : YCell := ⟨⟨6277101735386680763835789423236912749530472553458526318592, 0, true⟩, ⟨6277101735386680763835789423236951435156700221592116924416, 0, true⟩, ⟨6277101735386680763835789423236932092343586387525321621504, 0, true⟩, ⟨6277101735386680763835789423282609300642842516360959013617, 8570635801738729, true⟩, ⟨6277101735386680763835789423273894706286477452540671417255, 63859380072458669, true⟩, ⟨6277101735386680763835789422944531405772282380882137194518, 30092708406399256, true⟩, ⟨6277101735386680763835789423285178821681116388264117838057, 183821869586004790942125679, true⟩, ⟨6277101735386680763835789423440203632838638275864284488389, 551465608758014372826377001, true⟩⟩
def yc2_429 : YCell := ⟨⟨6277101735386680763835789423236951435156700221592116916224, 0, true⟩, ⟨6277101735386680763835789423236990120782927889725707522048, 0, true⟩, ⟨6277101735386680763835789423236970777969814055658912219136, 0, true⟩, ⟨6277101735386680763835789423282641575947896630534186470336, 8537594311494788, true⟩, ⟨6277101735386680763835789423273637793856462028992250508966, 63859380072254224, true⟩, ⟨6277101735386680763835789422944644680125365679598092151640, 29950891907243955, true⟩, ⟨6277101735386680763835789423284811673890567100639539565117, 183325921147996003708352144, true⟩, ⟨6277101735386680763835789423439102189466990412990549669571, 549977763443988011125056397, true⟩⟩
def yc2_430 : YCell := ⟨⟨6277101735386680763835789423236990120782927889725707513856, 0, true⟩, ⟨6277101735386680763835789423237028806409155557859298119680, 0, true⟩, ⟨6277101735386680763835789423237009463596041723792502816768, 0, true⟩, ⟨6277101735386680763835789423282673725834392273830217547686, 8504568316553940, true⟩, ⟨6277101735386680763835789423273380991783564147281696949841, 63859380072049868, true⟩, ⟨6277101735386680763835789422944757417390410336108251081500, 29809462303819144, true⟩, ⟨6277101735386680763835789423284445514889664402257860639619, 182833079938969149915294464, true⟩, ⟨6277101735386680763835789423438003712464282317845512893077, 548499239816907449745883355, true⟩⟩
def yc2_431 : YCell := ⟨⟨6277101735386680763835789423237028806409155557859298111488, 0, true⟩, ⟨6277101735386680763835789423237067492035383225992888717312, 0, true⟩, ⟨6277101735386680763835789423237048149222269391926093414400, 0, true⟩, ⟨6277101735386680763835789423282705750356086820722524864968, 8471557732732478, true⟩, ⟨6277101735386680763835789423273124299543989524346428757479, 63859380071845599, true⟩, ⟨6277101735386680763835789422944869619011289236971155330351, 29668417131631940, true⟩, ⟨6277101735386680763835789423284080338481625460230938675411, 182343328283796046476124138, true⟩, ⟨6277101735386680763835789423436908183240165491764747000453, 547029984851388139428372379, true⟩⟩
def yc2_432 : YCell := ⟨⟨6277101735386680763835789423237067492035383225992888709120, 0, true⟩, ⟨6277101735386680763835789423237106177661610894126479314944, 0, true⟩, ⟨6277101735386680763835789423237086834848497060059684012032, 0, true⟩, ⟨6277101735386680763835789423282737649566482230323603685205, 8438562476195567, true⟩, ⟨6277101735386680763835789423272867716615349485064401334536, 63859380071641417, true⟩, ⟨6277101735386680763835789422944981286422823823727955815460, 29527753940702561, true⟩, ⟨6277101735386680763835789423283716138504871423308477286513, 181856648653623222642818758, true⟩, ⟨6277101735386680763835789423435815583309903380997362833758, 545569945960869667928456239, true⟩⟩
def yc2_433 : YCell := ⟨⟨6277101735386680763835789423237106177661610894126479306752, 0, true⟩, ⟨6277101735386680763835789423237144863287838562260069912576, 0, true⟩, ⟨6277101735386680763835789423237125520474724728193274609664, 0, true⟩, ⟨6277101735386680763835789423282769423518825730368777576908, 8405582463454740, true⟩, ⟨6277101735386680763835789423272611242476652149628483404511, 63859380071437321, true⟩, ⟨6277101735386680763835789422945092421050835446441135080103, 29387470295441161, true⟩, ⟨6277101735386680763835789423283352908832736139196153703479, 181373023664605177334999072, true⟩, ⟨6277101735386680763835789423434725894293497528660392084655, 544119070993815532004997180, true⟩⟩
def yc2_434 : YCell := ⟨⟨6277101735386680763835789423237144863287838562260069904384, 0, true⟩, ⟨6277101735386680763835789423237183548914066230393660510208, 0, true⟩, ⟨6277101735386680763835789423237164206100952396326865207296, 0, true⟩, ⟨6277101735386680763835789423282801072266110497393323394356, 8372617611365430, true⟩, ⟨6277101735386680763835789423272354876608293666962027190909, 63859380071233311, true⟩, ⟨6277101735386680763835789422945203024312196294100549388336, 29247563774525893, true⟩, ⟨6277101735386680763835789423282990643373177391561582101122, 180892436076651433974198016, true⟩, ⟨6277101735386680763835789423433639097914821285756677277586, 542677308229954301922594013, true⟩⟩
def yc2_435 : YCell := ⟨⟨6277101735386680763835789423237183548914066230393660502016, 0, true⟩, ⟨6277101735386680763835789423237222234540293898527251107840, 0, true⟩, ⟨6277101735386680763835789423237202891727180064460455804928, 0, true⟩, ⟨6277101735386680763835789423282832595861076332256891162175, 8339667837124490, true⟩, ⟨6277101735386680763835789423272098618492049500752946303111, 63859380071029388, true⟩, ⟨6277101735386680763835789422945313097614879902515954223637, 29108031970781905, true⟩, ⟨6277101735386680763835789423282629336068490625178840029010, 180414868792191347085319122, true⟩, ⟨6277101735386680763835789423432555176000760986608451061247, 541244606376574041255957330, true⟩⟩
def yc2_436 : YCell := ⟨⟨6277101735386680763835789423237222234540293898527251099648, 0, true⟩, ⟨6277101735386680763835789423237260920166521566660841705472, 0, true⟩, ⟨6277101735386680763835789423237241577353407732594046402560, 0, true⟩, ⟨6277101735386680763835789423282863994356210331296697975099, 8306733058267767, true⟩, ⟨6277101735386680763835789423271842467611065765670259305485, 63859380070825549, true⟩, ⟨6277101735386680763835789422945422642358011244229688831639, 28968872491061565, true⟩, ⟨6277101735386680763835789423282268980895025133853239738324, 179940304854946515449124570, true⟩, ⟨6277101735386680763835789423431474110480364512631650189190, 539820914564839546347373675, true⟩⟩
def yc2_437 : YCell := ⟨⟨6277101735386680763835789423237260920166521566660841697280, 0, true⟩, ⟨6277101735386680763835789423237299605792749234794432303104, 0, true⟩, ⟨6277101735386680763835789423237280262979635400727637000192, 0, true⟩, ⟨6277101735386680763835789423282895267803747553799958377842, 8273813192667660, true⟩, ⟨6277101735386680763835789423271586423449850607916598113462, 63859380070621796, true⟩, ⟨6277101735386680763835789422945531659931916406364561140539, 28830082956125645, true⟩, ⟨6277101735386680763835789423281909571862902688798315661264, 179468727448717916732449840, true⟩, ⟨6277101735386680763835789423430395883383997177466877958009, 538406182346153750197349484, true⟩⟩
def yc2_438 : YCell := ⟨⟨6277101735386680763835789423237299605792749234794432294912, 0, true⟩, ⟨6277101735386680763835789423237338291418976902928022900736, 0, true⟩, ⟨6277101735386680763835789423237318948605863068861227597824, 0, true⟩, ⟨6277101735386680763835789423282926416255671684869114195592, 8240908158530719, true⟩, ⟨6277101735386680763835789423271330485494265637424807286916, 63859380070418127, true⟩, ⟨6277101735386680763835789422945640151718171856639951771284, 28691661000525614, true⟩, ⟨6277101735386680763835789423281551103015738576666597042362, 179000119896189119071704672, true⟩, ⟨6277101735386680763835789423429320476842504841071722101304, 537000359688567357215113981, true⟩⟩
def yc2_439 : YCell := ⟨⟨6277101735386680763835789423237338291418976902928022892544, 0, true⟩, ⟨6277101735386680763835789423237376977045204571061613498368, 0, true⟩, ⟨6277101735386680763835789423237357634232090736994818195456, 0, true⟩, ⟨6277101735386680763835789423282957439763715694019101411044, 8208017874395242, true⟩, ⟨6277101735386680763835789423271074653231517408775383792737, 63859380070214542, true⟩, ⟨6277101735386680763835789422945748119089653302177402218835, 28553604272486933, true⟩, ⟨6277101735386680763835789423281193568430365023943284654227, 178534465657736706584167401, true⟩, ⟨6277101735386680763835789423428247873086384182901784936899, 535603396973210119752502169, true⟩⟩
def yc2_440 : YCell := ⟨⟨6277101735386680763835789423237376977045204571061613490176, 0, true⟩, ⟨6277101735386680763835789423237415662671432239195204096000, 0, true⟩, ⟨6277101735386680763835789423237396319858318405128408793088, 0, true⟩, ⟨6277101735386680763835789423282988338379362490072331351454, 8175142259128907, true⟩, ⟨6277101735386680763835789423270818926150148945962673189650, 63859380070011041, true⟩, ⟨6277101735386680763835789422945855563410584146460322535780, 28415910433793431, true⟩, ⟨6277101735386680763835789423280836962216556985694765981932, 178071748330255499017113688, true⟩, ⟨6277101735386680763835789423427178054444960068156228920015, 534215244990766497051341031, true⟩⟩
def yc2_441 : YCell := ⟨⟨6277101735386680763835789423237415662671432239195204087808, 0, true⟩, ⟨6277101735386680763835789423237454348297659907328794693632, 0, true⟩, ⟨6277101735386680763835789423237435005484546073261999390720, 0, true⟩, ⟨6277101735386680763835789423283019112153845571613529810387, 8142281231926402, true⟩, ⟨6277101735386680763835789423270563303740031316856323091592, 63859380069807623, true⟩, ⟨6277101735386680763835789422945962486036583545236942412659, 28278577159672645, true⟩, ⟨6277101735386680763835789423280481278516760268079400177880, 177611951645999569827820883, true⟩, ⟨6277101735386680763835789423426111003345569915310131507858, 532835854937998709483462613, true⟩⟩
def yc2_442 : YCell := ⟨⟨6277101735386680763835789423237454348297659907328794685440, 0, true⟩, ⟨6277101735386680763835789423237493033923887575462385291264, 0, true⟩, ⟨6277101735386680763835789423237473691110773741395589988352, 0, true⟩, ⟨6277101735386680763835789423283049761138149673222005689808, 8109434712307090, true⟩, ⟨6277101735386680763835789423270307785492355255409160290884, 63859380069604288, true⟩, ⟨6277101735386680763835789422946068888314714065453055772192, 28141602138682228, true⟩, ⟨6277101735386680763835789423280126511505821962839435263691, 177155059471429246970231980, true⟩, ⟨6277101735386680763835789423425046702312754999590236765290, 531465178414287740910695905, true⟩⟩
def yc2_443 : YCell := ⟨⟨6277101735386680763835789423237493033923887575462385283072, 0, true⟩, ⟨6277101735386680763835789423237531719550115243595975888896, 0, true⟩, ⟨6277101735386680763835789423237512376737001409529180585984, 0, true⟩, ⟨6277101735386680763835789423283080285383011408013316585199, 8076602620112672, true⟩, ⟨6277101735386680763835789423270052370899622826983011696619, 63859380069401035, true⟩, ⟨6277101735386680763835789422946174771583528952351644242240, 28004983072597291, true⟩, ⟨6277101735386680763835789423279772655390723172744038425792, 176701055806073160994124893, true⟩, ⟨6277101735386680763835789423423985133967458629304046251594, 530103167418219482982374643, true⟩⟩
def yc2_444 : YCell := ⟨⟨6277101735386680763835789423237531719550115243595975880704, 0, true⟩, ⟨6277101735386680763835789423237570405176342911729566486528, 0, true⟩, ⟨6277101735386680763835789423237551062363229077662771183616, 0, true⟩, ⟨6277101735386680763835789423283110684938919905936344243166, 8043784875504884, true⟩, ⟨6277101735386680763835789423269797059455639141177344730494, 63859380069197865, true⟩, ⟨6277101735386680763835789422946280137173119006067902083253, 27868717676298800, true⟩, ⟨6277101735386680763835789423279419704410313997738098131026, 176249924781405491173061529, true⟩, ⟨6277101735386680763835789423422926281026231104286225367297, 528749774344216473519184555, true⟩⟩
def yc2_445 : YCell := ⟨⟨6277101735386680763835789423237570405176342911729566478336, 0, true⟩, ⟨6277101735386680763835789423237609090802570579863157084160, 0, true⟩, ⟨6277101735386680763835789423237589747989456745796361781248, 0, true⟩, ⟨6277101735386680763835789423283140959856117447721430455097, 8010981398963191, true⟩, ⟨6277101735386680763835789423269541850655504112891539787129, 63859380068994777, true⟩, ⟨6277101735386680763835789422946384986405159070583430502188, 27732803677662875, true⟩, ⟨6277101735386680763835789423279067652835050761648509869582, 175801650659728161891761117, true⟩, ⟨6277101735386680763835789423421870126300441396017460582965, 527404951979184485675283319, true⟩⟩
def yc2_446 : YCell := ⟨⟨6277101735386680763835789423237609090802570579863157075968, 0, true⟩, ⟨6277101735386680763835789423237647776428798247996747681792, 0, true⟩, ⟨6277101735386680763835789423237628433615684413929952378880, 0, true⟩, ⟨6277101735386680763835789423283171110184600095471362794144, 7978192111282516, true⟩, ⟨6277101735386680763835789423269286743995604263094647676754, 63859380068791769, true⟩, ⟨6277101735386680763835789422946489320592954141663806361146, 27597238817451138, true⟩, ⟨6277101735386680763835789423278716494966735457514909717918, 175356217833070021809867878, true⟩, ⟨6277101735386680763835789423420816652695495483616660127973, 526068653499210065429603600, true⟩⟩
def yc2_447 : YCell := ⟨⟨6277101735386680763835789423237647776428798247996747673600, 0, true⟩, ⟨6277101735386680763835789423237686462055025916130338279424, 0, true⟩, ⟨6277101735386680763835789423237667119241912082063542976512, 0, true⟩, ⟨6277101735386680763835789423283201135974118318625324476016, 7945416933570968, true⟩, ⟨6277101735386680763835789423269031738973604569777612751160, 63859380068588842, true⟩, ⟨6277101735386680763835789422946593141041485092531626258925, 27462020849201939, true⟩, ⟨6277101735386680763835789423278366225138257384309771291266, 174913610822096275333765675, true⟩, ⟨6277101735386680763835789423419765843210061264001244848018, 524740832466288826001296993, true⟩⟩
def yc2_448 : YCell := ⟨⟨6277101735386680763835789423237686462055025916130338271232, 0, true⟩, ⟨6277101735386680763835789423237725147681253584263928877056, 0, true⟩, ⟨6277101735386680763835789423237705804868139750197133574144, 0, true⟩, ⟨6277101735386680763835789423283231037274177616346151207419, 7912655787247601, true⟩, ⟨6277101735386680763835789423268776835088440360074606226083, 63859380068385996, true⟩, ⟨6277101735386680763835789422946696449047454024035639545548, 27327147539122590, true⟩, ⟨6277101735386680763835789423278016837713336954148732915371, 174473814275028560913527186, true⟩, ⟨6277101735386680763835789423418717680935299973518129720332, 523421442825085682740581525, true⟩⟩
def yc2_449 : YCell := ⟨⟨6277101735386680763835789423237725147681253584263928868864, 0, true⟩, ⟨6277101735386680763835789423237763833307481252397519474688, 0, true⟩, ⟨6277101735386680763835789423237744490494367418330724171776, 0, true⟩, ⟨6277101735386680763835789423283260814134039135788114300186, 7879908594040171, true⟩, ⟨6277101735386680763835789423268522031840309247938345342284, 63859380068183231, true⟩, ⟨6277101735386680763835789422946799245899329240523471883369, 27192616665982490, true⟩, ⟨6277101735386680763835789423277668327086271648976417471215, 174036812966575397252285457, true⟩, ⟨6277101735386680763835789423417672149054104058001183387862, 522110438899726191756856337, true⟩⟩
def yc2_450 : YCell := ⟨⟨6277101735386680763835789423237763833307481252397519466496, 0, true⟩, ⟨6277101735386680763835789423237802518933708920531110072320, 0, true⟩, ⟨6277101735386680763835789423237783176120595086464314769408, 0, true⟩, ⟨6277101735386680763835789423283290466602720286625222169996, 7847175275982922, true⟩, ⟨6277101735386680763835789423268267328730663113958939532450, 63859380067980544, true⟩, ⟨6277101735386680763835789422946901532877389855787277734006, 27058426021007183, true⟩, ⟨6277101735386680763835789423277320687681684101787263714523, 173602591796877202084392076, true⟩, ⟨6277101735386680763835789423416629230840341416433722117785, 520807775390631606253176194, true⟩⟩
def yc2_451 : YCell := ⟨⟨6277101735386680763835789423237802518933708920531110064128, 0, true⟩, ⟨6277101735386680763835789423237841204559936588664700669952, 0, true⟩, ⟨6277101735386680763835789423237821861746822754597905367040, 0, true⟩, ⟨6277101735386680763835789423283319994728995351278873980591, 7814455755414385, true⟩, ⟨6277101735386680763835789423268012725262200131954743438513, 63859380067777937, true⟩, ⟨6277101735386680763835789422947003311253770030169067096444, 26924573407773378, true⟩, ⟨6277101735386680763835789423276973913954272279706755437190, 173171135790459412998432100, true⟩, ⟨6277101735386680763835789423415588909658105950192197285789, 519513407371378238995296267, true⟩⟩
def yc2_452 : YCell := ⟨⟨6277101735386680763835789423237841204559936588664700661760, 0, true⟩, ⟨6277101735386680763835789423237879890186164256798291267584, 0, true⟩, ⟨6277101735386680763835789423237860547373050422731495964672, 0, true⟩, ⟨6277101735386680763835789423283349398561396091762254931117, 7781749954975184, true⟩, ⟨6277101735386680763835789423267758220938856834296278101956, 63859380067575409, true⟩, ⟨6277101735386680763835789422947104582292502844983680329652, 26791056642104792, true⟩, ⟨6277101735386680763835789423276628000388561750983466416577, 172742430095195455797446828, true⟩, ⟨6277101735386680763835789423414551168960974364022330223949, 518227290285586367392340450, true⟩⟩
def yc2_453 : YCell := ⟨⟨6277101735386680763835789423237879890186164256798291259392, 0, true⟩, ⟨6277101735386680763835789423237918575812391924931881865216, 0, true⟩, ⟨6277101735386680763835789423237899232999278090865086562304, 0, true⟩, ⟨6277101735386680763835789423283378678148212352324871226909, 7749057797605867, true⟩, ⟨6277101735386680763835789423267503815265800222784137992801, 63859380067372959, true⟩, ⟨6277101735386680763835789422947205347249563814401609311761, 26657873551968973, true⟩, ⟨6277101735386680763835789423276282941498660009539256617968, 172316459981286217986493654, true⟩, ⟨6277101735386680763835789423413515992291269139689700828123, 516949379943858653959480931, true⟩⟩
def yc2_454 : YCell := ⟨⟨6277101735386680763835789423237918575812391924931881857024, 0, true⟩, ⟨6277101735386680763835789423237957261438619593065472462848, 0, true⟩, ⟨6277101735386680763835789423237937918625505758998677159936, 0, true⟩, ⟨6277101735386680763835789423283407833537492658249078546811, 7716379206544744, true⟩, ⟨6277101735386680763835789423267249507749419921914029246772, 63859380067170588, true⟩, ⟨6277101735386680763835789422947305607372914038937372363367, 26525021977374945, true⟩, ⟨6277101735386680763835789423275938731828012837770510861218, 171893210840242324241668129, true⟩, ⟨6277101735386680763835789423412483363279327624383463557872, 515679632520726972725004353, true⟩⟩
def yc2_455 : YCell := ⟨⟨6277101735386680763835789423237957261438619593065472454656, 0, true⟩, ⟨6277101735386680763835789423237995947064847261199063060480, 0, true⟩, ⟨6277101735386680763835789423237976604251733427132267757568, 0, true⟩, ⟨6277101735386680763835789423283436864777044811168403666408, 7683714105325743, true⟩, ⟨6277101735386680763835789423266995297897320371118480277804, 63859380066968294, true⟩, ⟨6277101735386680763835789422947405363902543004713028831037, 26392499770271767, true⟩, ⟨6277101735386680763835789423275595365949162688355628029745, 171472668183882854689595705, true⟩, ⟨6277101735386680763835789423411453265642777176138815063453, 514418004551648564068787084, true⟩⟩
def yc2_456 : YCell := ⟨⟨6277101735386680763835789423237995947064847261199063052288, 0, true⟩, ⟨6277101735386680763835789423238034632691074929332653658112, 0, true⟩, ⟨6277101735386680763835789423238015289877961095265858355200, 0, true⟩, ⟨6277101735386680763835789423283465771914436480188076446970, 7651062417776279, true⟩, ⟨6277101735386680763835789423266741185218313062075329824537, 63859380066766077, true⟩, ⟨6277101735386680763835789422947504618070511028889763479715, 26260304794447942, true⟩, ⟨6277101735386680763835789423275252838463509059276493799233, 171054817643343412643486482, true⟩, ⟨6277101735386680763835789423410425683185816288901412371915, 513164452930030237930459413, true⟩⟩
def yc2_457 : YCell := ⟨⟨6277101735386680763835789423238034632691074929332653649920, 0, true⟩, ⟨6277101735386680763835789423238073318317302597466244255744, 0, true⟩, ⟨6277101735386680763835789423238053975504188763399448952832, 0, true⟩, ⟨6277101735386680763835789423283494554996995789213199958143, 7618424068015141, true⟩, ⟨6277101735386680763835789423266487169222408817428929395604, 63859380066563938, true⟩, ⟨6277101735386680763835789422947603371100991355504434445052, 26128434925431699, true⟩, ⟨6277101735386680763835789423274911144001070845412496365584, 170639644968091484323157200, true⟩, ⟨6277101735386680763835789423409400599798501647309420070971, 511918934904274452969471570, true⟩⟩
def yc2_458 : YCell := ⟨⟨6277101735386680763835789423238073318317302597466244247552, 0, true⟩, ⟨6277101735386680763835789423238112003943530265599834853376, 0, true⟩, ⟨6277101735386680763835789423238092661130416431533039550464, 0, true⟩, ⟨6277101735386680763835789423283523214071811901097893073695, 7585798980450390, true⟩, ⟨6277101735386680763835789423266233249420810105321163459764, 63859380066361875, true⟩, ⟨6277101735386680763835789422947701624210311906622699679791, 25996888050392114, true⟩, ⟨6277101735386680763835789423274570277220250645495353022879, 170227136024955718323245102, true⟩, ⟨6277101735386680763835789423408377999456041047557990042853, 510681408074867154969735272, true⟩⟩
def yc2_459 : YCell := ⟨⟨6277101735386680763835789423238112003943530265599834845184, 0, true⟩, ⟨6277101735386680763835789423238150689569757933733425451008, 0, true⟩, ⟨6277101735386680763835789423238131346756644099666630148096, 0, true⟩, ⟨6277101735386680763835789423283551749185735597296881839362, 7553187079777265, true⟩, ⟨6277101735386680763835789423265979425325903401181684891138, 63859380066159888, true⟩, ⟨6277101735386680763835789422947799378606996687063198617756, 25865662068041060, true⟩, ⟨6277101735386680763835789423274230232807601002618617593300, 169817276797163091463237523, true⟩, ⟨6277101735386680763835789423407357866218092118927783754117, 509451830391489274389712536, true⟩⟩
def yc2_460 : YCell := ⟨⟨6277101735386680763835789423238150689569757933733425442816, 0, true⟩, ⟨6277101735386680763835789423238189375195985601867016048640, 0, true⟩, ⟨6277101735386680763835789423238170032382871767800220745728, 0, true⟩, ⟨6277101735386680763835789423283580160385379854193277641692, 7520588290976116, true⟩, ⟨6277101735386680763835789423265725696451251586302384968662, 63859380065957977, true⟩, ⟨6277101735386680763835789422947896635491806849474233674741, 25734754888536022, true⟩, ⟨6277101735386680763835789423273891005477592558864437060776, 169410053383387625687343625, true⟩, ⟨6277101735386680763835789423406340184228066787665242156547, 508230160150162877062030845, true⟩⟩
def yc2_461 : YCell := ⟨⟨6277101735386680763835789423238189375195985601867016040448, 0, true⟩, ⟨6277101735386680763835789423238228060822213270000606646272, 0, true⟩, ⟨6277101735386680763835789423238208718009099435933811343360, 0, true⟩, ⟨6277101735386680763835789423283608447717120415776078255290, 7488002539310341, true⟩, ⟨6277101735386680763835789423265472062311586385875744155583, 63859380065756142, true⟩, ⟨6277101735386680763835789422947993396057781421362168600386, 25604164433383689, true⟩, ⟨6277101735386680763835789423273552589972384104970972351755, 169005451996806630499589968, true⟩, ⟨6277101735386680763835789423405324937712441425984848029483, 507016355990419891498769872, true⟩⟩
def yc2_462 : YCell := ⟨⟨6277101735386680763835789423238228060822213270000606638080, 0, true⟩, ⟨6277101735386680763835789423238266746448440938134197243904, 0, true⟩, ⟨6277101735386680763835789423238247403635327104067401940992, 0, true⟩, ⟨6277101735386680763835789423283636611227096362459823477114, 7455429750324341, true⟩, ⟨6277101735386680763835789423265218522422800848202293075395, 63859380065554381, true⟩, ⟨6277101735386680763835789422948089661490277696055823884308, 25473888635344412, true⟩, ⟨6277101735386680763835789423273214981061594505363903151288, 168603458964169096443813417, true⟩, ⟨6277101735386680763835789423404312110980072627163640428081, 505810376892507289331440221, true⟩⟩
def yc2_463 : YCell := ⟨⟨6277101735386680763835789423238266746448440938134197235712, 0, true⟩, ⟨6277101735386680763835789423238305432074668606267787841536, 0, true⟩, ⟨6277101735386680763835789423238286089261554772200992538624, 0, true⟩, ⟨6277101735386680763835789423283664650961210676303488431634, 7422869849841484, true⟩, ⟨6277101735386680763835789423264965076301941862631141660779, 63859380065352695, true⟩, ⟨6277101735386680763835789422948185432967011291154162982344, 25343925438337413, true⟩, ⟨6277101735386680763835789423272878173542076477300870143576, 168204060724873188685376805, true⟩, ⟨6277101735386680763835789423403301688421518542974541404943, 504612182174619566056130383, true⟩⟩
def yc2_464 : YCell := ⟨⟨6277101735386680763835789423238305432074668606267787833344, 0, true⟩, ⟨6277101735386680763835789423238344117700896274401378439168, 0, true⟩, ⟨6277101735386680763835789423238324774887782440334583136256, 0, true⟩, ⟨6277101735386680763835789423283692566965130802610415503835, 7390322763962088, true⟩, ⟨6277101735386680763835789423264711723467202716233576475529, 63859380065151084, true⟩, ⟨6277101735386680763835789422948280711658095877032781575770, 25214272797346835, true⟩, ⟨6277101735386680763835789423272542162237692208280349260074, 167807243830050488996587811, true⟩, ⟨6277101735386680763835789423402293654508365735912978754437, 503421731490151466989763401, true⟩⟩
def yc2_465 : YCell := ⟨⟨6277101735386680763835789423238344117700896274401378430976, 0, true⟩, ⟨6277101735386680763835789423238382803327123942534969036800, 0, true⟩, ⟨6277101735386680763835789423238363460514010108468173733888, 0, true⟩, ⟨6277101735386680763835789423283720359284289207919048974848, 7357788419061414, true⟩, ⟨6277101735386680763835789423264458463437915688966122007128, 63859380064949545, true⟩, ⟨6277101735386680763835789422948375498726082578053381754081, 25084928678328545, true⟩, ⟨6277101735386680763835789423272206941999090789104662203834, 167412994941666099634155077, true⟩, ⟨6277101735386680763835789423401287993792561478385917585720, 502238984824998298902465200, true⟩⟩
def yc2_466 : YCell := ⟨⟨6277101735386680763835789423238382803327123942534969028608, 0, true⟩, ⟨6277101735386680763835789423238421488953351610668559634432, 0, true⟩, ⟨6277101735386680763835789423238402146140237776601764331520, 0, true⟩, ⟨6277101735386680763835789423283748027963883934128950845606, 7325266741787671, true⟩, ⟨6277101735386680763835789423264205295734544689515503751087, 63859380064748081, true⟩, ⟨6277101735386680763835789422948469795325999048189690023468, 24955891058117753, true⟩, ⟨6277101735386680763835789423271872507703487445046518943100, 167021300831620435928922885, true⟩, ⟨6277101735386680763835789423400284690905751446211487803517, 501063902494861307786768626, true⟩⟩
def yc2_467 : YCell := ⟨⟨6277101735386680763835789423238421488953351610668559626240, 0, true⟩, ⟨6277101735386680763835789423238460174579579278802150232064, 0, true⟩, ⟨6277101735386680763835789423238440831766465444735354929152, 0, true⟩, ⟨6277101735386680763835789423283775573048879149679933720634, 7292757659060037, true⟩, ⟨6277101735386680763835789423263952219878677923299366004933, 63859380064546689, true⟩, ⟨6277101735386680763835789422948563602605388226756385554823, 24827157924337358, true⟩, ⟨6277101735386680763835789423271538854254444549700545521732, 166632148380864748709988573, true⟩, ⟨6277101735386680763835789423399283730558622760173567539412, 499896445142594246129965688, true⟩⟩
def yc2_468 : YCell := ⟨⟨6277101735386680763835789423238460174579579278802150223872, 0, true⟩, ⟨6277101735386680763835789423238498860205806946935740829696, 0, true⟩, ⟨6277101735386680763835789423238479517392693112868945526784, 0, true⟩, ⟨6277101735386680763835789423283802994584005696406679870335, 7260261098066692, true⟩, ⟨6277101735386680763835789423263699235393020605046558691498, 63859380064345371, true⟩, ⟨6277101735386680763835789422948656921704346772074360552467, 24698727275307099, true⟩, ⟨6277101735386680763835789423271205976581654397748206073827, 166245524578526688485558618, true⟩, ⟨6277101735386680763835789423398285097540252304316549195698, 498736573735580065456675822, true⟩⟩
def yc2_469 : YCell := ⟨⟨6277101735386680763835789423238498860205806946935740821504, 0, true⟩, ⟨6277101735386680763835789423238537545832034615069331427328, 0, true⟩, ⟨6277101735386680763835789423238518203018920781002536124416, 0, true⟩, ⟨6277101735386680763835789423283830292613761633203698802288, 7227776986262863, true⟩, ⟨6277101735386680763835789423263446341801387705482012510623, 63859380064144125, true⟩, ⟨6277101735386680763835789422948749753755563179447961132934, 24570597119953451, true⟩, ⟨6277101735386680763835789423270873869640723721293340454896, 165861416521041170645662209, true⟩, ⟨6277101735386680763835789423397288776717460274951952338905, 497584249563123511936986597, true⟩⟩
def yc2_470 : YCell := ⟨⟨6277101735386680763835789423238537545832034615069331419136, 0, true⟩, ⟨6277101735386680763835789423238576231458262283202922024960, 0, true⟩, ⟨6277101735386680763835789423238556888645148449136126722048, 0, true⟩, ⟨6277101735386680763835789423283857467182412776318658203501, 7195305251368882, true⟩, ⟨6277101735386680763835789423263193538628696733577827633366, 63859380063942950, true⟩, ⟨6277101735386680763835789422948842099884355585308653508426, 24442765477720231, true⟩, ⟨6277101735386680763835789423270542528412959933308649896501, 165479811411292399310609087, true⟩, ⟨6277101735386680763835789423396294753034168910997880663721, 496439434233877197931827232, true⟩⟩
def yc2_471 : YCell := ⟨⟨6277101735386680763835789423238576231458262283202922016768, 0, true⟩, ⟨6277101735386680763835789423238614917084489951336512622592, 0, true⟩, ⟨6277101735386680763835789423238595574271376117269717319680, 0, true⟩, ⟨6277101735386680763835789423283884518333993235786325380039, 7162845821368253, true⟩, ⟨6277101735386680763835789423262940825400960558755451580930, 63859380063741848, true⟩, ⟨6277101735386680763835789422948933961208709258319797064928, 24315230378479997, true⟩, ⟨6277101735386680763835789423270211947905159077595291596567, 165100696557765330372799265, true⟩, ⟨6277101735386680763835789423395303011510766343857805763918, 495302089673295991118397765, true⟩⟩
def yc2_472 : YCell := ⟨⟨6277101735386680763835789423238614917084489951336512614400, 0, true⟩, ⟨6277101735386680763835789423238653602710717619470103220224, 0, true⟩, ⟨6277101735386680763835789423238634259897603785403307917312, 0, true⟩, ⟨6277101735386680763835789423283911446112305948594732896721, 7130398624505744, true⟩, ⟨6277101735386680763835789423262688201645280267436049634352, 63859380063540816, true⟩, ⟨6277101735386680763835789422949025338839313781883053820061, 24187989862446157, true⟩, ⟨6277101735386680763835789423269882123149395468384438378821, 164724059373704566489055784, true⟩, ⟨6277101735386680763835789423394313537243475516225246110681, 494172178121113699467167322, true⟩⟩
def yc2_473 : YCell := ⟨⟨6277101735386680763835789423238653602710717619470103212032, 0, true⟩, ⟨6277101735386680763835789423238692288336945287603693817856, 0, true⟩, ⟨6277101735386680763835789423238672945523831453536898514944, 0, true⟩, ⟨6277101735386680763835789423283938250560923208304748874179, 7097963589285468, true⟩, ⟨6277101735386680763835789423262435666889838056375109798432, 63859380063339855, true⟩, ⟨6277101735386680763835789422949116233879599929500113352198, 24061041980085767, true⟩, ⟨6277101735386680763835789423269553049202813002729545588876, 164349887376282671380275207, true⟩, ⟨6277101735386680763835789423393326315403728119260567740843, 493049662128848014140825590, true⟩⟩
def yc2_474 : YCell := ⟨⟨6277101735386680763835789423238692288336945287603693809664, 0, true⟩, ⟨6277101735386680763835789423238730973963172955737284415488, 0, true⟩, ⟨6277101735386680763835789423238711631150059121670489112576, 0, true⟩, ⟨6277101735386680763835789423283964931723187191162499817530, 7065540644469008, true⟩, ⟨6277101735386680763835789423262183220663890162294073915185, 63859380063138965, true⟩, ⟨6277101735386680763835789422949206647425776235502379550349, 23934384792033133, true⟩, ⟨6277101735386680763835789423269224721147418129641490632930, 163978168185775112658362498, true⟩, ⟨6277101735386680763835789423392341331237543499996402873008, 491934504557325337975087466, true⟩⟩
def yc2_475 : YCell := ⟨⟨6277101735386680763835789423238730973963172955737284407296, 0, true⟩, ⟨6277101735386680763835789423238769659589400623870875013120, 0, true⟩, ⟨6277101735386680763835789423238750316776286789804079710208, 0, true⟩, ⟨6277101735386680763835789423283991489642210478897011427417, 7033129719073520, true⟩, ⟨6277101735386680763835789423261930862497759825860161308066, 63859380062938144, true⟩, ⟨6277101735386680763835789422949296580566865264153872312843, 23808016369004005, true⟩, ⟨6277101735386680763835789423268897134089874455984241330091, 163608889524748558469718688, true⟩, ⟨6277101735386680763835789423391358570064912479024654964490, 490826668574245675409156036, true⟩⟩
def yc2_476 : YCell := ⟨⟨6277101735386680763835789423238769659589400623870875004928, 0, true⟩, ⟨6277101735386680763835789423238808345215628292004465610752, 0, true⟩, ⟨6277101735386680763835789423238789002402514457937670307840, 0, true⟩, ⟨6277101735386680763835789423284017924360876577905602919743, 7000730742369877, true⟩, ⟨6277101735386680763835789423261678591922830292694031182769, 63859380062737394, true⟩, ⟨6277101735386680763835789422949386034384739578447977176652, 23681934791710587, true⟩, ⟨6277101735386680763835789423268570283161298973454789066782, 163242039217251496586195170, true⟩, ⟨6277101735386680763835789423390378017279186031436298174563, 489726117651754489758585482, true⟩⟩
def yc2_477 : YCell := ⟨⟨6277101735386680763835789423238808345215628292004465602560, 0, true⟩, ⟨6277101735386680763835789423238847030841855960138056208384, 0, true⟩, ⟨6277101735386680763835789423238827688028742126071260905472, 0, true⟩, ⟨6277101735386680763835789423284044235921840435149089533755, 6968343643880801, true⟩, ⟨6277101735386680763835789423261426408471537848238429154092, 63859380062536713, true⟩, ⟨6277101735386680763835789422949475009954157411994770053137, 23556138150777127, true⟩, ⟨6277101735386680763835789423268244163517059892722789332053, 162877605188016455606010546, true⟩, ⟨6277101735386680763835789423389399658346468789240298970375, 488632815564049366818031609, true⟩⟩
def yc2_478 : YCell := ⟨⟨6277101735386680763835789423238847030841855960138056200192, 0, true⟩, ⟨6277101735386680763835789423238885716468083628271646806016, 0, true⟩, ⟨6277101735386680763835789423238866373654969794204851503104, 0, true⟩, ⟨6277101735386680763835789423284070424367528950816037332859, 6935968353379030, true⟩, ⟨6277101735386680763835789423261174311677364885757005291855, 63859380062336100, true⟩, ⟨6277101735386680763835789422949563508342798046478296190826, 23430624546656320, true⟩, ⟨6277101735386680763835789423267918770336576063702392868031, 162515575461671651561478437, true⟩, ⟨6277101735386680763835789423388423478805017302179109578309, 487546726385014954684435281, true⟩⟩
def yc2_479 : YCell := ⟨⟨6277101735386680763835789423238885716468083628271646797824, 0, true⟩, ⟨6277101735386680763835789423238924402094311296405237403648, 0, true⟩, ⟨6277101735386680763835789423238905059281197462338442100736, 0, true⟩, ⟨6277101735386680763835789423284096489740141487134997963189, 6903604800885476, true⟩, ⟨6277101735386680763835789423260922301074833013309804542150, 63859380062135557, true⟩, ⟨6277101735386680763835789422949651530611296894842252656189, 23305392089546269, true⟩, ⟨6277101735386680763835789423267594098823117968221332752382, 162155938161956944054615216, true⟩, ⟨6277101735386680763835789423387449464264643015735929231362, 486467814485870832163845620, true⟩⟩
def yc2_480 : YCell := ⟨⟨6277101735386680763835789423238924402094311296405237395456, 0, true⟩, ⟨6277101735386680763835789423238963087720538964538828001280, 0, true⟩, ⟨6277101735386680763835789423238943744907425130472032698368, 0, true⟩, ⟨6277101735386680763835789423284122432081650374362940234948, 6871252916667404, true⟩, ⟨6277101735386680763835789423260670376199496189717657227743, 63859380061935082, true⟩, ⟨6277101735386680763835789422949739077813280295914901564881, 23180438899308198, true⟩, ⟨6277101735386680763835789423267270144203610269929771856603, 161798681510950640360431664, true⟩, ⟨6277101735386680763835789423386477600406119920861246544024, 485396044532851921081294962, true⟩⟩
def yc2_481 : YCell := ⟨⟨6277101735386680763835789423238963087720538964538827993088, 0, true⟩, ⟨6277101735386680763835789423239001773346766632672418598912, 0, true⟩, ⟨6277101735386680763835789423238982430533652798605623296000, 0, true⟩, ⟨6277101735386680763835789423284148251433801413098948780858, 6838912631236628, true⟩, ⟨6277101735386680763835789423260418536587933897554408305060, 63859380061734674, true⟩, ⟨6277101735386680763835789422949826150995400019807277796546, 23055763105384803, true⟩, ⟨6277101735386680763835789423266946901728435902219171702073, 161443793828304681301526284, true⟩, ⟨6277101735386680763835789423385507872980596817729446080435, 484331381484914043904578822, true⟩⟩
def yc2_482 : YCell := ⟨⟨6277101735386680763835789423239001773346766632672418590720, 0, true⟩, ⟨6277101735386680763835789423239040458972994300806009196544, 0, true⟩, ⟨6277101735386680763835789423239021116159880466739213893632, 0, true⟩, ⟨6277101735386680763835789423284173947838114373342980935558, 6806583875347704, true⟩, ⟨6277101735386680763835789423260166781777744349025713937860, 63859380061534334, true⟩, ⟨6277101735386680763835789422949912751197367487692901699577, 22931362846719247, true⟩, ⟨6277101735386680763835789423266624366671241680903110568865, 161091263530484693423529510, true⟩, ⟨6277101735386680763835789423384540267809014153781262680812, 483273790591454080270588501, true⟩⟩
def yc2_483 : YCell := ⟨⟨6277101735386680763835789423239040458972994300806009188352, 0, true⟩, ⟨6277101735386680763835789423239079144599221968939599794176, 0, true⟩, ⟨6277101735386680763835789423239059801786108134872804491264, 0, true⟩, ⟨6277101735386680763835789423284199521335883490359775066657, 6774266579996150, true⟩, ⟨6277101735386680763835789423259915111307537724003592780561, 63859380061334060, true⟩, ⟨6277101735386680763835789422949998879451987708336231540221, 22807236271674845, true⟩, ⟨6277101735386680763835789423266302534328745426367709709964, 160741079130020467210851724, true⟩, ⟨6277101735386680763835789423383574770781525390175060104108, 482223237390061401632555143, true⟩⟩
def yc2_484 : YCell := ⟨⟨6277101735386680763835789423239079144599221968939599785984, 0, true⟩, ⟨6277101735386680763835789423239117830225449637073190391808, 0, true⟩, ⟨6277101735386680763835789423239098487412335803006395088896, 0, true⟩, ⟨6277101735386680763835789423284224971968177957135968062527, 6741960676416661, true⟩, ⟨6277101735386680763835789423259663524716929442165565589994, 63859380061133854, true⟩, ⟨6277101735386680763835789422950084536785192932798727752764, 22683381537955346, true⟩, ⟨6277101735386680763835789423265981400020544576786767638123, 160393229234764414162167568, true⟩, ⟨6277101735386680763835789423382611367856922841432233888585, 481179687704293242486502676, true⟩⟩
def yc2_485 : YCell := ⟨⟨6277101735386680763835789423239117830225449637073190383616, 0, true⟩, ⟨6277101735386680763835789423239156515851677305206780989440, 0, true⟩, ⟨6277101735386680763835789423239137173038563471139985686528, 0, true⟩, ⟨6277101735386680763835789423284250299775842413422462693879, 6709666096081350, true⟩, ⟨6277101735386680763835789423259412021546533469238383165570, 63859380060933714, true⟩, ⟨6277101735386680763835789422950169724216076029419248703521, 22559796812525883, true⟩, ⟨6277101735386680763835789423265660959088926279780301019698, 160047702547154666307636892, true⟩, ⟨6277101735386680763835789423381650045062067950412834033310, 480143107641463998922910648, true⟩⟩
def yc2_486 : YCell := ⟨⟨6277101735386680763835789423239156515851677305206780981248, 0, true⟩, ⟨6277101735386680763835789423239195201477904973340371587072, 0, true⟩, ⟨6277101735386680763835789423239175858664791139273576284160, 0, true⟩, ⟨6277101735386680763835789423284275504799497431964321019305, 6677382770697990, true⟩, ⟨6277101735386680763835789423259160601337955651256237559232, 63859380060733641, true⟩, ⟨6277101735386680763835789422950254442756923583194444875626, 22436480271534547, true⟩, ⟨6277101735386680763835789423265341206898678947391023149217, 159704487863488658753422435, true⟩, ⟨6277101735386680763835789423380690788491325953245000421868, 479113463590465976260267278, true⟩⟩
def yc2_487 : YCell := ⟨⟨6277101735386680763835789423239195201477904973340371578880, 0, true⟩, ⟨6277101735386680763835789423239233887104132641473962184704, 0, true⟩, ⟨6277101735386680763835789423239214544291018807407166881792, 0, true⟩, ⟨6277101735386680763835789423284300587079540000971275199053, 6645110632208273, true⟩, ⟨6277101735386680763835789423258909263633787086090416244315, 63859380060533632, true⟩, ⟨6277101735386680763835789422950338693413248718450848051615, 22313430100234600, true⟩, ⟨6277101735386680763835789423265022138836905257237224798368, 159363574073203370734124215, true⟩, ⟨6277101735386680763835789423379733584306004882783605369321, 478090722219610112202372619, true⟩⟩
def yc2_488 : YCell := ⟨⟨6277101735386680763835789423239233887104132641473962176512, 0, true⟩, ⟨6277101735386680763835789423239272572730360309607552782336, 0, true⟩, ⟨6277101735386680763835789423239253229917246475540757479424, 0, true⟩, ⟨6277101735386680763835789423284325546656144003655092865195, 6612849612786070, true⟩, ⟨6277101735386680763835789423258658007977597523967856363575, 63859380060333689, true⟩, ⟨6277101735386680763835789422950422477183823649646058075161, 22190644492907251, true⟩, ⟨6277101735386680763835789423264703750312836586898035428879, 159024950158161852179314725, true⟩, ⟨6277101735386680763835789423378778418733798871766037260852, 477074850474485556537944146, true⟩⟩
def yc2_489 : YCell := ⟨⟨6277101735386680763835789423239272572730360309607552774144, 0, true⟩, ⟨6277101735386680763835789423239311258356587977741143379968, 0, true⟩, ⟨6277101735386680763835789423239291915543474143674348077056, 0, true⟩, ⟨6277101735386680763835789423284350383569260694501355285355, 6580599644835721, true⟩, ⟨6277101735386680763835789423258406833913928800145453686866, 63859380060133812, true⟩, ⟨6277101735386680763835789422950505795060711961215317316878, 22068121652785129, true⟩, ⟨6277101735386680763835789423264386036757648866405392822423, 158688605191948590437927142, true⟩, ⟨6277101735386680763835789423377825278068235710288109441485, 476065815575845771313781398, true⟩⟩
def yc2_490 : YCell := ⟨⟨6277101735386680763835789423239311258356587977741143371776, 0, true⟩, ⟨6277101735386680763835789423239349943982815645874733977600, 0, true⟩, ⟨6277101735386680763835789423239330601169701811807938674688, 0, true⟩, ⟨6277101735386680763835789423284375097858619172338532316128, 6548360660990310, true⟩, ⟨6277101735386680763835789423258155740988288299009313671433, 63859380059933998, true⟩, ⟨6277101735386680763835789422950588648029300618689792195061, 21945859791976278, true⟩, ⟨6277101735386680763835789423264068993624279833254753617236, 158354528339171624812307706, true⟩, ⟨6277101735386680763835789423376874148668128610836191825924, 475063585017514874436923090, true⟩⟩
def yc2_491 : YCell := ⟨⟨6277101735386680763835789423239349943982815645874733969408, 0, true⟩, ⟨6277101735386680763835789423239388629609043314008324575232, 0, true⟩, ⟨6277101735386680763835789423239369286795929479941529272320, 0, true⟩, ⟨6277101735386680763835789423284399689563726850122740695909, 6516132594109969, true⟩, ⟨6277101735386680763835789423257904728747142450329757231867, 63859380059734249, true⟩, ⟨6277101735386680763835789422950671037068331712807346166290, 21823857131388800, true⟩, ⟨6277101735386680763835789423263752616387247677578440463337, 158022708854770269386898822, true⟩, ⟨6277101735386680763835789423375925016957032143807252364226, 474068126564310808160696438, true⟩⟩
def yc2_492 : YCell := ⟨⟨6277101735386680763835789423239388629609043314008324567040, 0, true⟩, ⟨6277101735386680763835789423239427315235270982141915172864, 0, true⟩, ⟨6277101735386680763835789423239407972422157148075119869952, 0, true⟩, ⟨6277101735386680763835789423284424158723869921715751386390, 6483915377280187, true⟩, ⟨6277101735386680763835789423257653796737910254748830791560, 63859380059534564, true⟩, ⟨6277101735386680763835789422950752963149933939519906302833, 21702111900656074, true⟩, ⟨6277101735386680763835789423263436900542471061573680710654, 157693136083333135507383861, true⟩, ⟨6277101735386680763835789423374977869422702295792973106179, 473079408249999406522151556, true⟩⟩
def yc2_493 : YCell := ⟨⟨6277101735386680763835789423239427315235270982141915164672, 0, true⟩, ⟨6277101735386680763835789423239466000861498650275505770496, 0, true⟩, ⟨6277101735386680763835789423239446658048384816208710467584, 0, true⟩, ⟨6277101735386680763835789423284448505378113825428798613906, 6451708943810131, true⟩, ⟨6277101735386680763835789423257402944508956840692758436774, 63859380059334942, true⟩, ⟨6277101735386680763835789422950834427239653817087472770851, 21580622338062569, true⟩, ⟨6277101735386680763835789423263121841607090499269801173532, 157365799458419770144833430, true⟩, ⟨6277101735386680763835789423374032692616560608881334494811, 472097398375259310434500263, true⟩⟩
def yc2_494 : YCell := ⟨⟨6277101735386680763835789423239466000861498650275505762304, 0, true⟩, ⟨6277101735386680763835789423239504686487726318409096368128, 0, true⟩, ⟨6277101735386680763835789423239485343674612484342301065216, 0, true⟩, ⟨6277101735386680763835789423284472729565303704418951199692, 6419513227230968, true⟩, ⟨6277101735386680763835789423257152171609587051734919363951, 63859380059135383, true⟩, ⟨6277101735386680763835789422950915430296486642483207081848, 21459386690470211, true⟩, ⟨6277101735386680763835789423262807435119291083785779828820, 157040688501891527173999568, true⟩, ⟨6277101735386680763835789423373089473153162362429270460677, 471122065505674581521998679, true⟩⟩
def yc2_495 : YCell := ⟨⟨6277101735386680763835789423239504686487726318409096359936, 0, true⟩, ⟨6277101735386680763835789423239543372113953986542686965760, 0, true⟩, ⟨6277101735386680763835789423239524029300840152475891662848, 0, true⟩, ⟨6277101735386680763835789423284496831324064863928782244195, 6387328161294211, true⟩, ⟨6277101735386680763835789423256901477590039064409350620254, 63859380058935887, true⟩, ⟨6277101735386680763835789422950995973272907188992106742942, 21338403213245370, true⟩, ⟨6277101735386680763835789423262493676638126547062522888814, 156717792823248221369027245, true⟩, ⟨6277101735386680763835789423372148197709668752259499640658, 470153378469744664107081709, true⟩⟩
def yc2_496 : YCell := ⟨⟨6277101735386680763835789423239543372113953986542686957568, 0, true⟩, ⟨6277101735386680763835789423239582057740181654676277563392, 0, true⟩, ⟨6277101735386680763835789423239562714927067820609482260480, 0, true⟩, ⟨6277101735386680763835789423284520810692803225570336625826, 6355153679970067, true⟩, ⟨6277101735386680763835789423256650862001478034282337316224, 63859380058736453, true⟩, ⟨6277101735386680763835789422951076057114900147568473251749, 21217670170186369, true⟩, ⟨6277101735386680763835789423262180561743344639039468499467, 156397102118972030080504569, true⟩, ⟨6277101735386680763835789423371208853025323028190336472617, 469191306356916090241513681, true⟩⟩
def yc2_497 : YCell := ⟨⟨6277101735386680763835789423239582057740181654676277555200, 0, true⟩, ⟨6277101735386680763835789423239620743366409322809868161024, 0, true⟩, ⟨6277101735386680763835789423239601400553295488743072858112, 0, true⟩, ⟨6277101735386680763835789423284544667709705778291951449911, 6322989717445793, true⟩, ⟨6277101735386680763835789423256400324395989773936153345755, 63859380058537082, true⟩, ⟨6277101735386680763835789422951155682761990312618145089715, 21097185833451585, true⟩, ⟨6277101735386680763835789423261868086035213812461464889434, 156078606171877961283355139, true⟩, ⟨6277101735386680763835789423370271425900930548456325642518, 468235818515633883850065390, true⟩⟩
def yc2_498 : YCell := ⟨⟨6277101735386680763835789423239620743366409322809868152832, 0, true⟩, ⟨6277101735386680763835789423239659428992636990943458758656, 0, true⟩, ⟨6277101735386680763835789423239640086179523156876663455744, 0, true⟩, ⟨6277101735386680763835789423284568402412741026440821996369, 6290836208124067, true⟩, ⟨6277101735386680763835789423256149864326574458480076971142, 63859380058337772, true⟩, ⟨6277101735386680763835789422951234851147272515440470292133, 20976948483488079, true⟩, ⟨6277101735386680763835789423261556245134351200399946191391, 155762294850470671230673051, true⟩, ⟨6277101735386680763835789423369335903198342712271769548387, 467286884551412013692019126, true⟩⟩
def yc2_499 : YCell := ⟨⟨6277101735386680763835789423239659428992636990943458750464, 0, true⟩, ⟨6277101735386680763835789423239698114618864659077049356288, 0, true⟩, ⟨6277101735386680763835789423239678771805750825010254053376, 0, true⟩, ⟨6277101735386680763835789423284592014839659434746146884971, 6258693086621364, true⟩, ⟨6277101735386680763835789423255899481347140360293910689648, 63859380058138524, true⟩, ⟨6277101735386680763835789422951313563197441306579603243000, 20856956408960797, true⟩, ⟨6277101735386680763835789423261245034681551872642675347410, 155448158108308778232209793, true⟩, ⟨6277101735386680763835789423368402271839944728999957016447, 466344474324926334696629354, true⟩⟩
def yc2_500 : YCell := ⟨⟨6277101735386680763835789423239698114618864659077049348096, 0, true⟩, ⟨6277101735386680763835789423239736800245092327210639953920, 0, true⟩, ⟨6277101735386680763835789423239717457431978493143844651008, 0, true⟩, ⟨6277101735386680763835789423284615505027993870054897380532, 6226560287766350, true⟩, ⟨6277101735386680763835789423255649175012497614709234797976, 63859380057939336, true⟩, ⟨6277101735386680763835789422951391819832820388342973292109, 20737207906682330, true⟩, ⟨6277101735386680763835789423260934450337619358452129959665, 155136185983374180232354100, true⟩, ⟨6277101735386680763835789423367470518808147186428320853212, 465408557950122540697062275, true⟩⟩
def yc2_501 : YCell := ⟨⟨6277101735386680763835789423239736800245092327210639945728, 0, true⟩, ⟨6277101735386680763835789423239775485871319995344230551552, 0, true⟩, ⟨6277101735386680763835789423239756143058206161277435248640, 0, true⟩, ⟨6277101735386680763835789423284638873015060040294888966808, 6194437746598271, true⟩, ⟨6277101735386680763835789423255398944878352011512706405426, 63859380057740209, true⟩, ⟨6277101735386680763835789422951469621967391800867962808213, 20617701281543158, true⟩, ⟨6277101735386680763835789423260624487783197422265119449130, 154826368597449796000262286, true⟩, ⟨6277101735386680763835789423366540631144881377867289321606, 464479105792349388000786832, true⟩⟩
def yc2_502 : YCell := ⟨⟨6277101735386680763835789423239775485871319995344230543360, 0, true⟩, ⟨6277101735386680763835789423239814171497547663477821149184, 0, true⟩, ⟨6277101735386680763835789423239794828684433829411025846272, 0, true⟩, ⟨6277101735386680763835789423284662118837956930331618849785, 6162325398365368, true⟩, ⟨6277101735386680763835789423255148790501298815681862728538, 63859380057541143, true⟩, ⟨6277101735386680763835789422951546970508824862403390344903, 20498434846442479, true⟩, ⟨6277101735386680763835789423260315142718603079486919359282, 154518696155501729422007192, true⟩, ⟨6277101735386680763835789423365612595951098349532689052061, 463556088466505188266021550, true⟩⟩
def yc2_503 : YCell := ⟨⟨6277101735386680763835789423239814171497547663477821140992, 0, true⟩, ⟨6277101735386680763835789423239852857123775331611411746816, 0, true⟩, ⟨6277101735386680763835789423239833514310661497544616443904, 0, true⟩, ⟨6277101735386680763835789423284685242533567234623496489679, 6130223178523288, true⟩, ⟨6277101735386680763835789423254898711438816618327845476633, 63859380057342136, true⟩, ⟨6277101735386680763835789422951623866358504865251466077559, 20379406922219561, true⟩, ⟨6277101735386680763835789423260006410863660839967926955650, 154213158945069422686563618, true⟩, ⟨6277101735386680763835789423364686400386271630975711841164, 462639476835208268059690828, true⟩⟩
def yc2_504 : YCell := ⟨⟨6277101735386680763835789423239852857123775331611411738624, 0, true⟩, ⟨6277101735386680763835789423239891542750002999745002344448, 0, true⟩, ⟨6277101735386680763835789423239872199936889165678207041536, 0, true⟩, ⟨6277101735386680763835789423284708244138557787210604923571, 6098131022733512, true⟩, ⟨6277101735386680763835789423254648707249261211998545471940, 63859380057143189, true⟩, ⟨6277101735386680763835789422951700310411561530894279417579, 20260615837585567, true⟩, ⟨6277101735386680763835789423259698287957538166717025970967, 153909747335660266390113475, true⟩, ⟨6277101735386680763835789423363762031667903611223008887116, 461729242006980799170340400, true⟩⟩
def yc2_505 : YCell := ⟨⟨6277101735386680763835789423239891542750002999745002336256, 0, true⟩, ⟨6277101735386680763835789423239930228376230667878592942080, 0, true⟩, ⟨6277101735386680763835789423239910885563116833811797639168, 0, true⟩, ⟨6277101735386680763835789423284731123689379988461527633588, 6066048866861787, true⟩, ⟨6277101735386680763835789423254398777491859496432272562949, 63859380056944301, true⟩, ⟨6277101735386680763835789422951776303556897224114917753575, 20142059929055955, true⟩, ⟨6277101735386680763835789423259390769758582136187939989101, 153608451778153416442543855, true⟩, ⟨6277101735386680763835789423362839477071035519635750941518, 460825355334460249327631541, true⟩⟩
def yc2_506 : YCell := ⟨⟨6277101735386680763835789423239930228376230667878592933888, 0, true⟩, ⟨6277101735386680763835789423239968914002458336012183539712, 0, true⟩, ⟨6277101735386680763835789423239949571189344501945388236800, 0, true⟩, ⟨6277101735386680763835789423284753881222270228845017582941, 6033976646976575, true⟩, ⟨6277101735386680763835789423254148921726703411838700402863, 63859380056745473, true⟩, ⟨6277101735386680763835789422951851846677214928709869071475, 20023737540883374, true⟩, ⟨6277101735386680763835789423259083852044157289742734449463, 153309262804204800011776353, true⟩, ⟨6277101735386680763835789423361918723927760980300134322604, 459927788412614400035329035, true⟩⟩
def yc2_507 : YCell := ⟨⟨6277101735386680763835789423239968914002458336012183531520, 0, true⟩, ⟨6277101735386680763835789423240007599628686004145774137344, 0, true⟩, ⟨6277101735386680763835789423239988256815572170078978834432, 0, true⟩, ⟨6277101735386680763835789423284776516773250310049472413333, 6001914299347497, true⟩, ⟨6277101735386680763835789423253899139514743896053023057926, 63859380056546702, true⟩, ⟨6277101735386680763835789422951926940649045987554077415948, 19905647024991011, true⟩, ⟨6277101735386680763835789423258777530610484663321575577567, 153012171025663903321965131, true⟩, ⟨6277101735386680763835789423360999759626743101036657706916, 459036513076991709965895367, true⟩⟩
def yc2_508 : YCell := ⟨⟨6277101735386680763835789423240007599628686004145774129152, 0, true⟩, ⟨6277101735386680763835789423240046285254913672279364734976, 0, true⟩, ⟨6277101735386680763835789423240026942441799838212569432064, 0, true⟩, ⟨6277101735386680763835789423284799030378127862796667800710, 5969861760443807, true⟩, ⟨6277101735386680763835789423253649430417784872627845313693, 63859380056347990, true⟩, ⟨6277101735386680763835789422952001586342777606521045127433, 19787786740906557, true⟩, ⟨6277101735386680763835789423258471801272481981567170366162, 152717167133992529173707597, true⟩, ⟨6277101735386680763835789423360082571612735055773442072700, 458151501401977587521122766, true⟩⟩
def yc2_509 : YCell := ⟨⟨6277101735386680763835789423240046285254913672279364726784, 0, true⟩, ⟨6277101735386680763835789423240084970881141340412955332608, 0, true⟩, ⟨6277101735386680763835789423240065628068027506346160029696, 0, true⟩, ⟨6277101735386680763835789423284821422072496761878285876454, 5937818966932849, true⟩, ⟨6277101735386680763835789423253399793998477264016305822917, 63859380056149336, true⟩, ⟨6277101735386680763835789422952075784622680125669378403511, 19670155055696514, true⟩, ⟨6277101735386680763835789423258166659863605006227481472264, 152424241899691761148382660, true⟩, ⟨6277101735386680763835789423359167147386104129754375391007, 457272725699075283445147956, true⟩⟩
def yc2_510 : YCell := ⟨⟨6277101735386680763835789423240084970881141340412955324416, 0, true⟩, ⟨6277101735386680763835789423240123656507369008546545930240, 0, true⟩, ⟨6277101735386680763835789423240104313694255174479750627328, 0, true⟩, ⟨6277101735386680763835789423284843691891737538315969576450, 5905785855678547, true⟩, ⟨6277101735386680763835789423253150229820313030820849904441, 63859380055950739, true⟩, ⟨6277101735386680763835789422952149536346934059003569944056, 19552750343901134, true⟩, ⟨6277101735386680763835789423257862102235690028150181075101, 152133386171731407664322085, true⟩, ⟨6277101735386680763835789423358253474502359195522474199518, 456400158515194222992966229, true⟩⟩
def yc2_511 : YCell := ⟨⟨6277101735386680763835789423240123656507369008546545922048, 0, true⟩, ⟨6277101735386680763835789423240162342133596676680136527872, 0, true⟩, ⟨6277101735386680763835789423240142999320482842613341224960, 0, true⟩, ⟨6277101735386680763835789423284865839871017788614809566842, 5873762363739888, true⟩, ⟨6277101735386680763835789423252900737447619237351256195454, 63859380055752199, true⟩, ⟨6277101735386680763835789422952222842367656904330564945400, 19435570987469754, true⟩, ⟨6277101735386680763835789423257558124258797488588326838066, 151844590876991246698011058, true⟩, ⟨6277101735386680763835789423357341540571681576836911488413, 455533772630973740094033149, true⟩⟩
def yc2_512 : YCell := ⟨⟨6277101735386680763835789423240162342133596676680136519680, 0, true⟩, ⟨6277101735386680763835789423240201027759824344813727125504, 0, true⟩, ⟨6277101735386680763835789423240181684946710510746931822592, 0, true⟩, ⟨6277101735386680763835789423284887866045292580974656448123, 5841748428369416, true⟩, ⟨6277101735386680763835789423252651316445552144953542371166, 63859380055553716, true⟩, ⟨6277101735386680763835789422952295703530929724368654344584, 19318615375696639, true⟩, ⟨6277101735386680763835789423257254721821056717739771292083, 151557847019702547328947654, true⟩, ⟨6277101735386680763835789423356431333258459264291244850464, 454673541059107641986842938, true⟩⟩
def yc2_513 : YCell := ⟨⟨6277101735386680763835789423240201027759824344813727117312, 0, true⟩, ⟨6277101735386680763835789423240239713386052012947317723136, 0, true⟩, ⟨6277101735386680763835789423240220370572938178880522420224, 0, true⟩, ⟨6277101735386680763835789423284909770449304858799480394724, 5809743987011746, true⟩, ⟨6277101735386680763835789423252401966380091329212082694386, 63859380055355290, true⟩, ⟨6277101735386680763835789422952368120676823501823571538918, 19201881905157309, true⟩, ⟨6277101735386680763835789423256951890828511783306113565208, 151273145680896528651923990, true⟩, ⟨6277101735386680763835789423355522840280824460990271669838, 453819437042689585955771944, true⟩⟩
def yc2_514 : YCell := ⟨⟨6277101735386680763835789423240239713386052012947317714944, 0, true⟩, ⟨6277101735386680763835789423240278399012279681080908320768, 0, true⟩, ⟨6277101735386680763835789423240259056199165847014113017856, 0, true⟩, ⟨6277101735386680763835789423284931553117585841321884112962, 5777748977302065, true⟩, ⟨6277101735386680763835789423252152686818033822973771013753, 63859380055156919, true⟩, ⟨6277101735386680763835789422952440094639425269397349488870, 19085368979645305, true⟩, ⟨6277101735386680763835789423256649627204968433055761293651, 150990478017861896754055804, true⟩, ⟨6277101735386680763835789423354616049410194410239214855167, 452971434053585690262167388, true⟩⟩
def yc2_515 : YCell := ⟨⟨6277101735386680763835789423240278399012279681080908312576, 0, true⟩, ⟨6277101735386680763835789423240317084638507349214498918400, 0, true⟩, ⟨6277101735386680763835789423240297741825393515147703615488, 0, true⟩, ⟨6277101735386680763835789423284953214084455421210173998729, 5745763337064665, true⟩, ⟨6277101735386680763835789423251903477326988286655854424721, 63859380054958605, true⟩, ⟨6277101735386680763835789422952511626246864015848268653513, 18969075010109466, true⟩, ⟨6277101735386680763835789423256347926891842122019112474491, 150709835263602675617308671, true⟩, ⟨6277101735386680763835789423353710948470815477129268397689, 452129505790808026851925991, true⟩⟩
def yc2_516 : YCell := ⟨⟨6277101735386680763835789423240317084638507349214498910208, 0, true⟩, ⟨6277101735386680763835789423240355770264735017348089516032, 0, true⟩, ⟨6277101735386680763835789423240336427451621183281294213120, 0, true⟩, ⟨6277101735386680763835789423284974753384022559535764091159, 5713787004311466, true⟩, ⟨6277101735386680763835789423251654337475369201452561951034, 63859380054760346, true⟩, ⟨6277101735386680763835789422952582716321336370890273564265, 18852998414591616, true⟩, ⟨6277101735386680763835789423256046785848007114454433885676, 150431208726305605518907234, true⟩, ⟨6277101735386680763835789423352807525339310454435232631243, 451293626178916816556721680, true⟩⟩
def yc2_517 : YCell := ⟨⟨6277101735386680763835789423240355770264735017348089507840, 0, true⟩, ⟨6277101735386680763835789423240394455890962685481680113664, 0, true⟩, ⟨6277101735386680763835789423240375113077848851414884810752, 0, true⟩, ⟨6277101735386680763835789423284996171050185677899184890299, 5681819917240557, true⟩, ⟨6277101735386680763835789423251405266832391087632966067843, 63859380054562141, true⟩, ⟨6277101735386680763835789422952653365679132069787873752980, 18737137618164737, true⟩, ⟨6277101735386680763835789423255746200049646646396571936915, 150154589788812161798002973, true⟩, ⟨6277101735386680763835789423351905767944229050261646784959, 450463769366436485394008895, true⟩⟩
def yc2_518 : YCell := ⟨⟨6277101735386680763835789423240394455890962685481680105472, 0, true⟩, ⟨6277101735386680763835789423240433141517190353615270711296, 0, true⟩, ⟨6277101735386680763835789423240413798704076519548475408384, 0, true⟩, ⟨6277101735386680763835789423285017467116633047397263081387, 5649862014234742, true⟩, ⟨6277101735386680763835789423251156264968062751584140101630, 63859380054363992, true⟩, ⟨6277101735386680763835789422952723575130659198108599582933, 18621491052871597, true⟩, ⟨6277101735386680763835789423255446165490104140468637076800, 149879969908094273114963244, true⟩, ⟨6277101735386680763835789423351005664265601532477842204616, 449639909724282819344889709, true⟩⟩
def yc2_519 : YCell := ⟨⟨6277101735386680763835789423240433141517190353615270703104, 0, true⟩, ⟨6277101735386680763835789423240471827143418021748861308928, 0, true⟩, ⟨6277101735386680763835789423240452484330304187682066006016, 0, true⟩, ⟨6277101735386680763835789423285038641616843175409654288910, 5617913233860093, true⟩, ⟨6277101735386680763835789423250907331453181550150213996685, 63859380054165897, true⟩, ⟨6277101735386680763835789422952793345480469221352136425560, 18506057157663786, true⟩, ⟨6277101735386680763835789423255146678179735461930391642659, 149607340614737366488157646, true⟩, ⟨6277101735386680763835789423350107202334495496863105902192, 448822021844212099464472915, true⟩⟩
def yc2_520 : YCell := ⟨⟨6277101735386680763835789423240471827143418021748861300736, 0, true⟩, ⟨6277101735386680763835789423240510512769645689882451906560, 0, true⟩, ⟨6277101735386680763835789423240491169956531855815656603648, 0, true⟩, ⟨6277101735386680763835789423285059694584085189024365554277, 5585973514864514, true⟩, ⟨6277101735386680763835789423250658465859327685909163779515, 63859380053967856, true⟩, ⟨6277101735386680763835789422952862677527281797039211273712, 18390834378341238, true⟩, ⟨6277101735386680763835789423254847734145762203576511709195, 149336693512428472382696028, true⟩, ⟨6277101735386680763835789423349210370232575721801466101801, 448010080537285417148088061, true⟩⟩
def yc2_521 : YCell := ⟨⟨6277101735386680763835789423240510512769645689882451898368, 0, true⟩, ⟨6277101735386680763835789423240549198395873358016042504192, 0, true⟩, ⟨6277101735386680763835789423240529855582759523949247201280, 0, true⟩, ⟨6277101735386680763835789423285080626051419215853740490692, 5554042796176312, true⟩, ⟨6277101735386680763835789423250409667758858524617583436724, 63859380053769869, true⟩, ⟨6277101735386680763835789422952931572064009373201979200560, 18275821167492160, true⟩, ⟨6277101735386680763835789423254549329432125989703670953881, 149068020277449050799201882, true⟩, ⟨6277101735386680763835789423348315156091667080182943835857, 447204060832347152397605622, true⟩⟩
def yc2_522 : YCell := ⟨⟨6277101735386680763835789423240549198395873358016042496000, 0, true⟩, ⟨6277101735386680763835789423240587884022101026149633101824, 0, true⟩, ⟨6277101735386680763835789423240568541208987192082837798912, 0, true⟩, ⟨6277101735386680763835789423285101436051696762330497502323, 5522121016902771, true⟩, ⟨6277101735386680763835789423250160936724902933605418194634, 63859380053571935, true⟩, ⟨6277101735386680763835789422953000029877781575015067077552, 18161015984433407, true⟩, ⟨6277101735386680763835789423254251460099343789893367110892, 148801312658172349441983470, true⟩, ⟨6277101735386680763835789423347421548093320480752032306892, 446403937974517048325950388, true⟩⟩
def yc2_523 : YCell := ⟨⟨6277101735386680763835789423240587884022101026149633093632, 0, true⟩, ⟨6277101735386680763835789423240626569648328694283223699456, 0, true⟩, ⟨6277101735386680763835789423240607226835214860216428396544, 0, true⟩, ⟨6277101735386680763835789423285122124617561088882484076369, 5490208116328744, true⟩, ⟨6277101735386680763835789423249912272331355648185181068691, 63859380053374054, true⟩, ⟨6277101735386680763835789422953068051749969379019294843384, 18046417295151268, true⟩, ⟨6277101735386680763835789423253954122224364230533567735565, 148536562474568306731090172, true⟩, ⟨6277101735386680763835789423346529534468381802672634180908, 445609687423704920193270493, true⟩⟩
def yc2_524 : YCell := ⟨⟨6277101735386680763835789423240626569648328694283223691264, 0, true⟩, ⟨6277101735386680763835789423240665255274556362416814297088, 0, true⟩, ⟨6277101735386680763835789423240645912461442528350018994176, 0, true⟩, ⟨6277101735386680763835789423285142691781447582557472129463, 5458304033915239, true⟩, ⟨6277101735386680763835789423249663674152871659254735016954, 63859380053176226, true⟩, ⟨6277101735386680763835789422953135638456209078236385678770, 17932023572242689, true⟩, ⟨6277101735386680763835789423253657311900424893277896767945, 148273761617711711248999828, true⟩, ⟨6277101735386680763835789423345639103496563790905621278048, 444821284853135133746999461, true⟩⟩
def yc2_525 : YCell := ⟨⟨6277101735386680763835789423240665255274556362416814288896, 0, true⟩, ⟨6277101735386680763835789423240703940900784030550404894720, 0, true⟩, ⟨6277101735386680763835789423240684598087670196483609591808, 0, true⟩, ⟨6277101735386680763835789423285163137575584126845332817751, 5426408709298026, true⟩, ⟨6277101735386680763835789423249415141764860625016891125822, 63859380052978450, true⟩, ⟨6277101735386680763835789422953202790766426038744782245665, 17817833294856913, true⟩, ⟨6277101735386680763835789423253361025236910593230260660240, 148012902049294316853915100, true⟩, ⟨6277101735386680763835789423344750243506020890762712954934, 444038706147882950561745276, true⟩⟩
def yc2_526 : YCell := ⟨⟨6277101735386680763835789423240703940900784030550404886528, 0, true⟩, ⟨6277101735386680763835789423240742626527011698683995492352, 0, true⟩, ⟨6277101735386680763835789423240723283713897864617200189440, 0, true⟩, ⟨6277101735386680763835789423285183462031991468953352154710, 5394522082286244, true⟩, ⟨6277101735386680763835789423249166674743481303648968197520, 63859380052780726, true⟩, ⟨6277101735386680763835789422953269509444858249944361968262, 17703844948637537, true⟩, ⟨6277101735386680763835789423253065258359212623331847741163, 147753975801146525192782588, true⟩, ⟨6277101735386680763835789423343862942872926981067474197702, 443261927403439575578347740, true⟩⟩
def yc2_527 : YCell := ⟨⟨6277101735386680763835789423240742626527011698683995484160, 0, true⟩, ⟨6277101735386680763835789423240781312153239366817586089984, 0, true⟩, ⟨6277101735386680763835789423240761969340125532750790787072, 0, true⟩, ⟨6277101735386680763835789423285203665182483583989151140615, 5362644092861013, true⟩, ⟨6277101735386680763835789423248918272665636013499627202652, 63859380052583054, true⟩, ⟨6277101735386680763835789422953335795250079668091697181737, 17590057025664938, true⟩, ⟨6277101735386680763835789423252770007408588956035843524927, 147496974974758415471886049, true⟩, ⟨6277101735386680763835789423342977190021055979179461548996, 442490924924275246415658126, true⟩⟩
def yc2_528 : YCell := ⟨⟨6277101735386680763835789423240781312153239366817586081792, 0, true⟩, ⟨6277101735386680763835789423240819997779467034951176687616, 0, true⟩, ⟨6277101735386680763835789423240800654966353200884381384704, 0, true⟩, ⟨6277101735386680763835789423285223747058668036866683173629, 5330774681174066, true⟩, ⟨6277101735386680763835789423248669935108965110825208301666, 63859380052385434, true⟩, ⟨6277101735386680763835789422953401648935023357142775361018, 17476468024399190, true⟩, ⟨6277101735386680763835789423252475268542025394316971131414, 147241891740809379860703750, true⟩, ⟨6277101735386680763835789423342092973421365294022844368456, 441725675222428139582111228, true⟩⟩
def yc2_529 : YCell := ⟨⟨6277101735386680763835789423240819997779467034951176679424, 0, true⟩, ⟨6277101735386680763835789423240858683405694703084767285248, 0, true⟩, ⟨6277101735386680763835789423240839340592580869017971982336, 0, true⟩, ⟨6277101735386680763835789423285243707691946341327704673733, 5298913787546369, true⟩, ⟨6277101735386680763835789423248421661651841492373696505597, 63859380052187864, true⟩, ⟨6277101735386680763835789422953467071247004426251924735811, 17363076449623272, true⟩, ⟨6277101735386680763835789423252181037932097658785565585515, 146988718338702383553738210, true⟩, ⟨6277101735386680763835789423341210281591582087428627730760, 440966155016107150661214609, true⟩⟩
def yc2_530 : YCell := ⟨⟨6277101735386680763835789423240858683405694703084767277056, 0, true⟩, ⟨6277101735386680763835789423240897369031922371218357882880, 0, true⟩, ⟨6277101735386680763835789423240878026218808537151562579968, 0, true⟩, ⟨6277101735386680763835789423285263547113514316081613684223, 5267061352466767, true⟩, ⟨6277101735386680763835789423248173451873365122816315976085, 63859380051990344, true⟩, ⟨6277101735386680763835789422953532062927742765269504761835, 17249880812386774, true⟩, ⟨6277101735386680763835789423251887311766834403138333854357, 146737447076101368022519446, true⟩, ⟨6277101735386680763835789423340329103095792320486932537285, 440212341228304104067558315, true⟩⟩
def yc2_531 : YCell := ⟨⟨6277101735386680763835789423240897369031922371218357874688, 0, true⟩, ⟨6277101735386680763835789423240936054658150039351948480512, 0, true⟩, ⟨6277101735386680763835789423240916711845036205285153177600, 0, true⟩, ⟨6277101735386680763835789423285283265354362438800726264059, 5235217316590629, true⟩, ⟨6277101735386680763835789423247925305353357577769793275536, 63859380051792876, true⟩, ⟨6277101735386680763835789422953596624713385581970307881548, 17136879629949934, true⟩, ⟨6277101735386680763835789423251594086249581149385014851439, 146488070328474071863210197, true⟩, ⟨6277101735386680763835789423339449426544032559226975528533, 439464210985422215589630570, true⟩⟩
def yc2_532 : YCell := ⟨⟨6277101735386680763835789423240936054658150039351948472320, 0, true⟩, ⟨6277101735386680763835789423240974740284377707485539078144, 0, true⟩, ⟨6277101735386680763835789423240955397471263873418743775232, 0, true⟩, ⟨6277101735386680763835789423285302862445276196909008013672, 5203381620738493, true⟩, ⟨6277101735386680763835789423247677221672356615563916494085, 63859380051595457, true⟩, ⟨6277101735386680763835789422953660757334529738835173621999, 17024071425728062, true⟩, ⟨6277101735386680763835789423251301357598865130345164571432, 146240580538641939823449890, true⟩, ⟨6277101735386680763835789423338571240591884502107424688509, 438721741615925819470349648, true⟩⟩
def yc2_533 : YCell := ⟨⟨6277101735386680763835789423240974740284377707485539069952, 0, true⟩, ⟨6277101735386680763835789423241013425910605375619129675776, 0, true⟩, ⟨6277101735386680763835789423240994083097491541552334372864, 0, true⟩, ⟨6277101735386680763835789423285322338416836435983197864013, 5171554205894733, true⟩, ⟨6277101735386680763835789423247429200411610767523013754855, 63859380051398088, true⟩, ⟨6277101735386680763835789422953724461516243893359712879647, 16911454729236401, true⟩, ⟨6277101735386680763835789423251009122048261031471535879448, 145994970216330887180440484, true⟩, ⟨6277101735386680763835789423337694533940072205486538612557, 437984910648992661541321429, true⟩⟩
def yc2_534 : YCell := ⟨⟨6277101735386680763835789423241013425910605375619129667584, 0, true⟩, ⟨6277101735386680763835789423241052111536833043752720273408, 0, true⟩, ⟨6277101735386680763835789423241032768723719209685924970496, 0, true⟩, ⟨6277101735386680763835789423285341693299419705618731753511, 5139735013206220, true⟩, ⟨6277101735386680763835789423247181241153073948466580513917, 63859380051200768, true⟩, ⟨6277101735386680763835789422953787737978090442680758651878, 16799028076035293, true⟩, ⟨6277101735386680763835789423250717375846257624278058900523, 145751231937728930761849102, true⟩, ⟨6277101735386680763835789423336819295334061983906107675783, 437253695813186792285547286, true⟩⟩
def yc2_535 : YCell := ⟨⟨6277101735386680763835789423241052111536833043752720265216, 0, true⟩, ⟨6277101735386680763835789423241090797163060711886310871040, 0, true⟩, ⟨6277101735386680763835789423241071454349946877819515568128, 0, true⟩, ⟨6277101735386680763835789423285360927123198602469228019287, 5107923983980999, true⟩, ⟨6277101735386680763835789423246933343479400091083118690151, 63859380051003498, true⟩, ⟨6277101735386680763835789422953850587434147272830644098150, 16686790007675791, true⟩, ⟨6277101735386680763835789423250426115256125279136057680166, 145509358345049189688227347, true⟩, ⟨6277101735386680763835789423335945513563664948480104014712, 436528075035147569064682020, true⟩⟩
def yc2_536 : YCell := ⟨⟨6277101735386680763835789423241090797163060711886310862848, 0, true⟩, ⟨6277101735386680763835789423241129482789288380019901468672, 0, true⟩, ⟨6277101735386680763835789423241110139976174545953106165760, 0, true⟩, ⟨6277101735386680763835789423285380039918142110650957908750, 5076121059686969, true⟩, ⟨6277101735386680763835789423246685506973937801741145601536, 63859380050806276, true⟩, ⟨6277101735386680763835789422953913010593029314496071464377, 16574739071645600, true⟩, ⟨6277101735386680763835789423250135336555784349175788407310, 145269342146095779308626911, true⟩, ⟨6277101735386680763835789423335073177462642158599296196144, 435808026438287337925880714, true⟩⟩
def yc2_537 : YCell := ⟨⟨6277101735386680763835789423241129482789288380019901460480, 0, true⟩, ⟨6277101735386680763835789423241168168415516048153492066304, 0, true⟩, ⟨6277101735386680763835789423241148825602402214086696763392, 0, true⟩, ⟨6277101735386680763835789423285399031714015939825609900732, 5044326181950564, true⟩, ⟨6277101735386680763835789423246437731220725033596101268002, 63859380050609102, true⟩, ⟨6277101735386680763835789422953975008157909907540622540499, 16462873821315391, true⟩, ⟨6277101735386680763835789423249845036037674418247076570813, 145031176113833858165652010, true⟩, ⟨6277101735386680763835789423334202275908312365813160686654, 435093528341501574496956009, true⟩⟩
def yc2_538 : YCell := ⟨⟨6277101735386680763835789423241168168415516048153492058112, 0, true⟩, ⟨6277101735386680763835789423241206854041743716287082663936, 0, true⟩, ⟨6277101735386680763835789423241187511228629882220287361024, 0, true⟩, ⟨6277101735386680763835789423285417902540382860408785072957, 5012539292555452, true⟩, ⟨6277101735386680763835789423246190015804483784057675948874, 63859380050411976, true⟩, ⟨6277101735386680763835789422954036580826541973708586692559, 16351192815885483, true⟩, ⟨6277101735386680763835789423249555210008624400543032194154, 144794853085967917951934588, true⟩, ⟨6277101735386680763835789423333332797821162312701027556676, 434384559257903753855803744, true⟩⟩
def yc2_539 : YCell := ⟨⟨6277101735386680763835789423241206854041743716287082655744, 0, true⟩, ⟨6277101735386680763835789423241245539667971384420673261568, 0, true⟩, ⟨6277101735386680763835789423241226196854857550353877958656, 0, true⟩, ⟨6277101735386680763835789423285436652426603036169498935059, 4980760333441236, true⟩, ⟨6277101735386680763835789423245942360310614813207099082045, 63859380050214898, true⟩, ⟨6277101735386680763835789422954097729291278999588616754355, 16239694620332915, true⟩, ⟨6277101735386680763835789423249265854789723484578291619719, 144560365964519139026719500, true⟩, ⟨6277101735386680763835789423332464732164459564806805833371, 433681097893557417080158479, true⟩⟩
def yc2_540 : YCell := ⟨⟨6277101735386680763835789423241245539667971384420673253376, 0, true⟩, ⟨6277101735386680763835789423241284225294199052554263859200, 0, true⟩, ⟨6277101735386680763835789423241264882481085218487468556288, 0, true⟩, ⟨6277101735386680763835789423285455281401834354601757205393, 4948989246702155, true⟩, ⟨6277101735386680763835789423245694764325192378048701375649, 63859380050017868, true⟩, ⟨6277101735386680763835789422954158454239095832277038734196, 16128377805358806, true⟩, ⟨6277101735386680763835789423248976966716192914856208148580, 144327707715410345950037996, true⟩, ⟨6277101735386680763835789423331598067943867855640555419953, 432983123146231037850113968, true⟩⟩
def yc2_541 : YCell := ⟨⟨6277101735386680763835789423241284225294199052554263851008, 0, true⟩, ⟨6277101735386680763835789423241322910920426720687854456832, 0, true⟩, ⟨6277101735386680763835789423241303568107312886621059153920, 0, true⟩, ⟨6277101735386680763835789423285473789495032754359466796453, 4917225974585801, true⟩, ⟨6277101735386680763835789423245447227434958991852709741344, 63859380049820884, true⟩, ⟨6277101735386680763835789422954218756351609286613478403951, 16017240947336132, true⟩, ⟨6277101735386680763835789423248688542137258597658751185819, 144096871368056929239646964, true⟩, ⟨6277101735386680763835789423330732794207064904048184531671, 432290614104170787718940871, true⟩⟩
def yc2_542 : YCell := ⟨⟨6277101735386680763835789423241322910920426720687854448640, 0, true⟩, ⟨6277101735386680763835789423241361596546654388821445054464, 0, true⟩, ⟨6277101735386680763835789423241342253733540554754649751552, 0, true⟩, ⟨6277101735386680763835789423285492176734952550236154627211, 4885470459491842, true⟩, ⟨6277101735386680763835789423245199749227320202255565808238, 63859380049623947, true⟩, ⟨6277101735386680763835789422954278636305098566733024409458, 15906282628257835, true⟩, ⟨6277101735386680763835789423248400577416024524885986855033, 143867850014957874032242801, true⟩, ⟨6277101735386680763835789423329868900043362685729891539313, 431603550044873622096728383, true⟩⟩
def yc2_543 : YCell := ⟨⟨6277101735386680763835789423241361596546654388821445046272, 0, true⟩, ⟨6277101735386680763835789423241400282172882056955035652096, 0, true⟩, ⟨6277101735386680763835789423241380939359768222888240349184, 0, true⟩, ⟨6277101735386680763835789423285510443150146755771345301288, 4853722643970737, true⟩, ⟨6277101735386680763835789423244952329290339386899747005711, 63859380049427057, true⟩, ⟨6277101735386680763835789422954338094770525503360358297653, 15795501435685231, true⟩, ⟨6277101735386680763835789423248113068929347009787746199175, 143640636811292839234287581, true⟩, ⟨6277101735386680763835789423329006374583330140435169571737, 430921910433878517702862723, true⟩⟩
def yc2_544 : YCell := ⟨⟨6277101735386680763835789423241400282172882056955035643904, 0, true⟩, ⟨6277101735386680763835789423241438967799109725088626249728, 0, true⟩, ⟨6277101735386680763835789423241419624985995891021830946816, 0, true⟩, ⟨6277101735386680763835789423285528588768967403134026778857, 4821982470722482, true⟩, ⟨6277101735386680763835789423244704967212732571241570059710, 63859380049230212, true⟩, ⟨6277101735386680763835789422954397132413554606854810410402, 15684895962696848, true⟩, ⟨6277101735386680763835789423247826013067709720991112116665, 143415224974526782552077952, true⟩, ⟨6277101735386680763835789423328145206998418274045267324208, 430245674923580347656233837, true⟩⟩
def yc2_545 : YCell := ⟨⟨6277101735386680763835789423241438967799109725088626241536, 0, true⟩, ⟨6277101735386680763835789423241477653425337393222216847360, 0, true⟩, ⟨6277101735386680763835789423241458310612223559155421544448, 0, true⟩, ⟨6277101735386680763835789423285546613619565860411888566954, 4790249882595339, true⟩, ⟨6277101735386680763835789423244457662583863266821747486108, 63859380049033413, true⟩, ⟨6277101735386680763835789422954455749894572937562434058015, 15574464807837505, true⟩, ⟨6277101735386680763835789423247539406235099509108814714893, 143191607784012754552893152, true⟩, ⟨6277101735386680763835789423327285386500587638398375118894, 429574823352038263658679437, true⟩⟩
def yc2_546 : YCell := ⟨⟨6277101735386680763835789423241477653425337393222216839168, 0, true⟩, ⟨6277101735386680763835789423241516339051565061355807444992, 0, true⟩, ⟨6277101735386680763835789423241496996238451227289012142080, 0, true⟩, ⟨6277101735386680763835789423285564517729893146780924678001, 4758524822584583, true⟩, ⟨6277101735386680763835789423244210414993737323421383617761, 63859380048836660, true⟩, ⟨6277101735386680763835789422954513947868709796141755007329, 15464206575067791, true⟩, ⟨6277101735386680763835789423247253244848883018863813873917, 142969778580603588416275026, true⟩, ⟨6277101735386680763835789423326426902341938167663372595964, 428909335741810765248825057, true⟩⟩
def yc2_547 : YCell := ⟨⟨6277101735386680763835789423241516339051565061355807436800, 0, true⟩, ⟨6277101735386680763835789423241555024677792729489398042624, 0, true⟩, ⟨6277101735386680763835789423241535681864678895422602739712, 0, true⟩, ⟨6277101735386680763835789423285582301127700244643340970033, 4726807233831257, true⟩, ⟨6277101735386680763835789423243963224032997807527224484934, 63859380048639952, true⟩, ⟨6277101735386680763835789422954571726985856232008069148527, 15354119873713865, true⟩, ⟨6277101735386680763835789423246967525339684075211955462012, 142749730766266212108738248, true⟩, ⟨6277101735386680763835789423325569743814341336707797360249, 428249192298798636326214723, true⟩⟩
def yc2_548 : YCell := ⟨⟨6277101735386680763835789423241555024677792729489398034432, 0, true⟩, ⟨6277101735386680763835789423241593710304020397622988640256, 0, true⟩, ⟨6277101735386680763835789423241574367490906563556193337344, 0, true⟩, ⟨6277101735386680763835789423285599963840538409621893408497, 4695097059620926, true⟩, ⟨6277101735386680763835789423243716089292919894925951431776, 63859380048443288, true⟩, ⟨6277101735386680763835789422954629087890684373885183090971, 15244203318417553, true⟩, ⟨6277101735386680763835789423246682244151261836693552937813, 142531457803700107283319471, true⟩, ⟨6277101735386680763835789423324713900249074621152589787653, 427594373411100321849958393, true⟩⟩
def yc2_549 : YCell := ⟨⟨6277101735386680763835789423241593710304020397622988632064, 0, true⟩, ⟨6277101735386680763835789423241632395930248065756579237888, 0, true⟩, ⟨6277101735386680763835789423241613053117134231689783934976, 0, true⟩, ⟨6277101735386680763835789423285617505895759477995100398560, 4663394243382435, true⟩, ⟨6277101735386680763835789423243469010365405783030415122823, 63859380048246669, true⟩, ⟨6277101735386680763835789422954686031222666582200361571769, 15134455529086778, true⟩, ⟨6277101735386680763835789423246397397740389709299442324472, 142314953215958335906305927, true⟩, ⟨6277101735386680763835789423323859361016458238970257947629, 426944859647875007718917762, true⟩⟩
def yc2_550 : YCell := ⟨⟨6277101735386680763835789423241632395930248065756579229696, 0, true⟩, ⟨6277101735386680763835789423241671081556475733890169835520, 0, true⟩, ⟨6277101735386680763835789423241651738743361899823374532608, 0, true⟩, ⟨6277101735386680763835789423285634927320516171573395108592, 4631698728686688, true⟩, ⟨6277101735386680763835789423243221986842979622937809939503, 63859380048050094, true⟩, ⟨6277101735386680763835789422954742557616094424399880681900, 15024875130846335, true⟩, ⟨6277101735386680763835789423246112982576735010694029509611, 142100210586076156637834562, true⟩, ⟨6277101735386680763835789423323006115525494143154019503045, 426300631758228469913503667, true⟩⟩
def yc2_551 : YCell := ⟨⟨6277101735386680763835789423241671081556475733890169827328, 0, true⟩, ⟨6277101735386680763835789423241709767182703402023760433152, 0, true⟩, ⟨6277101735386680763835789423241690424369589567956965130240, 0, true⟩, ⟨6277101735386680763835789423285652228141762400152995772946, 4600010459245418, true⟩, ⟨6277101735386680763835789423242975018318782469270955147897, 63859380047853562, true⟩, ⟨6277101735386680763835789422954798667700097474694408444537, 14915460753988972, true⟩, ⟨6277101735386680763835789423245828995142739376401668902324, 141887223556700445119593147, true⟩, ⟨6277101735386680763835789423322154153223507240276937681185, 425661670670101335358779422, true⟩⟩
def yc2_552 : YCell := ⟨⟨6277101735386680763835789423241709767182703402023760424960, 0, true⟩, ⟨6277101735386680763835789423241748452808931070157351030784, 0, true⟩, ⟨6277101735386680763835789423241729109995817236090555727872, 0, true⟩, ⟨6277101735386680763835789423285669408386253561508622888852, 4568329378909964, true⟩, ⟨6277101735386680763835789423242728104386567248289891242443, 63859380047657075, true⟩, ⟨6277101735386680763835789422954854362098661939161218051139, 14806211033926746, true⟩, ⟨6277101735386680763835789423245545431933499902857882959353, 141675985829723408845910995, true⟩, ⟨6277101735386680763835789423321303463595788819645579852270, 425027957489170226537732966, true⟩⟩
def yc2_553 : YCell := ⟨⟨6277101735386680763835789423241748452808931070157351022592, 0, true⟩, ⟨6277101735386680763835789423241787138435158738290941628416, 0, true⟩, ⟨6277101735386680763835789423241767795622044904224146325504, 0, true⟩, ⟨6277101735386680763835789423285686468080546839039662848639, 4536655431670066, true⟩, ⟨6277101735386680763835789423242481244640693742568562049150, 63859380047460630, true⟩, ⟨6277101735386680763835789422954909641430649107616643185221, 14697124611142746, true⟩, ⟨6277101735386680763835789423245262289456651016681080857425, 141466491165922651793186738, true⟩, ⟨6277101735386680763835789423320454036165242161115173546488, 424399473497767955379560197, true⟩⟩
def yc2_554 : YCell := ⟨⟨6277101735386680763835789423241787138435158738290941620224, 0, true⟩, ⟨6277101735386680763835789423241825824061386406424532226048, 0, true⟩, ⟨6277101735386680763835789423241806481248272572357736923136, 0, true⟩, ⟨6277101735386680763835789423285703407251001496612052280170, 4504988561652650, true⟩, ⟨6277101735386680763835789423242234438676123598813896051680, 63859380047264228, true⟩, ⟨6277101735386680763835789422954964506309813631806431220851, 14588200131143088, true⟩, ⟨6277101735386680763835789423244979564232247062679474960994, 141258733384602374592333474, true⟩, ⟨6277101735386680763835789423319605860492030299110355857197, 423776200153807123777000405, true⟩⟩
def yc2_555 : YCell := ⟨⟨6277101735386680763835789423241825824061386406424532217856, 0, true⟩, ⟨6277101735386680763835789423241864509687614074558122823680, 0, true⟩, ⟨6277101735386680763835789423241845166874500240491327520768, 0, true⟩, ⟨6277101735386680763835789423285720225923779171553592457836, 4473328713120630, true⟩, ⟨6277101735386680763835789423241987686088415344941847406562, 63859380047067868, true⟩, ⟨6277101735386680763835789422955018957344821634037279720419, 14479436244409204, true⟩, ⟨6277101735386680763835789423244697252792645604569905788409, 141052706363239462447507115, true⟩, ⟨6277101735386680763835789423318758926173225924781648339438, 423158119089718387342521326, true⟩⟩
def yc2_556 : YCell := ⟨⟨6277101735386680763835789423241864509687614074558122815488, 0, true⟩, ⟨6277101735386680763835789423241903195313841742691713421312, 0, true⟩, ⟨6277101735386680763835789423241883852500727908624918118400, 0, true⟩, ⟨6277101735386680763835789423285736924124844164621692874058, 4441675830471709, true⟩, ⟨6277101735386680763835789423241740986473719433462690811774, 63859380046871551, true⟩, ⟨6277101735386680763835789422955072995139268643431479787398, 14370831606350462, true⟩, ⟨6277101735386680763835789423244415351682391429093397824906, 140848404037134000486206707, true⟩, ⟨6277101735386680763835789423317913222842463398352124448932, 422545212111402001458620104, true⟩⟩
def yc2_557 : YCell := ⟨⟨6277101735386680763835789423241903195313841742691713413120, 0, true⟩, ⟨6277101735386680763835789423241941880940069410825304018944, 0, true⟩, ⟨6277101735386680763835789423241922538126955576758508716032, 0, true⟩, ⟨6277101735386680763835789423285753501879963727916159660295, 4410029858237192, true⟩, ⟨6277101735386680763835789423241494339428773297046526492604, 63859380046675276, true⟩, ⟨6277101735386680763835789422955126620291697363953859102209, 14262384877257065, true⟩, ⟨6277101735386680763835789423244133857458101245960580723782, 140645820399062928543465010, true⟩, ⟨6277101735386680763835789423317068740169592848953673145558, 421937461197188785630395011, true⟩⟩
def yc2_558 : YCell := ⟨⟨6277101735386680763835789423241941880940069410825304010752, 0, true⟩, ⟨6277101735386680763835789423241980566566297078958894616576, 0, true⟩, ⟨6277101735386680763835789423241961223753183244892099313664, 0, true⟩, ⟨6277101735386680763835789423285769959214708350344510438436, 4378390741080795, true⟩, ⟨6277101735386680763835789423241247744550896421871891958768, 63859380046479042, true⟩, ⟨6277101735386680763835789422955179833395615273925579588852, 14154094722253222, true⟩, ⟨6277101735386680763835789423243852766688349077789808713422, 140444949498936393679134595, true⟩, ⟨6277101735386680763835789423316225467860336344441357114478, 421334848496809181037403767, true⟩⟩
def yc2_559 : YCell := ⟨⟨6277101735386680763835789423241980566566297078958894608384, 0, true⟩, ⟨6277101735386680763835789423242019252192524747092485214208, 0, true⟩, ⟨6277101735386680763835789423241999909379410913025689911296, 0, true⟩, ⟨6277101735386680763835789423285786296154452040542577414320, 4346758423797471, true⟩, ⟨6277101735386680763835789423241001201437985440219105746852, 63859380046282849, true⟩, ⟨6277101735386680763835789422955232635039512057687190487613, 14045959811250658, true⟩, ⟨6277101735386680763835789423243572075953552329954854893493, 140245785443461488085398654, true⟩, ⟨6277101735386680763835789423315383395655946100936495654692, 420737356330384464256195944, true⟩⟩
def yc2_560 : YCell := ⟨⟨6277101735386680763835789423242019252192524747092485206016, 0, true⟩, ⟨6277101735386680763835789423242057937818752415226075811840, 0, true⟩, ⟨6277101735386680763835789423242038595005638581159280508928, 0, true⟩, ⟨6277101735386680763835789423285802512724372607478695623652, 4315132851312232, true⟩, ⟨6277101735386680763835789423240754709688509238897884315233, 63859380046086697, true⟩, ⟨6277101735386680763835789422955285025806876871115278763575, 13937978818902360, true⟩, ⟨6277101735386680763835789423243291781845858533799996436845, 140048322395805143788043976, true⟩, ⟨6277101735386680763835789423314542513332864712471920284748, 420144967187415431364131909, true⟩⟩
def yc2_561 : YCell := ⟨⟨6277101735386680763835789423242057937818752415226075803648, 0, true⟩, ⟨6277101735386680763835789423242096623444980083359666409472, 0, true⟩, ⟨6277101735386680763835789423242077280631866249292871106560, 0, true⟩, ⟨6277101735386680763835789423285818608949451938814754827292, 4283513968678982, true⟩, ⟨6277101735386680763835789423240508268901504082291211079749, 63859380045890586, true⟩, ⟨6277101735386680763835789422955337006276215442183592644858, 13830150424556638, true⟩, ⟨6277101735386680763835789423243011880969032758816519834501, 139852554575262276524837810, true⟩, ⟨6277101735386680763835789423313702810702387387521490477715, 419557663725786829574513413, true⟩⟩
def yc2_562 : YCell := ⟨⟨6277101735386680763835789423242096623444980083359666401280, 0, true⟩, ⟨6277101735386680763835789423242135309071207751493257007104, 0, true⟩, ⟨6277101735386680763835789423242115966258093917426461704192, 0, true⟩, ⟨6277101735386680763835789423285834584854476276605497650697, 4251901721079349, true⟩, ⟨6277101735386680763835789423240261878676568756349166851121, 63859380045694515, true⟩, ⟨6277101735386680763835789422955388577021067006160834985657, 13722473312211447, true⟩, ⟨6277101735386680763835789423242732369938345681396040235995, 139658476256931065052751978, true⟩, ⟨6277101735386680763835789423312864277610326155260051682198, 418975428770793195158255917, true⟩⟩
def yc2_563 : YCell := ⟨⟨6277101735386680763835789423242135309071207751493256998912, 0, true⟩, ⟨6277101735386680763835789423242173994697435419626847604736, 0, true⟩, ⟨6277101735386680763835789423242154651884321585560052301824, 0, true⟩, ⟨6277101735386680763835789423285850440464036490863784457939, 4220296053821532, true⟩, ⟨6277101735386680763835789423240015538613859725493782996704, 63859380045498483, true⟩, ⟨6277101735386680763835789422955439738610021078084386733899, 13614946170469003, true⟩, ⟨6277101735386680763835789423242453245380462305878079592388, 139466081771385377581635772, true⟩, ⟨6277101735386680763835789423312026903936676028706169751378, 418398245314156132744907299, true⟩⟩
def yc2_564 : YCell := ⟨⟨6277101735386680763835789423242173994697435419626847596544, 0, true⟩, ⟨6277101735386680763835789423242212680323663087760438202368, 0, true⟩, ⟨6277101735386680763835789423242193337510549253693642899456, 0, true⟩, ⟨6277101735386680763835789423285866175802528350667776676232, 4188696912339145, true⟩, ⟨6277101735386680763835789423239769248314086307307001373483, 63859380045302492, true⟩, ⟨6277101735386680763835789422955490491606734062386677338680, 13507567692490654, true⟩, ⟨6277101735386680763835789423242174503933331332276215346163, 139275365504355666769699186, true⟩, ⟨6277101735386680763835789423311190679595283107900577012703, 417826096513067000309097541, true⟩⟩
def yc2_565 : YCell := ⟨⟨6277101735386680763835789423242212680323663087760438194176, 0, true⟩, ⟨6277101735386680763835789423242251365949890755894028800000, 0, true⟩, ⟨6277101735386680763835789423242232023136776921827233497088, 0, true⟩, ⟨6277101735386680763835789423285881790894152792951403687154, 4157104242190066, true⟩, ⟨6277101735386680763835789423239523007378505862809303211205, 63859380045106539, true⟩, ⟨6277101735386680763835789422955540836569945701044440613776, 13400336575952037, true⟩, ⟨6277101735386680763835789423241896142246075159184696810769, 139086321896412894260046377, true⟩, ⟨6277101735386680763835789423310355594533514588626021406520, 417258965689238682780139116, true⟩⟩
def yc2_566 : YCell := ⟨⟨6277101735386680763835789423242251365949890755894028791808, 0, true⟩, ⟨6277101735386680763835789423242290051576118424027619397632, 0, true⟩, ⟨6277101735386680763835789423242270708763004589960824094720, 0, true⟩, ⟨6277101735386680763835789423285897285762916188913161092573, 4125517989055300, true⟩, ⟨6277101735386680763835789423239276815408919003303423755037, 63859380044910626, true⟩, ⟨6277101735386680763835789422955590774053495360944773668596, 13293251522998503, true⟩, ⟨6277101735386680763835789423241618156978880517753736507125, 138898945442653537468894834, true⟩, ⟨6277101735386680763835789423309521638731930664333140495588, 416696836327960612406684485, true⟩⟩
def yc2_567 : YCell := ⟨⟨6277101735386680763835789423242290051576118424027619389440, 0, true⟩, ⟨6277101735386680763835789423242328737202346092161209995264, 0, true⟩, ⟨6277101735386680763835789423242309394389232258094414692352, 0, true⟩, ⟨6277101735386680763835789423285912660432630608088681082554, 4093938098737833, true⟩, ⟨6277101735386680763835789423239030672007664813052340060698, 63859380044714751, true⟩, ⟨6277101735386680763835789422955640304606338161508185563117, 13186311240200777, true⟩, ⟨6277101735386680763835789423241340544802889731007698577056, 138713230692389239899992145, true⟩, ⟨6277101735386680763835789423308688802203958304095026705381, 416139692077167719699976419, true⟩⟩
def yc2_568 : YCell := ⟨⟨6277101735386680763835789423242328737202346092161209987072, 0, true⟩, ⟨6277101735386680763835789423242367422828573760294800592896, 0, true⟩, ⟨6277101735386680763835789423242348080015459926228005289984, 0, true⟩, ⟨6277101735386680763835789423285927914926914080190477892739, 4062364517161506, true⟩, ⟨6277101735386680763835789423238784576777616086086302525653, 63859380044518915, true⟩, ⟨6277101735386680763835789422955689428772560943785089375513, 13079514438510935, true⟩, ⟨6277101735386680763835789423241063302400092587750522943166, 138529172248842573594168858, true⟩, ⟨6277101735386680763835789423307857074995566874323499803710, 415587516746527720782506557, true⟩⟩
def yc2_569 : YCell := ⟨⟨6277101735386680763835789423242367422828573760294800584704, 0, true⟩, ⟨6277101735386680763835789423242406108454801428428391190528, 0, true⟩, ⟨6277101735386680763835789423242386765641687594361595887616, 0, true⟩, ⟨6277101735386680763835789423285943049269190854439193008571, 4030797190369882, true⟩, ⟨6277101735386680763835789423238538529322174581523785798598, 63859380044323117, true⟩, ⟨6277101735386680763835789422955738147091398081011318846148, 12972859833218578, true⟩, ⟨6277101735386680763835789423240786426463218826142144111410, 138346764768841605684862210, true⟩, ⟨6277101735386680763835789423307026447184945589498363308443, 415040294306524817054586614, true⟩⟩
def yc2_570 : YCell := ⟨⟨6277101735386680763835789423242406108454801428428391182336, 0, true⟩, ⟨6277101735386680763835789423242444794081029096561981788160, 0, true⟩, ⟨6277101735386680763835789423242425451267915262495186485248, 0, true⟩, ⟨6277101735386680763835789423285958063482691656794388767662, 3999236064525125, true⟩, ⟨6277101735386680763835789423238292529245266290829045603885, 63859380044127356, true⟩, ⟨6277101735386680763835789422955786460097247132800955524734, 12866346143907322, true⟩, ⟨6277101735386680763835789423240509913695631222075595446037, 138166002962520531156842447, true⟩, ⟨6277101735386680763835789423306196908882182777298717312323, 414498008887561593470527325, true⟩⟩
def yc2_571 : YCell := ⟨⟨6277101735386680763835789423242444794081029096561981779968, 0, true⟩, ⟨6277101735386680763835789423242483479707256764695572385792, 0, true⟩, ⟨6277101735386680763835789423242464136894142930628777082880, 0, true⟩, ⟨6277101735386680763835789423285972957590453944719048698640, 3967681085906880, true⟩, ⟨6277101735386680763835789423238046576151336722852782337204, 63859380043931633, true⟩, ⟨6277101735386680763835789422955834368319684342652244732264, 12759972094411477, true⟩, ⟨6277101735386680763835789423240233760811219272322739730766, 137986881593024271460925870, true⟩, ⟨6277101735386680763835789423305368450228946928040150166510, 413960644779072814382777592, true⟩⟩
def yc2_572 : YCell := ⟨⟨6277101735386680763835789423242483479707256764695572377600, 0, true⟩, ⟨6277101735386680763835789423242522165333484432829162983424, 0, true⟩, ⟨6277101735386680763835789423242502822520370598762367680512, 0, true⟩, ⟨6277101735386680763835789423285987731615322159688741872408, 3936132200911159, true⟩, ⟨6277101735386680763835789423237800669645346203245452599662, 63859380043735947, true⟩, ⟨6277101735386680763835789422955881872283479980290699523842, 12653736412773028, true⟩, ⟨6277101735386680763835789423239957964534293466322896169795, 137809395476215233002550650, true⟩, ⟨6277101735386680763835789423304541061398169510040619483597, 413428186428645699007651932, true⟩⟩
def yc2_573 : YCell := ⟨⟨6277101735386680763835789423242522165333484432829162975232, 0, true⟩, ⟨6277101735386680763835789423242560850959712100962753581056, 0, true⟩, ⟨6277101735386680763835789423242541508146598266895958278144, 0, true⟩, ⟨6277101735386680763835789423286002385579947977470424070429, 3904589356049232, true⟩, ⟨6277101735386680763835789423237554809332765187756020265585, 63859380043540297, true⟩, ⟨6277101735386680763835789422955928972508613529764254501658, 12547637831198847, true⟩, ⟨6277101735386680763835789423239682521599480142855943008046, 137633539480381664177313563, true⟩, ⟨6277101735386680763835789423303714732593729539639759998350, 412900618441144992531940672, true⟩⟩
def yc2_574 : YCell := ⟨⟨6277101735386680763835789423242560850959712100962753572864, 0, true⟩, ⟨6277101735386680763835789423242599536585939769096344178688, 0, true⟩, ⟨6277101735386680763835789423242580193772825935029548875776, 0, true⟩, ⟨6277101735386680763835789423286016919506790556051086587484, 3873052497946524, true⟩, ⟨6277101735386680763835789423237308994819569591364980702798, 63859380043344684, true⟩, ⟨6277101735386680763835789422955975669510288723730665701280, 12441675086018134, true⟩, ⟨6277101735386680763835789423239407428751616921197655426088, 137459308525954816099893426, true⟩, ⟨6277101735386680763835789423302889454050139874664897252477, 412377925577864448299680262, true⟩⟩
def yc2_575 : YCell := ⟨⟨6277101735386680763835789423242599536585939769096344170496, 0, true⟩, ⟨6277101735386680763835789423242638222212167437229934776320, 0, true⟩, ⟨6277101735386680763835789423242618879399053603163139473408, 0, true⟩, ⟨6277101735386680763835789423286031333418116781260968758364, 3841521573341514, true⟩, ⟨6277101735386680763835789423237063225712236132520845538349, 63859380043149107, true⟩, ⟨6277101735386680763835789422956021963798948424897424539181, 12335846917640119, true⟩, ⟨6277101735386680763835789423239132682745648701736869773228, 137286697585222320048527396, true⟩, ⟨6277101735386680763835789423302065216032235216282540293898, 411860092755666960145582173, true⟩⟩
def yc2_576 : YCell := ⟨⟨6277101735386680763835789423242638222212167437229934768128, 0, true⟩, ⟨6277101735386680763835789423242676907838395105363525373952, 0, true⟩, ⟨6277101735386680763835789423242657565025281271296730071040, 0, true⟩, ⟨6277101735386680763835789423286045627336001510260820780786, 3809996529084637, true⟩, ⟨6277101735386680763835789423236817501617737689556837541523, 63859380042953566, true⟩, ⟨6277101735386680763835789422956067855880289355965269443929, 12230152070511995, true⟩, ⟨6277101735386680763835789423238858280346524231629300429821, 137115701682049773367646354, true⟩, ⟨6277101735386680763835789423301242008834861805959832263675, 411347105046149320102939048, true⟩⟩
def yc2_577 : YCell := ⟨⟨6277101735386680763835789423242676907838395105363525365760, 0, true⟩, ⟨6277101735386680763835789423242715593464622773497115971584, 0, true⟩, ⟨6277101735386680763835789423242696250651508939430320668672, 0, true⟩, ⟨6277101735386680763835789423286059801282327812618197122306, 3778477312137199, true⟩, ⟨6277101735386680763835789423236571822143538673916275468730, 63859380042758061, true⟩, ⟨6277101735386680763835789422956113346255276677989252425159, 12124589293077086, true⟩, ⟨6277101735386680763835789423238584218329093224703768360666, 136946315891604901153292310, true⟩, ⟨6277101735386680763835789423300419822782568785183236056210, 410838947674814703459876914, true⟩⟩
def yc2_578 : YCell := ⟨⟨6277101735386680763835789423242715593464622773497115963392, 0, true⟩, ⟨6277101735386680763835789423242754279090850441630706569216, 0, true⟩, ⟨6277101735386680763835789423242734936277736607563911266304, 0, true⟩, ⟨6277101735386680763835789423286073855278787209160134853597, 3746963869570282, true⟩, ⟨6277101735386680763835789423236326186897590417019794239754, 63859380042562591, true⟩, ⟨6277101735386680763835789422956158435420158418547932465331, 12019157337733236, true⟩, ⟨6277101735386680763835789423238310493478004032657984929265, 136778535340082105012187022, true⟩, ⟨6277101735386680763835789423299598648229301209045885762006, 410335606020246315036561049, true⟩⟩
def yc2_579 : YCell := ⟨⟨6277101735386680763835789423242754279090850441630706561024, 0, true⟩, ⟨6277101735386680763835789423242792964717078109764297166848, 0, true⟩, ⟨6277101735386680763835789423242773621903964275697501863936, 0, true⟩, ⟨6277101735386680763835789423286087789346879908695425867729, 3715456148563675, true⟩, ⟨6277101735386680763835789423236080595488326569069171028950, 63859380042367155, true⟩, ⟨6277101735386680763835789422956203123866479750798589141443, 11913854960791482, true⟩, ⟨6277101735386680763835789423238037102587601860811241674362, 136612355204433357396450883, true⟩, ⟨6277101735386680763835789423298778475558094693505655997298, 409837065613300072189352634, true⟩⟩
def yc2_580 : YCell := ⟨⟨6277101735386680763835789423242792964717078109764297158656, 0, true⟩, ⟨6277101735386680763835789423242831650343305777897887764480, 0, true⟩, ⟨6277101735386680763835789423242812307530191943831092461568, 0, true⟩, ⟨6277101735386680763835789423286101603507915042297946421405, 3683954096404783, true⟩, ⟨6277101735386680763835789423235835047524658515147049723006, 63859380042171754, true⟩, ⟨6277101735386680763835789422956247412081097123198774822159, 11808680922434864, true⟩, ⟨6277101735386680763835789423237764042461827520374167239641, 136447770712100790201483603, true⟩, ⟨6277101735386680763835789423297959295180771672194432693134, 409343312136302370604450794, true⟩⟩
def yc2_581 : YCell := ⟨⟨6277101735386680763835789423242831650343305777897887756288, 0, true⟩, ⟨6277101735386680763835789423242870335969533446031478362112, 0, true⟩, ⟨6277101735386680763835789423242850993156419611964683059200, 0, true⟩, ⟨6277101735386680763835789423286115297783010895540041913542, 3652457660487560, true⟩, ⟨6277101735386680763835789423235589542615970801791646079563, 63859380041976387, true⟩, ⟨6277101735386680763835789422956291300546192241903539398367, 11703633986677532, true⟩, ⟨6277101735386680763835789423237491309914116712101732539389, 136284777140752722919603164, true⟩, ⟨6277101735386680763835789423297141097537639247377128592377, 408854331422258168758809476, true⟩⟩
def yc2_582 : YCell := ⟨⟨6277101735386680763835789423242870335969533446031478353920, 0, true⟩, ⟨6277101735386680763835789423242909021595761114165068959744, 0, true⟩, ⟨6277101735386680763835789423242889678782647280098273656832, 0, true⟩, ⟨6277101735386680763835789423286128872193095138355304564240, 3620966788311441, true⟩, ⟨6277101735386680763835789423235344080372116579649330240679, 63859380041781055, true⟩, ⟨6277101735386680763835789422956334789739285905562130421361, 11598712921324066, true⟩, ⟨6277101735386680763835789423237218901767299836097138525577, 136123369818021483603563936, true⟩, ⟨6277101735386680763835789423296323873097188619363346550943, 408370109454064450810691794, true⟩⟩
def yc2_583 : YCell := ⟨⟨6277101735386680763835789423242909021595761114165068951552, 0, true⟩, ⟨6277101735386680763835789423242947707221988782298659557376, 0, true⟩, ⟨6277101735386680763835789423242928364408874948231864254464, 0, true⟩, ⟨6277101735386680763835789423286142326758905052803811495244, 3589481427480273, true⟩, ⟨6277101735386680763835789423235098660403413057333002554188, 63859380041585756, true⟩, ⟨6277101735386680763835789422956377880133251694133265512740, 11493916497928978, true⟩, ⟨6277101735386680763835789423236946814853502319742148152536, 135963544121247461458602308, true⟩, ⟨6277101735386680763835789423295507612355796070298375431820, 407890632363742384375806909, true⟩⟩
def yc2_584 : YCell := ⟨⟨6277101735386680763835789423242947707221988782298659549184, 0, true⟩, ⟨6277101735386680763835789423242986392848216450432250155008, 0, true⟩, ⟨6277101735386680763835789423242967050035102616365454852096, 0, true⟩, ⟨6277101735386680763835789423286155661500987758467550874355, 3558001525701261, true⟩, ⟨6277101735386680763835789423234853282320636971358346749898, 63859380041390490, true⟩, ⟨6277101735386680763835789422956420572196329511581312316291, 11389243491756486, true⟩, ⟨6277101735386680763835789423236675046014045458212130957906, 135805295477222469537538935, true⟩, ⟨6277101735386680763835789423294692305837425485708323847930, 407415886431667408612616791, true⟩⟩
def yc2_585 : YCell := ⟨⟨6277101735386680763835789423242986392848216450432250146816, 0, true⟩, ⟨6277101735386680763835789423243025078474444118565840752640, 0, true⟩, ⟨6277101735386680763835789423243005735661330284499045449728, 0, true⟩, ⟨6277101735386680763835789423286168876439700435823857539273, 3526527030783907, true⟩, ⟨6277101735386680763835789423234607945735020065824251209616, 63859380041195257, true⟩, ⟨6277101735386680763835789422956462866392138984293727999327, 11284692681740447, true⟩, ⟨6277101735386680763835789423236403592099347762889983983857, 135648619361938483169103184, true⟩, ⟨6277101735386680763835789423293877944093332399741882925782, 406945858085815449507309537, true⟩⟩
def yc2_586 : YCell := ⟨⟨6277101735386680763835789423243025078474444118565840744448, 0, true⟩, ⟨6277101735386680763835789423243063764100671786699431350272, 0, true⟩, ⟨6277101735386680763835789423243044421287557952632636047360, 0, true⟩, ⟨6277101735386680763835789423286181971595210547247699370587, 3495057890638951, true⟩, ⟨6277101735386680763835789423234362650258244588171107592007, 63859380041000058, true⟩, ⟨6277101735386680763835789422956504763179692714818974659467, 11180262850444526, true⟩, ⟨6277101735386680763835789423236132449968826809927700559230, 135493511300338753881517515, true⟩, ⟨6277101735386680763835789423293064517701769540855032651900, 406480533901016261644552530, true⟩⟩
def yc2_587 : YCell := ⟨⟨6277101735386680763835789423243063764100671786699431342080, 0, true⟩, ⟨6277101735386680763835789423243102449726899454833021947904, 0, true⟩, ⟨6277101735386680763835789423243083106913785620766226644992, 0, true⟩, ⟨6277101735386680763835789423286194946987496055908612644028, 3463594053277340, true⟩, ⟨6277101735386680763835789423234117395502438796144902765353, 63859380040804890, true⟩, ⟨6277101735386680763835789422956546263013409392485153054388, 11075952784022606, true⟩, ⟨6277101735386680763835789423235861616490801583415542855825, 135339966866072087874911454, true⟩, ⟨6277101735386680763835789423292252017267693861318559541687, 406019900598216263624734348, true⟩⟩
def yc2_588 : YCell := ⟨⟨6277101735386680763835789423243102449726899454833021939712, 0, true⟩, ⟨6277101735386680763835789423243141135353127122966612545536, 0, true⟩, ⟨6277101735386680763835789423243121792540013288899817242624, 0, true⟩, ⟨6277101735386680763835789423286207802636345642466663273206, 3432135466809167, true⟩, ⟨6277101735386680763835789423233872181080172477672333464659, 63859380040609755, true⟩, ⟨6277101735386680763835789422956587366343126761293501685394, 10971761272179346, true⟩, ⟨6277101735386680763835789423235591088542395307792733896560, 135187981681249326029231016, true⟩, ⟨6277101735386680763835789423291440433422475034450132663893, 405563945043747978087693034, true⟩⟩
def yc2_589 : YCell := ⟨⟨6277101735386680763835789423243141135353127122966612537344, 0, true⟩, ⟨6277101735386680763835789423243179820979354791100203143168, 0, true⟩, ⟨6277101735386680763835789423243160478166240957033407840256, 0, true⟩, ⟨6277101735386680763835789423286220538561358919541833386763, 3400682079442638, true⟩, ⟨6277101735386680763835789423233627006604452484134152077765, 63859380040414651, true⟩, ⟨6277101735386680763835789422956628073614114445697124983828, 10867687108130976, true⟩, ⟨6277101735386680763835789423235320863009438763637090847640, 135037551416203484954823217, true⟩, ⟨6277101735386680763835789423290629756823605401983203517133, 405112654248610454864469637, true⟩⟩
def yc2_590 : YCell := ⟨⟨6277101735386680763835789423243179820979354791100203134976, 0, true⟩, ⟨6277101735386680763835789423243218506605582459233793740800, 0, true⟩, ⟨6277101735386680763835789423243199163792468625166998437888, 0, true⟩, ⟨6277101735386680763835789423286233154781946644058395598198, 3369233839483037, true⟩, ⟨6277101735386680763835789423233381871688718275087909941724, 63859380040219579, true⟩, ⟨6277101735386680763835789422956668385267086635273456146486, 10763729088566317, true⟩, ⟨6277101735386680763835789423235050936786374079806357777783, 134888671789253264242165170, true⟩, ⟨6277101735386680763835789423289819978154411350491004307562, 404666015367759792726495497, true⟩⟩
def yc2_591 : YCell := ⟨⟨6277101735386680763835789423243218506605582459233793732608, 0, true⟩, ⟨6277101735386680763835789423243257192231810127367384338432, 0, true⟩, ⟨6277101735386680763835789423243237849418696293300589035520, 0, true⟩, ⟨6277101735386680763835789423286245651317330927385785269223, 3337790695331687, true⟩, ⟨6277101735386680763835789423233136775946837475901723363509, 63859380040024538, true⟩, ⟨6277101735386680763835789422956708301738214628714838188709, 10659886013607921, true⟩, ⟨6277101735386680763835789423234781306776158997498955792293, 134741338566467619794543498, true⟩, ⟨6277101735386680763835789423289011088123766103568798351091, 404224015699402859383630481, true⟩⟩
def yc2_592 : YCell := ⟨⟨6277101735386680763835789423243257192231810127367384330240, 0, true⟩, ⟨6277101735386680763835789423243295877858037795500974936064, 0, true⟩, ⟨6277101735386680763835789423243276535044923961434179633152, 0, true⟩, ⟨6277101735386680763835789423286258028186545443375018642403, 3306352595484928, true⟩, ⟨6277101735386680763835789423232891718993101446350228746285, 63859380039829528, true⟩, ⟨6277101735386680763835789422956747823459139238120883245047, 10556156686773521, true⟩, ⟨6277101735386680763835789423234511969890171600230467263284, 134595547561435274761064753, true⟩, ⟨6277101735386680763835789423288203077465803911763332764062, 403786642684305824283194245, true⟩⟩
def yc2_593 : YCell := ⟨⟨6277101735386680763835789423243295877858037795500974927872, 0, true⟩, ⟨6277101735386680763835789423243334563484265463634565533696, 0, true⟩, ⟨6277101735386680763835789423243315220671151629567770230784, 0, true⟩, ⟨6277101735386680763835789423286270285408435634043126844044, 3274919488533090, true⟩, ⟨6277101735386680763835789423232646700442220865044810868158, 63859380039634548, true⟩, ⟨6277101735386680763835789422956786950856983053461168751394, 10452539914937574, true⟩, ⟨6277101735386680763835789423234242923048115503093417239702, 134451294635035925306253844, true⟩, ⟨6277101735386680763835789423287395936939635620352182693317, 403353883905107775918761519, true⟩⟩
def yc2_594 : YCell := ⟨⟨6277101735386680763835789423243334563484265463634565525504, 0, true⟩, ⟨6277101735386680763835789423243373249110493131768156131328, 0, true⟩, ⟨6277101735386680763835789423243353906297379297701360828416, 0, true⟩, ⟨6277101735386680763835789423286282423001658913397945432791, 3243491323159464, true⟩, ⟨6277101735386680763835789423232401719909321319953936219576, 63859380039439599, true⟩, ⟨6277101735386680763835789422956825684354362569431431953175, 10349034508293040, true⟩, ⟨6277101735386680763835789423233974163177925496854266735941, 134308575695214197628368273, true⟩, ⟨6277101735386680763835789423286589657329065601634731182036, 402925727085642592885104806, true⟩⟩
def yc2_595 : YCell := ⟨⟨6277101735386680763835789423243373249110493131768156123136, 0, true⟩, ⟨6277101735386680763835789423243411934736720799901746728960, 0, true⟩, ⟨6277101735386680763835789423243392591923606965834951426048, 0, true⟩, ⟨6277101735386680763835789423286294440984684868883337635899, 3212068048139301, true⟩, ⟨6277101735386680763835789423232156777009938915244967897902, 63859380039244679, true⟩, ⟨6277101735386680763835789422956864024369400173685667831241, 10245639280313372, true⟩, ⟨6277101735386680763835789423233705687215673640070656075877, 134167386696757670690822328, true⟩, ⟨6277101735386680763835789423285784229442310031283899201843, 402502160090273012072466970, true⟩⟩
def yc2_596 : YCell := ⟨⟨6277101735386680763835789423243411934736720799901746720768, 0, true⟩, ⟨6277101735386680763835789423243450620362948468035337326592, 0, true⟩, ⟨6277101735386680763835789423243431277549834633968542023680, 0, true⟩, ⟨6277101735386680763835789423286306339375795460730231829929, 3180649612338778, true⟩, ⟨6277101735386680763835789423231911871360015888844565405205, 63859380039049790, true⟩, ⟨6277101735386680763835789422956901971315735997990596769574, 10142353047714639, true⟩, ⟨6277101735386680763835789423233437492105475794857523834938, 134027723641075204614961281, true⟩, ⟨6277101735386680763835789423284979644111716495644502479026, 402083170923225613844883831, true⟩⟩
def yc2_597 : YCell := ⟨⟨6277101735386680763835789423243450620362948468035337318400, 0, true⟩, ⟨6277101735386680763835789423243489305989176136168927924224, 0, true⟩, ⟨6277101735386680763835789423243469963176062302102132621312, 0, true⟩, ⟨6277101735386680763835789423286318118193085219267922342979, 3149235964714005, true⟩, ⟨6277101735386680763835789423231667002575896239499648337537, 63859380038854929, true⟩, ⟨6277101735386680763835789422956939525602539633102652980875, 10039174630417885, true⟩, ⟨6277101735386680763835789423233169574799398600366505522614, 133889582575980899007345770, true⟩, ⟨6277101735386680763835789423284175892193484912171447542054, 401668747727942697022037298, true⟩⟩
def yc2_598 : YCell := ⟨⟨6277101735386680763835789423243489305989176136168927916032, 0, true⟩, ⟨6277101735386680763835789423243527991615403804302518521856, 0, true⟩, ⟨6277101735386680763835789423243508648802289970235723218944, 0, true⟩, ⟨6277101735386680763835789423286329777454461439968857087094, 3117827054310007, true⟩, ⟨6277101735386680763835789423231422170274321367967403810277, 63859380038660098, true⟩, ⟨6277101735386680763835789422956976687634521707263170840975, 9936102851511644, true⟩, ⟨6277101735386680763835789423232901932257366877281188226162, 133752959595479118776307729, true⟩, ⟨6277101735386680763835789423283372964567389742915495652698, 401258878786437356328923176, true⟩⟩
def yc2_599 : YCell := ⟨⟨6277101735386680763835789423243527991615403804302518513664, 0, true⟩, ⟨6277101735386680763835789423243566677241631472436109119488, 0, true⟩, ⟨6277101735386680763835789423243547334428517638369313816576, 0, true⟩, ⟨6277101735386680763835789423286341317177644376463998931854, 3086422830259722, true⟩, ⟨6277101735386680763835789423231177374072425727462253572610, 63859380038465295, true⟩, ⟨6277101735386680763835789422957013457811945329679214876115, 9833136537214617, true⟩, ⟨6277101735386680763835789423232634561447071459472235877789, 133617850839552308444575066, true⟩, ⟨6277101735386680763835789423282570852136503489488638607577, 400853552518656925333725184, true⟩⟩
def yc2_600 : YCell := ⟨⟨6277101735386680763835789423243566677241631472436109111296, 0, true⟩, ⟨6277101735386680763835789423243605362867859140569699717120, 0, true⟩, ⟨6277101735386680763835789423243586020054745306502904414208, 0, true⟩, ⟨6277101735386680763835789423286352737380167431385722103993, 3055023241783010, true⟩, ⟨6277101735386680763835789423230932613587732486283031239308, 63859380038270521, true⟩, ⟨6277101735386680763835789422957049836530637399137265264172, 9730274516838607, true⟩, ⟨6277101735386680763835789423232367459343877446988800247933, 133484252493951841550727439, true⟩, ⟨6277101735386680763835789423281769545826921452038331718011, 400452757481855524652182306, true⟩⟩
def yc2_601 : YCell := ⟨⟨6277101735386680763835789423243605362867859140569699708928, 0, true⟩, ⟨6277101735386680763835789423243644048494086808703290314752, 0, true⟩, ⟨6277101735386680763835789423243624705680972974636495011840, 0, true⟩, ⟨6277101735386680763835789423286364038079377345141927900872, 3023628238185643, true⟩, ⟨6277101735386680763835789423230687888438149200427931818685, 63859380038075775, true⟩, ⟨6277101735386680763835789422957085824181999778675948511742, 9627515622751502, true⟩, ⟨6277101735386680763835789423232100622930732874203876548990, 133352160789992017302939100, true⟩, ⟨6277101735386680763835789423280969036587487733683560621182, 400056482369976051908817288, true⟩⟩
def yc2_602 : YCell := ⟨⟨6277101735386680763835789423243644048494086808703290306560, 0, true⟩, ⟨6277101735386680763835789423243682734120314476836880912384, 0, true⟩, ⟨6277101735386680763835789423243663391307200642770085609472, 0, true⟩, ⟨6277101735386680763835789423286375219292434382495628833230, 2992237768858324, true⟩, ⟨6277101735386680763835789423230443198241963498876879762540, 63859380037881057, true⟩, ⟨6277101735386680763835789422957121421153020336505269771423, 9524858690340561, true⟩, ⟨6277101735386680763835789423231834049198077788563747977245, 133221572004345459836109370, true⟩, ⟨6277101735386680763835789423280169315389522476763174905948, 399664716013036379508328099, true⟩⟩
def yc2_603 : YCell := ⟨⟨6277101735386680763835789423243682734120314476836880904192, 0, true⟩, ⟨6277101735386680763835789423243721419746542144970471510016, 0, true⟩, ⟨6277101735386680763835789423243702076933428310903676207104, 0, true⟩, ⟨6277101735386680763835789423286386281036312517163709117854, 2960851783275686, true⟩, ⟨6277101735386680763835789423230198542617838776912835693514, 63859380037686366, true⟩, ⟨6277101735386680763835789422957156627826283854433393211516, 9422302557975769, true⟩, ⟨6277101735386680763835789423231567735143753734893510073775, 133092482458842162874727180, true⟩, ⟨6277101735386680763835789423279370373226550315752461195536, 399277447376526488624181528, true⟩⟩
def yc2_604 : YCell := ⟨⟨6277101735386680763835789423243721419746542144970471501824, 0, true⟩, ⟨6277101735386680763835789423243760105372769813104062107648, 0, true⟩, ⟨6277101735386680763835789423243740762559655979037266804736, 0, true⟩, ⟨6277101735386680763835789423286397223327799614208505990546, 2929470230995319, true⟩, ⟨6277101735386680763835789423229953921184809902354125856776, 63859380037491702, true⟩, ⟨6277101735386680763835789422957191444579982803652928778456, 9319846066973448, true⟩, ⟨6277101735386680763835789423231301677772913638124379760894, 132964888520272023285147404, true⟩, ⟨6277101735386680763835789423278572201114030025445070256892, 398894665560816069855442199, true⟩⟩
def yc2_605 : YCell := ⟨⟨6277101735386680763835789423243760105372769813104062099456, 0, true⟩, ⟨6277101735386680763835789423243798790998997481237652705280, 0, true⟩, ⟨6277101735386680763835789423243779448185883647170857402368, 0, true⟩, ⟨6277101735386680763835789423286408046183497610358161464393, 2898093061656771, true⟩, ⟨6277101735386680763835789423229709333562278931774543867895, 63859380037297066, true⟩, ⟨6277101735386680763835789422957225871787927988885146938262, 9217488061559938, true⟩, ⟨6277101735386680763835789423231035874097932081455534684506, 132838786600186872992827451, true⟩, ⟨6277101735386680763835789423277774790089085355438535027730, 398516359800560618978482341, true⟩⟩
def yc2_606 : YCell := ⟨⟨6277101735386680763835789423243798790998997481237652697088, 0, true⟩, ⟨6277101735386680763835789423243837476625225149371243302912, 0, true⟩, ⟨6277101735386680763835789423243818133812111315304448000000, 0, true⟩, ⟨6277101735386680763835789423286418749619822692296057485502, 2866720224980583, true⟩, ⟨6277101735386680763835789423229464779370010835736807947501, 63859380037102456, true⟩, ⟨6277101735386680763835789422957259909819559061568049543447, 9115227388835550, true⟩, ⟨6277101735386680763835789423230770321138315974342854840646, 132714173154708620162627740, true⟩, ⟨6277101735386680763835789423276978131210237034100495496150, 398142519464125860487883208, true⟩⟩
def yc2_607 : YCell := ⟨⟨6277101735386680763835789423243837476625225149371243294720, 0, true⟩, ⟨6277101735386680763835789423243876162251452817504833900544, 0, true⟩, ⟨6277101735386680763835789423243856819438338983438038597632, 0, true⟩, ⟨6277101735386680763835789423286429333653005472830514582838, 2835351670767303, true⟩, ⟨6277101735386680763835789423229220258228129234988207261516, 63859380036907872, true⟩, ⟨6277101735386680763835789422957293559039954902356085315360, 9013062898738588, true⟩, ⟨6277101735386680763835789423230505015920615603021289270173, 132591044684338574393266691, true⟩, ⟨6277101735386680763835789423276182215557135920135798784729, 397773134053015723179800060, true⟩⟩
def yc2_608 : YCell := ⟨⟨6277101735386680763835789423243876162251452817504833892352, 0, true⟩, ⟨6277101735386680763835789423243914847877680485638424498176, 0, true⟩, ⟨6277101735386680763835789423243895505064566651571629195264, 0, true⟩, ⟨6277101735386680763835789423286439798299091164895011768682, 2803987348896511, true⟩, ⟨6277101735386680763835789423228975769757112148836458378681, 63859380036713314, true⟩, ⟨6277101735386680763835789422957326819809843873316769827353, 8910993444009568, true⟩, ⟨6277101735386680763835789423230239955478336060804423504045, 132469397733768344321941162, true⟩, ⟨6277101735386680763835789423275387034230297293485201486345, 397408193201305032965823475, true⟩⟩
def yc2_609 : YCell := ⟨⟨6277101735386680763835789423243914847877680485638424489984, 0, true⟩, ⟨6277101735386680763835789423243953533503908153772015095808, 0, true⟩, ⟨6277101735386680763835789423243934190690794319705219792896, 0, true⟩, ⟨6277101735386680763835789423286450143573939753641856769823, 2772627209325858, true⟩, ⟨6277101735386680763835789423228731313577787749615666786720, 63859380036518782, true⟩, ⟨6277101735386680763835789422957359692485613941195906604407, 8809017880155631, true⟩, ⟨6277101735386680763835789423229975136851849053048863618096, 132349228891694275202924869, true⟩, ⟨6277101735386680763835789423274592578350836270218521828499, 397047686675082825608774596, true⟩⟩
def yc2_610 : YCell := ⟨⟨6277101735386680763835789423243953533503908153772015087616, 0, true⟩, ⟨6277101735386680763835789423243992219130135821905605693440, 0, true⟩, ⟨6277101735386680763835789423243972876317021987838810390528, 0, true⟩, ⟨6277101735386680763835789423286460369493226166392926872872, 2741271202090087, true⟩, ⟨6277101735386680763835789423228486889311330128601685918770, 63859380036324276, true⟩, ⟨6277101735386680763835789422957392177419322671528147066363, 8707135065415033, true⟩, ⟨6277101735386680763835789423229710557088305069330542877356, 132230534790635799406211115, true⟩, ⟨6277101735386680763835789423273798839060204319063559606281, 396691604371907398218633335, true⟩⟩
def yc2_611 : YCell := ⟨⟨6277101735386680763835789423243992219130135821905605685248, 0, true⟩, ⟨6277101735386680763835789423244030904756363490039196291072, 0, true⟩, ⟨6277101735386680763835789423244011561943249655972400988160, 0, true⟩, ⟨6277101735386680763835789423286470476072440440402499275777, 2709919277300081, true⟩, ⟨6277101735386680763835789423228242496579255074594894701789, 63859380036129794, true⟩, ⟨6277101735386680763835789422957424274958707093971808089762, 8605343860721882, true⟩, ⟨6277101735386680763835789423229446213241545920033760353528, 132113312106752673186729923, true⟩, ⟨6277101735386680763835789423273005807519926871173212034795, 396339936320258019560189758, true⟩⟩
def yc2_612 : YCell := ⟨⟨6277101735386680763835789423244030904756363490039196282880, 0, true⟩, ⟨6277101735386680763835789423244069590382591158172786888704, 0, true⟩, ⟨6277101735386680763835789423244050247569477324105991585792, 0, true⟩, ⟨6277101735386680763835789423286480463326887888798144169815, 2678571385141885, true⟩, ⟨6277101735386680763835789423227998135003415856400642342505, 63859380035935337, true⟩, ⟨6277101735386680763835789422957455985447193440544642338934, 8503643129670918, true⟩, ⟨6277101735386680763835789423229182102372017632338866648887, 131997557559668341267859819, true⟩, ⟨6277101735386680763835789423272213474911342008088530920870, 395992672679005023803579445, true⟩⟩
def yc2_613 : YCell := ⟨⟨6277101735386680763835789423244069590382591158172786880512, 0, true⟩, ⟨6277101735386680763835789423244108276008818826306377486336, 0, true⟩, ⟨6277101735386680763835789423244088933195704992239582183424, 0, true⟩, ⟨6277101735386680763835789423286490331271689264279165441286, 2647227475875764, true⟩, ⟨6277101735386680763835789423227753804205999019195132647073, 63859380035740905, true⟩, ⟨6277101735386680763835789422957487309223906755931559143830, 8402031738482544, true⟩, ⟨6277101735386680763835789423228918221546683698385301573309, 131883267912294396905800548, true⟩, ⟨6277101735386680763835789423271421832435340206227835694136, 395649803736883190717401631, true⟩⟩
def yc2_614 : YCell := ⟨⟨6277101735386680763835789423244108276008818826306377478144, 0, true⟩, ⟨6277101735386680763835789423244146961635046494439968083968, 0, true⟩, ⟨6277101735386680763835789423244127618821932660373172781056, 0, true⟩, ⟨6277101735386680763835789423286500079921780920809483467990, 2615887499835237, true⟩, ⟨6277101735386680763835789423227509503809520189173851220492, 63859380035546497, true⟩, ⟨6277101735386680763835789422957518246623680381116977853722, 8300508555967949, true⟩, ⟨6277101735386680763835789423228654567838938673031632533357, 131770439970656524824328195, true⟩, ⟨6277101735386680763835789423270630871312105130166828574281, 395311319911969574472984575, true⟩⟩
def yc2_615 : YCell := ⟨⟨6277101735386680763835789423244146961635046494439968075776, 0, true⟩, ⟨6277101735386680763835789423244185647261274162573558681600, 0, true⟩, ⟨6277101735386680763835789423244166304448160328506763378688, 0, true⟩, ⟨6277101735386680763835789423286509709291914973310665408389, 2584551407426126, true⟩, ⟨6277101735386680763835789423227265233436819886238931343444, 63859380035352112, true⟩, ⟨6277101735386680763835789422957548797977065310852550521408, 8199072453494378, true⟩, ⟨6277101735386680763835789423228391138328522115893338445571, 131659070583724280534358048, true⟩, ⟨6277101735386680763835789423269840582780855458751946310924, 394977211751172841603074133, true⟩⟩
def yc2_616 : YCell := ⟨⟨6277101735386680763835789423244185647261274162573558673408, 0, true⟩, ⟨6277101735386680763835789423244224332887501830707149279232, 0, true⟩, ⟨6277101735386680763835789423244204990074387996640353976320, 0, true⟩, ⟨6277101735386680763835789423286519219396659455294314443790, 2553219149125610, true⟩, ⟨6277101735386680763835789423227020992711059346187083740611, 63859380035157752, true⟩, ⟨6277101735386680763835789422957578963610339425253106451186, 8097722304950579, true⟩, ⟨6277101735386680763835789423228127930101432871713456602439, 131549156643242978151273468, true⟩, ⟨6277101735386680763835789423269050958099587726212300781527, 394647469929728934453820394, true⟩⟩
def yc2_617 : YCell := ⟨⟨6277101735386680763835789423244224332887501830707149271040, 0, true⟩, ⟨6277101735386680763835789423244263018513729498840739876864, 0, true⟩, ⟨6277101735386680763835789423244243675700615664773944573952, 0, true⟩, ⟨6277101735386680763835789423286528610250398474379116436667, 2521890675481271, true⟩, ⟨6277101735386680763835789423226776781255716353859715454562, 63859380034963415, true⟩, ⟨6277101735386680763835789422957608743845516595826422665483, 7996456986712335, true⟩, ⟨6277101735386680763835789423227864940249843684599402137474, 131440695083567936404844569, true⟩, ⟨6277101735386680763835789423268261988544820164870137386633, 394322085250703809214533697, true⟩⟩
def yc2_618 : YCell := ⟨⟨6277101735386680763835789423244263018513729498840739868672, 0, true⟩, ⟨6277101735386680763835789423244301704139957166974330474496, 0, true⟩, ⟨6277101735386680763835789423244282361326843332907535171584, 0, true⟩, ⟨6277101735386680763835789423286537881867332365919655765251, 2490565937110156, true⟩, ⟨6277101735386680763835789423226532598694581081408736968904, 63859380034769100, true⟩, ⟨6277101735386680763835789422957638139000355667129226077920, 7895275377608188, true⟩, ⟨6277101735386680763835789423227602165872016142078298161003, 131333682881500414118487727, true⟩, ⟨6277101735386680763835789423267473665411337537306825457219, 394001048644501242355463171, true⟩⟩
def yc2_619 : YCell := ⟨⟨6277101735386680763835789423244301704139957166974330466304, 0, true⟩, ⟨6277101735386680763835789423244340389766184835107921072128, 0, true⟩, ⟨6277101735386680763835789423244321046953071001041125769216, 0, true⟩, ⟨6277101735386680763835789423286547034261477844471054705033, 2459244884697829, true⟩, ⟨6277101735386680763835789423226288444651751938742579448724, 63859380034574809, true⟩, ⟨6277101735386680763835789422957667149388369313639269720662, 7794176358885273, true⟩, ⟨6277101735386680763835789423227339604072215943114883687889, 131228117056127712152065213, true⟩, ⟨6277101735386680763835789423266685980011936940416582037879, 393684351168383136456195629, true⟩⟩
def yc2_620 : YCell := ⟨⟨6277101735386680763835789423244340389766184835107921063936, 0, true⟩, ⟨6277101735386680763835789423244379075392412503241511669760, 0, true⟩, ⟨6277101735386680763835789423244359732579298669174716366848, 0, true⟩, ⟨6277101735386680763835789423286556067446668153289010133790, 2427927468997437, true⟩, ⟨6277101735386680763835789423226044318751631431036733849061, 63859380034380540, true⟩, ⟨6277101735386680763835789422957695775318832772934896822751, 7693158814175295, true⟩, ⟨6277101735386680763835789423227077251960628485575946945845, 131123994668663624933558281, true⟩, ⟨6277101735386680763835789423265898923677174567799771811746, 393371984005990874800674834, true⟩⟩
def yc2_621 : YCell := ⟨⟨6277101735386680763835789423244379075392412503241511661568, 0, true⟩, ⟨6277101735386680763835789423244417761018640171375102267392, 0, true⟩, ⟨6277101735386680763835789423244398418205526337308306964480, 0, true⟩, ⟨6277101735386680763835789423286564981436553211842174501368, 2396613640828770, true⟩, ⟨6277101735386680763835789423225800220618922023796020296102, 63859380034186292, true⟩, ⟨6277101735386680763835789422957724017096792455560300474677, 7592221629460633, true⟩, ⟨6277101735386680763835789423226815106653274769960878639365, 131021312822291722807293911, true⟩, ⟨6277101735386680763835789423265112487755113420954566892305, 393063938466875168421881723, true⟩⟩
def yc2_622 : YCell := ⟨⟨6277101735386680763835789423244417761018640171375102259200, 0, true⟩, ⟨6277101735386680763835789423244456446644867839508692865024, 0, true⟩, ⟨6277101735386680763835789423244437103831754005441897562112, 0, true⟩, ⟨6277101735386680763835789423286573776244599761228945701946, 2365303351077329, true⟩, ⟨6277101735386680763835789423225556149878622018391838169251, 63859380033992067, true⟩, ⟨6277101735386680763835789422957751875023074431679266806925, 7491363693040571, true⟩, ⟨6277101735386680763835789423226553165271927611793170016725, 130920068662013408740772669, true⟩, ⟨6277101735386680763835789423264326663611071946451441024385, 392760205986040226222317996, true⟩⟩
def yc2_623 : YCell := ⟨⟨6277101735386680763835789423244456446644867839508692856832, 0, true⟩, ⟨6277101735386680763835789423244495132271095507642283462656, 0, true⟩, ⟨6277101735386680763835789423244475789457981673575488159744, 0, true⟩, ⟨6277101735386680763835789423286582451884091507626104828049, 2333996550693391, true⟩, ⟨6277101735386680763835789423225312106156021434663938051225, 63859380033797863, true⟩, ⟨6277101735386680763835789422957779349394292795359421175672, 7390583895497678, true⟩, ⟨6277101735386680763835789423226291424944028159155183625234, 130820259374494718345012383, true⟩, ⟨6277101735386680763835789423263541442627373588537481849912, 392460778123484155035037139, true⟩⟩
def yc2_624 : YCell := ⟨⟨6277101735386680763835789423244495132271095507642283454464, 0, true⟩, ⟨6277101735386680763835789423244533817897323175775874060288, 0, true⟩, ⟨6277101735386680763835789423244514475084209341709078757376, 0, true⟩, ⟨6277101735386680763835789423286591008368129263748222311441, 2302693190691088, true⟩, ⟨6277101735386680763835789423225068089076697901073923950873, 63859380033603681, true⟩, ⟨6277101735386680763835789422957806440502857906851442297771, 7289881129664306, true⟩, ⟨6277101735386680763835789423226029882802602713176826239176, 130721882187916565951893725, true⟩, ⟨6277101735386680763835789423262756816203097250602409691738, 392165646563749697855681166, true⟩⟩
def yc2_625 : YCell := ⟨⟨6277101735386680763835789423244533817897323175775874052096, 0, true⟩, ⟨6277101735386680763835789423244572503523550843909464657920, 0, true⟩, ⟨6277101735386680763835789423244553160710437009842669355008, 0, true⟩, ⟨6277101735386680763835789423286599445709631088290692770726, 2271393222147469, true⟩, ⟨6277101735386680763835789423224824098266512553141298405757, 63859380033409519, true⟩, ⟨6277101735386680763835789422957833148636984513202039233877, 7189254290589175, true⟩, ⟨6277101735386680763835789423225768535986179842779347654854, 130624934371830243410811620, true⟩, ⟨6277101735386680763835789423261972775753828639409973938771, 391874803115490730232434849, true⟩⟩
def yc2_626 : YCell := ⟨⟨6277101735386680763835789423244572503523550843909464649728, 0, true⟩, ⟨6277101735386680763835789423244611189149778512043055255552, 0, true⟩, ⟨6277101735386680763835789423244591846336664677976259952640, 0, true⟩, ⟨6277101735386680763835789423286607763921332423291274369343, 2240096596201586, true⟩, ⟨6277101735386680763835789423224580133351605942110884083259, 63859380033215378, true⟩, ⟨6277101735386680763835789422957859474080699747412857087233, 7088702275504161, true⟩, ⟨6277101735386680763835789423225507381638707791274812296783, 130529413237010065619078881, true⟩, ⟨6277101735386680763835789423261189312711412484896367864558, 391588239711030196857236632, true⟩⟩
def yc2_627 : YCell := ⟨⟨6277101735386680763835789423244611189149778512043055247360, 0, true⟩, ⟨6277101735386680763835789423244649874776006180176645853184, 0, true⟩, ⟨6277101735386680763835789423244630531962892346109850550272, 0, true⟩, ⟨6277101735386680763835789423286615963015786229653748289377, 2208803264053566, true⟩, ⟨6277101735386680763835789423224336193958393946787100012179, 63859380033021257, true⟩, ⟨6277101735386680763835789422957885417113851007328066492232, 6988223983791114, true⟩, ⟨6277101735386680763835789423225246416909472171007925832809, 130435316135312682636381964, true⟩, ⟨6277101735386680763835789423260406418523705624095708472637, 391305948405938047909145883, true⟩⟩
def yc2_628 : YCell := ⟨⟨6277101735386680763835789423244649874776006180176645844992, 0, true⟩, ⟨6277101735386680763835789423244688560402233848310236450816, 0, true⟩, ⟨6277101735386680763835789423244669217589120014243441147904, 0, true⟩, ⟨6277101735386680763835789423286624043005363120537648712747, 2177513176963695, true⟩, ⟨6277101735386680763835789423224092279713563697061239526945, 63859380032827156, true⟩, ⟨6277101735386680763835789422957910978012113713718554452366, 6887818316948873, true⟩, ⟨6277101735386680763835789423224985638953013938987836527955, 130342640459536777595456895, true⟩, ⟨6277101735386680763835789423259624084654330928035440558076, 391027921378610332786370676, true⟩⟩
def yc2_629 : YCell := ⟨⟨6277101735386680763835789423244688560402233848310236442624, 0, true⟩, ⟨6277101735386680763835789423244727246028461516443827048448, 0, true⟩, ⟨6277101735386680763835789423244707903215347682377031745536, 0, true⟩, ⟨6277101735386680763835789423286632003902251492809259653293, 2146226286251500, true⟩, ⟨6277101735386680763835789423223848390244069503528853270457, 63859380032633075, true⟩, ⟨6277101735386680763835789422957936157046998948579290591870, 6787484178560349, true⟩, ⟨6277101735386680763835789423224725044929047650789784383770, 130251383643285098943500336, true⟩, ⟨6277101735386680763835789423258842302582432063441284125520, 390754150929855296830500999, true⟩⟩
def yc2_630 : YCell := ⟨⟨6277101735386680763835789423244727246028461516443827040256, 0, true⟩, ⟨6277101735386680763835789423244765931654689184577417646080, 0, true⟩, ⟨6277101735386680763835789423244746588841575350510622343168, 0, true⟩, ⟨6277101735386680763835789423286639845718457656533395446600, 2114942543294833, true⟩, ⟨6277101735386680763835789423223604525177128793684445660282, 63859380032439013, true⟩, ⟨6277101735386680763835789422957960954485860973967029967566, 6687220474259735, true⟩, ⟨6277101735386680763835789423224464632002379988459951867532, 130161543160828424999043226, true⟩, ⟨6277101735386680763835789423258061063802429076451786576808, 390484629482485274997129670, true⟩⟩
def yc2_631 : YCell := ⟨⟨6277101735386680763835789423244765931654689184577417637888, 0, true⟩, ⟨6277101735386680763835789423244804617280916852711008243712, 0, true⟩, ⟨6277101735386680763835789423244785274467803018644212940800, 0, true⟩, ⟨6277101735386680763835789423286647568465805962464809555805, 2083661899528961, true⟩, ⟨6277101735386680763835789423223360684140218055911505829909, 63859380032244971, true⟩, ⟨6277101735386680763835789422957985370591904631633873587412, 6587026111699844, true⟩, ⟨6277101735386680763835789423224204397342828556620169715529, 130073116526973399539879710, true⟩, ⟨6277101735386680763835789423257280359823774780932440120796, 390219349580920198619639119, true⟩⟩
def yc2_632 : YCell := ⟨⟨6277101735386680763835789423244804617280916852711008235520, 0, true⟩, ⟨6277101735386680763835789423244843302907144520844598841344, 0, true⟩, ⟨6277101735386680763835789423244823960094030686777803538432, 0, true⟩, ⟨6277101735386680763835789423286655172155938927495672418633, 2052384306445653, true⟩, ⟨6277101735386680763835789423223116866761068792729498259147, 63859380032050947, true⟩, ⟨6277101735386680763835789422958009405624192623698445525034, 6486900000519546, true⟩, ⟨6277101735386680763835789423223944338125140942425092107177, 129986101296930843745646040, true⟩, ⟨6277101735386680763835789423256500182170711938347207295741, 389958303890792531236938110, true⟩⟩
def yc2_633 : YCell := ⟨⟨6277101735386680763835789423244843302907144520844598833152, 0, true⟩, ⟨6277101735386680763835789423244881988533372188978189438976, 0, true⟩, ⟨6277101735386680763835789423244862645720258354911394136064, 0, true⟩, ⟨6277101735386680763835789423286662656800317358259072021329, 2021109715592274, true⟩, ⟨6277101735386680763835789423222873072667663476964103832681, 63859380031856942, true⟩, ⟨6277101735386680763835789422958033059837652675359826952979, 6386841052311301, true⟩, ⟨6277101735386680763835789423223684451528914036994613348422, 129900495066185969013613134, true⟩, ⟨6277101735386680763835789423255720522382031222055771019474, 389701485198557907040839393, true⟩⟩
def yc2_634 : YCell := ⟨⟨6277101735386680763835789423244881988533372188978189430784, 0, true⟩, ⟨6277101735386680763835789423244920674159599857111780036608, 0, true⟩, ⟨6277101735386680763835789423244901331346486023044984733696, 0, true⟩, ⟨6277101735386680763835789423286670022410220472655422186186, 1989838078570877, true⟩, ⟨6277101735386680763835789423222629301488231518148837397144, 63859380031662955, true⟩, ⟨6277101735386680763835789422958056333483084579283849004542, 6286848180588828, true⟩, ⟨6277101735386680763835789423223424734738513611027554258054, 129816295470373982873073855, true⟩, ⟨6277101735386680763835789423254941372010829944154593748371, 389448886411121948619221557, true⟩⟩
def yc2_635 : YCell := ⟨⟨6277101735386680763835789423244920674159599857111780028416, 0, true⟩, ⟨6277101735386680763835789423244959359785827525245370634240, 0, true⟩, ⟨6277101735386680763835789423244940016972713691178575331328, 0, true⟩, ⟨6277101735386680763835789423286677268996746019420685401134, 1958569347037303, true⟩, ⟨6277101735386680763835789423222385552851245235503978781534, 63859380031468986, true⟩, ⟨6277101735386680763835789422958079226807167122398187394119, 6186920300754879, true⟩, ⟨6277101735386680763835789423223165184942994141094262821992, 129733500185153804156572539, true⟩, ⟨6277101735386680763835789423254162722624271534354719440185, 389200500555461412469717609, true⟩⟩
def yc2_636 : YCell := ⟨⟨6277101735386680763835789423244959359785827525245370626048, 0, true⟩, ⟨6277101735386680763835789423244998045412055193378961231872, 0, true⟩, ⟨6277101735386680763835789423244978702598941359312165928960, 0, true⟩, ⟨6277101735386680763835789423286684396570810395799141078779, 1927303472700273, true⟩, ⟨6277101735386680763835789423222141826385415835300379459859, 63859380031275035, true⟩, ⟨6277101735386680763835789422958101740052464895648463500563, 6087056330069064, true⟩, ⟨6277101735386680763835789423222905799336018884292883122372, 129652106926085984160287457, true⟩, ⟨6277101735386680763835789423253384565803345763950580341325, 388956320778257952480862362, true⟩⟩
def yc2_637 : YCell := ⟨⟨6277101735386680763835789423244998045412055193378961223680, 0, true⟩, ⟨6277101735386680763835789423245036731038282861512551829504, 0, true⟩, ⟨6277101735386680763835789423245017388225169027445756526592, 0, true⟩, ⟨6277101735386680763835789423286691405143148763173860778495, 1896040407320494, true⟩, ⟨6277101735386680763835789423221898121719689397480228902914, 63859380031081101, true⟩, ⟨6277101735386680763835789422958123873457434986599291581742, 5987255187615862, true⟩, ⟨6277101735386680763835789423222646575115780193912432442653, 129572113448513778675361122, true⟩, ⟨6277101735386680763835789423252606893142629692809228302167, 388716340345541336026083357, true⟩⟩
def yc2_638 : YCell := ⟨⟨6277101735386680763835789423245036731038282861512551821312, 0, true⟩, ⟨6277101735386680763835789423245075416664510529646142427136, 0, true⟩, ⟨6277101735386680763835789423245056073851396695579347124224, 0, true⟩, ⟨6277101735386680763835789423286698294724315160786850608786, 1864780102709759, true⟩, ⟨6277101735386680763835789423221654438483242867149904976991, 63859380030887184, true⟩, ⟨6277101735386680763835789422958145627256433555638919494530, 5887515794272664, true⟩, ⟨6277101735386680763835789423222387509484920073180035388976, 129493517547443991799444504, true⟩, ⟨6277101735386680763835789423251829696250049330612037141138, 388480552642331975398333504, true⟩⟩
def yc2_639 : YCell := ⟨⟨6277101735386680763835789423245075416664510529646142418944, 0, true⟩, ⟨6277101735386680763835789423245114102290738197779733024768, 0, true⟩, ⟨6277101735386680763835789423245094759477624363712937721856, 0, true⟩, ⟨6277101735386680763835789423286705065324682617476304944978, 1833522510730048, true⟩, ⟨6277101735386680763835789423221410776305480053380950412954, 63859380030693284, true⟩, ⟨6277101735386680763835789422958167001679722295893769789106, 5787837072677940, true⟩, ⟨6277101735386680763835789423222128599650450963279862367819, 129416317057431860420689305, true⟩, ⟨6277101735386680763835789423251052966746642000911518077666, 388248951172295581262067905, true⟩⟩
def yc2_640 : YCell := ⟨⟨6277101735386680763835789423245114102290738197779733016576, 0, true⟩, ⟨6277101735386680763835789423245152787916965865913323622400, 0, true⟩, ⟨6277101735386680763835789423245133445103852031846528319488, 0, true⟩, ⟨6277101735386680763835789423286711716954443261493515165358, 1802267583292643, true⟩, ⟨6277101735386680763835789423221167134816027633126737524576, 63859380030499400, true⟩, ⟨6277101735386680763835789422958187996953474777379775057669, 5688217947199524, true⟩, ⟨6277101735386680763835789423221869842823676760165824048139, 129340509852467375977665895, true⟩, ⟨6277101735386680763835789423250276696266319391569403118626, 388021529557402127932997677, true⟩⟩
def yc2_641 : YCell := ⟨⟨6277101735386680763835789423245152787916965865913323614208, 0, true⟩, ⟨6277101735386680763835789423245191473543193534046914220032, 0, true⟩, ⟨6277101735386680763835789423245172130730079699980118917120, 0, true⟩, ⟨6277101735386680763835789423286718249623608428337333908683, 1771015272357222, true⟩, ⟨6277101735386680763835789423220923513644731162447258997264, 63859380030305532, true⟩, ⟨6277101735386680763835789422958208613299782675517705820591, 5588657343902930, true⟩, ⟨6277101735386680763835789423221611236220114056783152897665, 129266093845863553812267949, true⟩, ⟨6277101735386680763835789423249500876455631281421389667206, 387798281537590661436803840, true⟩⟩
def yc2_642 : YCell := ⟨⟨6277101735386680763835789423245191473543193534046914211840, 0, true⟩, ⟨6277101735386680763835789423245230159169421202180504817664, 0, true⟩, ⟨6277101735386680763835789423245210816356307368113709514752, 0, true⟩, ⟨6277101735386680763835789423286724663342008766648330961325, 1739765529930984, true⟩, ⟨6277101735386680763835789423220679912421651093580419533071, 63859380030111681, true⟩, ⟨6277101735386680763835789422958228850936661884462754360005, 5489154190519844, true⟩, ⟨6277101735386680763835789423221352777059413605908139632556, 129193066990147545661793089, true⟩, ⟨6277101735386680763835789423248725498973529928796349871879, 387579200970442636985379261, true⟩⟩
def yc2_643 : YCell := ⟨⟨6277101735386680763835789423245230159169421202180504809472, 0, true⟩, ⟨6277101735386680763835789423245268844795648870314095415296, 0, true⟩, ⟨6277101735386680763835789423245249501982535036247300112384, 0, true⟩, ⟨6277101735386680763835789423286730958119294342199485485364, 1708518308067749, true⟩, ⟨6277101735386680763835789423220436330777058796398203137942, 63859380029917844, true⟩, ⟨6277101735386680763835789422958248710078058515675721460052, 5389707416416641, true⟩, ⟨6277101735386680763835789423221094462565281999610070690942, 129121427276952904965738944, true⟩, ⟨6277101735386680763835789423247950555491135109902143047035, 387364281830858714897216824, true⟩⟩
def yc2_644 : YCell := ⟨⟨6277101735386680763835789423245268844795648870314095407104, 0, true⟩, ⟨6277101735386680763835789423245307530421876538447686012928, 0, true⟩, ⟨6277101735386680763835789423245288187608762704380890710016, 0, true⟩, ⟨6277101735386680763835789423286737133964934739868138556352, 1677273558867081, true⟩, ⟨6277101735386680763835789423220192768341432588632591693412, 63859380029724024, true⟩, ⟨6277101735386680763835789422958268190933854781677183383661, 5290315952563036, true⟩, ⟨6277101735386680763835789423220836289965403560841212241270, 129051172736915193512374819, true⟩, ⟨6277101735386680763835789423247176037691499793595567698018, 387153518210745580537124449, true⟩⟩
def yc2_645 : YCell := ⟨⟨6277101735386680763835789423245307530421876538447686004736, 0, true⟩, ⟨6277101735386680763835789423245346216048104206581276610560, 0, true⟩, ⟨6277101735386680763835789423245326873234990372514481307648, 0, true⟩, ⟨6277101735386680763835789423286743190888219163749342129271, 1646031234473391, true⟩, ⟨6277101735386680763835789423219949224745453768781129754101, 63859380029530218, true⟩, ⟨6277101735386680763835789422958287293709874765789027875259, 5190978731500777, true⟩, ⟨6277101735386680763835789423220578256491362443581306649577, 128982301439567820279615565, true⟩, ⟨6277101735386680763835789423246401937269376441815850922939, 386946904318703460838846687, true⟩⟩
def yc2_646 : YCell := ⟨⟨6277101735386680763835789423245346216048104206581276602368, 0, true⟩, ⟨6277101735386680763835789423245384901674331874714867208192, 0, true⟩, ⟨6277101735386680763835789423245365558861218040648071905280, 0, true⟩, ⟨6277101735386680763835789423286749128898256535300445287091, 1614791287075067, true⟩, ⟨6277101735386680763835789423219705699620002655833407010900, 63859380029336427, true⟩, ⟨6277101735386680763835789422958306018607890077808867847834, 5091694687312471, true⟩, ⟨6277101735386680763835789423220320359378564936819210081744, 128914811493242365452919089, true⟩, ⟨6277101735386680763835789423245628245930983921529561219442, 386744434479727096358757260, true⟩⟩
def yc2_647 : YCell := ⟨⟨6277101735386680763835789423245384901674331874714867200000, 0, true⟩, ⟨6277101735386680763835789423245423587300559542848457805824, 0, true⟩, ⟨6277101735386680763835789423245404244487445708781662502912, 0, true⟩, ⟨6277101735386680763835789423286754948003975589526976234180, 1583553668903583, true⟩, ⟨6277101735386680763835789423219462192596154635574854217497, 63859380029142650, true⟩, ⟨6277101735386680763835789422958324365825625395936337471934, 4992462755590468, true⟩, ⟨6277101735386680763835789423220062595866161967800170150588, 128848701044968990767252306, true⟩, ⟨6277101735386680763835789423244854955393775014472441425974, 386546103134906972301756911, true⟩⟩
def yc2_648 : YCell := ⟨⟨6277101735386680763835789423245423587300559542848457797632, 0, true⟩, ⟨6277101735386680763835789423245462272926787210982048403456, 0, true⟩, ⟨6277101735386680763835789423245442930113673376915253100544, 0, true⟩, ⟨6277101735386680763835789423286760648214124969298328684353, 1552318332232623, true⟩, ⟨6277101735386680763835789423219218703305176209813789545046, 63859380028948887, true⟩, ⟨6277101735386680763835789422958342335556763895511604313351, 4893281873405822, true⟩, ⟨6277101735386680763835789423219804963196971801790799970418, 128783968280379511468627906, true⟩, ⟨6277101735386680763835789423244082057386204516444330885463, 386351904841138534405883709, true⟩⟩
def yc2_649 : YCell := ⟨⟨6277101735386680763835789423245462272926787210982048395264, 0, true⟩, ⟨6277101735386680763835789423245500958553014879115639001088, 0, true⟩, ⟨6277101735386680763835789423245481615739901045048843698176, 0, true⟩, ⟨6277101735386680763835789423286766229537273317680068350376, 1521085229377207, true⟩, ⟨6277101735386680763835789423218975231378521053160195209564, 63859380028755138, true⟩, ⟨6277101735386680763835789422958359927990952564484518491130, 4794150979277372, true⟩, ⟨6277101735386680763835789423219547458617402932404883000792, 128720611423613763521690469, true⟩, ⟨6277101735386680763835789423243309543647497908286579976586, 386161834270841290565071400, true⟩⟩
def yc2_650 : YCell := ⟨⟨6277101735386680763835789423245500958553014879115638992896, 0, true⟩, ⟨6277101735386680763835789423245539644179242547249229598720, 0, true⟩, ⟨6277101735386680763835789423245520301366128713182434295808, 0, true⟩, ⟨6277101735386680763835789423286771691981809368366490588814, 1489854312692803, true⟩, ⟨6277101735386680763835789423218731776447826073945765539205, 63859380028561403, true⟩, ⟨6277101735386680763835789422958377143313807406147593726444, 4695069013140828, true⟩, ⟨6277101735386680763835789423219290079377377159386789599437, 128658628737225778790335163, true⟩, ⟨6277101735386680763835789423242537405927420589232299772520, 385975886211677336371005482, true⟩⟩
def yc2_651 : YCell := ⟨⟨6277101735386680763835789423245539644179242547249229590528, 0, true⟩, ⟨6277101735386680763835789423245578329805470215382820196352, 0, true⟩, ⟨6277101735386680763835789423245558986992356381316024893440, 0, true⟩, ⟨6277101735386680763835789423286777035555942034199557887605, 1458625534574464, true⟩, ⟨6277101735386680763835789423218488338144907479772434886107, 63859380028367681, true⟩, ⟨6277101735386680763835789422958393981706918529352641990038, 4596034916318023, true⟩, ⟨6277101735386680763835789423219032822730252850891557802502, 128598018522093113192777562, true⟩, ⟨6277101735386680763835789423241765635986047663746604381713, 385794055566279339578332679, true⟩⟩
def yc2_652 : YCell := ⟨⟨6277101735386680763835789423245578329805470215382820188160, 0, true⟩, ⟨6277101735386680763835789423245617015431697883516410793984, 0, true⟩, ⟨6277101735386680763835789423245597672618584049449615491072, 0, true⟩, ⟨6277101735386680763835789423286782260267700493767791423303, 1427398847455946, true⟩, ⟨6277101735386680763835789423218244916101756847932989585157, 63859380028173972, true⟩, ⟨6277101735386680763835789422958410443347855126448566184501, 4497047631486173, true⟩, ⟨6277101735386680763835789423218775685932748383195279761278, 128538779117330088240745074, true⟩, ⟨6277101735386680763835789423240994225593534260657770258044, 385616337351990264722235216, true⟩⟩
def yc2_653 : YCell := ⟨⟨6277101735386680763835789423245617015431697883516410785792, 0, true⟩, ⟨6277101735386680763835789423245655701057925551650001391616, 0, true⟩, ⟨6277101735386680763835789423245636358244811717583206088704, 0, true⟩, ⟨6277101735386680763835789423286787366124934276034562236661, 1396174203808840, true⟩, ⟨6277101735386680763835789423218001509950537203139805983130, 63859380027980276, true⟩, ⟨6277101735386680763835789422958426528410170339033022463870, 4398106102647235, true⟩, ⟨6277101735386680763835789423218518666244865756193247451954, 128480908900198761740932093, true⟩, ⟨6277101735386680763835789423240223166529886379651673330070, 385442726700596285222796270, true⟩⟩
def yc2_654 : YCell := ⟨⟨6277101735386680763835789423245655701057925551650001383424, 0, true⟩, ⟨6277101735386680763835789423245694386684153219783591989248, 0, true⟩, ⟨6277101735386680763835789423245675043871039385716796686336, 0, true⟩, ⟨6277101735386680763835789423286792353135313343152379217245, 1364951556141704, true⟩, ⟨6277101735386680763835789423217758119323579095253588467827, 63859380027786592, true⟩, ⟨6277101735386680763835789422958442237063406012257508492966, 4299209275097362, true⟩, ⟨6277101735386680763835789423218261760929814380482286765267, 128424406286026372905086364, true⟩, ⟨6277101735386680763835789423239452450584732252518791270009, 385273218858079118715259086, true⟩⟩
def yc2_655 : YCell := ⟨⟨6277101735386680763835789423245694386684153219783591981056, 0, true⟩, ⟨6277101735386680763835789423245733072310380887917182586880, 0, true⟩, ⟨6277101735386680763835789423245713729497267053850387283968, 0, true⟩, ⟨6277101735386680763835789423286797221306328171264364660582, 1333730856999184, true⟩, ⟨6277101735386680763835789423217514743853376686269067186361, 63859380027592919, true⟩, ⟨6277101735386680763835789422958457569473097337299879092143, 4200356095396351, true⟩, ⟨6277101735386680763835789423218004967253935030293382982523, 128369269728122046948459569, true⟩, ⟨6277101735386680763835789423238682069557094201952079921778, 385107809184366140845378701, true⟩⟩
def yc2_656 : YCell := ⟨⟨6277101735386680763835789423245733072310380887917182578688, 0, true⟩, ⟨6277101735386680763835789423245771757936608556050773184512, 0, true⟩, ⟨6277101735386680763835789423245752415123494721983977881600, 0, true⟩, ⟨6277101735386680763835789423286801970645289829449793313071, 1302512058961157, true⟩, ⟨6277101735386680763835789423217271383172583839249529382208, 63859380027399259, true⟩, ⟨6277101735386680763835789422958472525800777382733210001276, 4101545511337276, true⟩, ⟨6277101735386680763835789423217748282486623960158264676801, 128315497717696356532856696, true⟩, ⟨6277101735386680763835789423237912015255160991546725004611, 384946493153089069598570080, true⟩⟩
def yc2_657 : YCell := ⟨⟨6277101735386680763835789423245771757936608556050773176320, 0, true⟩, ⟨6277101735386680763835789423245810443562836224184363782144, 0, true⟩, ⟨6277101735386680763835789423245791100749722390117568479232, 0, true⟩, ⟨6277101735386680763835789423286806601159330056764004409058, 1271295114641857, true⟩, ⟨6277101735386680763835789423217028036914010211402622172133, 63859380027205610, true⟩, ⟨6277101735386680763835789422958487106203981514863326347932, 4002776471916070, true⟩, ⟨6277101735386680763835789423217491703900257180632516185500, 128263088783782703794942295, true⟩, ⟨6277101735386680763835789423237142279496060652969479530709, 384789266351348111384826880, true⟩⟩
def yc2_658 : YCell := ⟨⟨6277101735386680763835789423245810443562836224184363773952, 0, true⟩, ⟨6277101735386680763835789423245849129189063892317954379776, 0, true⟩, ⟨6277101735386680763835789423245829786375950058251159076864, 0, true⟩, ⟨6277101735386680763835789423286811112855401337336369431366, 1240079976689017, true⟩, ⟨6277101735386680763835789423216784704710617353246260381770, 63859380027011973, true⟩, ⟨6277101735386680763835789422958501310836251707143866929346, 3904047927301264, true⟩, ⟨6277101735386680763835789423217235228770114888156677152017, 128212041493161800330793923, true⟩, ⟨6277101735386680763835789423236372854105633775541962430261, 384636124479485400992381765, true⟩⟩
def yc2_659 : YCell := ⟨⟨6277101735386680763835789423245849129189063892317954371584, 0, true⟩, ⟨6277101735386680763835789423245887814815291560451544977408, 0, true⟩, ⟨6277101735386680763835789423245868472002177726384749674496, 0, true⟩, ⟨6277101735386680763835789423286815505740276973589080886377, 1208866597782993, true⟩, ⟨6277101735386680763835789423216541386195514810697784809344, 63859380026818346, true⟩, ⟨6277101735386680763835789422958515139847140739084071093878, 3805358828803718, true⟩, ⟨6277101735386680763835789423216978854374306046076061519173, 128162354450286028491827573, true⟩, ⟨6277101735386680763835789423235603730918207249300115531728, 384487063350858085475482713, true⟩⟩
def yc2_660 : YCell := ⟨⟨6277101735386680763835789423245887814815291560451544969216, 0, true⟩, ⟨6277101735386680763835789423245926500441519228585135575040, 0, true⟩, ⟨6277101735386680763835789423245907157628405394518340272128, 0, true⟩, ⟨6277101735386680763835789423286819779820551157564256560062, 1177654930635917, true⟩, ⟨6277101735386680763835789423216298081001956230573579322248, 63859380026624730, true⟩, ⟨6277101735386680763835789422958528593382216284821709773600, 3706708128846486, true⟩, ⟨6277101735386680763835789423216722577993693113466102089588, 128114026297207274563237758, true⟩, ⟨6277101735386680763835789423234834901776368451470237242972, 384342078891621823689713268, true⟩⟩
def yc2_661 : YCell := ⟨⟨6277101735386680763835789423245926500441519228585135566848, 0, true⟩, ⟨6277101735386680763835789423245965186067746896718726172672, 0, true⟩, ⟨6277101735386680763835789423245945843254633062651930869760, 0, true⟩, ⟨6277101735386680763835789423286823935102639040320414366901, 1146444927990822, true⟩, ⟨6277101735386680763835789423216054788763335471691584607562, 63859380026431124, true⟩, ⟨6277101735386680763835789422958541671583064891444762072759, 3608094780934661, true⟩, ⟨6277101735386680763835789423216466396911816915598718713441, 128067055713507454561864307, true⟩, ⟨6277101735386680763835789423234066358530739857868087114534, 384201167140522363685592917, true⟩⟩
def yc2_662 : YCell := ⟨⟨6277101735386680763835789423245965186067746896718726164480, 0, true⟩, ⟨6277101735386680763835789423246003871693974564852316770304, 0, true⟩, ⟨6277101735386680763835789423245984528880860730785521467392, 0, true⟩, ⟨6277101735386680763835789423286827971592776799451924651230, 1115236542620790, true⟩, ⟨6277101735386680763835789423215811509113182718653458148382, 63859380026237528, true⟩, ⟨6277101735386680763835789422958554374587295847431158415775, 3509517739625364, true⟩, ⟨6277101735386680763835789423216210308414821653876351666107, 128021441416228520773071789, true⟩, ⟨6277101735386680763835789423233298093039754072700985972529, 384064324248685562319215360, true⟩⟩
def yc2_663 : YCell := ⟨⟨6277101735386680763835789423246003871693974564852316762112, 0, true⟩, ⟨6277101735386680763835789423246042557320202232985907367936, 0, true⟩, ⟨6277101735386680763835789423246023214507088398919112065024, 0, true⟩, ⟨6277101735386680763835789423286831889297021704704471205532, 1084029727328086, true⟩, ⟨6277101735386680763835789423215568241685160599768005640030, 63859380026043942, true⟩, ⟨6277101735386680763835789422958566702528544941316617074664, 3410975960497702, true⟩, ⟨6277101735386680763835789423215954309791380051786916584605, 127977182159806434292249136, true⟩, ⟨6277101735386680763835789423232530097169429266432680728023, 383931546479419302876747403, true⟩⟩
def yc2_664 : YCell := ⟨⟨6277101735386680763835789423246042557320202232985907359744, 0, true⟩, ⟨6277101735386680763835789423246081242946429901119497965568, 0, true⟩, ⟨6277101735386680763835789423246061900133316067052702662656, 0, true⟩, ⟨6277101735386680763835789423286835688221252181710560227196, 1052824434943309, true⟩, ⟨6277101735386680763835789423215324986113060307654258632067, 63859380025850365, true⟩, ⟨6277101735386680763835789422958578655536478110855556977759, 3312468400122867, true⟩, ⟨6277101735386680763835789423215698398332618631007703067731, 127934276736007043539586030, true⟩, ⟨6277101735386680763835789423231762362793145004095040177401, 383802830208021130618758084, true⟩⟩
def yc2_665 : YCell := ⟨⟨6277101735386680763835789423246081242946429901119497957376, 0, true⟩, ⟨6277101735386680763835789423246119928572657569253088563200, 0, true⟩, ⟨6277101735386680763835789423246100585759543735186293260288, 0, true⟩, ⟨6277101735386680763835789423286839368371167873791259803826, 1021620618324525, true⟩, ⟨6277101735386680763835789423215081742030797725934657228953, 63859380025656798, true⟩, ⟨6277101735386680763835789422958590233736794982689492795971, 3213994016034215, true⟩, ⟨6277101735386680763835789423215442571332043114107489989269, 127892723973863607528524897, true⟩, ⟨6277101735386680763835789423230994881791418453394400942016, 383678171921590822585574686, true⟩⟩
def yc2_666 : YCell := ⟨⟨6277101735386680763835789423246119928572657569253088555008, 0, true⟩, ⟨6277101735386680763835789423246158614198885237386679160832, 0, true⟩, ⟨6277101735386680763835789423246139271385771403319883857920, 0, true⟩, ⟨6277101735386680763835789423286842929752289701924319808020, 990418230356418, true⟩, ⟨6277101735386680763835789423214838509072409555684628588361, 63859380025463240, true⟩, ⟨6277101735386680763835789422958601437251232303016209622679, 3115551766697454, true⟩, ⟨6277101735386680763835789423215186826085463952226203944421, 127852522739614295054118965, true⟩, ⟨6277101735386680763835789423230227646051680967750542807470, 383557568218842885162356889, true⟩⟩
def yc2_667 : YCell := ⟨⟨6277101735386680763835789423246158614198885237386679152640, 0, true⟩, ⟨6277101735386680763835789423246197299825112905520269758464, 0, true⟩, ⟨6277101735386680763835789423246177957011999071453474455552, 0, true⟩, ⟨6277101735386680763835789423286846372369959922778273630985, 959217223949432, true⟩, ⟨6277101735386680763835789423214595286872049447972270478136, 63859380025269690, true⟩, ⟨6277101735386680763835789422958612266197567259116422326464, 3017140611480839, true⟩, ⟨6277101735386680763835789423214931159890921971253162769769, 127813671936646186919545686, true⟩, ⟨6277101735386680763835789423229460647468055024831419283516, 383441015809938560758637054, true⟩⟩
def yc2_668 : YCell := ⟨⟨6277101735386680763835789423246197299825112905520269750272, 0, true⟩, ⟨6277101735386680763835789423246235985451340573653860356096, 0, true⟩, ⟨6277101735386680763835789423246216642638226739587065053184, 0, true⟩, ⟨6277101735386680763835789423286849696229342184864719598737, 928017552038917, true⟩, ⟨6277101735386680763835789423214352075063984139321285261409, 63859380025076147, true⟩, ⟨6277101735386680763835789422958622720689620692069252547262, 2918759510625446, true⟩, ⟨6277101735386680763835789423214675570048614132981858141090, 127776170505436297170462314, true⟩, ⟨6277101735386680763835789423228693877941131510017505397478, 383328511516308891511386937, true⟩⟩
def yc2_669 : YCell := ⟨⟨6277101735386680763835789423246235985451340573653860347904, 0, true⟩, ⟨6277101735386680763835789423246274671077568241787450953728, 0, true⟩, ⟨6277101735386680763835789423246255328264454407720655650816, 0, true⟩, ⟨6277101735386680763835789423286852901335421582836387481442, 896819167584279, true⟩, ⟨6277101735386680763835789423214108873282589587904726488747, 63859380024882614, true⟩, ⟨6277101735386680763835789422958632800837260200904872547829, 2820407425215484, true⟩, ⟨6277101735386680763835789423214420053860819409393625804637, 127740017423497422972965418, true⟩, ⟨6277101735386680763835789423227927329377747339252808388120, 383220052270492268918896251, true⟩⟩
def yc2_670 : YCell := ⟨⟨6277101735386680763835789423246274671077568241787450945536, 0, true⟩, ⟨6277101735386680763835789423246313356703795909921041551360, 0, true⟩, ⟨6277101735386680763835789423246294013890682075854246248448, 0, true⟩, ⟨6277101735386680763835789423286855987693004709859439015207, 865622023568124, true⟩, ⟨6277101735386680763835789423213865681162347115585246346596, 63859380024689087, true⟩, ⟨6277101735386680763835789422958642506746403138125288239945, 2722083317148639, true⟩, ⟨6277101735386680763835789423214164608631824762981475005648, 127705211705326254576384512, true⟩, ⟨6277101735386680763835789423227160993690763400016355991152, 383115635115978763729153530, true⟩⟩
def yc2_671 : YCell := ⟨⟨6277101735386680763835789423246313356703795909921041543168, 0, true⟩, ⟨6277101735386680763835789423246352042330023578054632148992, 0, true⟩, ⟨6277101735386680763835789423246332699516909743987836846080, 0, true⟩, ⟨6277101735386680763835789423286858955306719708110744000614, 834426072995406, true⟩, ⟨6277101735386680763835789423213622498337839552391385129200, 63859380024495569, true⟩, ⟨6277101735386680763835789422958651838519019496903418175273, 2623786149106477, true⟩, ⟨6277101735386680763835789423213909231667851231923588660941, 127671752402350415679696451, true⟩, ⟨6277101735386680763835789423226394862798842806842696957032, 383015257207051247039089350, true⟩⟩
def yc2_672 : YCell := ⟨⟨6277101735386680763835789423246352042330023578054632140800, 0, true⟩, ⟨6277101735386680763835789423246390727956251246188222746624, 0, true⟩, ⟨6277101735386680763835789423246371385143137412121427443712, 0, true⟩, ⟨6277101735386680763835789423286861804181016317426751284494, 803231268892583, true⟩, ⟨6277101735386680763835789423213379324443747380993860710499, 63859380024302057, true⟩, ⟨6277101735386680763835789422958660796253134690189191808846, 2525514884524893, true⟩, ⟨6277101735386680763835789423213653920276980115851852297544, 127639638602880828036298895, true⟩, ⟨6277101735386680763835789423225628928626229458627487866840, 382918915808642484108896682, true⟩⟩
def yc2_673 : YCell := ⟨⟨6277101735386680763835789423246390727956251246188222738432, 0, true⟩, ⟨6277101735386680763835789423246429413582478914321813344256, 0, true⟩, ⟨6277101735386680763835789423246410070769365080255018041344, 0, true⟩, ⟨6277101735386680763835789423286864534320165922027780486385, 772037564306759, true⟩, ⟨6277101735386680763835789423213136159114844887271963074691, 63859380024108552, true⟩, ⟨6277101735386680763835789422958669380042832221622692550199, 2427268487564587, true⟩, ⟨6277101735386680763835789423213398671769079256434452951905, 127608869432064532779231884, true⟩, ⟨6277101735386680763835789423224863183102526880375289829925, 382826608296193598337695649, true⟩⟩
def yc2_674 : YCell := ⟨⟨6277101735386680763835789423246429413582478914321813336064, 0, true⟩, ⟨6277101735386680763835789423246468099208706582455403941888, 0, true⟩, ⟨6277101735386680763835789423246448756395592748388608638976, 0, true⟩, ⟨6277101735386680763835789423286867145728261595375633482343, 740844912304842, true⟩, ⟨6277101735386680763835789423212893001985996312585178263207, 63859380023915054, true⟩, ⟨6277101735386680763835789422958677589978256248570539405415, 2329045923081583, true⟩, ⟨6277101735386680763835789423213143483455729410837942296778, 127579444051838989631685984, true⟩, ⟨6277101735386680763835789423224097618162477343585757864542, 382738332155516968895057949, true⟩⟩
def yc2_675 : YCell := ⟨⟨6277101735386680763835789423246468099208706582455403933696, 0, true⟩, ⟨6277101735386680763835789423246506784834934250588994539520, 0, true⟩, ⟨6277101735386680763835789423246487442021820416522199236608, 0, true⟩, ⟨6277101735386680763835789423286869638409218143173979453207, 709653265972694, true⟩, ⟨6277101735386680763835789423212649852692152006532020726377, 63859380023721562, true⟩, ⟨6277101735386680763835789422958685426145614037443855957678, 2230846156597799, true⟩, ⟨6277101735386680763835789423212888352650150714860520676831, 127551361660888106475544545, true⟩, ⟨6277101735386680763835789423223332225745741255653493004701, 382654084982664319426633630, true⟩⟩
def yc2_676 : YCell := ⟨⟨6277101735386680763835789423246506784834934250588994531328, 0, true⟩, ⟨6277101735386680763835789423246545470461161918722585137152, 0, true⟩, ⟨6277101735386680763835789423246526127648048084655789834240, 0, true⟩, ⟨6277101735386680763835789423286872012366772144470191752437, 678462578414278, true⟩, ⟨6277101735386680763835789423212406710868344583850137114980, 63859380023528076, true⟩, ⟨6277101735386680763835789422958692888627178311291117450680, 2132668154271615, true⟩, ⟨6277101735386680763835789423212633276667129229213065491284, 127524621494603062038455304, true⟩, ⟨6277101735386680763835789423222566997796676798711127448061, 382573864483809186115365910, true⟩⟩
def yc2_677 : YCell := ⟨⟨6277101735386680763835789423246545470461161918722585128960, 0, true⟩, ⟨6277101735386680763835789423246584156087389586856175734784, 0, true⟩, ⟨6277101735386680763835789423246564813274275752789380431872, 0, true⟩, ⟨6277101735386680763835789423286874267604481990875942660701, 647272802750823, true⟩, ⟨6277101735386680763835789423212163576149685084239660499942, 63859380023334596, true⟩, ⟨6277101735386680763835789422958699977501289489838080808081, 2034510882868547, true⟩, ⟨6277101735386680763835789423212378252822943567161012949102, 127499222825040122353348853, true⟩, ⟨6277101735386680763835789423221801926264119812554969821514, 382497668475120367060046555, true⟩⟩
def yc2_678 : YCell := ⟨⟨6277101735386680763835789423246584156087389586856175726592, 0, true⟩, ⟨6277101735386680763835789423246622841713617254989766332416, 0, true⟩, ⟨6277101735386680763835789423246603498900503420922971029504, 0, true⟩, ⟨6277101735386680763835789423286876404125727923934036774570, 616083892119965, true⟩, ⟨6277101735386680763835789423211920448171359132186564592033, 63859380023141120, true⟩, ⟨6277101735386680763835789422958706692842357822173532624128, 1936373309731854, true⟩, ⟨6277101735386680763835789423212123278435291599957316933038, 127475164960885033221775657, true⟩, ⟨6277101735386680763835789423221037003101163910943881773322, 382425494882655099665326966, true⟩⟩
def yc2_679 : YCell := ⟨⟨6277101735386680763835789423246622841713617254989766324224, 0, true⟩, ⟨6277101735386680763835789423246661527339844923123356930048, 0, true⟩, ⟨6277101735386680763835789423246642184526731089056561627136, 0, true⟩, ⟨6277101735386680763835789423286878421933712070598850604725, 584895799674912, true⟩, ⟨6277101735386680763835789423211677326568623099952872592066, 63859380022947651, true⟩, ⟨6277101735386680763835789422958713034720865412085214762132, 1838254402753277, true⟩, ⟨6277101735386680763835789423211868350823217234585646867793, 127452447247416317511531041, true⟩, ⟨6277101735386680763835789423220272220264940814828871577586, 382357341742248952534593119, true⟩⟩
def yc2_680 : YCell := ⟨⟨6277101735386680763835789423246661527339844923123356921856, 0, true⟩, ⟨6277101735386680763835789423246700212966072591256947527680, 0, true⟩, ⟨6277101735386680763835789423246680870152958757190152224768, 0, true⟩, ⟨6277101735386680763835789423286880321031458476838121187216, 553708478583591, true⟩, ⟨6277101735386680763835789423211434210976800273246512266888, 63859380022754185, true⟩, ⟨6277101735386680763835789422958719003203368136171818559847, 1740153130343725, true⟩, ⟨6277101735386680763835789423211613467307037261662141186069, 127431069066471819303400114, true⟩, ⟨6277101735386680763835789423219507569716400896058354532416, 382293207199415457910200340, true⟩⟩
def yc2_681 : YCell := ⟨⟨6277101735386680763835789423246700212966072591256947519488, 0, true⟩, ⟨6277101735386680763835789423246738898592300259390538125312, 0, true⟩, ⟨6277101735386680763835789423246719555779186425323742822400, 0, true⟩, ⟨6277101735386680763835789423286882101421813139376079855197, 522521882027811, true⟩, ⟨6277101735386680763835789423211191101031277017134775227734, 63859380022560724, true⟩, ⟨6277101735386680763835789422958724598352497454890040441792, 1642068461404056, true⟩, ⟨6277101735386680763835789423211358625208268268793743227863, 127411029836416703161949186, true⟩, ⟨6277101735386680763835789423218743043420093917453160657798, 382233089509250109485847555, true⟩⟩
def yc2_682 : YCell := ⟨⟨6277101735386680763835789423246738898592300259390538117120, 0, true⟩, ⟨6277101735386680763835789423246777584218527927524128722944, 0, true⟩, ⟨6277101735386680763835789423246758241405414093457333420032, 0, true⟩, ⟨6277101735386680763835789423286883763107444035558265742452, 491335963202414, true⟩, ⟨6277101735386680763835789423210947996367498944393818232025, 63859380022367268, true⟩, ⟨6277101735386680763835789422958729820226962116565649314927, 1543999365295828, true⟩, ⟨6277101735386680763835789423211103821849553615846744019076, 127392329012113544657826292, true⟩, ⟨6277101735386680763835789423217978633343949958612163031435, 382176987036340633973478871, true⟩⟩
def yc2_683 : YCell := ⟨⟨6277101735386680763835789423246777584218527927524128714752, 0, true⟩, ⟨6277101735386680763835789423246816269844755595657719320576, 0, true⟩, ⟨6277101735386680763835789423246796927031641761590924017664, 0, true⟩, ⟨6277101735386680763835789423286885306090841151337679585951, 460150675314435, true⟩, ⟨6277101735386680763835789423210704896620967086781414913325, 63859380022173815, true⟩, ⟨6277101735386680763835789422958734668881549754452889806968, 1445944811812114, true⟩, ⟨6277101735386680763835789423210849054554590468200966624738, 127374966084894254203859075, true⟩, ⟨6277101735386680763835789423217214331459060515674830848422, 382124898254682762611577221, true⟩⟩
def yc2_684 : YCell := ⟨⟨6277101735386680763835789423246816269844755595657719312384, 0, true⟩, ⟨6277101735386680763835789423246854955470983263791309918208, 0, true⟩, ⟨6277101735386680763835789423246835612657869429724514615296, 0, true⟩, ⟨6277101735386680763835789423286886730374316507414290718239, 428965971582258, true⟩, ⟨6277101735386680763835789423210461801427234064360873892526, 63859380021980366, true⟩, ⟨6277101735386680763835789422958739144367128377022831169906, 1347903771148327, true⟩, ⟨6277101735386680763835789423210594320648056885218545383089, 127358940582532938624050772, true⟩, ⟨6277101735386680763835789423216450129739459766727567123474, 382076821747598815872152312, true⟩⟩
def yc2_685 : YCell := ⟨⟨6277101735386680763835789423246854955470983263791309910016, 0, true⟩, ⟨6277101735386680763835789423246893641097210931924900515840, 0, true⟩, ⟨6277101735386680763835789423246874298284097097858105212928, 0, true⟩, ⟨6277101735386680763835789423286888035960004183478795817323, 397781805234769, true⟩, ⟨6277101735386680763835789423210218710421900260184249340649, 63859380021786920, true⟩, ⟨6277101735386680763835789422958743246730647751401008747501, 1249875213873043, true⟩, ⟨6277101735386680763835789423210339617455538958225015657747, 127344252069223527274042593, true⟩, ⟨6277101735386680763835789423215686020161905985746977947449, 382032756207670581822127778, true⟩⟩
def yc2_686 : YCell := ⟨⟨6277101735386680763835789423246893641097210931924900507648, 0, true⟩, ⟨6277101735386680763835789423246932326723438600058491113472, 0, true⟩, ⟨6277101735386680763835789423246912983910324765991695810560, 0, true⟩, ⟨6277101735386680763835789423286889222849860340601443518853, 366598129510525, true⟩, ⟨6277101735386680763835789423209975623240609994488343136943, 63859380021593478, true⟩, ⟨6277101735386680763835789422958746976015140680151906387380, 1151858110898903, true⟩, ⟨6277101735386680763835789423210084942303457995240461903672, 127330900145555395862315710, true⟩, ⟨6277101735386680763835789423214921994705663096793316685223, 381992700436666187586947128, true⟩⟩
def yc2_687 : YCell := ⟨⟨6277101735386680763835789423246932326723438600058491105280, 0, true⟩, ⟨6277101735386680763835789423246971012349666268192081711104, 0, true⟩, ⟨6277101735386680763835789423246951669536552434125286408192, 0, true⟩, ⟨6277101735386680763835789423286890291045663241756964657047, 335414897656900, true⟩, ⟨6277101735386680763835789423209732539519047699134311229337, 63859380021400038, true⟩, ⟨6277101735386680763835789422958750332259724171446053835356, 1053851433453454, true⟩, ⟨6277101735386680763835789423209830292518997750340093679595, 127318884448493113201022685, true⟩, ⟨6277101735386680763835789423214158045352282362092212012992, 381956653345479339603068053, true⟩⟩
def yc2_688 : YCell := ⟨⟨6277101735386680763835789423246971012349666268192081702912, 0, true⟩, ⟨6277101735386680763835789423247009697975893936325672308736, 0, true⟩, ⟨6277101735386680763835789423246990355162780102258877005824, 0, true⟩, ⟨6277101735386680763835789423286891240549013270474505341104, 304232062929253, true⟩, ⟨6277101735386680763835789423209489458892934094483312018354, 63859380021206600, true⟩, ⟨6277101735386680763835789422958753315499600502633443789927, 955854153050094, true⟩, ⟨6277101735386680763835789423209575665430031690805137225538, 127308204651358904139572549, true⟩, ⟨6277101735386680763835789423213394164085384183487342650822, 381924613954076712418717646, true⟩⟩
def yc2_689 : YCell := ⟨⟨6277101735386680763835789423247009697975893936325672300544, 0, true⟩, ⟨6277101735386680763835789423247048383602121604459262906368, 0, true⟩, ⟨6277101735386680763835789423247029040789007770392467603456, 0, true⟩, ⟨6277101735386680763835789423286892071361332947620430179472, 273049578590086, true⟩, ⟨6277101735386680763835789423209246380998022367733779955090, 63859380021013165, true⟩, ⟨6277101735386680763835789422958755925766058177301238477725, 857865241458964, true⟩, ⟨6277101735386680763835789423209321058365050299950378332594, 127298860463814509979736778, true⟩, ⟨6277101735386680763835789423212630342890440010923065971989, 381896581391443529939210332, true⟩⟩
def yc2_690 : YCell := ⟨⟨6277101735386680763835789423247048383602121604459262898176, 0, true⟩, ⟨6277101735386680763835789423247087069228349272592853504000, 0, true⟩, ⟨6277101735386680763835789423247067726415235438526058201088, 0, true⟩, ⟨6277101735386680763835789423286892783483866946323646645154, 241867397908193, true⟩, ⟨6277101735386680763835789423209003305470094349797073925126, 63859380020819732, true⟩, ⟨6277101735386680763835789422958758163086472775893996481877, 759883670677856, true⟩, ⟨6277101735386680763835789423209066468653088412878977503988, 127290851631846400788237042, true⟩, ⟨6277101735386680763835789423211866573754554349708863486171, 381872554895539202364711124, true⟩⟩
def yc2_691 : YCell := ⟨⟨6277101735386680763835789423247087069228349272592853495808, 0, true⟩, ⟨6277101735386680763835789423247125754854576940726444101632, 0, true⟩, ⟨6277101735386680763835789423247106412041463106659648798720, 0, true⟩, ⟨6277101735386680763835789423286893376917682105025445686929, 210685474157835, true⟩, ⟨6277101735386680763835789423208760231944956695339980262930, 63859380020626300, true⟩, ⟨6277101735386680763835789422958760027484307699882427255487, 661908412903205, true⟩, ⟨6277101735386680763835789423208811893623652579355715314102, 127284177937753444653946244, true⟩, ⟨6277101735386680763835789423211102848666246849139076916513, 381852533813260333961838730, true⟩⟩
def yc2_692 : YCell := ⟨⟨6277101735386680763835789423247125754854576940726444093440, 0, true⟩, ⟨6277101735386680763835789423247164440480804608860034699264, 0, true⟩, ⟨6277101735386680763835789423247145097667690774793239396352, 0, true⟩, ⟨6277101735386680763835789423286893851663667438666777510482, 179503760617888, true⟩, ⟨6277101735386680763835789423208517160058437063314424170962, 63859380020432870, true⟩, ⟨6277101735386680763835789422958761518979114809558510478072, 563938440501002, true⟩, ⟨6277101735386680763835789423208557330606648450671739213745, 127278839200135246929229654, true⟩, ⟨6277101735386680763835789423210339159615234463087148615443, 381836517600405740787688960, true⟩⟩
def yc2_693 : YCell := ⟨⟨6277101735386680763835789423247164440480804608860034691072, 0, true⟩, ⟨6277101735386680763835789423247203126107032276993625296896, 0, true⟩, ⟨6277101735386680763835789423247183783293918442926829993984, 0, true⟩, ⟨6277101735386680763835789423286894207722534148015175157321, 148322210571009, true⟩, ⟨6277101735386680763835789423208274089446380295781951722340, 63859380020239440, true⟩, ⟨6277101735386680763835789422958762637586534955495850086716, 465972725977764, true⟩, ⟨6277101735386680763835789423208302776932308188268484065868, 127274835273882051814863493, true⟩, ⟨6277101735386680763835789423209575498592213675877383171811, 381824505821646155444590477, true⟩⟩
def yc2_694 : YCell := ⟨⟨6277101735386680763835789423247203126107032276993625288704, 0, true⟩, ⟨6277101735386680763835789423247241811733259945127215894528, 0, true⟩, ⟨6277101735386680763835789423247222468920146111060420591616, 0, true⟩, ⟨6277101735386680763835789423286894445094815627120690378842, 117140777302795, true⟩, ⟨6277101735386680763835789423208031019744644599174253886986, 63859380020046012, true⟩, ⟨6277101735386680763835789422958763383318298403668445455054, 368010241951518, true⟩, ⟨6277101735386680763835789423208048229931117888445894953659, 127272166050168756472835813, true⟩, ⟨6277101735386680763835789423208811857588642776409615835185, 381816498150506269418507438, true⟩⟩
def yc2_695 : YCell := ⟨⟨6277101735386680763835789423247241811733259945127215886336, 0, true⟩, ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩, ⟨6277101735386680763835789423247261154546373779194011189248, 0, true⟩, ⟨6277101735386680763835789423286894563780867468907808392556, 85959414100938, true⟩, ⟨6277101735386680763835789423207787950589097727746128378863, 63859380019852583, true⟩, ⟨6277101735386680763835789422958763756182225154271041036804, 270049961122741, true⟩, ⟨6277101735386680763835789423207793686933778456215799020359, 127270831423011751764507467, true⟩, ⟨6277101735386680763835789423208048228596624479719328035287, 381812494269035255293522395, true⟩⟩
def yt2_0_2 (idx : Nat) : YCell := bsel (Nat.blt idx 1) yc2_0 yc2_1
def yt2_3_5 (idx : Nat) : YCell := bsel (Nat.blt idx 4) yc2_3 yc2_4
def yt2_2_5 (idx : Nat) : YCell := bsel (Nat.blt idx 3) yc2_2 (yt2_3_5 idx)
def yt2_0_5 (idx : Nat) : YCell := bsel (Nat.blt idx 2) (yt2_0_2 idx) (yt2_2_5 idx)
def yt2_5_7 (idx : Nat) : YCell := bsel (Nat.blt idx 6) yc2_5 yc2_6
def yt2_8_10 (idx : Nat) : YCell := bsel (Nat.blt idx 9) yc2_8 yc2_9
def yt2_7_10 (idx : Nat) : YCell := bsel (Nat.blt idx 8) yc2_7 (yt2_8_10 idx)
def yt2_5_10 (idx : Nat) : YCell := bsel (Nat.blt idx 7) (yt2_5_7 idx) (yt2_7_10 idx)
def yt2_0_10 (idx : Nat) : YCell := bsel (Nat.blt idx 5) (yt2_0_5 idx) (yt2_5_10 idx)
def yt2_10_12 (idx : Nat) : YCell := bsel (Nat.blt idx 11) yc2_10 yc2_11
def yt2_13_15 (idx : Nat) : YCell := bsel (Nat.blt idx 14) yc2_13 yc2_14
def yt2_12_15 (idx : Nat) : YCell := bsel (Nat.blt idx 13) yc2_12 (yt2_13_15 idx)
def yt2_10_15 (idx : Nat) : YCell := bsel (Nat.blt idx 12) (yt2_10_12 idx) (yt2_12_15 idx)
def yt2_16_18 (idx : Nat) : YCell := bsel (Nat.blt idx 17) yc2_16 yc2_17
def yt2_15_18 (idx : Nat) : YCell := bsel (Nat.blt idx 16) yc2_15 (yt2_16_18 idx)
def yt2_19_21 (idx : Nat) : YCell := bsel (Nat.blt idx 20) yc2_19 yc2_20
def yt2_18_21 (idx : Nat) : YCell := bsel (Nat.blt idx 19) yc2_18 (yt2_19_21 idx)
def yt2_15_21 (idx : Nat) : YCell := bsel (Nat.blt idx 18) (yt2_15_18 idx) (yt2_18_21 idx)
def yt2_10_21 (idx : Nat) : YCell := bsel (Nat.blt idx 15) (yt2_10_15 idx) (yt2_15_21 idx)
def yt2_0_21 (idx : Nat) : YCell := bsel (Nat.blt idx 10) (yt2_0_10 idx) (yt2_10_21 idx)
def yt2_21_23 (idx : Nat) : YCell := bsel (Nat.blt idx 22) yc2_21 yc2_22
def yt2_24_26 (idx : Nat) : YCell := bsel (Nat.blt idx 25) yc2_24 yc2_25
def yt2_23_26 (idx : Nat) : YCell := bsel (Nat.blt idx 24) yc2_23 (yt2_24_26 idx)
def yt2_21_26 (idx : Nat) : YCell := bsel (Nat.blt idx 23) (yt2_21_23 idx) (yt2_23_26 idx)
def yt2_27_29 (idx : Nat) : YCell := bsel (Nat.blt idx 28) yc2_27 yc2_28
def yt2_26_29 (idx : Nat) : YCell := bsel (Nat.blt idx 27) yc2_26 (yt2_27_29 idx)
def yt2_30_32 (idx : Nat) : YCell := bsel (Nat.blt idx 31) yc2_30 yc2_31
def yt2_29_32 (idx : Nat) : YCell := bsel (Nat.blt idx 30) yc2_29 (yt2_30_32 idx)
def yt2_26_32 (idx : Nat) : YCell := bsel (Nat.blt idx 29) (yt2_26_29 idx) (yt2_29_32 idx)
def yt2_21_32 (idx : Nat) : YCell := bsel (Nat.blt idx 26) (yt2_21_26 idx) (yt2_26_32 idx)
def yt2_32_34 (idx : Nat) : YCell := bsel (Nat.blt idx 33) yc2_32 yc2_33
def yt2_35_37 (idx : Nat) : YCell := bsel (Nat.blt idx 36) yc2_35 yc2_36
def yt2_34_37 (idx : Nat) : YCell := bsel (Nat.blt idx 35) yc2_34 (yt2_35_37 idx)
def yt2_32_37 (idx : Nat) : YCell := bsel (Nat.blt idx 34) (yt2_32_34 idx) (yt2_34_37 idx)
def yt2_38_40 (idx : Nat) : YCell := bsel (Nat.blt idx 39) yc2_38 yc2_39
def yt2_37_40 (idx : Nat) : YCell := bsel (Nat.blt idx 38) yc2_37 (yt2_38_40 idx)
def yt2_41_43 (idx : Nat) : YCell := bsel (Nat.blt idx 42) yc2_41 yc2_42
def yt2_40_43 (idx : Nat) : YCell := bsel (Nat.blt idx 41) yc2_40 (yt2_41_43 idx)
def yt2_37_43 (idx : Nat) : YCell := bsel (Nat.blt idx 40) (yt2_37_40 idx) (yt2_40_43 idx)
def yt2_32_43 (idx : Nat) : YCell := bsel (Nat.blt idx 37) (yt2_32_37 idx) (yt2_37_43 idx)
def yt2_21_43 (idx : Nat) : YCell := bsel (Nat.blt idx 32) (yt2_21_32 idx) (yt2_32_43 idx)
def yt2_0_43 (idx : Nat) : YCell := bsel (Nat.blt idx 21) (yt2_0_21 idx) (yt2_21_43 idx)
def yt2_43_45 (idx : Nat) : YCell := bsel (Nat.blt idx 44) yc2_43 yc2_44
def yt2_46_48 (idx : Nat) : YCell := bsel (Nat.blt idx 47) yc2_46 yc2_47
def yt2_45_48 (idx : Nat) : YCell := bsel (Nat.blt idx 46) yc2_45 (yt2_46_48 idx)
def yt2_43_48 (idx : Nat) : YCell := bsel (Nat.blt idx 45) (yt2_43_45 idx) (yt2_45_48 idx)
def yt2_49_51 (idx : Nat) : YCell := bsel (Nat.blt idx 50) yc2_49 yc2_50
def yt2_48_51 (idx : Nat) : YCell := bsel (Nat.blt idx 49) yc2_48 (yt2_49_51 idx)
def yt2_52_54 (idx : Nat) : YCell := bsel (Nat.blt idx 53) yc2_52 yc2_53
def yt2_51_54 (idx : Nat) : YCell := bsel (Nat.blt idx 52) yc2_51 (yt2_52_54 idx)
def yt2_48_54 (idx : Nat) : YCell := bsel (Nat.blt idx 51) (yt2_48_51 idx) (yt2_51_54 idx)
def yt2_43_54 (idx : Nat) : YCell := bsel (Nat.blt idx 48) (yt2_43_48 idx) (yt2_48_54 idx)
def yt2_54_56 (idx : Nat) : YCell := bsel (Nat.blt idx 55) yc2_54 yc2_55
def yt2_57_59 (idx : Nat) : YCell := bsel (Nat.blt idx 58) yc2_57 yc2_58
def yt2_56_59 (idx : Nat) : YCell := bsel (Nat.blt idx 57) yc2_56 (yt2_57_59 idx)
def yt2_54_59 (idx : Nat) : YCell := bsel (Nat.blt idx 56) (yt2_54_56 idx) (yt2_56_59 idx)
def yt2_60_62 (idx : Nat) : YCell := bsel (Nat.blt idx 61) yc2_60 yc2_61
def yt2_59_62 (idx : Nat) : YCell := bsel (Nat.blt idx 60) yc2_59 (yt2_60_62 idx)
def yt2_63_65 (idx : Nat) : YCell := bsel (Nat.blt idx 64) yc2_63 yc2_64
def yt2_62_65 (idx : Nat) : YCell := bsel (Nat.blt idx 63) yc2_62 (yt2_63_65 idx)
def yt2_59_65 (idx : Nat) : YCell := bsel (Nat.blt idx 62) (yt2_59_62 idx) (yt2_62_65 idx)
def yt2_54_65 (idx : Nat) : YCell := bsel (Nat.blt idx 59) (yt2_54_59 idx) (yt2_59_65 idx)
def yt2_43_65 (idx : Nat) : YCell := bsel (Nat.blt idx 54) (yt2_43_54 idx) (yt2_54_65 idx)
def yt2_65_67 (idx : Nat) : YCell := bsel (Nat.blt idx 66) yc2_65 yc2_66
def yt2_68_70 (idx : Nat) : YCell := bsel (Nat.blt idx 69) yc2_68 yc2_69
def yt2_67_70 (idx : Nat) : YCell := bsel (Nat.blt idx 68) yc2_67 (yt2_68_70 idx)
def yt2_65_70 (idx : Nat) : YCell := bsel (Nat.blt idx 67) (yt2_65_67 idx) (yt2_67_70 idx)
def yt2_71_73 (idx : Nat) : YCell := bsel (Nat.blt idx 72) yc2_71 yc2_72
def yt2_70_73 (idx : Nat) : YCell := bsel (Nat.blt idx 71) yc2_70 (yt2_71_73 idx)
def yt2_74_76 (idx : Nat) : YCell := bsel (Nat.blt idx 75) yc2_74 yc2_75
def yt2_73_76 (idx : Nat) : YCell := bsel (Nat.blt idx 74) yc2_73 (yt2_74_76 idx)
def yt2_70_76 (idx : Nat) : YCell := bsel (Nat.blt idx 73) (yt2_70_73 idx) (yt2_73_76 idx)
def yt2_65_76 (idx : Nat) : YCell := bsel (Nat.blt idx 70) (yt2_65_70 idx) (yt2_70_76 idx)
def yt2_76_78 (idx : Nat) : YCell := bsel (Nat.blt idx 77) yc2_76 yc2_77
def yt2_79_81 (idx : Nat) : YCell := bsel (Nat.blt idx 80) yc2_79 yc2_80
def yt2_78_81 (idx : Nat) : YCell := bsel (Nat.blt idx 79) yc2_78 (yt2_79_81 idx)
def yt2_76_81 (idx : Nat) : YCell := bsel (Nat.blt idx 78) (yt2_76_78 idx) (yt2_78_81 idx)
def yt2_82_84 (idx : Nat) : YCell := bsel (Nat.blt idx 83) yc2_82 yc2_83
def yt2_81_84 (idx : Nat) : YCell := bsel (Nat.blt idx 82) yc2_81 (yt2_82_84 idx)
def yt2_85_87 (idx : Nat) : YCell := bsel (Nat.blt idx 86) yc2_85 yc2_86
def yt2_84_87 (idx : Nat) : YCell := bsel (Nat.blt idx 85) yc2_84 (yt2_85_87 idx)
def yt2_81_87 (idx : Nat) : YCell := bsel (Nat.blt idx 84) (yt2_81_84 idx) (yt2_84_87 idx)
def yt2_76_87 (idx : Nat) : YCell := bsel (Nat.blt idx 81) (yt2_76_81 idx) (yt2_81_87 idx)
def yt2_65_87 (idx : Nat) : YCell := bsel (Nat.blt idx 76) (yt2_65_76 idx) (yt2_76_87 idx)
def yt2_43_87 (idx : Nat) : YCell := bsel (Nat.blt idx 65) (yt2_43_65 idx) (yt2_65_87 idx)
def yt2_0_87 (idx : Nat) : YCell := bsel (Nat.blt idx 43) (yt2_0_43 idx) (yt2_43_87 idx)
def yt2_87_89 (idx : Nat) : YCell := bsel (Nat.blt idx 88) yc2_87 yc2_88
def yt2_90_92 (idx : Nat) : YCell := bsel (Nat.blt idx 91) yc2_90 yc2_91
def yt2_89_92 (idx : Nat) : YCell := bsel (Nat.blt idx 90) yc2_89 (yt2_90_92 idx)
def yt2_87_92 (idx : Nat) : YCell := bsel (Nat.blt idx 89) (yt2_87_89 idx) (yt2_89_92 idx)
def yt2_92_94 (idx : Nat) : YCell := bsel (Nat.blt idx 93) yc2_92 yc2_93
def yt2_95_97 (idx : Nat) : YCell := bsel (Nat.blt idx 96) yc2_95 yc2_96
def yt2_94_97 (idx : Nat) : YCell := bsel (Nat.blt idx 95) yc2_94 (yt2_95_97 idx)
def yt2_92_97 (idx : Nat) : YCell := bsel (Nat.blt idx 94) (yt2_92_94 idx) (yt2_94_97 idx)
def yt2_87_97 (idx : Nat) : YCell := bsel (Nat.blt idx 92) (yt2_87_92 idx) (yt2_92_97 idx)
def yt2_97_99 (idx : Nat) : YCell := bsel (Nat.blt idx 98) yc2_97 yc2_98
def yt2_100_102 (idx : Nat) : YCell := bsel (Nat.blt idx 101) yc2_100 yc2_101
def yt2_99_102 (idx : Nat) : YCell := bsel (Nat.blt idx 100) yc2_99 (yt2_100_102 idx)
def yt2_97_102 (idx : Nat) : YCell := bsel (Nat.blt idx 99) (yt2_97_99 idx) (yt2_99_102 idx)
def yt2_103_105 (idx : Nat) : YCell := bsel (Nat.blt idx 104) yc2_103 yc2_104
def yt2_102_105 (idx : Nat) : YCell := bsel (Nat.blt idx 103) yc2_102 (yt2_103_105 idx)
def yt2_106_108 (idx : Nat) : YCell := bsel (Nat.blt idx 107) yc2_106 yc2_107
def yt2_105_108 (idx : Nat) : YCell := bsel (Nat.blt idx 106) yc2_105 (yt2_106_108 idx)
def yt2_102_108 (idx : Nat) : YCell := bsel (Nat.blt idx 105) (yt2_102_105 idx) (yt2_105_108 idx)
def yt2_97_108 (idx : Nat) : YCell := bsel (Nat.blt idx 102) (yt2_97_102 idx) (yt2_102_108 idx)
def yt2_87_108 (idx : Nat) : YCell := bsel (Nat.blt idx 97) (yt2_87_97 idx) (yt2_97_108 idx)
def yt2_108_110 (idx : Nat) : YCell := bsel (Nat.blt idx 109) yc2_108 yc2_109
def yt2_111_113 (idx : Nat) : YCell := bsel (Nat.blt idx 112) yc2_111 yc2_112
def yt2_110_113 (idx : Nat) : YCell := bsel (Nat.blt idx 111) yc2_110 (yt2_111_113 idx)
def yt2_108_113 (idx : Nat) : YCell := bsel (Nat.blt idx 110) (yt2_108_110 idx) (yt2_110_113 idx)
def yt2_114_116 (idx : Nat) : YCell := bsel (Nat.blt idx 115) yc2_114 yc2_115
def yt2_113_116 (idx : Nat) : YCell := bsel (Nat.blt idx 114) yc2_113 (yt2_114_116 idx)
def yt2_117_119 (idx : Nat) : YCell := bsel (Nat.blt idx 118) yc2_117 yc2_118
def yt2_116_119 (idx : Nat) : YCell := bsel (Nat.blt idx 117) yc2_116 (yt2_117_119 idx)
def yt2_113_119 (idx : Nat) : YCell := bsel (Nat.blt idx 116) (yt2_113_116 idx) (yt2_116_119 idx)
def yt2_108_119 (idx : Nat) : YCell := bsel (Nat.blt idx 113) (yt2_108_113 idx) (yt2_113_119 idx)
def yt2_119_121 (idx : Nat) : YCell := bsel (Nat.blt idx 120) yc2_119 yc2_120
def yt2_122_124 (idx : Nat) : YCell := bsel (Nat.blt idx 123) yc2_122 yc2_123
def yt2_121_124 (idx : Nat) : YCell := bsel (Nat.blt idx 122) yc2_121 (yt2_122_124 idx)
def yt2_119_124 (idx : Nat) : YCell := bsel (Nat.blt idx 121) (yt2_119_121 idx) (yt2_121_124 idx)
def yt2_125_127 (idx : Nat) : YCell := bsel (Nat.blt idx 126) yc2_125 yc2_126
def yt2_124_127 (idx : Nat) : YCell := bsel (Nat.blt idx 125) yc2_124 (yt2_125_127 idx)
def yt2_128_130 (idx : Nat) : YCell := bsel (Nat.blt idx 129) yc2_128 yc2_129
def yt2_127_130 (idx : Nat) : YCell := bsel (Nat.blt idx 128) yc2_127 (yt2_128_130 idx)
def yt2_124_130 (idx : Nat) : YCell := bsel (Nat.blt idx 127) (yt2_124_127 idx) (yt2_127_130 idx)
def yt2_119_130 (idx : Nat) : YCell := bsel (Nat.blt idx 124) (yt2_119_124 idx) (yt2_124_130 idx)
def yt2_108_130 (idx : Nat) : YCell := bsel (Nat.blt idx 119) (yt2_108_119 idx) (yt2_119_130 idx)
def yt2_87_130 (idx : Nat) : YCell := bsel (Nat.blt idx 108) (yt2_87_108 idx) (yt2_108_130 idx)
def yt2_130_132 (idx : Nat) : YCell := bsel (Nat.blt idx 131) yc2_130 yc2_131
def yt2_133_135 (idx : Nat) : YCell := bsel (Nat.blt idx 134) yc2_133 yc2_134
def yt2_132_135 (idx : Nat) : YCell := bsel (Nat.blt idx 133) yc2_132 (yt2_133_135 idx)
def yt2_130_135 (idx : Nat) : YCell := bsel (Nat.blt idx 132) (yt2_130_132 idx) (yt2_132_135 idx)
def yt2_136_138 (idx : Nat) : YCell := bsel (Nat.blt idx 137) yc2_136 yc2_137
def yt2_135_138 (idx : Nat) : YCell := bsel (Nat.blt idx 136) yc2_135 (yt2_136_138 idx)
def yt2_139_141 (idx : Nat) : YCell := bsel (Nat.blt idx 140) yc2_139 yc2_140
def yt2_138_141 (idx : Nat) : YCell := bsel (Nat.blt idx 139) yc2_138 (yt2_139_141 idx)
def yt2_135_141 (idx : Nat) : YCell := bsel (Nat.blt idx 138) (yt2_135_138 idx) (yt2_138_141 idx)
def yt2_130_141 (idx : Nat) : YCell := bsel (Nat.blt idx 135) (yt2_130_135 idx) (yt2_135_141 idx)
def yt2_141_143 (idx : Nat) : YCell := bsel (Nat.blt idx 142) yc2_141 yc2_142
def yt2_144_146 (idx : Nat) : YCell := bsel (Nat.blt idx 145) yc2_144 yc2_145
def yt2_143_146 (idx : Nat) : YCell := bsel (Nat.blt idx 144) yc2_143 (yt2_144_146 idx)
def yt2_141_146 (idx : Nat) : YCell := bsel (Nat.blt idx 143) (yt2_141_143 idx) (yt2_143_146 idx)
def yt2_147_149 (idx : Nat) : YCell := bsel (Nat.blt idx 148) yc2_147 yc2_148
def yt2_146_149 (idx : Nat) : YCell := bsel (Nat.blt idx 147) yc2_146 (yt2_147_149 idx)
def yt2_150_152 (idx : Nat) : YCell := bsel (Nat.blt idx 151) yc2_150 yc2_151
def yt2_149_152 (idx : Nat) : YCell := bsel (Nat.blt idx 150) yc2_149 (yt2_150_152 idx)
def yt2_146_152 (idx : Nat) : YCell := bsel (Nat.blt idx 149) (yt2_146_149 idx) (yt2_149_152 idx)
def yt2_141_152 (idx : Nat) : YCell := bsel (Nat.blt idx 146) (yt2_141_146 idx) (yt2_146_152 idx)
def yt2_130_152 (idx : Nat) : YCell := bsel (Nat.blt idx 141) (yt2_130_141 idx) (yt2_141_152 idx)
def yt2_152_154 (idx : Nat) : YCell := bsel (Nat.blt idx 153) yc2_152 yc2_153
def yt2_155_157 (idx : Nat) : YCell := bsel (Nat.blt idx 156) yc2_155 yc2_156
def yt2_154_157 (idx : Nat) : YCell := bsel (Nat.blt idx 155) yc2_154 (yt2_155_157 idx)
def yt2_152_157 (idx : Nat) : YCell := bsel (Nat.blt idx 154) (yt2_152_154 idx) (yt2_154_157 idx)
def yt2_158_160 (idx : Nat) : YCell := bsel (Nat.blt idx 159) yc2_158 yc2_159
def yt2_157_160 (idx : Nat) : YCell := bsel (Nat.blt idx 158) yc2_157 (yt2_158_160 idx)
def yt2_161_163 (idx : Nat) : YCell := bsel (Nat.blt idx 162) yc2_161 yc2_162
def yt2_160_163 (idx : Nat) : YCell := bsel (Nat.blt idx 161) yc2_160 (yt2_161_163 idx)
def yt2_157_163 (idx : Nat) : YCell := bsel (Nat.blt idx 160) (yt2_157_160 idx) (yt2_160_163 idx)
def yt2_152_163 (idx : Nat) : YCell := bsel (Nat.blt idx 157) (yt2_152_157 idx) (yt2_157_163 idx)
def yt2_163_165 (idx : Nat) : YCell := bsel (Nat.blt idx 164) yc2_163 yc2_164
def yt2_166_168 (idx : Nat) : YCell := bsel (Nat.blt idx 167) yc2_166 yc2_167
def yt2_165_168 (idx : Nat) : YCell := bsel (Nat.blt idx 166) yc2_165 (yt2_166_168 idx)
def yt2_163_168 (idx : Nat) : YCell := bsel (Nat.blt idx 165) (yt2_163_165 idx) (yt2_165_168 idx)
def yt2_169_171 (idx : Nat) : YCell := bsel (Nat.blt idx 170) yc2_169 yc2_170
def yt2_168_171 (idx : Nat) : YCell := bsel (Nat.blt idx 169) yc2_168 (yt2_169_171 idx)
def yt2_172_174 (idx : Nat) : YCell := bsel (Nat.blt idx 173) yc2_172 yc2_173
def yt2_171_174 (idx : Nat) : YCell := bsel (Nat.blt idx 172) yc2_171 (yt2_172_174 idx)
def yt2_168_174 (idx : Nat) : YCell := bsel (Nat.blt idx 171) (yt2_168_171 idx) (yt2_171_174 idx)
def yt2_163_174 (idx : Nat) : YCell := bsel (Nat.blt idx 168) (yt2_163_168 idx) (yt2_168_174 idx)
def yt2_152_174 (idx : Nat) : YCell := bsel (Nat.blt idx 163) (yt2_152_163 idx) (yt2_163_174 idx)
def yt2_130_174 (idx : Nat) : YCell := bsel (Nat.blt idx 152) (yt2_130_152 idx) (yt2_152_174 idx)
def yt2_87_174 (idx : Nat) : YCell := bsel (Nat.blt idx 130) (yt2_87_130 idx) (yt2_130_174 idx)
def yt2_0_174 (idx : Nat) : YCell := bsel (Nat.blt idx 87) (yt2_0_87 idx) (yt2_87_174 idx)
def yt2_174_176 (idx : Nat) : YCell := bsel (Nat.blt idx 175) yc2_174 yc2_175
def yt2_177_179 (idx : Nat) : YCell := bsel (Nat.blt idx 178) yc2_177 yc2_178
def yt2_176_179 (idx : Nat) : YCell := bsel (Nat.blt idx 177) yc2_176 (yt2_177_179 idx)
def yt2_174_179 (idx : Nat) : YCell := bsel (Nat.blt idx 176) (yt2_174_176 idx) (yt2_176_179 idx)
def yt2_179_181 (idx : Nat) : YCell := bsel (Nat.blt idx 180) yc2_179 yc2_180
def yt2_182_184 (idx : Nat) : YCell := bsel (Nat.blt idx 183) yc2_182 yc2_183
def yt2_181_184 (idx : Nat) : YCell := bsel (Nat.blt idx 182) yc2_181 (yt2_182_184 idx)
def yt2_179_184 (idx : Nat) : YCell := bsel (Nat.blt idx 181) (yt2_179_181 idx) (yt2_181_184 idx)
def yt2_174_184 (idx : Nat) : YCell := bsel (Nat.blt idx 179) (yt2_174_179 idx) (yt2_179_184 idx)
def yt2_184_186 (idx : Nat) : YCell := bsel (Nat.blt idx 185) yc2_184 yc2_185
def yt2_187_189 (idx : Nat) : YCell := bsel (Nat.blt idx 188) yc2_187 yc2_188
def yt2_186_189 (idx : Nat) : YCell := bsel (Nat.blt idx 187) yc2_186 (yt2_187_189 idx)
def yt2_184_189 (idx : Nat) : YCell := bsel (Nat.blt idx 186) (yt2_184_186 idx) (yt2_186_189 idx)
def yt2_190_192 (idx : Nat) : YCell := bsel (Nat.blt idx 191) yc2_190 yc2_191
def yt2_189_192 (idx : Nat) : YCell := bsel (Nat.blt idx 190) yc2_189 (yt2_190_192 idx)
def yt2_193_195 (idx : Nat) : YCell := bsel (Nat.blt idx 194) yc2_193 yc2_194
def yt2_192_195 (idx : Nat) : YCell := bsel (Nat.blt idx 193) yc2_192 (yt2_193_195 idx)
def yt2_189_195 (idx : Nat) : YCell := bsel (Nat.blt idx 192) (yt2_189_192 idx) (yt2_192_195 idx)
def yt2_184_195 (idx : Nat) : YCell := bsel (Nat.blt idx 189) (yt2_184_189 idx) (yt2_189_195 idx)
def yt2_174_195 (idx : Nat) : YCell := bsel (Nat.blt idx 184) (yt2_174_184 idx) (yt2_184_195 idx)
def yt2_195_197 (idx : Nat) : YCell := bsel (Nat.blt idx 196) yc2_195 yc2_196
def yt2_198_200 (idx : Nat) : YCell := bsel (Nat.blt idx 199) yc2_198 yc2_199
def yt2_197_200 (idx : Nat) : YCell := bsel (Nat.blt idx 198) yc2_197 (yt2_198_200 idx)
def yt2_195_200 (idx : Nat) : YCell := bsel (Nat.blt idx 197) (yt2_195_197 idx) (yt2_197_200 idx)
def yt2_201_203 (idx : Nat) : YCell := bsel (Nat.blt idx 202) yc2_201 yc2_202
def yt2_200_203 (idx : Nat) : YCell := bsel (Nat.blt idx 201) yc2_200 (yt2_201_203 idx)
def yt2_204_206 (idx : Nat) : YCell := bsel (Nat.blt idx 205) yc2_204 yc2_205
def yt2_203_206 (idx : Nat) : YCell := bsel (Nat.blt idx 204) yc2_203 (yt2_204_206 idx)
def yt2_200_206 (idx : Nat) : YCell := bsel (Nat.blt idx 203) (yt2_200_203 idx) (yt2_203_206 idx)
def yt2_195_206 (idx : Nat) : YCell := bsel (Nat.blt idx 200) (yt2_195_200 idx) (yt2_200_206 idx)
def yt2_206_208 (idx : Nat) : YCell := bsel (Nat.blt idx 207) yc2_206 yc2_207
def yt2_209_211 (idx : Nat) : YCell := bsel (Nat.blt idx 210) yc2_209 yc2_210
def yt2_208_211 (idx : Nat) : YCell := bsel (Nat.blt idx 209) yc2_208 (yt2_209_211 idx)
def yt2_206_211 (idx : Nat) : YCell := bsel (Nat.blt idx 208) (yt2_206_208 idx) (yt2_208_211 idx)
def yt2_212_214 (idx : Nat) : YCell := bsel (Nat.blt idx 213) yc2_212 yc2_213
def yt2_211_214 (idx : Nat) : YCell := bsel (Nat.blt idx 212) yc2_211 (yt2_212_214 idx)
def yt2_215_217 (idx : Nat) : YCell := bsel (Nat.blt idx 216) yc2_215 yc2_216
def yt2_214_217 (idx : Nat) : YCell := bsel (Nat.blt idx 215) yc2_214 (yt2_215_217 idx)
def yt2_211_217 (idx : Nat) : YCell := bsel (Nat.blt idx 214) (yt2_211_214 idx) (yt2_214_217 idx)
def yt2_206_217 (idx : Nat) : YCell := bsel (Nat.blt idx 211) (yt2_206_211 idx) (yt2_211_217 idx)
def yt2_195_217 (idx : Nat) : YCell := bsel (Nat.blt idx 206) (yt2_195_206 idx) (yt2_206_217 idx)
def yt2_174_217 (idx : Nat) : YCell := bsel (Nat.blt idx 195) (yt2_174_195 idx) (yt2_195_217 idx)
def yt2_217_219 (idx : Nat) : YCell := bsel (Nat.blt idx 218) yc2_217 yc2_218
def yt2_220_222 (idx : Nat) : YCell := bsel (Nat.blt idx 221) yc2_220 yc2_221
def yt2_219_222 (idx : Nat) : YCell := bsel (Nat.blt idx 220) yc2_219 (yt2_220_222 idx)
def yt2_217_222 (idx : Nat) : YCell := bsel (Nat.blt idx 219) (yt2_217_219 idx) (yt2_219_222 idx)
def yt2_223_225 (idx : Nat) : YCell := bsel (Nat.blt idx 224) yc2_223 yc2_224
def yt2_222_225 (idx : Nat) : YCell := bsel (Nat.blt idx 223) yc2_222 (yt2_223_225 idx)
def yt2_226_228 (idx : Nat) : YCell := bsel (Nat.blt idx 227) yc2_226 yc2_227
def yt2_225_228 (idx : Nat) : YCell := bsel (Nat.blt idx 226) yc2_225 (yt2_226_228 idx)
def yt2_222_228 (idx : Nat) : YCell := bsel (Nat.blt idx 225) (yt2_222_225 idx) (yt2_225_228 idx)
def yt2_217_228 (idx : Nat) : YCell := bsel (Nat.blt idx 222) (yt2_217_222 idx) (yt2_222_228 idx)
def yt2_228_230 (idx : Nat) : YCell := bsel (Nat.blt idx 229) yc2_228 yc2_229
def yt2_231_233 (idx : Nat) : YCell := bsel (Nat.blt idx 232) yc2_231 yc2_232
def yt2_230_233 (idx : Nat) : YCell := bsel (Nat.blt idx 231) yc2_230 (yt2_231_233 idx)
def yt2_228_233 (idx : Nat) : YCell := bsel (Nat.blt idx 230) (yt2_228_230 idx) (yt2_230_233 idx)
def yt2_234_236 (idx : Nat) : YCell := bsel (Nat.blt idx 235) yc2_234 yc2_235
def yt2_233_236 (idx : Nat) : YCell := bsel (Nat.blt idx 234) yc2_233 (yt2_234_236 idx)
def yt2_237_239 (idx : Nat) : YCell := bsel (Nat.blt idx 238) yc2_237 yc2_238
def yt2_236_239 (idx : Nat) : YCell := bsel (Nat.blt idx 237) yc2_236 (yt2_237_239 idx)
def yt2_233_239 (idx : Nat) : YCell := bsel (Nat.blt idx 236) (yt2_233_236 idx) (yt2_236_239 idx)
def yt2_228_239 (idx : Nat) : YCell := bsel (Nat.blt idx 233) (yt2_228_233 idx) (yt2_233_239 idx)
def yt2_217_239 (idx : Nat) : YCell := bsel (Nat.blt idx 228) (yt2_217_228 idx) (yt2_228_239 idx)
def yt2_239_241 (idx : Nat) : YCell := bsel (Nat.blt idx 240) yc2_239 yc2_240
def yt2_242_244 (idx : Nat) : YCell := bsel (Nat.blt idx 243) yc2_242 yc2_243
def yt2_241_244 (idx : Nat) : YCell := bsel (Nat.blt idx 242) yc2_241 (yt2_242_244 idx)
def yt2_239_244 (idx : Nat) : YCell := bsel (Nat.blt idx 241) (yt2_239_241 idx) (yt2_241_244 idx)
def yt2_245_247 (idx : Nat) : YCell := bsel (Nat.blt idx 246) yc2_245 yc2_246
def yt2_244_247 (idx : Nat) : YCell := bsel (Nat.blt idx 245) yc2_244 (yt2_245_247 idx)
def yt2_248_250 (idx : Nat) : YCell := bsel (Nat.blt idx 249) yc2_248 yc2_249
def yt2_247_250 (idx : Nat) : YCell := bsel (Nat.blt idx 248) yc2_247 (yt2_248_250 idx)
def yt2_244_250 (idx : Nat) : YCell := bsel (Nat.blt idx 247) (yt2_244_247 idx) (yt2_247_250 idx)
def yt2_239_250 (idx : Nat) : YCell := bsel (Nat.blt idx 244) (yt2_239_244 idx) (yt2_244_250 idx)
def yt2_250_252 (idx : Nat) : YCell := bsel (Nat.blt idx 251) yc2_250 yc2_251
def yt2_253_255 (idx : Nat) : YCell := bsel (Nat.blt idx 254) yc2_253 yc2_254
def yt2_252_255 (idx : Nat) : YCell := bsel (Nat.blt idx 253) yc2_252 (yt2_253_255 idx)
def yt2_250_255 (idx : Nat) : YCell := bsel (Nat.blt idx 252) (yt2_250_252 idx) (yt2_252_255 idx)
def yt2_256_258 (idx : Nat) : YCell := bsel (Nat.blt idx 257) yc2_256 yc2_257
def yt2_255_258 (idx : Nat) : YCell := bsel (Nat.blt idx 256) yc2_255 (yt2_256_258 idx)
def yt2_259_261 (idx : Nat) : YCell := bsel (Nat.blt idx 260) yc2_259 yc2_260
def yt2_258_261 (idx : Nat) : YCell := bsel (Nat.blt idx 259) yc2_258 (yt2_259_261 idx)
def yt2_255_261 (idx : Nat) : YCell := bsel (Nat.blt idx 258) (yt2_255_258 idx) (yt2_258_261 idx)
def yt2_250_261 (idx : Nat) : YCell := bsel (Nat.blt idx 255) (yt2_250_255 idx) (yt2_255_261 idx)
def yt2_239_261 (idx : Nat) : YCell := bsel (Nat.blt idx 250) (yt2_239_250 idx) (yt2_250_261 idx)
def yt2_217_261 (idx : Nat) : YCell := bsel (Nat.blt idx 239) (yt2_217_239 idx) (yt2_239_261 idx)
def yt2_174_261 (idx : Nat) : YCell := bsel (Nat.blt idx 217) (yt2_174_217 idx) (yt2_217_261 idx)
def yt2_261_263 (idx : Nat) : YCell := bsel (Nat.blt idx 262) yc2_261 yc2_262
def yt2_264_266 (idx : Nat) : YCell := bsel (Nat.blt idx 265) yc2_264 yc2_265
def yt2_263_266 (idx : Nat) : YCell := bsel (Nat.blt idx 264) yc2_263 (yt2_264_266 idx)
def yt2_261_266 (idx : Nat) : YCell := bsel (Nat.blt idx 263) (yt2_261_263 idx) (yt2_263_266 idx)
def yt2_266_268 (idx : Nat) : YCell := bsel (Nat.blt idx 267) yc2_266 yc2_267
def yt2_269_271 (idx : Nat) : YCell := bsel (Nat.blt idx 270) yc2_269 yc2_270
def yt2_268_271 (idx : Nat) : YCell := bsel (Nat.blt idx 269) yc2_268 (yt2_269_271 idx)
def yt2_266_271 (idx : Nat) : YCell := bsel (Nat.blt idx 268) (yt2_266_268 idx) (yt2_268_271 idx)
def yt2_261_271 (idx : Nat) : YCell := bsel (Nat.blt idx 266) (yt2_261_266 idx) (yt2_266_271 idx)
def yt2_271_273 (idx : Nat) : YCell := bsel (Nat.blt idx 272) yc2_271 yc2_272
def yt2_274_276 (idx : Nat) : YCell := bsel (Nat.blt idx 275) yc2_274 yc2_275
def yt2_273_276 (idx : Nat) : YCell := bsel (Nat.blt idx 274) yc2_273 (yt2_274_276 idx)
def yt2_271_276 (idx : Nat) : YCell := bsel (Nat.blt idx 273) (yt2_271_273 idx) (yt2_273_276 idx)
def yt2_277_279 (idx : Nat) : YCell := bsel (Nat.blt idx 278) yc2_277 yc2_278
def yt2_276_279 (idx : Nat) : YCell := bsel (Nat.blt idx 277) yc2_276 (yt2_277_279 idx)
def yt2_280_282 (idx : Nat) : YCell := bsel (Nat.blt idx 281) yc2_280 yc2_281
def yt2_279_282 (idx : Nat) : YCell := bsel (Nat.blt idx 280) yc2_279 (yt2_280_282 idx)
def yt2_276_282 (idx : Nat) : YCell := bsel (Nat.blt idx 279) (yt2_276_279 idx) (yt2_279_282 idx)
def yt2_271_282 (idx : Nat) : YCell := bsel (Nat.blt idx 276) (yt2_271_276 idx) (yt2_276_282 idx)
def yt2_261_282 (idx : Nat) : YCell := bsel (Nat.blt idx 271) (yt2_261_271 idx) (yt2_271_282 idx)
def yt2_282_284 (idx : Nat) : YCell := bsel (Nat.blt idx 283) yc2_282 yc2_283
def yt2_285_287 (idx : Nat) : YCell := bsel (Nat.blt idx 286) yc2_285 yc2_286
def yt2_284_287 (idx : Nat) : YCell := bsel (Nat.blt idx 285) yc2_284 (yt2_285_287 idx)
def yt2_282_287 (idx : Nat) : YCell := bsel (Nat.blt idx 284) (yt2_282_284 idx) (yt2_284_287 idx)
def yt2_288_290 (idx : Nat) : YCell := bsel (Nat.blt idx 289) yc2_288 yc2_289
def yt2_287_290 (idx : Nat) : YCell := bsel (Nat.blt idx 288) yc2_287 (yt2_288_290 idx)
def yt2_291_293 (idx : Nat) : YCell := bsel (Nat.blt idx 292) yc2_291 yc2_292
def yt2_290_293 (idx : Nat) : YCell := bsel (Nat.blt idx 291) yc2_290 (yt2_291_293 idx)
def yt2_287_293 (idx : Nat) : YCell := bsel (Nat.blt idx 290) (yt2_287_290 idx) (yt2_290_293 idx)
def yt2_282_293 (idx : Nat) : YCell := bsel (Nat.blt idx 287) (yt2_282_287 idx) (yt2_287_293 idx)
def yt2_293_295 (idx : Nat) : YCell := bsel (Nat.blt idx 294) yc2_293 yc2_294
def yt2_296_298 (idx : Nat) : YCell := bsel (Nat.blt idx 297) yc2_296 yc2_297
def yt2_295_298 (idx : Nat) : YCell := bsel (Nat.blt idx 296) yc2_295 (yt2_296_298 idx)
def yt2_293_298 (idx : Nat) : YCell := bsel (Nat.blt idx 295) (yt2_293_295 idx) (yt2_295_298 idx)
def yt2_299_301 (idx : Nat) : YCell := bsel (Nat.blt idx 300) yc2_299 yc2_300
def yt2_298_301 (idx : Nat) : YCell := bsel (Nat.blt idx 299) yc2_298 (yt2_299_301 idx)
def yt2_302_304 (idx : Nat) : YCell := bsel (Nat.blt idx 303) yc2_302 yc2_303
def yt2_301_304 (idx : Nat) : YCell := bsel (Nat.blt idx 302) yc2_301 (yt2_302_304 idx)
def yt2_298_304 (idx : Nat) : YCell := bsel (Nat.blt idx 301) (yt2_298_301 idx) (yt2_301_304 idx)
def yt2_293_304 (idx : Nat) : YCell := bsel (Nat.blt idx 298) (yt2_293_298 idx) (yt2_298_304 idx)
def yt2_282_304 (idx : Nat) : YCell := bsel (Nat.blt idx 293) (yt2_282_293 idx) (yt2_293_304 idx)
def yt2_261_304 (idx : Nat) : YCell := bsel (Nat.blt idx 282) (yt2_261_282 idx) (yt2_282_304 idx)
def yt2_304_306 (idx : Nat) : YCell := bsel (Nat.blt idx 305) yc2_304 yc2_305
def yt2_307_309 (idx : Nat) : YCell := bsel (Nat.blt idx 308) yc2_307 yc2_308
def yt2_306_309 (idx : Nat) : YCell := bsel (Nat.blt idx 307) yc2_306 (yt2_307_309 idx)
def yt2_304_309 (idx : Nat) : YCell := bsel (Nat.blt idx 306) (yt2_304_306 idx) (yt2_306_309 idx)
def yt2_310_312 (idx : Nat) : YCell := bsel (Nat.blt idx 311) yc2_310 yc2_311
def yt2_309_312 (idx : Nat) : YCell := bsel (Nat.blt idx 310) yc2_309 (yt2_310_312 idx)
def yt2_313_315 (idx : Nat) : YCell := bsel (Nat.blt idx 314) yc2_313 yc2_314
def yt2_312_315 (idx : Nat) : YCell := bsel (Nat.blt idx 313) yc2_312 (yt2_313_315 idx)
def yt2_309_315 (idx : Nat) : YCell := bsel (Nat.blt idx 312) (yt2_309_312 idx) (yt2_312_315 idx)
def yt2_304_315 (idx : Nat) : YCell := bsel (Nat.blt idx 309) (yt2_304_309 idx) (yt2_309_315 idx)
def yt2_315_317 (idx : Nat) : YCell := bsel (Nat.blt idx 316) yc2_315 yc2_316
def yt2_318_320 (idx : Nat) : YCell := bsel (Nat.blt idx 319) yc2_318 yc2_319
def yt2_317_320 (idx : Nat) : YCell := bsel (Nat.blt idx 318) yc2_317 (yt2_318_320 idx)
def yt2_315_320 (idx : Nat) : YCell := bsel (Nat.blt idx 317) (yt2_315_317 idx) (yt2_317_320 idx)
def yt2_321_323 (idx : Nat) : YCell := bsel (Nat.blt idx 322) yc2_321 yc2_322
def yt2_320_323 (idx : Nat) : YCell := bsel (Nat.blt idx 321) yc2_320 (yt2_321_323 idx)
def yt2_324_326 (idx : Nat) : YCell := bsel (Nat.blt idx 325) yc2_324 yc2_325
def yt2_323_326 (idx : Nat) : YCell := bsel (Nat.blt idx 324) yc2_323 (yt2_324_326 idx)
def yt2_320_326 (idx : Nat) : YCell := bsel (Nat.blt idx 323) (yt2_320_323 idx) (yt2_323_326 idx)
def yt2_315_326 (idx : Nat) : YCell := bsel (Nat.blt idx 320) (yt2_315_320 idx) (yt2_320_326 idx)
def yt2_304_326 (idx : Nat) : YCell := bsel (Nat.blt idx 315) (yt2_304_315 idx) (yt2_315_326 idx)
def yt2_326_328 (idx : Nat) : YCell := bsel (Nat.blt idx 327) yc2_326 yc2_327
def yt2_329_331 (idx : Nat) : YCell := bsel (Nat.blt idx 330) yc2_329 yc2_330
def yt2_328_331 (idx : Nat) : YCell := bsel (Nat.blt idx 329) yc2_328 (yt2_329_331 idx)
def yt2_326_331 (idx : Nat) : YCell := bsel (Nat.blt idx 328) (yt2_326_328 idx) (yt2_328_331 idx)
def yt2_332_334 (idx : Nat) : YCell := bsel (Nat.blt idx 333) yc2_332 yc2_333
def yt2_331_334 (idx : Nat) : YCell := bsel (Nat.blt idx 332) yc2_331 (yt2_332_334 idx)
def yt2_335_337 (idx : Nat) : YCell := bsel (Nat.blt idx 336) yc2_335 yc2_336
def yt2_334_337 (idx : Nat) : YCell := bsel (Nat.blt idx 335) yc2_334 (yt2_335_337 idx)
def yt2_331_337 (idx : Nat) : YCell := bsel (Nat.blt idx 334) (yt2_331_334 idx) (yt2_334_337 idx)
def yt2_326_337 (idx : Nat) : YCell := bsel (Nat.blt idx 331) (yt2_326_331 idx) (yt2_331_337 idx)
def yt2_337_339 (idx : Nat) : YCell := bsel (Nat.blt idx 338) yc2_337 yc2_338
def yt2_340_342 (idx : Nat) : YCell := bsel (Nat.blt idx 341) yc2_340 yc2_341
def yt2_339_342 (idx : Nat) : YCell := bsel (Nat.blt idx 340) yc2_339 (yt2_340_342 idx)
def yt2_337_342 (idx : Nat) : YCell := bsel (Nat.blt idx 339) (yt2_337_339 idx) (yt2_339_342 idx)
def yt2_343_345 (idx : Nat) : YCell := bsel (Nat.blt idx 344) yc2_343 yc2_344
def yt2_342_345 (idx : Nat) : YCell := bsel (Nat.blt idx 343) yc2_342 (yt2_343_345 idx)
def yt2_346_348 (idx : Nat) : YCell := bsel (Nat.blt idx 347) yc2_346 yc2_347
def yt2_345_348 (idx : Nat) : YCell := bsel (Nat.blt idx 346) yc2_345 (yt2_346_348 idx)
def yt2_342_348 (idx : Nat) : YCell := bsel (Nat.blt idx 345) (yt2_342_345 idx) (yt2_345_348 idx)
def yt2_337_348 (idx : Nat) : YCell := bsel (Nat.blt idx 342) (yt2_337_342 idx) (yt2_342_348 idx)
def yt2_326_348 (idx : Nat) : YCell := bsel (Nat.blt idx 337) (yt2_326_337 idx) (yt2_337_348 idx)
def yt2_304_348 (idx : Nat) : YCell := bsel (Nat.blt idx 326) (yt2_304_326 idx) (yt2_326_348 idx)
def yt2_261_348 (idx : Nat) : YCell := bsel (Nat.blt idx 304) (yt2_261_304 idx) (yt2_304_348 idx)
def yt2_174_348 (idx : Nat) : YCell := bsel (Nat.blt idx 261) (yt2_174_261 idx) (yt2_261_348 idx)
def yt2_0_348 (idx : Nat) : YCell := bsel (Nat.blt idx 174) (yt2_0_174 idx) (yt2_174_348 idx)
def yt2_348_350 (idx : Nat) : YCell := bsel (Nat.blt idx 349) yc2_348 yc2_349
def yt2_351_353 (idx : Nat) : YCell := bsel (Nat.blt idx 352) yc2_351 yc2_352
def yt2_350_353 (idx : Nat) : YCell := bsel (Nat.blt idx 351) yc2_350 (yt2_351_353 idx)
def yt2_348_353 (idx : Nat) : YCell := bsel (Nat.blt idx 350) (yt2_348_350 idx) (yt2_350_353 idx)
def yt2_353_355 (idx : Nat) : YCell := bsel (Nat.blt idx 354) yc2_353 yc2_354
def yt2_356_358 (idx : Nat) : YCell := bsel (Nat.blt idx 357) yc2_356 yc2_357
def yt2_355_358 (idx : Nat) : YCell := bsel (Nat.blt idx 356) yc2_355 (yt2_356_358 idx)
def yt2_353_358 (idx : Nat) : YCell := bsel (Nat.blt idx 355) (yt2_353_355 idx) (yt2_355_358 idx)
def yt2_348_358 (idx : Nat) : YCell := bsel (Nat.blt idx 353) (yt2_348_353 idx) (yt2_353_358 idx)
def yt2_358_360 (idx : Nat) : YCell := bsel (Nat.blt idx 359) yc2_358 yc2_359
def yt2_361_363 (idx : Nat) : YCell := bsel (Nat.blt idx 362) yc2_361 yc2_362
def yt2_360_363 (idx : Nat) : YCell := bsel (Nat.blt idx 361) yc2_360 (yt2_361_363 idx)
def yt2_358_363 (idx : Nat) : YCell := bsel (Nat.blt idx 360) (yt2_358_360 idx) (yt2_360_363 idx)
def yt2_364_366 (idx : Nat) : YCell := bsel (Nat.blt idx 365) yc2_364 yc2_365
def yt2_363_366 (idx : Nat) : YCell := bsel (Nat.blt idx 364) yc2_363 (yt2_364_366 idx)
def yt2_367_369 (idx : Nat) : YCell := bsel (Nat.blt idx 368) yc2_367 yc2_368
def yt2_366_369 (idx : Nat) : YCell := bsel (Nat.blt idx 367) yc2_366 (yt2_367_369 idx)
def yt2_363_369 (idx : Nat) : YCell := bsel (Nat.blt idx 366) (yt2_363_366 idx) (yt2_366_369 idx)
def yt2_358_369 (idx : Nat) : YCell := bsel (Nat.blt idx 363) (yt2_358_363 idx) (yt2_363_369 idx)
def yt2_348_369 (idx : Nat) : YCell := bsel (Nat.blt idx 358) (yt2_348_358 idx) (yt2_358_369 idx)
def yt2_369_371 (idx : Nat) : YCell := bsel (Nat.blt idx 370) yc2_369 yc2_370
def yt2_372_374 (idx : Nat) : YCell := bsel (Nat.blt idx 373) yc2_372 yc2_373
def yt2_371_374 (idx : Nat) : YCell := bsel (Nat.blt idx 372) yc2_371 (yt2_372_374 idx)
def yt2_369_374 (idx : Nat) : YCell := bsel (Nat.blt idx 371) (yt2_369_371 idx) (yt2_371_374 idx)
def yt2_375_377 (idx : Nat) : YCell := bsel (Nat.blt idx 376) yc2_375 yc2_376
def yt2_374_377 (idx : Nat) : YCell := bsel (Nat.blt idx 375) yc2_374 (yt2_375_377 idx)
def yt2_378_380 (idx : Nat) : YCell := bsel (Nat.blt idx 379) yc2_378 yc2_379
def yt2_377_380 (idx : Nat) : YCell := bsel (Nat.blt idx 378) yc2_377 (yt2_378_380 idx)
def yt2_374_380 (idx : Nat) : YCell := bsel (Nat.blt idx 377) (yt2_374_377 idx) (yt2_377_380 idx)
def yt2_369_380 (idx : Nat) : YCell := bsel (Nat.blt idx 374) (yt2_369_374 idx) (yt2_374_380 idx)
def yt2_380_382 (idx : Nat) : YCell := bsel (Nat.blt idx 381) yc2_380 yc2_381
def yt2_383_385 (idx : Nat) : YCell := bsel (Nat.blt idx 384) yc2_383 yc2_384
def yt2_382_385 (idx : Nat) : YCell := bsel (Nat.blt idx 383) yc2_382 (yt2_383_385 idx)
def yt2_380_385 (idx : Nat) : YCell := bsel (Nat.blt idx 382) (yt2_380_382 idx) (yt2_382_385 idx)
def yt2_386_388 (idx : Nat) : YCell := bsel (Nat.blt idx 387) yc2_386 yc2_387
def yt2_385_388 (idx : Nat) : YCell := bsel (Nat.blt idx 386) yc2_385 (yt2_386_388 idx)
def yt2_389_391 (idx : Nat) : YCell := bsel (Nat.blt idx 390) yc2_389 yc2_390
def yt2_388_391 (idx : Nat) : YCell := bsel (Nat.blt idx 389) yc2_388 (yt2_389_391 idx)
def yt2_385_391 (idx : Nat) : YCell := bsel (Nat.blt idx 388) (yt2_385_388 idx) (yt2_388_391 idx)
def yt2_380_391 (idx : Nat) : YCell := bsel (Nat.blt idx 385) (yt2_380_385 idx) (yt2_385_391 idx)
def yt2_369_391 (idx : Nat) : YCell := bsel (Nat.blt idx 380) (yt2_369_380 idx) (yt2_380_391 idx)
def yt2_348_391 (idx : Nat) : YCell := bsel (Nat.blt idx 369) (yt2_348_369 idx) (yt2_369_391 idx)
def yt2_391_393 (idx : Nat) : YCell := bsel (Nat.blt idx 392) yc2_391 yc2_392
def yt2_394_396 (idx : Nat) : YCell := bsel (Nat.blt idx 395) yc2_394 yc2_395
def yt2_393_396 (idx : Nat) : YCell := bsel (Nat.blt idx 394) yc2_393 (yt2_394_396 idx)
def yt2_391_396 (idx : Nat) : YCell := bsel (Nat.blt idx 393) (yt2_391_393 idx) (yt2_393_396 idx)
def yt2_397_399 (idx : Nat) : YCell := bsel (Nat.blt idx 398) yc2_397 yc2_398
def yt2_396_399 (idx : Nat) : YCell := bsel (Nat.blt idx 397) yc2_396 (yt2_397_399 idx)
def yt2_400_402 (idx : Nat) : YCell := bsel (Nat.blt idx 401) yc2_400 yc2_401
def yt2_399_402 (idx : Nat) : YCell := bsel (Nat.blt idx 400) yc2_399 (yt2_400_402 idx)
def yt2_396_402 (idx : Nat) : YCell := bsel (Nat.blt idx 399) (yt2_396_399 idx) (yt2_399_402 idx)
def yt2_391_402 (idx : Nat) : YCell := bsel (Nat.blt idx 396) (yt2_391_396 idx) (yt2_396_402 idx)
def yt2_402_404 (idx : Nat) : YCell := bsel (Nat.blt idx 403) yc2_402 yc2_403
def yt2_405_407 (idx : Nat) : YCell := bsel (Nat.blt idx 406) yc2_405 yc2_406
def yt2_404_407 (idx : Nat) : YCell := bsel (Nat.blt idx 405) yc2_404 (yt2_405_407 idx)
def yt2_402_407 (idx : Nat) : YCell := bsel (Nat.blt idx 404) (yt2_402_404 idx) (yt2_404_407 idx)
def yt2_408_410 (idx : Nat) : YCell := bsel (Nat.blt idx 409) yc2_408 yc2_409
def yt2_407_410 (idx : Nat) : YCell := bsel (Nat.blt idx 408) yc2_407 (yt2_408_410 idx)
def yt2_411_413 (idx : Nat) : YCell := bsel (Nat.blt idx 412) yc2_411 yc2_412
def yt2_410_413 (idx : Nat) : YCell := bsel (Nat.blt idx 411) yc2_410 (yt2_411_413 idx)
def yt2_407_413 (idx : Nat) : YCell := bsel (Nat.blt idx 410) (yt2_407_410 idx) (yt2_410_413 idx)
def yt2_402_413 (idx : Nat) : YCell := bsel (Nat.blt idx 407) (yt2_402_407 idx) (yt2_407_413 idx)
def yt2_391_413 (idx : Nat) : YCell := bsel (Nat.blt idx 402) (yt2_391_402 idx) (yt2_402_413 idx)
def yt2_413_415 (idx : Nat) : YCell := bsel (Nat.blt idx 414) yc2_413 yc2_414
def yt2_416_418 (idx : Nat) : YCell := bsel (Nat.blt idx 417) yc2_416 yc2_417
def yt2_415_418 (idx : Nat) : YCell := bsel (Nat.blt idx 416) yc2_415 (yt2_416_418 idx)
def yt2_413_418 (idx : Nat) : YCell := bsel (Nat.blt idx 415) (yt2_413_415 idx) (yt2_415_418 idx)
def yt2_419_421 (idx : Nat) : YCell := bsel (Nat.blt idx 420) yc2_419 yc2_420
def yt2_418_421 (idx : Nat) : YCell := bsel (Nat.blt idx 419) yc2_418 (yt2_419_421 idx)
def yt2_422_424 (idx : Nat) : YCell := bsel (Nat.blt idx 423) yc2_422 yc2_423
def yt2_421_424 (idx : Nat) : YCell := bsel (Nat.blt idx 422) yc2_421 (yt2_422_424 idx)
def yt2_418_424 (idx : Nat) : YCell := bsel (Nat.blt idx 421) (yt2_418_421 idx) (yt2_421_424 idx)
def yt2_413_424 (idx : Nat) : YCell := bsel (Nat.blt idx 418) (yt2_413_418 idx) (yt2_418_424 idx)
def yt2_424_426 (idx : Nat) : YCell := bsel (Nat.blt idx 425) yc2_424 yc2_425
def yt2_427_429 (idx : Nat) : YCell := bsel (Nat.blt idx 428) yc2_427 yc2_428
def yt2_426_429 (idx : Nat) : YCell := bsel (Nat.blt idx 427) yc2_426 (yt2_427_429 idx)
def yt2_424_429 (idx : Nat) : YCell := bsel (Nat.blt idx 426) (yt2_424_426 idx) (yt2_426_429 idx)
def yt2_430_432 (idx : Nat) : YCell := bsel (Nat.blt idx 431) yc2_430 yc2_431
def yt2_429_432 (idx : Nat) : YCell := bsel (Nat.blt idx 430) yc2_429 (yt2_430_432 idx)
def yt2_433_435 (idx : Nat) : YCell := bsel (Nat.blt idx 434) yc2_433 yc2_434
def yt2_432_435 (idx : Nat) : YCell := bsel (Nat.blt idx 433) yc2_432 (yt2_433_435 idx)
def yt2_429_435 (idx : Nat) : YCell := bsel (Nat.blt idx 432) (yt2_429_432 idx) (yt2_432_435 idx)
def yt2_424_435 (idx : Nat) : YCell := bsel (Nat.blt idx 429) (yt2_424_429 idx) (yt2_429_435 idx)
def yt2_413_435 (idx : Nat) : YCell := bsel (Nat.blt idx 424) (yt2_413_424 idx) (yt2_424_435 idx)
def yt2_391_435 (idx : Nat) : YCell := bsel (Nat.blt idx 413) (yt2_391_413 idx) (yt2_413_435 idx)
def yt2_348_435 (idx : Nat) : YCell := bsel (Nat.blt idx 391) (yt2_348_391 idx) (yt2_391_435 idx)
def yt2_435_437 (idx : Nat) : YCell := bsel (Nat.blt idx 436) yc2_435 yc2_436
def yt2_438_440 (idx : Nat) : YCell := bsel (Nat.blt idx 439) yc2_438 yc2_439
def yt2_437_440 (idx : Nat) : YCell := bsel (Nat.blt idx 438) yc2_437 (yt2_438_440 idx)
def yt2_435_440 (idx : Nat) : YCell := bsel (Nat.blt idx 437) (yt2_435_437 idx) (yt2_437_440 idx)
def yt2_440_442 (idx : Nat) : YCell := bsel (Nat.blt idx 441) yc2_440 yc2_441
def yt2_443_445 (idx : Nat) : YCell := bsel (Nat.blt idx 444) yc2_443 yc2_444
def yt2_442_445 (idx : Nat) : YCell := bsel (Nat.blt idx 443) yc2_442 (yt2_443_445 idx)
def yt2_440_445 (idx : Nat) : YCell := bsel (Nat.blt idx 442) (yt2_440_442 idx) (yt2_442_445 idx)
def yt2_435_445 (idx : Nat) : YCell := bsel (Nat.blt idx 440) (yt2_435_440 idx) (yt2_440_445 idx)
def yt2_445_447 (idx : Nat) : YCell := bsel (Nat.blt idx 446) yc2_445 yc2_446
def yt2_448_450 (idx : Nat) : YCell := bsel (Nat.blt idx 449) yc2_448 yc2_449
def yt2_447_450 (idx : Nat) : YCell := bsel (Nat.blt idx 448) yc2_447 (yt2_448_450 idx)
def yt2_445_450 (idx : Nat) : YCell := bsel (Nat.blt idx 447) (yt2_445_447 idx) (yt2_447_450 idx)
def yt2_451_453 (idx : Nat) : YCell := bsel (Nat.blt idx 452) yc2_451 yc2_452
def yt2_450_453 (idx : Nat) : YCell := bsel (Nat.blt idx 451) yc2_450 (yt2_451_453 idx)
def yt2_454_456 (idx : Nat) : YCell := bsel (Nat.blt idx 455) yc2_454 yc2_455
def yt2_453_456 (idx : Nat) : YCell := bsel (Nat.blt idx 454) yc2_453 (yt2_454_456 idx)
def yt2_450_456 (idx : Nat) : YCell := bsel (Nat.blt idx 453) (yt2_450_453 idx) (yt2_453_456 idx)
def yt2_445_456 (idx : Nat) : YCell := bsel (Nat.blt idx 450) (yt2_445_450 idx) (yt2_450_456 idx)
def yt2_435_456 (idx : Nat) : YCell := bsel (Nat.blt idx 445) (yt2_435_445 idx) (yt2_445_456 idx)
def yt2_456_458 (idx : Nat) : YCell := bsel (Nat.blt idx 457) yc2_456 yc2_457
def yt2_459_461 (idx : Nat) : YCell := bsel (Nat.blt idx 460) yc2_459 yc2_460
def yt2_458_461 (idx : Nat) : YCell := bsel (Nat.blt idx 459) yc2_458 (yt2_459_461 idx)
def yt2_456_461 (idx : Nat) : YCell := bsel (Nat.blt idx 458) (yt2_456_458 idx) (yt2_458_461 idx)
def yt2_462_464 (idx : Nat) : YCell := bsel (Nat.blt idx 463) yc2_462 yc2_463
def yt2_461_464 (idx : Nat) : YCell := bsel (Nat.blt idx 462) yc2_461 (yt2_462_464 idx)
def yt2_465_467 (idx : Nat) : YCell := bsel (Nat.blt idx 466) yc2_465 yc2_466
def yt2_464_467 (idx : Nat) : YCell := bsel (Nat.blt idx 465) yc2_464 (yt2_465_467 idx)
def yt2_461_467 (idx : Nat) : YCell := bsel (Nat.blt idx 464) (yt2_461_464 idx) (yt2_464_467 idx)
def yt2_456_467 (idx : Nat) : YCell := bsel (Nat.blt idx 461) (yt2_456_461 idx) (yt2_461_467 idx)
def yt2_467_469 (idx : Nat) : YCell := bsel (Nat.blt idx 468) yc2_467 yc2_468
def yt2_470_472 (idx : Nat) : YCell := bsel (Nat.blt idx 471) yc2_470 yc2_471
def yt2_469_472 (idx : Nat) : YCell := bsel (Nat.blt idx 470) yc2_469 (yt2_470_472 idx)
def yt2_467_472 (idx : Nat) : YCell := bsel (Nat.blt idx 469) (yt2_467_469 idx) (yt2_469_472 idx)
def yt2_473_475 (idx : Nat) : YCell := bsel (Nat.blt idx 474) yc2_473 yc2_474
def yt2_472_475 (idx : Nat) : YCell := bsel (Nat.blt idx 473) yc2_472 (yt2_473_475 idx)
def yt2_476_478 (idx : Nat) : YCell := bsel (Nat.blt idx 477) yc2_476 yc2_477
def yt2_475_478 (idx : Nat) : YCell := bsel (Nat.blt idx 476) yc2_475 (yt2_476_478 idx)
def yt2_472_478 (idx : Nat) : YCell := bsel (Nat.blt idx 475) (yt2_472_475 idx) (yt2_475_478 idx)
def yt2_467_478 (idx : Nat) : YCell := bsel (Nat.blt idx 472) (yt2_467_472 idx) (yt2_472_478 idx)
def yt2_456_478 (idx : Nat) : YCell := bsel (Nat.blt idx 467) (yt2_456_467 idx) (yt2_467_478 idx)
def yt2_435_478 (idx : Nat) : YCell := bsel (Nat.blt idx 456) (yt2_435_456 idx) (yt2_456_478 idx)
def yt2_478_480 (idx : Nat) : YCell := bsel (Nat.blt idx 479) yc2_478 yc2_479
def yt2_481_483 (idx : Nat) : YCell := bsel (Nat.blt idx 482) yc2_481 yc2_482
def yt2_480_483 (idx : Nat) : YCell := bsel (Nat.blt idx 481) yc2_480 (yt2_481_483 idx)
def yt2_478_483 (idx : Nat) : YCell := bsel (Nat.blt idx 480) (yt2_478_480 idx) (yt2_480_483 idx)
def yt2_484_486 (idx : Nat) : YCell := bsel (Nat.blt idx 485) yc2_484 yc2_485
def yt2_483_486 (idx : Nat) : YCell := bsel (Nat.blt idx 484) yc2_483 (yt2_484_486 idx)
def yt2_487_489 (idx : Nat) : YCell := bsel (Nat.blt idx 488) yc2_487 yc2_488
def yt2_486_489 (idx : Nat) : YCell := bsel (Nat.blt idx 487) yc2_486 (yt2_487_489 idx)
def yt2_483_489 (idx : Nat) : YCell := bsel (Nat.blt idx 486) (yt2_483_486 idx) (yt2_486_489 idx)
def yt2_478_489 (idx : Nat) : YCell := bsel (Nat.blt idx 483) (yt2_478_483 idx) (yt2_483_489 idx)
def yt2_489_491 (idx : Nat) : YCell := bsel (Nat.blt idx 490) yc2_489 yc2_490
def yt2_492_494 (idx : Nat) : YCell := bsel (Nat.blt idx 493) yc2_492 yc2_493
def yt2_491_494 (idx : Nat) : YCell := bsel (Nat.blt idx 492) yc2_491 (yt2_492_494 idx)
def yt2_489_494 (idx : Nat) : YCell := bsel (Nat.blt idx 491) (yt2_489_491 idx) (yt2_491_494 idx)
def yt2_495_497 (idx : Nat) : YCell := bsel (Nat.blt idx 496) yc2_495 yc2_496
def yt2_494_497 (idx : Nat) : YCell := bsel (Nat.blt idx 495) yc2_494 (yt2_495_497 idx)
def yt2_498_500 (idx : Nat) : YCell := bsel (Nat.blt idx 499) yc2_498 yc2_499
def yt2_497_500 (idx : Nat) : YCell := bsel (Nat.blt idx 498) yc2_497 (yt2_498_500 idx)
def yt2_494_500 (idx : Nat) : YCell := bsel (Nat.blt idx 497) (yt2_494_497 idx) (yt2_497_500 idx)
def yt2_489_500 (idx : Nat) : YCell := bsel (Nat.blt idx 494) (yt2_489_494 idx) (yt2_494_500 idx)
def yt2_478_500 (idx : Nat) : YCell := bsel (Nat.blt idx 489) (yt2_478_489 idx) (yt2_489_500 idx)
def yt2_500_502 (idx : Nat) : YCell := bsel (Nat.blt idx 501) yc2_500 yc2_501
def yt2_503_505 (idx : Nat) : YCell := bsel (Nat.blt idx 504) yc2_503 yc2_504
def yt2_502_505 (idx : Nat) : YCell := bsel (Nat.blt idx 503) yc2_502 (yt2_503_505 idx)
def yt2_500_505 (idx : Nat) : YCell := bsel (Nat.blt idx 502) (yt2_500_502 idx) (yt2_502_505 idx)
def yt2_506_508 (idx : Nat) : YCell := bsel (Nat.blt idx 507) yc2_506 yc2_507
def yt2_505_508 (idx : Nat) : YCell := bsel (Nat.blt idx 506) yc2_505 (yt2_506_508 idx)
def yt2_509_511 (idx : Nat) : YCell := bsel (Nat.blt idx 510) yc2_509 yc2_510
def yt2_508_511 (idx : Nat) : YCell := bsel (Nat.blt idx 509) yc2_508 (yt2_509_511 idx)
def yt2_505_511 (idx : Nat) : YCell := bsel (Nat.blt idx 508) (yt2_505_508 idx) (yt2_508_511 idx)
def yt2_500_511 (idx : Nat) : YCell := bsel (Nat.blt idx 505) (yt2_500_505 idx) (yt2_505_511 idx)
def yt2_511_513 (idx : Nat) : YCell := bsel (Nat.blt idx 512) yc2_511 yc2_512
def yt2_514_516 (idx : Nat) : YCell := bsel (Nat.blt idx 515) yc2_514 yc2_515
def yt2_513_516 (idx : Nat) : YCell := bsel (Nat.blt idx 514) yc2_513 (yt2_514_516 idx)
def yt2_511_516 (idx : Nat) : YCell := bsel (Nat.blt idx 513) (yt2_511_513 idx) (yt2_513_516 idx)
def yt2_517_519 (idx : Nat) : YCell := bsel (Nat.blt idx 518) yc2_517 yc2_518
def yt2_516_519 (idx : Nat) : YCell := bsel (Nat.blt idx 517) yc2_516 (yt2_517_519 idx)
def yt2_520_522 (idx : Nat) : YCell := bsel (Nat.blt idx 521) yc2_520 yc2_521
def yt2_519_522 (idx : Nat) : YCell := bsel (Nat.blt idx 520) yc2_519 (yt2_520_522 idx)
def yt2_516_522 (idx : Nat) : YCell := bsel (Nat.blt idx 519) (yt2_516_519 idx) (yt2_519_522 idx)
def yt2_511_522 (idx : Nat) : YCell := bsel (Nat.blt idx 516) (yt2_511_516 idx) (yt2_516_522 idx)
def yt2_500_522 (idx : Nat) : YCell := bsel (Nat.blt idx 511) (yt2_500_511 idx) (yt2_511_522 idx)
def yt2_478_522 (idx : Nat) : YCell := bsel (Nat.blt idx 500) (yt2_478_500 idx) (yt2_500_522 idx)
def yt2_435_522 (idx : Nat) : YCell := bsel (Nat.blt idx 478) (yt2_435_478 idx) (yt2_478_522 idx)
def yt2_348_522 (idx : Nat) : YCell := bsel (Nat.blt idx 435) (yt2_348_435 idx) (yt2_435_522 idx)
def yt2_522_524 (idx : Nat) : YCell := bsel (Nat.blt idx 523) yc2_522 yc2_523
def yt2_525_527 (idx : Nat) : YCell := bsel (Nat.blt idx 526) yc2_525 yc2_526
def yt2_524_527 (idx : Nat) : YCell := bsel (Nat.blt idx 525) yc2_524 (yt2_525_527 idx)
def yt2_522_527 (idx : Nat) : YCell := bsel (Nat.blt idx 524) (yt2_522_524 idx) (yt2_524_527 idx)
def yt2_527_529 (idx : Nat) : YCell := bsel (Nat.blt idx 528) yc2_527 yc2_528
def yt2_530_532 (idx : Nat) : YCell := bsel (Nat.blt idx 531) yc2_530 yc2_531
def yt2_529_532 (idx : Nat) : YCell := bsel (Nat.blt idx 530) yc2_529 (yt2_530_532 idx)
def yt2_527_532 (idx : Nat) : YCell := bsel (Nat.blt idx 529) (yt2_527_529 idx) (yt2_529_532 idx)
def yt2_522_532 (idx : Nat) : YCell := bsel (Nat.blt idx 527) (yt2_522_527 idx) (yt2_527_532 idx)
def yt2_532_534 (idx : Nat) : YCell := bsel (Nat.blt idx 533) yc2_532 yc2_533
def yt2_535_537 (idx : Nat) : YCell := bsel (Nat.blt idx 536) yc2_535 yc2_536
def yt2_534_537 (idx : Nat) : YCell := bsel (Nat.blt idx 535) yc2_534 (yt2_535_537 idx)
def yt2_532_537 (idx : Nat) : YCell := bsel (Nat.blt idx 534) (yt2_532_534 idx) (yt2_534_537 idx)
def yt2_538_540 (idx : Nat) : YCell := bsel (Nat.blt idx 539) yc2_538 yc2_539
def yt2_537_540 (idx : Nat) : YCell := bsel (Nat.blt idx 538) yc2_537 (yt2_538_540 idx)
def yt2_541_543 (idx : Nat) : YCell := bsel (Nat.blt idx 542) yc2_541 yc2_542
def yt2_540_543 (idx : Nat) : YCell := bsel (Nat.blt idx 541) yc2_540 (yt2_541_543 idx)
def yt2_537_543 (idx : Nat) : YCell := bsel (Nat.blt idx 540) (yt2_537_540 idx) (yt2_540_543 idx)
def yt2_532_543 (idx : Nat) : YCell := bsel (Nat.blt idx 537) (yt2_532_537 idx) (yt2_537_543 idx)
def yt2_522_543 (idx : Nat) : YCell := bsel (Nat.blt idx 532) (yt2_522_532 idx) (yt2_532_543 idx)
def yt2_543_545 (idx : Nat) : YCell := bsel (Nat.blt idx 544) yc2_543 yc2_544
def yt2_546_548 (idx : Nat) : YCell := bsel (Nat.blt idx 547) yc2_546 yc2_547
def yt2_545_548 (idx : Nat) : YCell := bsel (Nat.blt idx 546) yc2_545 (yt2_546_548 idx)
def yt2_543_548 (idx : Nat) : YCell := bsel (Nat.blt idx 545) (yt2_543_545 idx) (yt2_545_548 idx)
def yt2_549_551 (idx : Nat) : YCell := bsel (Nat.blt idx 550) yc2_549 yc2_550
def yt2_548_551 (idx : Nat) : YCell := bsel (Nat.blt idx 549) yc2_548 (yt2_549_551 idx)
def yt2_552_554 (idx : Nat) : YCell := bsel (Nat.blt idx 553) yc2_552 yc2_553
def yt2_551_554 (idx : Nat) : YCell := bsel (Nat.blt idx 552) yc2_551 (yt2_552_554 idx)
def yt2_548_554 (idx : Nat) : YCell := bsel (Nat.blt idx 551) (yt2_548_551 idx) (yt2_551_554 idx)
def yt2_543_554 (idx : Nat) : YCell := bsel (Nat.blt idx 548) (yt2_543_548 idx) (yt2_548_554 idx)
def yt2_554_556 (idx : Nat) : YCell := bsel (Nat.blt idx 555) yc2_554 yc2_555
def yt2_557_559 (idx : Nat) : YCell := bsel (Nat.blt idx 558) yc2_557 yc2_558
def yt2_556_559 (idx : Nat) : YCell := bsel (Nat.blt idx 557) yc2_556 (yt2_557_559 idx)
def yt2_554_559 (idx : Nat) : YCell := bsel (Nat.blt idx 556) (yt2_554_556 idx) (yt2_556_559 idx)
def yt2_560_562 (idx : Nat) : YCell := bsel (Nat.blt idx 561) yc2_560 yc2_561
def yt2_559_562 (idx : Nat) : YCell := bsel (Nat.blt idx 560) yc2_559 (yt2_560_562 idx)
def yt2_563_565 (idx : Nat) : YCell := bsel (Nat.blt idx 564) yc2_563 yc2_564
def yt2_562_565 (idx : Nat) : YCell := bsel (Nat.blt idx 563) yc2_562 (yt2_563_565 idx)
def yt2_559_565 (idx : Nat) : YCell := bsel (Nat.blt idx 562) (yt2_559_562 idx) (yt2_562_565 idx)
def yt2_554_565 (idx : Nat) : YCell := bsel (Nat.blt idx 559) (yt2_554_559 idx) (yt2_559_565 idx)
def yt2_543_565 (idx : Nat) : YCell := bsel (Nat.blt idx 554) (yt2_543_554 idx) (yt2_554_565 idx)
def yt2_522_565 (idx : Nat) : YCell := bsel (Nat.blt idx 543) (yt2_522_543 idx) (yt2_543_565 idx)
def yt2_565_567 (idx : Nat) : YCell := bsel (Nat.blt idx 566) yc2_565 yc2_566
def yt2_568_570 (idx : Nat) : YCell := bsel (Nat.blt idx 569) yc2_568 yc2_569
def yt2_567_570 (idx : Nat) : YCell := bsel (Nat.blt idx 568) yc2_567 (yt2_568_570 idx)
def yt2_565_570 (idx : Nat) : YCell := bsel (Nat.blt idx 567) (yt2_565_567 idx) (yt2_567_570 idx)
def yt2_571_573 (idx : Nat) : YCell := bsel (Nat.blt idx 572) yc2_571 yc2_572
def yt2_570_573 (idx : Nat) : YCell := bsel (Nat.blt idx 571) yc2_570 (yt2_571_573 idx)
def yt2_574_576 (idx : Nat) : YCell := bsel (Nat.blt idx 575) yc2_574 yc2_575
def yt2_573_576 (idx : Nat) : YCell := bsel (Nat.blt idx 574) yc2_573 (yt2_574_576 idx)
def yt2_570_576 (idx : Nat) : YCell := bsel (Nat.blt idx 573) (yt2_570_573 idx) (yt2_573_576 idx)
def yt2_565_576 (idx : Nat) : YCell := bsel (Nat.blt idx 570) (yt2_565_570 idx) (yt2_570_576 idx)
def yt2_576_578 (idx : Nat) : YCell := bsel (Nat.blt idx 577) yc2_576 yc2_577
def yt2_579_581 (idx : Nat) : YCell := bsel (Nat.blt idx 580) yc2_579 yc2_580
def yt2_578_581 (idx : Nat) : YCell := bsel (Nat.blt idx 579) yc2_578 (yt2_579_581 idx)
def yt2_576_581 (idx : Nat) : YCell := bsel (Nat.blt idx 578) (yt2_576_578 idx) (yt2_578_581 idx)
def yt2_582_584 (idx : Nat) : YCell := bsel (Nat.blt idx 583) yc2_582 yc2_583
def yt2_581_584 (idx : Nat) : YCell := bsel (Nat.blt idx 582) yc2_581 (yt2_582_584 idx)
def yt2_585_587 (idx : Nat) : YCell := bsel (Nat.blt idx 586) yc2_585 yc2_586
def yt2_584_587 (idx : Nat) : YCell := bsel (Nat.blt idx 585) yc2_584 (yt2_585_587 idx)
def yt2_581_587 (idx : Nat) : YCell := bsel (Nat.blt idx 584) (yt2_581_584 idx) (yt2_584_587 idx)
def yt2_576_587 (idx : Nat) : YCell := bsel (Nat.blt idx 581) (yt2_576_581 idx) (yt2_581_587 idx)
def yt2_565_587 (idx : Nat) : YCell := bsel (Nat.blt idx 576) (yt2_565_576 idx) (yt2_576_587 idx)
def yt2_587_589 (idx : Nat) : YCell := bsel (Nat.blt idx 588) yc2_587 yc2_588
def yt2_590_592 (idx : Nat) : YCell := bsel (Nat.blt idx 591) yc2_590 yc2_591
def yt2_589_592 (idx : Nat) : YCell := bsel (Nat.blt idx 590) yc2_589 (yt2_590_592 idx)
def yt2_587_592 (idx : Nat) : YCell := bsel (Nat.blt idx 589) (yt2_587_589 idx) (yt2_589_592 idx)
def yt2_593_595 (idx : Nat) : YCell := bsel (Nat.blt idx 594) yc2_593 yc2_594
def yt2_592_595 (idx : Nat) : YCell := bsel (Nat.blt idx 593) yc2_592 (yt2_593_595 idx)
def yt2_596_598 (idx : Nat) : YCell := bsel (Nat.blt idx 597) yc2_596 yc2_597
def yt2_595_598 (idx : Nat) : YCell := bsel (Nat.blt idx 596) yc2_595 (yt2_596_598 idx)
def yt2_592_598 (idx : Nat) : YCell := bsel (Nat.blt idx 595) (yt2_592_595 idx) (yt2_595_598 idx)
def yt2_587_598 (idx : Nat) : YCell := bsel (Nat.blt idx 592) (yt2_587_592 idx) (yt2_592_598 idx)
def yt2_598_600 (idx : Nat) : YCell := bsel (Nat.blt idx 599) yc2_598 yc2_599
def yt2_601_603 (idx : Nat) : YCell := bsel (Nat.blt idx 602) yc2_601 yc2_602
def yt2_600_603 (idx : Nat) : YCell := bsel (Nat.blt idx 601) yc2_600 (yt2_601_603 idx)
def yt2_598_603 (idx : Nat) : YCell := bsel (Nat.blt idx 600) (yt2_598_600 idx) (yt2_600_603 idx)
def yt2_604_606 (idx : Nat) : YCell := bsel (Nat.blt idx 605) yc2_604 yc2_605
def yt2_603_606 (idx : Nat) : YCell := bsel (Nat.blt idx 604) yc2_603 (yt2_604_606 idx)
def yt2_607_609 (idx : Nat) : YCell := bsel (Nat.blt idx 608) yc2_607 yc2_608
def yt2_606_609 (idx : Nat) : YCell := bsel (Nat.blt idx 607) yc2_606 (yt2_607_609 idx)
def yt2_603_609 (idx : Nat) : YCell := bsel (Nat.blt idx 606) (yt2_603_606 idx) (yt2_606_609 idx)
def yt2_598_609 (idx : Nat) : YCell := bsel (Nat.blt idx 603) (yt2_598_603 idx) (yt2_603_609 idx)
def yt2_587_609 (idx : Nat) : YCell := bsel (Nat.blt idx 598) (yt2_587_598 idx) (yt2_598_609 idx)
def yt2_565_609 (idx : Nat) : YCell := bsel (Nat.blt idx 587) (yt2_565_587 idx) (yt2_587_609 idx)
def yt2_522_609 (idx : Nat) : YCell := bsel (Nat.blt idx 565) (yt2_522_565 idx) (yt2_565_609 idx)
def yt2_609_611 (idx : Nat) : YCell := bsel (Nat.blt idx 610) yc2_609 yc2_610
def yt2_612_614 (idx : Nat) : YCell := bsel (Nat.blt idx 613) yc2_612 yc2_613
def yt2_611_614 (idx : Nat) : YCell := bsel (Nat.blt idx 612) yc2_611 (yt2_612_614 idx)
def yt2_609_614 (idx : Nat) : YCell := bsel (Nat.blt idx 611) (yt2_609_611 idx) (yt2_611_614 idx)
def yt2_614_616 (idx : Nat) : YCell := bsel (Nat.blt idx 615) yc2_614 yc2_615
def yt2_617_619 (idx : Nat) : YCell := bsel (Nat.blt idx 618) yc2_617 yc2_618
def yt2_616_619 (idx : Nat) : YCell := bsel (Nat.blt idx 617) yc2_616 (yt2_617_619 idx)
def yt2_614_619 (idx : Nat) : YCell := bsel (Nat.blt idx 616) (yt2_614_616 idx) (yt2_616_619 idx)
def yt2_609_619 (idx : Nat) : YCell := bsel (Nat.blt idx 614) (yt2_609_614 idx) (yt2_614_619 idx)
def yt2_619_621 (idx : Nat) : YCell := bsel (Nat.blt idx 620) yc2_619 yc2_620
def yt2_622_624 (idx : Nat) : YCell := bsel (Nat.blt idx 623) yc2_622 yc2_623
def yt2_621_624 (idx : Nat) : YCell := bsel (Nat.blt idx 622) yc2_621 (yt2_622_624 idx)
def yt2_619_624 (idx : Nat) : YCell := bsel (Nat.blt idx 621) (yt2_619_621 idx) (yt2_621_624 idx)
def yt2_625_627 (idx : Nat) : YCell := bsel (Nat.blt idx 626) yc2_625 yc2_626
def yt2_624_627 (idx : Nat) : YCell := bsel (Nat.blt idx 625) yc2_624 (yt2_625_627 idx)
def yt2_628_630 (idx : Nat) : YCell := bsel (Nat.blt idx 629) yc2_628 yc2_629
def yt2_627_630 (idx : Nat) : YCell := bsel (Nat.blt idx 628) yc2_627 (yt2_628_630 idx)
def yt2_624_630 (idx : Nat) : YCell := bsel (Nat.blt idx 627) (yt2_624_627 idx) (yt2_627_630 idx)
def yt2_619_630 (idx : Nat) : YCell := bsel (Nat.blt idx 624) (yt2_619_624 idx) (yt2_624_630 idx)
def yt2_609_630 (idx : Nat) : YCell := bsel (Nat.blt idx 619) (yt2_609_619 idx) (yt2_619_630 idx)
def yt2_630_632 (idx : Nat) : YCell := bsel (Nat.blt idx 631) yc2_630 yc2_631
def yt2_633_635 (idx : Nat) : YCell := bsel (Nat.blt idx 634) yc2_633 yc2_634
def yt2_632_635 (idx : Nat) : YCell := bsel (Nat.blt idx 633) yc2_632 (yt2_633_635 idx)
def yt2_630_635 (idx : Nat) : YCell := bsel (Nat.blt idx 632) (yt2_630_632 idx) (yt2_632_635 idx)
def yt2_636_638 (idx : Nat) : YCell := bsel (Nat.blt idx 637) yc2_636 yc2_637
def yt2_635_638 (idx : Nat) : YCell := bsel (Nat.blt idx 636) yc2_635 (yt2_636_638 idx)
def yt2_639_641 (idx : Nat) : YCell := bsel (Nat.blt idx 640) yc2_639 yc2_640
def yt2_638_641 (idx : Nat) : YCell := bsel (Nat.blt idx 639) yc2_638 (yt2_639_641 idx)
def yt2_635_641 (idx : Nat) : YCell := bsel (Nat.blt idx 638) (yt2_635_638 idx) (yt2_638_641 idx)
def yt2_630_641 (idx : Nat) : YCell := bsel (Nat.blt idx 635) (yt2_630_635 idx) (yt2_635_641 idx)
def yt2_641_643 (idx : Nat) : YCell := bsel (Nat.blt idx 642) yc2_641 yc2_642
def yt2_644_646 (idx : Nat) : YCell := bsel (Nat.blt idx 645) yc2_644 yc2_645
def yt2_643_646 (idx : Nat) : YCell := bsel (Nat.blt idx 644) yc2_643 (yt2_644_646 idx)
def yt2_641_646 (idx : Nat) : YCell := bsel (Nat.blt idx 643) (yt2_641_643 idx) (yt2_643_646 idx)
def yt2_647_649 (idx : Nat) : YCell := bsel (Nat.blt idx 648) yc2_647 yc2_648
def yt2_646_649 (idx : Nat) : YCell := bsel (Nat.blt idx 647) yc2_646 (yt2_647_649 idx)
def yt2_650_652 (idx : Nat) : YCell := bsel (Nat.blt idx 651) yc2_650 yc2_651
def yt2_649_652 (idx : Nat) : YCell := bsel (Nat.blt idx 650) yc2_649 (yt2_650_652 idx)
def yt2_646_652 (idx : Nat) : YCell := bsel (Nat.blt idx 649) (yt2_646_649 idx) (yt2_649_652 idx)
def yt2_641_652 (idx : Nat) : YCell := bsel (Nat.blt idx 646) (yt2_641_646 idx) (yt2_646_652 idx)
def yt2_630_652 (idx : Nat) : YCell := bsel (Nat.blt idx 641) (yt2_630_641 idx) (yt2_641_652 idx)
def yt2_609_652 (idx : Nat) : YCell := bsel (Nat.blt idx 630) (yt2_609_630 idx) (yt2_630_652 idx)
def yt2_652_654 (idx : Nat) : YCell := bsel (Nat.blt idx 653) yc2_652 yc2_653
def yt2_655_657 (idx : Nat) : YCell := bsel (Nat.blt idx 656) yc2_655 yc2_656
def yt2_654_657 (idx : Nat) : YCell := bsel (Nat.blt idx 655) yc2_654 (yt2_655_657 idx)
def yt2_652_657 (idx : Nat) : YCell := bsel (Nat.blt idx 654) (yt2_652_654 idx) (yt2_654_657 idx)
def yt2_658_660 (idx : Nat) : YCell := bsel (Nat.blt idx 659) yc2_658 yc2_659
def yt2_657_660 (idx : Nat) : YCell := bsel (Nat.blt idx 658) yc2_657 (yt2_658_660 idx)
def yt2_661_663 (idx : Nat) : YCell := bsel (Nat.blt idx 662) yc2_661 yc2_662
def yt2_660_663 (idx : Nat) : YCell := bsel (Nat.blt idx 661) yc2_660 (yt2_661_663 idx)
def yt2_657_663 (idx : Nat) : YCell := bsel (Nat.blt idx 660) (yt2_657_660 idx) (yt2_660_663 idx)
def yt2_652_663 (idx : Nat) : YCell := bsel (Nat.blt idx 657) (yt2_652_657 idx) (yt2_657_663 idx)
def yt2_663_665 (idx : Nat) : YCell := bsel (Nat.blt idx 664) yc2_663 yc2_664
def yt2_666_668 (idx : Nat) : YCell := bsel (Nat.blt idx 667) yc2_666 yc2_667
def yt2_665_668 (idx : Nat) : YCell := bsel (Nat.blt idx 666) yc2_665 (yt2_666_668 idx)
def yt2_663_668 (idx : Nat) : YCell := bsel (Nat.blt idx 665) (yt2_663_665 idx) (yt2_665_668 idx)
def yt2_669_671 (idx : Nat) : YCell := bsel (Nat.blt idx 670) yc2_669 yc2_670
def yt2_668_671 (idx : Nat) : YCell := bsel (Nat.blt idx 669) yc2_668 (yt2_669_671 idx)
def yt2_672_674 (idx : Nat) : YCell := bsel (Nat.blt idx 673) yc2_672 yc2_673
def yt2_671_674 (idx : Nat) : YCell := bsel (Nat.blt idx 672) yc2_671 (yt2_672_674 idx)
def yt2_668_674 (idx : Nat) : YCell := bsel (Nat.blt idx 671) (yt2_668_671 idx) (yt2_671_674 idx)
def yt2_663_674 (idx : Nat) : YCell := bsel (Nat.blt idx 668) (yt2_663_668 idx) (yt2_668_674 idx)
def yt2_652_674 (idx : Nat) : YCell := bsel (Nat.blt idx 663) (yt2_652_663 idx) (yt2_663_674 idx)
def yt2_674_676 (idx : Nat) : YCell := bsel (Nat.blt idx 675) yc2_674 yc2_675
def yt2_677_679 (idx : Nat) : YCell := bsel (Nat.blt idx 678) yc2_677 yc2_678
def yt2_676_679 (idx : Nat) : YCell := bsel (Nat.blt idx 677) yc2_676 (yt2_677_679 idx)
def yt2_674_679 (idx : Nat) : YCell := bsel (Nat.blt idx 676) (yt2_674_676 idx) (yt2_676_679 idx)
def yt2_680_682 (idx : Nat) : YCell := bsel (Nat.blt idx 681) yc2_680 yc2_681
def yt2_679_682 (idx : Nat) : YCell := bsel (Nat.blt idx 680) yc2_679 (yt2_680_682 idx)
def yt2_683_685 (idx : Nat) : YCell := bsel (Nat.blt idx 684) yc2_683 yc2_684
def yt2_682_685 (idx : Nat) : YCell := bsel (Nat.blt idx 683) yc2_682 (yt2_683_685 idx)
def yt2_679_685 (idx : Nat) : YCell := bsel (Nat.blt idx 682) (yt2_679_682 idx) (yt2_682_685 idx)
def yt2_674_685 (idx : Nat) : YCell := bsel (Nat.blt idx 679) (yt2_674_679 idx) (yt2_679_685 idx)
def yt2_685_687 (idx : Nat) : YCell := bsel (Nat.blt idx 686) yc2_685 yc2_686
def yt2_688_690 (idx : Nat) : YCell := bsel (Nat.blt idx 689) yc2_688 yc2_689
def yt2_687_690 (idx : Nat) : YCell := bsel (Nat.blt idx 688) yc2_687 (yt2_688_690 idx)
def yt2_685_690 (idx : Nat) : YCell := bsel (Nat.blt idx 687) (yt2_685_687 idx) (yt2_687_690 idx)
def yt2_691_693 (idx : Nat) : YCell := bsel (Nat.blt idx 692) yc2_691 yc2_692
def yt2_690_693 (idx : Nat) : YCell := bsel (Nat.blt idx 691) yc2_690 (yt2_691_693 idx)
def yt2_694_696 (idx : Nat) : YCell := bsel (Nat.blt idx 695) yc2_694 yc2_695
def yt2_693_696 (idx : Nat) : YCell := bsel (Nat.blt idx 694) yc2_693 (yt2_694_696 idx)
def yt2_690_696 (idx : Nat) : YCell := bsel (Nat.blt idx 693) (yt2_690_693 idx) (yt2_693_696 idx)
def yt2_685_696 (idx : Nat) : YCell := bsel (Nat.blt idx 690) (yt2_685_690 idx) (yt2_690_696 idx)
def yt2_674_696 (idx : Nat) : YCell := bsel (Nat.blt idx 685) (yt2_674_685 idx) (yt2_685_696 idx)
def yt2_652_696 (idx : Nat) : YCell := bsel (Nat.blt idx 674) (yt2_652_674 idx) (yt2_674_696 idx)
def yt2_609_696 (idx : Nat) : YCell := bsel (Nat.blt idx 652) (yt2_609_652 idx) (yt2_652_696 idx)
def yt2_522_696 (idx : Nat) : YCell := bsel (Nat.blt idx 609) (yt2_522_609 idx) (yt2_609_696 idx)
def yt2_348_696 (idx : Nat) : YCell := bsel (Nat.blt idx 522) (yt2_348_522 idx) (yt2_522_696 idx)
def yt2_0_696 (idx : Nat) : YCell := bsel (Nat.blt idx 348) (yt2_0_348 idx) (yt2_348_696 idx)
def lookupTier2 (idx : Nat) : YCell := yt2_0_696 idx

def lookupYCell (p : B) : YCell :=
  let off96 := Nat.sub p.M B.cO
  bsel (B.lt p c9_256)
    (lookupTier0 (B.natMin 1024 (Nat.sub (Nat.shiftRight off96 81) 127)))
    (bsel (B.lt p c41_256)
      (lookupTier1 (B.natMin 1023 (Nat.sub (Nat.shiftRight off96 83) 288)))
      (lookupTier2 (B.natMin 695 (Nat.sub (Nat.shiftRight off96 85) 328))))

def evalYCell (p : B) (cell : YCell) : B × B :=
  let okDom := band (B.le cell.pLo p) (B.le p cell.pHi)
  let d := B.sub p cell.pM
  let yRaw := B.add cell.ym (B.mul d (B.add cell.dm (B.mul d (B.add cell.c2 (B.mul d cell.c3Iv)))))
  let ypRaw := B.add cell.dm (B.mul d (B.add (B.mul B.two cell.c2) (B.mul d cell.d2Iv)))
  (⟨yRaw.M, yRaw.R, band okDom yRaw.ok⟩, ⟨ypRaw.M, ypRaw.R, band okDom ypRaw.ok⟩)

def YValDerivTab (p : B) : B × B :=
  bsel (B.exactEq p B.half) (B.one, B.zero) (evalYCell p (lookupYCell p))

def YValLeftTab (p : B) : B :=
  (YValDerivTab p).1

def SValDerivExactPtTab (p0 : B) : B × B :=
  let okPt := band p0.ok (band (Nat.beq p0.R 0) (band (B.nonneg p0) (B.le p0 B.one)))
  let isRight := B.lt B.half p0
  let p := bsel isRight (B.sub B.one p0) p0
  let resLeft : B × B :=
    bsel (B.exactEq p B.zero) (B.zero, fastKap0Iso)
      (bsel (B.exactEq p B.half) (B.one, B.zero)
        (bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)
          (let yp := YValDerivTab p
           bsel (B.le cA2 p) yp
             (B.sub (B.mul fastKap0Iso p)
                (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1))) yp.1)),
              B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))))
  let sv := resLeft.1
  let sdv := bsel isRight (B.neg resLeft.2) resLeft.2
  (⟨sv.M, sv.R, band okPt sv.ok⟩, ⟨sdv.M, sdv.R, band okPt sdv.ok⟩)

def sDirectLeftTab (isRight : Bool) (p : B) : B × B :=
  let resLeft : B × B :=
    bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)
      (let yp := YValDerivTab p
       bsel (B.le cA2 p) yp
         (B.sub (B.mul fastKap0Iso p)
            (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1))) yp.1)),
          B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))
  (resLeft.1, bsel isRight (B.neg resLeft.2) resLeft.2)

def SValDerivPtTab (c : B) : B × B :=
  bsel (band (B.nonneg c) (B.le c B.half))
    (bsel (bor (B.le c cA1) (bor (band (B.le cA1 c) (B.le c cA2)) (band (B.le cA2 c) (B.le c B.half))))
      (sDirectLeftTab false c)
      (let cl := c.lower01
       let ch := c.upper01
       bsel (B.exactEq cl ch) (SValDerivExactPtTab cl)
         (let pl := SValDerivExactPtTab cl
          let ph := SValDerivExactPtTab ch
          let lo := B.min pl.1 ph.1
          let hi := bsel (band (B.lt cl B.half) (B.lt B.half ch)) B.one (B.max pl.1 ph.1)
          (B.hull lo hi, B.hull ph.2 pl.2))))
    (bsel (band (B.le B.half c) (B.le c B.one))
      (let p := B.sub B.one c
       bsel (band (B.nonneg p) (bor (B.le p cA1) (bor (band (B.le cA1 p) (B.le p cA2)) (band (B.le cA2 p) (B.le p B.half)))))
         (sDirectLeftTab true p)
         (let cl := c.lower01
          let ch := c.upper01
          bsel (B.exactEq cl ch) (SValDerivExactPtTab cl)
            (let pl := SValDerivExactPtTab cl
             let ph := SValDerivExactPtTab ch
             let lo := B.min pl.1 ph.1
             let hi := bsel (band (B.lt cl B.half) (B.lt B.half ch)) B.one (B.max pl.1 ph.1)
             (B.hull lo hi, B.hull ph.2 pl.2))))
      (let cl := c.lower01
       let ch := c.upper01
       bsel (B.exactEq cl ch) (SValDerivExactPtTab cl)
         (let pl := SValDerivExactPtTab cl
          let ph := SValDerivExactPtTab ch
          let lo := B.min pl.1 ph.1
          let hi := bsel (band (B.lt cl B.half) (B.lt B.half ch)) B.one (B.max pl.1 ph.1)
          (B.hull lo hi, B.hull ph.2 pl.2))))

def mergeInit (acc : Bool × B) (nxt : B) : Bool × B :=
  (true, bsel acc.1 (B.hull acc.2 nxt) nxt)

def SD2EnclTab (uLo uHi : B) : B :=
  let ul := uLo.lower01
  let uh := uHi.upper01
  let okOrd := B.le ul uh
  let wPair : B × B :=
    bsel (B.le uh B.half) (ul, uh)
      (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)
        ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))
  let wLo := wPair.1
  let wHi := wPair.2
  let isPt := B.exactEq wLo wHi
  let acc0 : Bool × B := (false, ⟨0, 0, false⟩)
  let acc1 : Bool × B :=
    bsel (bor (B.lt wLo cA1) (band isPt (B.exactEq wLo cA1)))
      (mergeInit acc0 B.zero) acc0
  let acc2 : Bool × B :=
    bsel (bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
              (band isPt (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))))
      (let pLo := (B.max wLo cA1).lower01
       let pHi := (B.min wHi cA2).upper01
       let yLo := YValLeftTab pLo
       let yHi := bsel (B.exactEq pLo pHi) yLo (YValLeftTab pHi)
       let twoPiRho := B.mul (B.mul B.two B.fastPi) fastRhoIso
       mergeInit acc1 (B.hull (B.neg (B.div twoPiRho yLo)) (B.neg (B.div twoPiRho yHi))))
      acc1
  let acc3 : Bool × B :=
    bsel (bor (B.lt cA2 wHi) (band isPt (B.exactEq wHi cA2)))
      (let pLo := (B.max wLo cA2).lower01
       let pHi := wHi.upper01
       let yLo := YValLeftTab pLo
       let yHi := bsel (B.exactEq pHi B.half) B.one
                    (bsel (B.exactEq pLo pHi) yLo (YValLeftTab pHi))
       let twoPi := B.mul B.two B.fastPi
       mergeInit acc2 (B.hull (B.neg (B.div twoPi yLo)) (B.neg (B.div twoPi yHi))))
      acc2
  ⟨acc3.2.M, acc3.2.R, band acc3.1 (band okOrd acc3.2.ok)⟩

end YuHalf.Cert.YTable

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B0a : BandSpec :=
  { name := "B0a"
    dLo  := ⟨0, 1⟩
    dHi  := ⟨1, 100000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8061, 10000⟩
    lam  := ⟨815, 1000⟩ }

abbrev fn2_B0a := checkReg2Leaf bandC2_B0a.al.toB bandC2_B0a.mu.toB bandC2_B0a.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B0a.al.toB (B.sub B.one bandC2_B0a.al.toB)))))
abbrev fn3a_B0a := checkReg3aQuadLeaf bandC2_B0a.al.toB bandC2_B0a.mu.toB bandC2_B0a.lam.toB
abbrev fn3b_B0a := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B0a.al.toB bandC2_B0a.mu.toB p0a p0b va vb bandC2_B0a.dLo.toB.lowerBall bandC2_B0a.dHi.toB.upperBall tag
abbrev fn3c_B0a := checkReg3cLeaf bandC2_B0a.al.toB bandC2_B0a.mu.toB bandC2_B0a.lam.toB
abbrev fn4a_B0a := checkReg4aLeaf bandC2_B0a.al.toB bandC2_B0a.mu.toB
abbrev fn4b_B0a := checkReg4bLeaf bandC2_B0a.al.toB bandC2_B0a.mu.toB bandC2_B0a.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B0b : BandSpec :=
  { name := "B0b"
    dLo  := ⟨1, 100000⟩
    dHi  := ⟨5, 100000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8086, 10000⟩
    lam  := ⟨820, 1000⟩ }

abbrev fn2_B0b := checkReg2Leaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B0b.al.toB (B.sub B.one bandC2_B0b.al.toB)))))
abbrev fn3a_B0b := checkReg3aQuadLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB
abbrev fn3b_B0b := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB p0a p0b va vb bandC2_B0b.dLo.toB.lowerBall bandC2_B0b.dHi.toB.upperBall tag
abbrev fn3c_B0b := checkReg3cLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB
abbrev fn4a_B0b := checkReg4aLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB
abbrev fn4b_B0b := checkReg4bLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B0c : BandSpec :=
  { name := "B0c"
    dLo  := ⟨5, 100000⟩
    dHi  := ⟨15, 100000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8118, 10000⟩
    lam  := ⟨825, 1000⟩ }

abbrev fn2_B0c := checkReg2Leaf bandC2_B0c.al.toB bandC2_B0c.mu.toB bandC2_B0c.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B0c.al.toB (B.sub B.one bandC2_B0c.al.toB)))))
abbrev fn3a_B0c := checkReg3aQuadLeaf bandC2_B0c.al.toB bandC2_B0c.mu.toB bandC2_B0c.lam.toB
abbrev fn3b_B0c := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B0c.al.toB bandC2_B0c.mu.toB p0a p0b va vb bandC2_B0c.dLo.toB.lowerBall bandC2_B0c.dHi.toB.upperBall tag
abbrev fn3c_B0c := checkReg3cLeaf bandC2_B0c.al.toB bandC2_B0c.mu.toB bandC2_B0c.lam.toB
abbrev fn4a_B0c := checkReg4aLeaf bandC2_B0c.al.toB bandC2_B0c.mu.toB
abbrev fn4b_B0c := checkReg4bLeaf bandC2_B0c.al.toB bandC2_B0c.mu.toB bandC2_B0c.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B0d : BandSpec :=
  { name := "B0d"
    dLo  := ⟨15, 100000⟩
    dHi  := ⟨3, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8159, 10000⟩
    lam  := ⟨830, 1000⟩ }

abbrev fn2_B0d := checkReg2Leaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B0d.al.toB (B.sub B.one bandC2_B0d.al.toB)))))
abbrev fn3a_B0d := checkReg3aQuadLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB
abbrev fn3b_B0d := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB p0a p0b va vb bandC2_B0d.dLo.toB.lowerBall bandC2_B0d.dHi.toB.upperBall tag
abbrev fn3c_B0d := checkReg3cLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB
abbrev fn4a_B0d := checkReg4aLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB
abbrev fn4b_B0d := checkReg4bLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B1a : BandSpec :=
  { name := "B1a"
    dLo  := ⟨3, 10000⟩
    dHi  := ⟨6, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8199, 10000⟩
    lam  := ⟨835, 1000⟩ }

abbrev fn2_B1a := checkReg2Leaf bandC2_B1a.al.toB bandC2_B1a.mu.toB bandC2_B1a.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B1a.al.toB (B.sub B.one bandC2_B1a.al.toB)))))
abbrev fn3a_B1a := checkReg3aQuadLeaf bandC2_B1a.al.toB bandC2_B1a.mu.toB bandC2_B1a.lam.toB
abbrev fn3b_B1a := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B1a.al.toB bandC2_B1a.mu.toB p0a p0b va vb bandC2_B1a.dLo.toB.lowerBall bandC2_B1a.dHi.toB.upperBall tag
abbrev fn3c_B1a := checkReg3cLeaf bandC2_B1a.al.toB bandC2_B1a.mu.toB bandC2_B1a.lam.toB
abbrev fn4a_B1a := checkReg4aLeaf bandC2_B1a.al.toB bandC2_B1a.mu.toB
abbrev fn4b_B1a := checkReg4bLeaf bandC2_B1a.al.toB bandC2_B1a.mu.toB bandC2_B1a.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B1b : BandSpec :=
  { name := "B1b"
    dLo  := ⟨6, 10000⟩
    dHi  := ⟨12, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8255, 10000⟩
    lam  := ⟨845, 1000⟩ }

abbrev fn2_B1b := checkReg2Leaf bandC2_B1b.al.toB bandC2_B1b.mu.toB bandC2_B1b.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B1b.al.toB (B.sub B.one bandC2_B1b.al.toB)))))
abbrev fn3a_B1b := checkReg3aQuadLeaf bandC2_B1b.al.toB bandC2_B1b.mu.toB bandC2_B1b.lam.toB
abbrev fn3b_B1b := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B1b.al.toB bandC2_B1b.mu.toB p0a p0b va vb bandC2_B1b.dLo.toB.lowerBall bandC2_B1b.dHi.toB.upperBall tag
abbrev fn3c_B1b := checkReg3cLeaf bandC2_B1b.al.toB bandC2_B1b.mu.toB bandC2_B1b.lam.toB
abbrev fn4a_B1b := checkReg4aLeaf bandC2_B1b.al.toB bandC2_B1b.mu.toB
abbrev fn4b_B1b := checkReg4bLeaf bandC2_B1b.al.toB bandC2_B1b.mu.toB bandC2_B1b.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B2a : BandSpec :=
  { name := "B2a"
    dLo  := ⟨12, 10000⟩
    dHi  := ⟨22, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8334, 10000⟩
    lam  := ⟨860, 1000⟩ }

abbrev fn2_B2a := checkReg2Leaf bandC2_B2a.al.toB bandC2_B2a.mu.toB bandC2_B2a.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B2a.al.toB (B.sub B.one bandC2_B2a.al.toB)))))
abbrev fn3a_B2a := checkReg3aQuadLeaf bandC2_B2a.al.toB bandC2_B2a.mu.toB bandC2_B2a.lam.toB
abbrev fn3b_B2a := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B2a.al.toB bandC2_B2a.mu.toB p0a p0b va vb bandC2_B2a.dLo.toB.lowerBall bandC2_B2a.dHi.toB.upperBall tag
abbrev fn3c_B2a := checkReg3cLeaf bandC2_B2a.al.toB bandC2_B2a.mu.toB bandC2_B2a.lam.toB
abbrev fn4a_B2a := checkReg4aLeaf bandC2_B2a.al.toB bandC2_B2a.mu.toB
abbrev fn4b_B2a := checkReg4bLeaf bandC2_B2a.al.toB bandC2_B2a.mu.toB bandC2_B2a.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B2b : BandSpec :=
  { name := "B2b"
    dLo  := ⟨22, 10000⟩
    dHi  := ⟨35, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8427, 10000⟩
    lam  := ⟨875, 1000⟩ }

abbrev fn2_B2b := checkReg2Leaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B2b.al.toB (B.sub B.one bandC2_B2b.al.toB)))))
abbrev fn3a_B2b := checkReg3aQuadLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB
abbrev fn3b_B2b := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB p0a p0b va vb bandC2_B2b.dLo.toB.lowerBall bandC2_B2b.dHi.toB.upperBall tag
abbrev fn3c_B2b := checkReg3cLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB
abbrev fn4a_B2b := checkReg4aLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB
abbrev fn4b_B2b := checkReg4bLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B3 : BandSpec :=
  { name := "B3"
    dLo  := ⟨35, 10000⟩
    dHi  := ⟨50, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8518, 10000⟩
    lam  := ⟨890, 1000⟩ }

abbrev fn2_B3 := checkReg2Leaf bandC2_B3.al.toB bandC2_B3.mu.toB bandC2_B3.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B3.al.toB (B.sub B.one bandC2_B3.al.toB)))))
abbrev fn3a_B3 := checkReg3aQuadLeaf bandC2_B3.al.toB bandC2_B3.mu.toB bandC2_B3.lam.toB
abbrev fn3b_B3 := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B3.al.toB bandC2_B3.mu.toB p0a p0b va vb bandC2_B3.dLo.toB.lowerBall bandC2_B3.dHi.toB.upperBall tag
abbrev fn3c_B3 := checkReg3cLeaf bandC2_B3.al.toB bandC2_B3.mu.toB bandC2_B3.lam.toB
abbrev fn4a_B3 := checkReg4aLeaf bandC2_B3.al.toB bandC2_B3.mu.toB
abbrev fn4b_B3 := checkReg4bLeaf bandC2_B3.al.toB bandC2_B3.mu.toB bandC2_B3.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B4 : BandSpec :=
  { name := "B4"
    dLo  := ⟨50, 10000⟩
    dHi  := ⟨90, 10000⟩
    al   := ⟨74, 100⟩
    mu   := ⟨8624, 10000⟩
    lam  := ⟨960, 1000⟩ }

abbrev fn2_B4 := checkReg2Leaf bandC2_B4.al.toB bandC2_B4.mu.toB bandC2_B4.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B4.al.toB (B.sub B.one bandC2_B4.al.toB)))))
abbrev fn3a_B4 := checkReg3aSmoothLeaf bandC2_B4.al.toB bandC2_B4.mu.toB bandC2_B4.lam.toB
abbrev fn3c_B4 := checkReg3cLeaf bandC2_B4.al.toB bandC2_B4.mu.toB bandC2_B4.lam.toB
abbrev fn4a_B4 := checkReg4aLeaf bandC2_B4.al.toB bandC2_B4.mu.toB
abbrev fn4b_B4 := checkReg4bLeaf bandC2_B4.al.toB bandC2_B4.mu.toB bandC2_B4.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B5 : BandSpec :=
  { name := "B5"
    dLo  := ⟨90, 10000⟩
    dHi  := ⟨140, 10000⟩
    al   := ⟨72, 100⟩
    mu   := ⟨8810, 10000⟩
    lam  := ⟨970, 1000⟩ }

abbrev fn2_B5 := checkReg2Leaf bandC2_B5.al.toB bandC2_B5.mu.toB bandC2_B5.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B5.al.toB (B.sub B.one bandC2_B5.al.toB)))))
abbrev fn3a_B5 := checkReg3aSmoothLeaf bandC2_B5.al.toB bandC2_B5.mu.toB bandC2_B5.lam.toB
abbrev fn3c_B5 := checkReg3cLeaf bandC2_B5.al.toB bandC2_B5.mu.toB bandC2_B5.lam.toB
abbrev fn4a_B5 := checkReg4aLeaf bandC2_B5.al.toB bandC2_B5.mu.toB
abbrev fn4b_B5 := checkReg4bLeaf bandC2_B5.al.toB bandC2_B5.mu.toB bandC2_B5.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B6 : BandSpec :=
  { name := "B6"
    dLo  := ⟨140, 10000⟩
    dHi  := ⟨200, 10000⟩
    al   := ⟨70, 100⟩
    mu   := ⟨8988, 10000⟩
    lam  := ⟨1000, 1000⟩ }

abbrev fn2_B6 := checkReg2Leaf bandC2_B6.al.toB bandC2_B6.mu.toB bandC2_B6.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B6.al.toB (B.sub B.one bandC2_B6.al.toB)))))
abbrev fn3a_B6 := checkReg3aSmoothLeaf bandC2_B6.al.toB bandC2_B6.mu.toB bandC2_B6.lam.toB
abbrev fn3c_B6 := checkReg3cLeaf bandC2_B6.al.toB bandC2_B6.mu.toB bandC2_B6.lam.toB
abbrev fn4a_B6 := checkReg4aLeaf bandC2_B6.al.toB bandC2_B6.mu.toB
abbrev fn4b_B6 := checkReg4bLeaf bandC2_B6.al.toB bandC2_B6.mu.toB bandC2_B6.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B7 : BandSpec :=
  { name := "B7"
    dLo  := ⟨200, 10000⟩
    dHi  := ⟨260, 10000⟩
    al   := ⟨70, 100⟩
    mu   := ⟨9160, 10000⟩
    lam  := ⟨970, 1000⟩ }

abbrev fn2_B7 := checkReg2Leaf bandC2_B7.al.toB bandC2_B7.mu.toB bandC2_B7.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B7.al.toB (B.sub B.one bandC2_B7.al.toB)))))
abbrev fn3a_B7 := checkReg3aSmoothLeaf bandC2_B7.al.toB bandC2_B7.mu.toB bandC2_B7.lam.toB
abbrev fn3c_B7 := checkReg3cLeaf bandC2_B7.al.toB bandC2_B7.mu.toB bandC2_B7.lam.toB
abbrev fn4a_B7 := checkReg4aLeaf bandC2_B7.al.toB bandC2_B7.mu.toB
abbrev fn4b_B7 := checkReg4bLeaf bandC2_B7.al.toB bandC2_B7.mu.toB bandC2_B7.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B8 : BandSpec :=
  { name := "B8"
    dLo  := ⟨260, 10000⟩
    dHi  := ⟨320, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9305, 10000⟩
    lam  := ⟨1000, 1000⟩ }

abbrev fn2_B8 := checkReg2Leaf bandC2_B8.al.toB bandC2_B8.mu.toB bandC2_B8.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B8.al.toB (B.sub B.one bandC2_B8.al.toB)))))
abbrev fn3a_B8 := checkReg3aSmoothLeaf bandC2_B8.al.toB bandC2_B8.mu.toB bandC2_B8.lam.toB
abbrev fn3c_B8 := checkReg3cLeaf bandC2_B8.al.toB bandC2_B8.mu.toB bandC2_B8.lam.toB
abbrev fn4a_B8 := checkReg4aLeaf bandC2_B8.al.toB bandC2_B8.mu.toB
abbrev fn4b_B8 := checkReg4bLeaf bandC2_B8.al.toB bandC2_B8.mu.toB bandC2_B8.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B9 : BandSpec :=
  { name := "B9"
    dLo  := ⟨320, 10000⟩
    dHi  := ⟨370, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9432, 10000⟩
    lam  := ⟨990, 1000⟩ }

abbrev fn2_B9 := checkReg2Leaf bandC2_B9.al.toB bandC2_B9.mu.toB bandC2_B9.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B9.al.toB (B.sub B.one bandC2_B9.al.toB)))))
abbrev fn3a_B9 := checkReg3aSmoothLeaf bandC2_B9.al.toB bandC2_B9.mu.toB bandC2_B9.lam.toB
abbrev fn3c_B9 := checkReg3cLeaf bandC2_B9.al.toB bandC2_B9.mu.toB bandC2_B9.lam.toB
abbrev fn4a_B9 := checkReg4aLeaf bandC2_B9.al.toB bandC2_B9.mu.toB
abbrev fn4b_B9 := checkReg4bLeaf bandC2_B9.al.toB bandC2_B9.mu.toB bandC2_B9.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B10 : BandSpec :=
  { name := "B10"
    dLo  := ⟨370, 10000⟩
    dHi  := ⟨420, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9528, 10000⟩
    lam  := ⟨975, 1000⟩ }

abbrev fn2_B10 := checkReg2Leaf bandC2_B10.al.toB bandC2_B10.mu.toB bandC2_B10.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B10.al.toB (B.sub B.one bandC2_B10.al.toB)))))
abbrev fn3a_B10 := checkReg3aSmoothLeaf bandC2_B10.al.toB bandC2_B10.mu.toB bandC2_B10.lam.toB
abbrev fn3c_B10 := checkReg3cLeaf bandC2_B10.al.toB bandC2_B10.mu.toB bandC2_B10.lam.toB
abbrev fn4a_B10 := checkReg4aLeaf bandC2_B10.al.toB bandC2_B10.mu.toB
abbrev fn4b_B10 := checkReg4bLeaf bandC2_B10.al.toB bandC2_B10.mu.toB bandC2_B10.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B11 : BandSpec :=
  { name := "B11"
    dLo  := ⟨420, 10000⟩
    dHi  := ⟨460, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9616, 10000⟩
    lam  := ⟨980, 1000⟩ }

abbrev fn2_B11 := checkReg2Leaf bandC2_B11.al.toB bandC2_B11.mu.toB bandC2_B11.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B11.al.toB (B.sub B.one bandC2_B11.al.toB)))))
abbrev fn3a_B11 := checkReg3aSmoothLeaf bandC2_B11.al.toB bandC2_B11.mu.toB bandC2_B11.lam.toB
abbrev fn3c_B11 := checkReg3cLeaf bandC2_B11.al.toB bandC2_B11.mu.toB bandC2_B11.lam.toB
abbrev fn4a_B11 := checkReg4aLeaf bandC2_B11.al.toB bandC2_B11.mu.toB
abbrev fn4b_B11 := checkReg4bLeaf bandC2_B11.al.toB bandC2_B11.mu.toB bandC2_B11.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B12 : BandSpec :=
  { name := "B12"
    dLo  := ⟨460, 10000⟩
    dHi  := ⟨485, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9682, 10000⟩
    lam  := ⟨985, 1000⟩ }

abbrev fn2_B12 := checkReg2Leaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B12.al.toB (B.sub B.one bandC2_B12.al.toB)))))
abbrev fn3a_B12 := checkReg3aSmoothLeaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB
abbrev fn3c_B12 := checkReg3cLeaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB
abbrev fn4a_B12 := checkReg4aLeaf bandC2_B12.al.toB bandC2_B12.mu.toB
abbrev fn4b_B12 := checkReg4bLeaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B13 : BandSpec :=
  { name := "B13"
    dLo  := ⟨485, 10000⟩
    dHi  := ⟨500, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9722, 10000⟩
    lam  := ⟨985, 1000⟩ }

abbrev fn2_B13 := checkReg2Leaf bandC2_B13.al.toB bandC2_B13.mu.toB bandC2_B13.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B13.al.toB (B.sub B.one bandC2_B13.al.toB)))))
abbrev fn3a_B13 := checkReg3aSmoothLeaf bandC2_B13.al.toB bandC2_B13.mu.toB bandC2_B13.lam.toB
abbrev fn3c_B13 := checkReg3cLeaf bandC2_B13.al.toB bandC2_B13.mu.toB bandC2_B13.lam.toB
abbrev fn4a_B13 := checkReg4aLeaf bandC2_B13.al.toB bandC2_B13.mu.toB
abbrev fn4b_B13 := checkReg4bLeaf bandC2_B13.al.toB bandC2_B13.mu.toB bandC2_B13.lam.toB

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Active coordinates, sections, and choice of a splitting coordinate ((M) Section 9.3, Lemma 9.4)

Properties of active coordinates (`IsActive`, `activeSet`) and coordinate sections (`secPlus`, `secMinus`),
together with (M) Lemma 9.4 (l. 2293-2310): every increasing Boolean function `f` of mean `m = E f` with at
least four active coordinates has an active coordinate `i` whose first-level Fourier coefficient `x = f̂({i})`
satisfies `0 < x ≤ b(m)`, and the sections `f₋, f₊` in coordinate `i` have means `m - x` and `m + x` and strictly
fewer active coordinates than `f`.

Paper reference: `refs/M/qstability_below_one_v6.txt` lines 2284-2310, 2441-2451, 2504.
-/

namespace QStab.Sec9

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Cap `b(m)` and domain `Ω` ((M) (9.8), l. 2290-2310) -/

/-- `b(m) ≤ 1 - |m|` for all `m` ((M) l. 2310). -/
theorem bcap_le_one_sub_abs (m : ℝ) : bcap m ≤ 1 - |m| :=
  min_le_right _ _

/-- If `|m| ≤ 1` and `0 ≤ x ≤ b(m)`, then `(m, x) ∈ Ω` and `m ± x ∈ [-1, 1]` ((M) l. 2310, 2347). -/
theorem inOmega_of_le_bcap {m x : ℝ} (hm : |m| ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ bcap m) :
    InOmega m x ∧ |m + x| ≤ 1 ∧ |m - x| ≤ 1 := by
  obtain ⟨hml, hmr⟩ := abs_le.mp hm
  have hb : x ≤ 1 - |m| := hx1.trans (bcap_le_one_sub_abs m)
  have hma : -m ≤ |m| ∧ m ≤ |m| := ⟨neg_le_abs m, le_abs_self m⟩
  refine ⟨⟨hml, hmr, hx0, hx1⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ## Sections and active coordinates ((M) Sec. 9.3, l. 2285-2297, and Sec. 9.5, l. 2441-2506) -/

omit [Fintype ι] in
/-- Sections of a Boolean function are Boolean. -/
theorem isBoolean_secPlus (i : ι) {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    IsBoolean (secPlus i f) :=
  fun x => hB (Function.update x i true)

omit [Fintype ι] in
/-- Sections of a Boolean function are Boolean. -/
theorem isBoolean_secMinus (i : ι) {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    IsBoolean (secMinus i f) :=
  fun x => hB (Function.update x i false)

omit [Fintype ι] in
/-- Sections of an increasing function are increasing ((M) l. 2443). -/
theorem monotone_secPlus (i : ι) {f : (ι → Bool) → ℝ} (hmono : Monotone f) :
    Monotone (secPlus i f) := by
  intro x y hxy
  apply hmono
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, hxy j]

omit [Fintype ι] in
/-- Sections of an increasing function are increasing ((M) l. 2443). -/
theorem monotone_secMinus (i : ι) {f : (ι → Bool) → ℝ} (hmono : Monotone f) :
    Monotone (secMinus i f) := by
  intro x y hxy
  apply hmono
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, hxy j]

omit [Fintype ι] in
/-- For increasing `f`, `f₋ ≤ f₊` pointwise ((M) l. 2443). -/
theorem secMinus_le_secPlus (i : ι) {f : (ι → Bool) → ℝ} (hmono : Monotone f) (x : ι → Bool) :
    secMinus i f x ≤ secPlus i f x := by
  apply hmono
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

omit [Fintype ι] in
/-- `s_i f = (f₊ + f₋) / 2`. -/
theorem secS_eq_secPlus_add_secMinus (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    secS i f x = (secPlus i f x + secMinus i f x) / 2 :=
  rfl

omit [Fintype ι] in
/-- `d_i f = (f₊ - f₋) / 2`. -/
theorem secD_eq_secPlus_sub_secMinus (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    secD i f x = (secPlus i f x - secMinus i f x) / 2 :=
  rfl

private lemma E_secD_eq_fc (i : ι) (f : (ι → Bool) → ℝ) :
    E (secD i f) = fc f {i} := by
  unfold fc
  rw [← Compression.E_secS i (fun x => f x * chi {i} x)]
  congr 1
  funext x
  simp only [secS, secD, chi_singleton, Function.update_self, sgn, if_true,
    Bool.false_eq_true, if_false]
  ring

/-- The section means `E f₋ = E f - f̂({i})` and `E f₊ = E f + f̂({i})` ((M) Lemma 9.4, l. 2295-2296, 2307-2308). -/
theorem E_secMinus_and_secPlus (i : ι) (f : (ι → Bool) → ℝ) :
    E (secMinus i f) = E f - fc f {i} ∧ E (secPlus i f) = E f + fc f {i} := by
  have hS := Compression.E_secS i f
  have hD := E_secD_eq_fc i f
  have hm : secMinus i f = fun x => secS i f x + (-1 : ℝ) * secD i f x := by
    funext x; unfold secS secD secMinus; ring
  have hp : secPlus i f = fun x => secS i f x + secD i f x := by
    funext x; unfold secS secD secPlus; ring
  refine ⟨?_, ?_⟩
  · rw [hm, E_add, E_smul, hS, hD]; ring
  · rw [hp, E_add, hS, hD]

/-- For increasing `f`, coordinate `i` is active iff `f̂({i}) > 0` ((M) Proof of Lemma 9.4, l. 2296-2297). -/
theorem isActive_iff_fc_pos {f : (ι → Bool) → ℝ} (hmono : Monotone f) (i : ι) :
    IsActive f i ↔ 0 < fc f {i} := by
  rw [← E_secD_eq_fc]
  have hnn : ∀ x, 0 ≤ secD i f x := fun x => by
    have := secMinus_le_secPlus i hmono x
    unfold secMinus secPlus at this
    unfold secD
    linarith
  constructor
  · rintro ⟨x₀, hx₀⟩
    have hlt : 0 < secD i f x₀ := by
      have hle := secMinus_le_secPlus i hmono x₀
      unfold secMinus secPlus at hle
      unfold secD
      have : f (Function.update x₀ i false) < f (Function.update x₀ i true) :=
        lt_of_le_of_ne hle hx₀.symm
      linarith
    calc (0 : ℝ) = E (fun _ : ι → Bool => 0) := (E_const 0).symm
      _ < E (secD i f) := E_lt_of_le_of_lt hnn x₀ hlt
  · intro hpos
    by_contra hna
    have hna' : ∀ x, f (Function.update x i true) = f (Function.update x i false) :=
      fun x => by_contra fun h => hna ⟨x, h⟩
    have hzero : secD i f = fun _ => 0 := by
      funext x; unfold secD; rw [hna' x, sub_self, zero_div]
    rw [hzero, E_const] at hpos
    exact lt_irrefl 0 hpos

private lemma activeSet_update_ssubset {f : (ι → Bool) → ℝ} {i : ι} (hi : i ∈ activeSet f)
    (b : Bool) : activeSet (fun x => f (Function.update x i b)) ⊂ activeSet f := by
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, hi, ?_⟩
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, IsActive, not_exists,
      not_not]
    intro x
    simp only [Function.update_idem]
  · intro j hj
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, IsActive] at hj ⊢
    rcases hj with ⟨x, hx⟩
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_idem] at hx
      exact absurd rfl hx
    · refine ⟨Function.update x i b, ?_⟩
      rwa [Function.update_comm hji, Function.update_comm hji] at hx

/-- If `i` is active for `f`, both sections `f₋` and `f₊` have strictly fewer active coordinates than `f`
((M) Proof of Prop. 9.6, l. 2504). -/
theorem card_activeSet_sec_lt {f : (ι → Bool) → ℝ} {i : ι} (hi : i ∈ activeSet f) :
    (activeSet (secMinus i f)).card < (activeSet f).card ∧
      (activeSet (secPlus i f)).card < (activeSet f).card :=
  ⟨Finset.card_lt_card (activeSet_update_ssubset hi false),
    Finset.card_lt_card (activeSet_update_ssubset hi true)⟩

/-! ## (M) Lemma 9.4: choice of a coordinate (l. 2293-2308) -/

private lemma fc_le_one_sub_abs (i : ι) {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    fc f {i} ≤ 1 - |E f| := by
  have ⟨hm, hp⟩ := E_secMinus_and_secPlus i f
  have h1 : (-1 : ℝ) ≤ E (secMinus i f) := by
    simpa [E_const] using E_mono (f := fun _ : ι → Bool => (-1 : ℝ)) (g := secMinus i f) fun x => by
      rcases isBoolean_secMinus i hB x with h | h <;> linarith
  have h2 : E (secPlus i f) ≤ 1 := by
    simpa [E_const] using E_mono (f := secPlus i f) (g := fun _ : ι → Bool => (1 : ℝ)) fun x => by
      rcases isBoolean_secPlus i hB x with h | h <;> linarith
  rcases le_total 0 (E f) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

private lemma E_Bool_split (i : ι) (g : Bool → (ι → Bool) → ℝ)
    (hg : ∀ b x v, g b (Function.update x i v) = g b x) :
    E (fun x => g (x i) x) = (E (g true) + E (g false)) / 2 := by
  rw [← Compression.E_secS i (fun x => g (x i) x)]
  have h : secS i (fun x => g (x i) x) =
      fun x => (1 / 2 : ℝ) * (g true x + g false x) := by
    funext x
    simp only [secS, Function.update_self, hg]
    ring
  rw [h, E_smul, E_add]
  ring

private lemma E_lift4 {i0 i1 i2 i3 : ι} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (Φ : Bool → Bool → Bool → Bool → ℝ) :
    E (fun x : ι → Bool => Φ (x i0) (x i1) (x i2) (x i3)) =
      (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, Φ b0 b1 b2 b3) / 16 := by
  rw [E_Bool_split i0 (fun b0 x => Φ b0 (x i1) (x i2) (x i3))
    (fun b0 x v => by simp [Function.update_of_ne h01.symm, Function.update_of_ne h02.symm,
      Function.update_of_ne h03.symm])]
  rw [E_Bool_split i1 (fun b1 x => Φ true b1 (x i2) (x i3))
    (fun b1 x v => by simp [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm])]
  rw [E_Bool_split i1 (fun b1 x => Φ false b1 (x i2) (x i3))
    (fun b1 x v => by simp [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm])]
  have h2 (b0 b1 : Bool) :
      E (fun x : ι → Bool => Φ b0 b1 (x i2) (x i3)) =
        ((Φ b0 b1 true true + Φ b0 b1 true false) / 2 +
          (Φ b0 b1 false true + Φ b0 b1 false false) / 2) / 2 := by
    rw [E_Bool_split i2 (fun b2 x => Φ b0 b1 b2 (x i3))
      (fun b2 x v => by simp [Function.update_of_ne h23.symm])]
    rw [E_Bool_split i3 (fun b3 _ => Φ b0 b1 true b3) (fun _ _ _ => rfl)]
    rw [E_Bool_split i3 (fun b3 _ => Φ b0 b1 false b3) (fun _ _ _ => rfl)]
    simp only [E_const]
  rw [h2, h2, h2, h2]
  simp only [Fintype.sum_bool]
  ring

private def Z4 (b0 b1 b2 b3 : Bool) : ℝ := sgn b0 + sgn b1 + sgn b2 + sgn b3

/-- (M) Lemma 9.4 (l. 2293-2295): if an increasing Boolean function `f` of mean `m = E f` has at least four
active coordinates, then one of them has first-level coefficient `0 < x = f̂({i}) ≤ b(m)`, and its sections
`f₋, f₊` have means `m - x` and `m + x`. -/
theorem exists_active_coord_le_bcap {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f)
    (hcard : 4 ≤ (activeSet f).card) :
    ∃ i ∈ activeSet f, 0 < fc f {i} ∧ fc f {i} ≤ bcap (E f) ∧
      E (secMinus i f) = E f - fc f {i} ∧ E (secPlus i f) = E f + fc f {i} := by
  have hne0 : (activeSet f).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (activeSet f) (fun i => fc f {i}) hne0
  set s1 := (activeSet f).erase i0
  have hc1 : 3 ≤ s1.card := by rw [Finset.card_erase_of_mem hi0]; omega
  obtain ⟨i1, hi1⟩ := Finset.card_pos.1 (by omega : 0 < s1.card)
  set s2 := s1.erase i1
  have hc2 : 2 ≤ s2.card := by rw [Finset.card_erase_of_mem hi1]; omega
  obtain ⟨i2, hi2⟩ := Finset.card_pos.1 (by omega : 0 < s2.card)
  set s3 := s2.erase i2
  have hc3 : 1 ≤ s3.card := by rw [Finset.card_erase_of_mem hi2]; omega
  obtain ⟨i3, hi3⟩ := Finset.card_pos.1 (by omega : 0 < s3.card)
  have ⟨h10, hi1_0⟩ := Finset.mem_erase.1 hi1
  have ⟨h21, hi2_1⟩ := Finset.mem_erase.1 hi2
  have ⟨h20, hi2_0⟩ := Finset.mem_erase.1 hi2_1
  have ⟨h32, hi3_2⟩ := Finset.mem_erase.1 hi3
  have ⟨h31, hi3_1⟩ := Finset.mem_erase.1 hi3_2
  have ⟨h30, hi3_0⟩ := Finset.mem_erase.1 hi3_1
  have hsum_ge : 4 * fc f {i0} ≤ E (fun x => f x * Z4 (x i0) (x i1) (x i2) (x i3)) := by
    have heq : (fun x => f x * Z4 (x i0) (x i1) (x i2) (x i3)) =
        fun x => (f x * chi {i0} x + f x * chi {i1} x) +
          (f x * chi {i2} x + f x * chi {i3} x) := by
      funext x
      simp only [Z4, chi_singleton]
      ring
    rw [heq, E_add, E_add, E_add]
    change 4 * fc f {i0} ≤ (fc f {i0} + fc f {i1}) + (fc f {i2} + fc f {i3})
    linarith [hmin i0 hi0, hmin i1 hi1_0, hmin i2 hi2_0, hmin i3 hi3_0]
  have hpt0 : ∀ x, f x * Z4 (x i0) (x i1) (x i2) (x i3) ≤ |Z4 (x i0) (x i1) (x i2) (x i3)| := by
    intro x
    rcases hB x with h | h <;> rw [h]
    · linarith [le_abs_self (Z4 (x i0) (x i1) (x i2) (x i3))]
    · linarith [neg_le_abs (Z4 (x i0) (x i1) (x i2) (x i3))]
  have hpt1 : ∀ x, f x * Z4 (x i0) (x i1) (x i2) (x i3) ≤
      2 * f x + |Z4 (x i0) (x i1) (x i2) (x i3) - 2| := by
    intro x
    rcases hB x with h | h <;> rw [h]
    · linarith [le_abs_self (Z4 (x i0) (x i1) (x i2) (x i3) - 2)]
    · linarith [neg_le_abs (Z4 (x i0) (x i1) (x i2) (x i3) - 2)]
  have hpt2 : ∀ x, f x * Z4 (x i0) (x i1) (x i2) (x i3) ≤
      (-2 : ℝ) * f x + |Z4 (x i0) (x i1) (x i2) (x i3) + 2| := by
    intro x
    rcases hB x with h | h <;> rw [h]
    · linarith [le_abs_self (Z4 (x i0) (x i1) (x i2) (x i3) + 2)]
    · linarith [neg_le_abs (Z4 (x i0) (x i1) (x i2) (x i3) + 2)]
  have hE0 : E (fun x : ι → Bool => |Z4 (x i0) (x i1) (x i2) (x i3)|) = 3 / 2 := by
    rw [E_lift4 h10.symm h20.symm h30.symm h21.symm h31.symm h32.symm
      (fun b0 b1 b2 b3 => |Z4 b0 b1 b2 b3|)]
    norm_num [Fintype.sum_bool, Z4, sgn]
  have hE1 : E (fun x : ι → Bool => |Z4 (x i0) (x i1) (x i2) (x i3) - 2|) = 9 / 4 := by
    rw [E_lift4 h10.symm h20.symm h30.symm h21.symm h31.symm h32.symm
      (fun b0 b1 b2 b3 => |Z4 b0 b1 b2 b3 - 2|)]
    norm_num [Fintype.sum_bool, Z4, sgn]
  have hE2 : E (fun x : ι → Bool => |Z4 (x i0) (x i1) (x i2) (x i3) + 2|) = 9 / 4 := by
    rw [E_lift4 h10.symm h20.symm h30.symm h21.symm h31.symm h32.symm
      (fun b0 b1 b2 b3 => |Z4 b0 b1 b2 b3 + 2|)]
    norm_num [Fintype.sum_bool, Z4, sgn]
  have hb0 : fc f {i0} ≤ 3 / 8 := by
    have := hsum_ge.trans (E_mono hpt0)
    linarith
  have hb1 : fc f {i0} ≤ 9 / 16 - |E f| / 2 := by
    have hm1 := hsum_ge.trans (E_mono hpt1)
    have hm2 := hsum_ge.trans (E_mono hpt2)
    rw [E_add, E_smul, hE1] at hm1
    rw [E_add, E_smul, hE2] at hm2
    rcases le_total 0 (E f) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have hi0_act : IsActive f i0 := by
    classical exact (Finset.mem_filter.1 hi0).2
  refine ⟨i0, hi0, (isActive_iff_fc_pos hmono i0).1 hi0_act, ?_, E_secMinus_and_secPlus i0 f⟩
  unfold bcap
  exact le_min (le_min hb0 hb1) (fc_le_one_sub_abs i0 hB)

end QStab.Sec9


