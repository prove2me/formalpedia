-- Prove2me | Definitions.hex_6d.hex_84.Def_YuQ9_Exterior_Claim1
-- name    : YuQ9_Exterior_Claim1
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T11:21:38.840942+00:00
-- url     : https://prove2.me/theorems/6d841cff-6b30-5ee3-a13e-dc476a5e7ad3
-- title:
--   YuQ9.Exterior.Claim1: clean re-lift of the upstream module, minimal header
-- statement:
--   Clean re-lift of the upstream module. The raw E-chain card for this module has a cumulative import closure that redeclares names the clean cards also declare, so it cannot sit in a closure next to them. This card carries the same declarations with a minimal header, so it can. The duplicate declaration is deliberate: the platform holds both, and no card imports both.

import Mathlib
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_a6.hex_7e.Def_YuQ9_Cert_Ball96ExtSound
import Definitions.hex_c4.hex_94.Def_YuQ9_Exterior_Claim1Eval
import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim1`: Structural Level-1 Cap & Low-`β` Envelope (Proposition 2.1)

Proves **Proposition 2.1 (Claim 1)** of `refs/yu_q9_end_to_end_proof.tex`:
For every balanced monotone Boolean function `g : (Fin N → Bool) → ℝ`:
1. Whenever `d(g) ≥ 1/32`, one has `β := max_i ĝ({i}) ≤ 15/16` and `W_1(g) ≤ 29/32`
   (and hence `v := W_1(g) - β² ≤ 29/32`).
2. On `β ∈ [0, 1/2]`, `W_1(g) ≤ W_{1,max}(β)` across all 10 rational intervals of Table 2:
   `[k/20, (k+1)/20]` → `table2CapNum k / 200` (`k = 0..9`).

To stay modular and unblocked on `YuQ9/Base97/Stein.lean` (Lemma 3.2(2)), the refined
Peano–Stein–Fejér Khintchine inequality is stated as the clean interface `Prop`
`PeanoSteinKhintchine`, which plugs in directly in one line once `Stein.lean` lands.
All numerical endpoint and Khintchine cap inequalities are certified via `decide +kernel`
in `YuQ9/Exterior/Claim1Eval.lean` over `YuQ9/Cert/Ball96Ext`.
-/

namespace YuQ9.Exterior

open Finset
open YuHalf.Cert
open YuQ9.Exterior.Claim1Eval

/-! ## 1. Definitions: Monotonicity, Dictator Distance, and `PeanoSteinKhintchine` -/

/-- A function on `{-1, 1}^N` is monotone if `x ≤ y` coordinatewise (`false ≤ true`) implies `g x ≤ g y`. -/
def IsMonotone {N : ℕ} (g : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x y : Fin N → Bool, (∀ i, x i ≤ y i) → g x ≤ g y

/-- Hamming distance `P(g ≠ σ x_i)` to the signed dictator `σ x_i` (`σ ∈ {-1, 1}`). -/
noncomputable def distToSignedDictator {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (σ : ℝ) : ℝ :=
  QStab.E (fun x => if g x = σ * QStab.sgn (x i) then 0 else 1)

/-- `d(g) ≥ c`: `g` is at distance at least `c` from every signed dictator `± x_i`. -/
def DistToDictatorsGe {N : ℕ} (g : (Fin N → Bool) → ℝ) (c : ℝ) : Prop :=
  ∀ (i : Fin N) (σ : ℝ), (σ = 1 ∨ σ = -1) → c ≤ distToSignedDictator g i σ

/-- **Refined Peano–Stein–Fejér Khintchine bound (Lemma 3.2(2))**:
For any normalized Rademacher sum `W(x) = ∑ i, u i * x_i` with `∑ i, u i ^ 2 = 1` and
`∀ i, |u i| ≤ δ < 1`,
`E|W| ≤ √(2 / π) · (1 + (1 / (2 √(1 - δ²)) - 1 / 8) · δ²)`. -/
def PeanoSteinKhintchine : Prop :=
  ∀ (N : ℕ) (u : Fin N → ℝ) (δ : ℝ),
    (∑ i, u i ^ 2) = 1 →
    (∀ i, |u i| ≤ δ) →
    δ < 1 →
    QStab.E (fun x => |QStab.radSum u x|) ≤
      Real.sqrt (2 / Real.pi) * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8) * δ ^ 2)

/-! ## 2. Coordinate-Fiber Averaging & Monotone Section Decomposition -/

/-- Averaging any function `F` on `Fin N → Bool` along coordinate `i₀` via reflection in `{i₀}`. -/
theorem E_eq_avg_update {N : ℕ} (i₀ : Fin N) (F : (Fin N → Bool) → ℝ) :
    QStab.E F =
      QStab.E (fun x => (F (Function.update x i₀ true) + F (Function.update x i₀ false)) / 2) := by
  let m : Fin N → Bool := fun j => decide (j = i₀)
  have hflip : QStab.E (fun x => F (QStab.reflectMask m x)) = QStab.E F :=
    QStab.E_comp_reflectMask m F
  have havg : QStab.E F = QStab.E (fun x => (F x + F (QStab.reflectMask m x)) / 2) := by
    rw [← QStab.HC.E_half_add, hflip]; ring
  rw [havg]
  congr 1
  funext x
  have hrm : QStab.reflectMask m x = Function.update x i₀ (!(x i₀)) := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [QStab.reflectMask, m]
    · simp [QStab.reflectMask, m, hj]
  rw [hrm]
  cases hx : x i₀
  · have h1 : Function.update x i₀ false = x := by
      funext j; by_cases hj : j = i₀ <;> simp [hj, hx]
    simp [h1, add_comm]
  · have h1 : Function.update x i₀ true = x := by
      funext j; by_cases hj : j = i₀ <;> simp [hj, hx]
    simp [h1]

/-- For every `i₀`, `ĝ({i₀}) = E[secD i₀ g]`. -/
theorem fc_singleton_eq_E_secD {N : ℕ} (g : (Fin N → Bool) → ℝ) (i₀ : Fin N) :
    QStab.fc g {i₀} = QStab.E (QStab.secD i₀ g) := by
  unfold QStab.fc
  rw [E_eq_avg_update i₀]
  congr 1; funext x
  simp [QStab.chi_singleton, QStab.secD, QStab.sgn]
  ring

/-- For monotone `g`, every level-1 Fourier coefficient is nonnegative: `0 ≤ ĝ({i})`. -/
theorem fc_singleton_nonneg_of_isMonotone {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hmono : IsMonotone g) (i : Fin N) : 0 ≤ QStab.fc g {i} := by
  rw [fc_singleton_eq_E_secD]
  refine QStab.HC.E_nonneg_of fun x => ?_
  unfold QStab.secD
  have hle : g (Function.update x i false) ≤ g (Function.update x i true) := by
    refine hmono _ _ fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  linarith

/-- For Boolean `g` and `σ ∈ {-1, 1}`, `P(g ≠ σ x_i) = (1 - σ ĝ({i})) / 2`. -/
theorem distToSignedDictator_eq {N : ℕ} {g : (Fin N → Bool) → ℝ} (hB : QStab.IsBoolean g)
    (i : Fin N) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    distToSignedDictator g i σ = (1 - σ * QStab.fc g {i}) / 2 := by
  unfold distToSignedDictator QStab.fc
  have hpt : (fun x : Fin N → Bool => if g x = σ * QStab.sgn (x i) then (0 : ℝ) else 1) =
      fun x => (1 : ℝ) / 2 + (-(σ / 2)) * (g x * QStab.chi {i} x) := by
    funext x
    rw [QStab.chi_singleton]
    rcases hB x with hg | hg <;> rcases QStab.sgn_eq_or (x i) with hs | hs <;>
      rcases hσ with rfl | rfl <;> rw [hg, hs] <;> norm_num
  rw [hpt, QStab.E_add, QStab.E_const, QStab.E_smul]
  ring

/-- For monotone Boolean `g`, `d(g) ≥ 1/32 ↔ ∀ i, ĝ({i}) ≤ 15/16`. -/
theorem distToDictatorsGe_iff_fc_le {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : QStab.IsBoolean g) (hmono : IsMonotone g) :
    DistToDictatorsGe g (1 / 32) ↔ ∀ i : Fin N, QStab.fc g {i} ≤ 15 / 16 := by
  constructor
  · intro hd i
    have h1 := hd i 1 (Or.inl rfl)
    rw [distToSignedDictator_eq hB i (Or.inl rfl)] at h1
    linarith
  · intro hle i σ hσ
    rw [distToSignedDictator_eq hB i hσ]
    have hnn := fc_singleton_nonneg_of_isMonotone hmono i
    have hfi := hle i
    rcases hσ with rfl | rfl <;> linarith

/-- Section decomposition properties for monotone Boolean `g` along any coordinate `i₀ : Fin N`. -/
theorem monotone_section_props {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : QStab.IsBoolean g) (hmono : IsMonotone g) (i₀ : Fin N) :
    let c := QStab.secS i₀ g
    let d := QStab.secD i₀ g
    let β := QStab.fc g {i₀}
    let a : Fin N → ℝ := fun j => if j = i₀ then 0 else QStab.fc g {j}
    let Y := QStab.radSum a
    let v := QStab.W1 g - β ^ 2
    (∀ x, c x = -1 ∨ c x = 0 ∨ c x = 1) ∧
    (∀ x, d x = 0 ∨ d x = 1) ∧
    (∀ x, c x ^ 2 + d x = 1) ∧
    QStab.E (fun x => c x ^ 2) = 1 - β ∧
    QStab.pow_sum a 2 = v ∧
    QStab.E (fun x => Y x ^ 2) = v ∧
    QStab.E (fun x => c x * Y x) = v ∧
    β + v ≤ 1 ∧
    v ≤ Real.sqrt (3 * (1 - β) ^ 3) := by
  intro c d β a Y v
  have hle_pt : ∀ x, g (Function.update x i₀ false) ≤ g (Function.update x i₀ true) := fun x =>
    hmono _ _ fun j => by
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]
  have hc_vals : ∀ x, c x = -1 ∨ c x = 0 ∨ c x = 1 := by
    intro x
    have hl := hle_pt x
    rcases hB (Function.update x i₀ true) with ht | ht <;>
      rcases hB (Function.update x i₀ false) with hf | hf <;>
      unfold c QStab.secS <;> rw [ht, hf] at hl ⊢ <;> first | linarith | norm_num
  have hd_vals : ∀ x, d x = 0 ∨ d x = 1 := by
    intro x
    have hl := hle_pt x
    rcases hB (Function.update x i₀ true) with ht | ht <;>
      rcases hB (Function.update x i₀ false) with hf | hf <;>
      unfold d QStab.secD <;> rw [ht, hf] at hl ⊢ <;> first | linarith | norm_num
  have hcd : ∀ x, c x ^ 2 + d x = 1 := by
    intro x
    have hl := hle_pt x
    rcases hB (Function.update x i₀ true) with ht | ht <;>
      rcases hB (Function.update x i₀ false) with hf | hf <;>
      unfold c d QStab.secS QStab.secD <;> rw [ht, hf] at hl ⊢ <;> linarith
  have hEd : QStab.E d = β := (fc_singleton_eq_E_secD g i₀).symm
  have hEc2 : QStab.E (fun x => c x ^ 2) = 1 - β := by
    have h1 : (fun x => c x ^ 2) = fun x => (1 : ℝ) + (-1) * d x := by
      funext x; linarith [hcd x]
    rw [h1, QStab.E_add, QStab.E_const, QStab.E_smul, hEd]; ring
  have hpow : QStab.pow_sum a 2 = v := by
    unfold QStab.pow_sum v QStab.W1 β
    have hsum := Finset.add_sum_erase Finset.univ (fun j : Fin N => QStab.fc g {j} ^ 2) (Finset.mem_univ i₀)
    have ha_sum : ∑ j : Fin N, a j ^ 2 = ∑ j ∈ Finset.univ.erase i₀, QStab.fc g {j} ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j : Fin N => a j ^ 2) (Finset.mem_univ i₀)]
      simp only [a, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      refine Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [ha_sum]; linarith
  have hEY2 : QStab.E (fun x => Y x ^ 2) = v := by
    rw [QStab.E_radSum_pow_two, hpow]
  have hEcY : QStab.E (fun x => c x * Y x) = v := by
    have h1 : (fun x => c x * Y x) = fun x => ∑ j : Fin N, a j * (c x * QStab.sgn (x j)) := by
      funext x; unfold Y QStab.radSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, QStab.E_sum]
    have hterm : ∀ j : Fin N, QStab.E (fun x => a j * (c x * QStab.sgn (x j))) = a j ^ 2 := by
      intro j
      rw [QStab.E_smul]
      by_cases hj : j = i₀
      · subst hj; simp [a]
      · have hcj : QStab.E (fun x => c x * QStab.sgn (x j)) = QStab.fc g {j} := by
          unfold QStab.fc
          rw [E_eq_avg_update i₀ (fun x => g x * QStab.chi {j} x)]
          congr 1; funext x
          simp only [QStab.chi_singleton, Function.update_of_ne hj, c, QStab.secS]
          ring
        rw [hcj]; simp [a, hj, sq]
    simp_rw [hterm]
    exact hpow
  have hbudget : β + v ≤ 1 := by
    have hnn : 0 ≤ QStab.E (fun x => (c x - Y x) ^ 2) := QStab.HC.E_nonneg_of fun _ => sq_nonneg _
    have hexp : QStab.E (fun x => (c x - Y x) ^ 2) =
        QStab.E (fun x => c x ^ 2) + (-2) * QStab.E (fun x => c x * Y x) + QStab.E (fun x => Y x ^ 2) := by
      rw [show (fun x => (c x - Y x) ^ 2) =
        fun x => c x ^ 2 + (-2) * (c x * Y x) + Y x ^ 2 from funext fun x => by ring,
        QStab.E_add, QStab.E_add, QStab.E_smul]
    rw [hexp, hEc2, hEcY, hEY2] at hnn
    linarith
  have hholder : v ≤ Real.sqrt (3 * (1 - β) ^ 3) := by
    have hv_nn : 0 ≤ v := by rw [← hEY2]; exact QStab.HC.E_nonneg_of fun _ => sq_nonneg _
    -- Double Cauchy–Schwarz using `c x ^ 3 = c x` and `c x ^ 4 = c x ^ 2` (since `c x ∈ {-1, 0, 1}`):
    have hc3 : ∀ x, c x * (c x ^ 2 * Y x) = c x * Y x := fun x => by
      rcases hc_vals x with h | h | h <;> rw [h] <;> ring
    have hc4 : ∀ x, (c x ^ 2 * Y x) ^ 2 = c x ^ 2 * Y x ^ 2 := fun x => by
      rcases hc_vals x with h | h | h <;> rw [h] <;> ring
    have hc4' : ∀ x, (c x ^ 2) ^ 2 = c x ^ 2 := fun x => by
      rcases hc_vals x with h | h | h <;> rw [h] <;> ring
    have hcs1 : v ^ 2 ≤ (1 - β) * QStab.E (fun x => c x ^ 2 * Y x ^ 2) := by
      have h := QStab.HC.E_mul_sq_le c (fun x => c x ^ 2 * Y x)
      simp_rw [hc3, hc4] at h
      rwa [hEcY, hEc2] at h
    have hcs2 : QStab.E (fun x => c x ^ 2 * Y x ^ 2) ^ 2 ≤ (1 - β) * QStab.E (fun x => Y x ^ 4) := by
      have h := QStab.HC.E_mul_sq_le (fun x => c x ^ 2) (fun x => Y x ^ 2)
      simp_rw [hc4'] at h
      have hY4 : (fun x => (Y x ^ 2) ^ 2) = fun x => Y x ^ 4 := funext fun x => by ring
      rw [hEc2, hY4] at h
      exact h
    have hY4_le : QStab.E (fun x => Y x ^ 4) ≤ 3 * v ^ 2 := by
      rw [QStab.E_radSum_pow_four, hpow]
      have hps4 : 0 ≤ QStab.pow_sum a 4 :=
        Finset.sum_nonneg fun j _ => by positivity
      linarith
    have h1mb : 0 ≤ 1 - β := by linarith [hbudget, hv_nn]
    have hEc2Y2 : 0 ≤ QStab.E (fun x => c x ^ 2 * Y x ^ 2) :=
      QStab.HC.E_nonneg_of fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hv4 : v ^ 4 ≤ 3 * (1 - β) ^ 3 * v ^ 2 := by
      calc v ^ 4 = (v ^ 2) ^ 2 := by ring
        _ ≤ ((1 - β) * QStab.E (fun x => c x ^ 2 * Y x ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg v) hcs1 2
        _ = (1 - β) ^ 2 * QStab.E (fun x => c x ^ 2 * Y x ^ 2) ^ 2 := by ring
        _ ≤ (1 - β) ^ 2 * ((1 - β) * QStab.E (fun x => Y x ^ 4)) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ ≤ (1 - β) ^ 2 * ((1 - β) * (3 * v ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY4_le h1mb) (sq_nonneg _)
        _ = 3 * (1 - β) ^ 3 * v ^ 2 := by ring
    have hv2 : v ^ 2 ≤ 3 * (1 - β) ^ 3 := by
      rcases hv_nn.eq_or_lt with hv0 | hv_pos
      · rw [← hv0, zero_pow (by norm_num)]; positivity
      · nlinarith [sq_pos_of_pos hv_pos]
    exact Real.le_sqrt_of_sq_le hv2
  exact ⟨hc_vals, hd_vals, hcd, hEc2, hpow, hEY2, hEcY, hbudget, hholder⟩

/-! ## 3. High-`β` Regime (`β ∈ [1/2, 15/16]`): Convexity + Kernel Endpoint Certification -/

private theorem Bmem_psiBall {bB : B} {b : ℝ} (hb : Bmem bB b) :
    Bmem (psiBall bB) (b ^ 2 + Real.sqrt (3 * (1 - b) ^ 3)) := by
  unfold psiBall
  exact Bmem_add (Bmem_sq hb) (Bmem_sqrt (Bmem_mul Bmem_three (Bmem_powNat (Bmem_sub Bmem_one hb) 3)))

theorem psi_endpoints_lt :
    (1 / 2 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 1 / 2) ^ 3) < 29 / 32 ∧
    (15 / 16 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 15 / 16) ^ 3) < 29 / 32 := by
  have hok := checkHighBeta_ok
  unfold checkHighBeta at hok
  obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hok
  have ht : Bmem (B.ofRat 29 32) ((29 : ℝ) / 32) := by simpa using Bmem_ofRat 29 32
  have hb2 : Bmem (B.ofRat 15 16) ((15 : ℝ) / 16) := by simpa using Bmem_ofRat 15 16
  exact ⟨B.lt_sound h1 (Bmem_psiBall Bmem_half) ht, B.lt_sound h2 (Bmem_psiBall hb2) ht⟩

theorem psi_lt_2932_on_Icc {β : ℝ} (hlo : 1 / 2 ≤ β) (hhi : β ≤ 15 / 16) :
    β ^ 2 + Real.sqrt (3 * (1 - β) ^ 3) < 29 / 32 := by
  have heq : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (15 / 16),
      x ^ 2 + Real.sqrt (3 * (1 - x) ^ 3) = x ^ 2 + Real.sqrt 3 * (1 - x) ^ ((3 : ℝ) / 2) := by
    intro x hx
    have h1mx : 0 ≤ 1 - x := by linarith [hx.2]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - x) 3, ← Real.rpow_mul h1mx]
    norm_num
  have hconv_sq : ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) (15 / 16)) (fun x : ℝ => x ^ 2) :=
    (convexOn_pow 2).subset (fun x hx => show (0 : ℝ) ≤ x by linarith [hx.1]) (convex_Icc _ _)
  have hconv_rpow : ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) (15 / 16))
      (fun x : ℝ => (1 - x) ^ ((3 : ℝ) / 2)) := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    have h1y : 0 ≤ 1 - y := by linarith [hy.2]
    have haff : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
      linear_combination -(hab)
    simpa only [smul_eq_mul, haff] using
      (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).2 h1x h1y ha hb hab
  have hconv : ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) (15 / 16))
      (fun x : ℝ => x ^ 2 + Real.sqrt 3 * (1 - x) ^ ((3 : ℝ) / 2)) :=
    hconv_sq.add (hconv_rpow.smul (Real.sqrt_nonneg 3))
  set t : ℝ := (β - 1 / 2) / (15 / 16 - 1 / 2)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by norm_num)
  have ht1 : t ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
  have hcomb : (1 - t) * (1 / 2 : ℝ) + t * (15 / 16 : ℝ) = β := by
    simp only [t]; field_simp; ring
  have hcv := hconv.2 (⟨le_rfl, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc _ _)
    (⟨by norm_num, le_rfl⟩ : (15 / 16 : ℝ) ∈ Set.Icc _ _) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hcv
  rw [heq β ⟨hlo, hhi⟩]
  rw [← heq (1 / 2) ⟨le_rfl, by norm_num⟩, ← heq (15 / 16) ⟨by norm_num, le_rfl⟩] at hcv
  obtain ⟨hp1, hp2⟩ := psi_endpoints_lt
  have hcomb_lt : (1 - t) * ((1 / 2 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 1 / 2) ^ 3)) +
      t * ((15 / 16 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 15 / 16) ^ 3)) < 29 / 32 := by
    have h1 : (1 - t) * ((1 / 2 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 1 / 2) ^ 3)) ≤ (1 - t) * (29 / 32) :=
      mul_le_mul_of_nonneg_left hp1.le (by linarith)
    have h2 : t * ((15 / 16 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 15 / 16) ^ 3)) ≤ t * (29 / 32) :=
      mul_le_mul_of_nonneg_left hp2.le ht0
    rcases lt_or_eq_of_le ht0 with ht_pos | ht_zero
    · have h2' : t * ((15 / 16 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 15 / 16) ^ 3)) < t * (29 / 32) :=
        mul_lt_mul_of_pos_left hp2 ht_pos
      linarith
    · rw [← ht_zero]; linarith
  linarith

/-- High-`β` structural cap: if `g` is monotone Boolean and `max_i ĝ({i}) ∈ [1/2, 15/16]`,
then `W_1(g) < 29/32`. -/
theorem claim1_high_beta {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : QStab.IsBoolean g) (hmono : IsMonotone g)
    {i₀ : Fin N} (hlo : 1 / 2 ≤ QStab.fc g {i₀}) (hhi : QStab.fc g {i₀} ≤ 15 / 16) :
    QStab.W1 g < 29 / 32 := by
  have hsec := monotone_section_props hB hmono i₀
  have hv_le : QStab.W1 g - QStab.fc g {i₀} ^ 2 ≤ Real.sqrt (3 * (1 - QStab.fc g {i₀}) ^ 3) :=
    hsec.2.2.2.2.2.2.2.2
  have hpsi := psi_lt_2932_on_Icc hlo hhi
  linarith

/-! ## 4. Low-`β` Regime (`β ∈ [0, 1/2]`): Peano–Stein–Fejér + Kernel Certification -/

theorem checkW1Cap_sound {bNum bDen wNum wDen : ℕ}
    (hok : checkW1Cap bNum bDen wNum wDen = true) :
    let bHi : ℝ := (bNum : ℝ) / (bDen : ℝ)
    let wCap : ℝ := (wNum : ℝ) / (wDen : ℝ)
    let d2 : ℝ := bHi ^ 2 / wCap
    0 < 1 - d2 ∧
    Real.sqrt (2 / Real.pi) * (1 + (1 / (2 * Real.sqrt (1 - d2)) - 1 / 8) * d2) < Real.sqrt wCap := by
  intro bHi wCap d2
  unfold checkW1Cap at hok
  obtain ⟨hpos, hlt⟩ := band_eq_true_iff.mp hok
  have hbh : Bmem (B.ofRat (Int.ofNat bNum) bDen) bHi := by
    simpa [bHi] using Bmem_ofRat (Int.ofNat bNum) bDen
  have hwc : Bmem (B.ofRat (Int.ofNat wNum) wDen) wCap := by
    simpa [wCap] using Bmem_ofRat (Int.ofNat wNum) wDen
  have hd2 : Bmem (B.div (B.sq (B.ofRat (Int.ofNat bNum) bDen)) (B.ofRat (Int.ofNat wNum) wDen)) d2 :=
    Bmem_div (Bmem_sq hbh) hwc
  have h1md2 : Bmem (B.sub B.one (B.div (B.sq (B.ofRat (Int.ofNat bNum) bDen)) (B.ofRat (Int.ofNat wNum) wDen)))
      (1 - d2) := Bmem_sub Bmem_one hd2
  have h2sqrt : Bmem (B.scalePow2 (B.sqrt (B.sub B.one (B.div (B.sq (B.ofRat (Int.ofNat bNum) bDen))
      (B.ofRat (Int.ofNat wNum) wDen)))) 1) (2 * Real.sqrt (1 - d2)) := by
    have := Bmem_scalePow2 (Bmem_sqrt h1md2) 1
    have he : Real.sqrt (1 - d2) * (2 : ℝ) ^ (1 : Int) = 2 * Real.sqrt (1 - d2) := by norm_num; ring
    rwa [he] at this
  have hcoeff : Bmem (B.sub (B.inv (B.scalePow2 (B.sqrt (B.sub B.one (B.div (B.sq (B.ofRat (Int.ofNat bNum) bDen))
      (B.ofRat (Int.ofNat wNum) wDen)))) 1)) (B.ofRat 1 8)) (1 / (2 * Real.sqrt (1 - d2)) - 1 / 8) := by
    rw [one_div]
    exact Bmem_sub (Bmem_inv h2sqrt) (by simpa using Bmem_ofRat 1 8)
  have hrhs := Bmem_mul Bmem_sqrt2DivPiBall (Bmem_add Bmem_one (Bmem_mul hcoeff hd2))
  have hlhs := Bmem_sqrt hwc
  exact ⟨B.pos_sound hpos h1md2, B.lt_sound hlt hrhs hlhs⟩

/-- General low-`β` cap: if `checkW1Cap bNum bDen wNum wDen = true`, then every Boolean `g`
with `∀ i, |ĝ({i})| ≤ bNum / bDen` satisfies `W_1(g) < wNum / wDen`. -/
theorem claim1_w1_lt_of_checkW1Cap (hPSK : PeanoSteinKhintchine)
    {bNum bDen wNum wDen : ℕ} (hbDen : 0 < bDen) (hwNum : 0 < wNum) (hwDen : 0 < wDen)
    (hok : checkW1Cap bNum bDen wNum wDen = true)
    {N : ℕ} {g : (Fin N → Bool) → ℝ} (hB : QStab.IsBoolean g)
    (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ (bNum : ℝ) / (bDen : ℝ)) :
    QStab.W1 g < (wNum : ℝ) / (wDen : ℝ) := by
  by_contra hge
  push Not at hge
  set bHi : ℝ := (bNum : ℝ) / (bDen : ℝ)
  set wCap : ℝ := (wNum : ℝ) / (wDen : ℝ)
  have hwCap_pos : 0 < wCap := by positivity
  have hW1_pos : 0 < QStab.W1 g := lt_of_lt_of_le hwCap_pos hge
  have hsqW1_pos : 0 < Real.sqrt (QStab.W1 g) := Real.sqrt_pos.mpr hW1_pos
  have hsqCap_pos : 0 < Real.sqrt wCap := Real.sqrt_pos.mpr hwCap_pos
  obtain ⟨h1md2, hcap_lt⟩ := checkW1Cap_sound hok
  change 0 < 1 - bHi ^ 2 / wCap at h1md2
  change Real.sqrt (2 / Real.pi) *
      (1 + (1 / (2 * Real.sqrt (1 - bHi ^ 2 / wCap)) - 1 / 8) * (bHi ^ 2 / wCap)) <
      Real.sqrt wCap at hcap_lt
  set δ : ℝ := bHi / Real.sqrt wCap
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ2_eq : δ ^ 2 = bHi ^ 2 / wCap := by
    simp only [δ, div_pow, Real.sq_sqrt hwCap_pos.le]
  have hδ_lt1 : δ < 1 := by
    have hδ2_lt1 : δ ^ 2 < 1 := by rw [hδ2_eq]; linarith
    by_contra h
    push Not at h
    have : (1 : ℝ) ≤ δ ^ 2 := by nlinarith only [h]
    linarith
  let u : Fin N → ℝ := fun i => QStab.fc g {i} / Real.sqrt (QStab.W1 g)
  have hu_norm : ∑ i : Fin N, u i ^ 2 = 1 := by
    have : ∑ i : Fin N, u i ^ 2 = (∑ i : Fin N, QStab.fc g {i} ^ 2) / Real.sqrt (QStab.W1 g) ^ 2 := by
      simp only [u, div_pow, ← Finset.sum_div]
    rw [this, Real.sq_sqrt hW1_pos.le]
    exact div_self hW1_pos.ne'
  have hu_le : ∀ i : Fin N, |u i| ≤ δ := by
    intro i
    simp only [u, abs_div, abs_of_pos hsqW1_pos, δ]
    calc |QStab.fc g {i}| / Real.sqrt (QStab.W1 g)
        ≤ bHi / Real.sqrt (QStab.W1 g) := div_le_div_of_nonneg_right (hfc i) hsqW1_pos.le
      _ ≤ bHi / Real.sqrt wCap := div_le_div_of_nonneg_left (by positivity) hsqCap_pos (Real.sqrt_le_sqrt hge)
  -- `W_1(g) = E[g · L] ≤ E[|L|] = √W_1(g) · E[|W|]`, hence `√W_1(g) ≤ E[|W|]`:
  have hEL : QStab.W1 g = QStab.E (fun x => g x * QStab.radSum (fun i => QStab.fc g {i}) x) := by
    have h1 : (fun x => g x * QStab.radSum (fun i => QStab.fc g {i}) x) =
        fun x => ∑ i : Fin N, QStab.fc g {i} * (g x * QStab.chi {i} x) := by
      funext x; unfold QStab.radSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [QStab.chi_singleton]; ring
    rw [h1, QStab.E_sum]
    unfold QStab.W1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QStab.E_smul]; unfold QStab.fc; ring
  have hEL_le : QStab.W1 g ≤ Real.sqrt (QStab.W1 g) * QStab.E (fun x => |QStab.radSum u x|) := by
    conv_lhs => rw [hEL]
    rw [← QStab.E_smul]
    refine QStab.E_mono fun x => ?_
    have hrad : QStab.radSum (fun i => QStab.fc g {i}) x =
        Real.sqrt (QStab.W1 g) * QStab.radSum u x := by
      unfold QStab.radSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [u]; field_simp [hsqW1_pos.ne']
    have habs_g : |g x| = 1 := by rcases hB x with h | h <;> rw [h] <;> norm_num
    calc g x * QStab.radSum (fun i => QStab.fc g {i}) x
        ≤ |g x * QStab.radSum (fun i => QStab.fc g {i}) x| := le_abs_self _
      _ = |g x| * |Real.sqrt (QStab.W1 g) * QStab.radSum u x| := by rw [abs_mul, hrad]
      _ = Real.sqrt (QStab.W1 g) * |QStab.radSum u x| := by
          rw [habs_g, one_mul, abs_mul, abs_of_pos hsqW1_pos]
  have hsq_le_EW : Real.sqrt (QStab.W1 g) ≤ QStab.E (fun x => |QStab.radSum u x|) := by
    have hmul : Real.sqrt (QStab.W1 g) * Real.sqrt (QStab.W1 g) ≤
        Real.sqrt (QStab.W1 g) * QStab.E (fun x => |QStab.radSum u x|) := by
      rwa [Real.mul_self_sqrt hW1_pos.le]
    exact le_of_mul_le_mul_left hmul hsqW1_pos
  have hpsk := hPSK N u δ hu_norm hu_le hδ_lt1
  rw [hδ2_eq] at hpsk
  have hsq_cap : Real.sqrt wCap ≤ Real.sqrt (QStab.W1 g) := Real.sqrt_le_sqrt hge
  linarith

/-- Overall low-`β` cap: if `∀ i, |ĝ({i})| ≤ 1/2`, then `W_1(g) < 29/32`. -/
theorem claim1_low_beta (hPSK : PeanoSteinKhintchine)
    {N : ℕ} {g : (Fin N → Bool) → ℝ} (hB : QStab.IsBoolean g)
    (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ 1 / 2) :
    QStab.W1 g < 29 / 32 := by
  have h := claim1_w1_lt_of_checkW1Cap hPSK (by decide : 0 < 2) (by decide : 0 < 29)
    (by decide : 0 < 32) checkLowBeta2932_ok hB (by simpa using hfc)
  simpa using h

/-- **Proposition 2.1(2) (Table 2, 10-piece rational low-`β` upper envelope)**:
For every `k : Fin 10`, if `∀ i, |ĝ({i})| ≤ (k + 1) / 20`, then `W_1(g) < table2CapNum k / 200`. -/
theorem claim1_table2_envelope (hPSK : PeanoSteinKhintchine)
    {N : ℕ} {g : (Fin N → Bool) → ℝ} (hB : QStab.IsBoolean g)
    (k : Fin 10) (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ ((k.val + 1 : ℕ) : ℝ) / 20) :
    QStab.W1 g < (table2CapNum k : ℝ) / 200 := by
  have hwpos : 0 < table2CapNum k := by fin_cases k <;> decide
  have h := claim1_w1_lt_of_checkW1Cap hPSK (by decide : 0 < 20) hwpos (by decide : 0 < 200)
    (checkTable2_ok k) hB (by simpa using hfc)
  simpa using h

/-! ## 5. Main Proposition 2.1 (Claim 1) -/

/-- **Proposition 2.1(1) (Structural Cap)**:
For every monotone Boolean `g : (Fin N → Bool) → ℝ` with `d(g) ≥ 1/32`:
`∀ i, ĝ({i}) ≤ 15/16` AND `W_1(g) ≤ 29/32` (in fact `< 29/32`). -/
theorem claim1_structural_cap (hPSK : PeanoSteinKhintchine)
    {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : QStab.IsBoolean g) (hmono : IsMonotone g)
    (hd : DistToDictatorsGe g (1 / 32)) :
    (∀ i : Fin N, QStab.fc g {i} ≤ 15 / 16) ∧ QStab.W1 g ≤ 29 / 32 := by
  have hle15 : ∀ i : Fin N, QStab.fc g {i} ≤ 15 / 16 :=
    (distToDictatorsGe_iff_fc_le hB hmono).mp hd
  refine ⟨hle15, ?_⟩
  by_cases hhigh : ∃ i₀ : Fin N, (1 / 2 : ℝ) ≤ QStab.fc g {i₀}
  · obtain ⟨i₀, hi₀⟩ := hhigh
    exact (claim1_high_beta hB hmono hi₀ (hle15 i₀)).le
  · push Not at hhigh
    have hlow : ∀ i : Fin N, |QStab.fc g {i}| ≤ 1 / 2 := fun i => by
      rw [abs_of_nonneg (fc_singleton_nonneg_of_isMonotone hmono i)]
      exact (hhigh i).le
    exact (claim1_low_beta hPSK hB hlow).le

end YuQ9.Exterior


