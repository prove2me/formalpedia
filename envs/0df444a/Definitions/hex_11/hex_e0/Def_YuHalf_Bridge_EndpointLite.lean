-- Prove2me | Definitions.hex_11.hex_e0.Def_YuHalf_Bridge_EndpointLite
-- name    : YuHalf_Bridge_EndpointLite
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T22:06:51.995748+00:00
-- url     : https://prove2.me/theorems/11e011f6-1f2d-5c3b-9aa0-d501c4c67ed8

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_a7.hex_9c.Def_YuHalf_SpecSanity
import Definitions.hex_cf.hex_06.Def_QStab_Stage1_Assembly
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Bridge.Endpoint`: Stage H0 (`|ρ| = 1`) and Full Reduction to `9/10 ≤ ρ < 1`

This file proves:
1. Definitional equalities connecting standalone `YuHalf.Spec` to `QStab.Spec` / `QStab` (all `rfl` on
   `Fin N → Bool`).
2. **Stage H0 (`yuHalfEndpointOne : YuHalf.Spec.YuHalfEndpointOne`)** with zero `sorry`: for every `N ≥ 0`,
   balanced bounded `f`, and `|ρ| = 1`, `0 ≤ deficit ρ f` and `deficit ρ f = 0 ↔ IsBoolean f`.
3. `nine_tenths_lt_R_old : (9 / 10 : ℝ) < QStab.Spec.R_old` (`0.90 < 0.9705814...`).
4. Complete, `sorry`-free reductions from the single positive-correlation Boolean contract
   `HighRhoBooleanPosContract` (`9/10 ≤ ρ < 1`) + `QStab.halfOrderOld_both` + `QStab.hull_ineq`/`hull_strict`
   to all 8 remaining headlines (`H1a–d` and `H2a–d`).
-/

namespace YuHalf.Bridge

open YuHalf.Spec

/-! ## Definitional Bridges `YuHalf.Spec` ↔ `QStab.Spec` -/

theorem expect_eq_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = QStab.Spec.expect f := rfl

theorem isBalanced_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ QStab.Spec.IsBalanced f := Iff.rfl

theorem isBoolean_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBoolean f ↔ QStab.IsBoolean f := Iff.rfl

theorem isBounded_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.Spec.IsBounded f := Iff.rfl

theorem isBounded_iff_qstab_internal {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.IsBounded f := Iff.rfl

theorem isDictator_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ QStab.Spec.IsDictator f := Iff.rfl

theorem noiseOp_eq_qstab {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    noiseOp ρ f = QStab.Spec.noiseOp ρ f := rfl

theorem D_eq_qstab (t : ℝ) : D t = QStab.Spec.D t := rfl

theorem deficit_eq_qstab {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    deficit ρ f = QStab.Spec.deficit ρ f := rfl

theorem isBounded_of_isBoolean {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBoolean f) :
    IsBounded f := by
  intro x
  rcases hf x with h | h <;> rw [h] <;> norm_num

/-- Sign symmetry of the half-order deficit: `deficit ρ f = deficit |ρ| f` for all `ρ ∈ ℝ`. -/
theorem deficit_abs {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    deficit ρ f = deficit |ρ| f := by
  rw [deficit, deficit, abs_abs, expect_eq_qstab, expect_eq_qstab,
    QStab.spec_expect_eq, QStab.spec_expect_eq]
  congr 1
  simp_rw [D_eq_qstab, noiseOp_eq_qstab, QStab.spec_noiseOp_eq]
  exact QStab.E_D_T_abs f ρ

/-! ## Stage H0: Endpoint Characterization (`|ρ| = 1`) -/

/-- At `ρ = 1`, `noiseOp 1 f = f`. -/
theorem noiseOp_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp 1 f x = f x := by
  unfold noiseOp noiseKernel
  rw [Finset.sum_eq_single x]
  · have hk1 : (∏ i : Fin N, if x i = x i then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 1 := by
      apply Finset.prod_eq_one
      intro i _; simp
    rw [hk1, one_mul]
  · intro y _ hyx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      apply hyx
      funext j
      exact (not_not.mp (not_exists.mp h j)).symm
    have hk0 : (∏ j : Fin N, if x j = y j then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
    rw [hk0, zero_mul]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- **Stage H0 (`YuHalfEndpointOne`):** At `|ρ| = 1`, every balanced bounded `f : {-1,1}^N → [-1,1]`
satisfies `0 ≤ deficit ρ f`, with `deficit ρ f = 0 ↔ IsBoolean f`. -/
theorem yuHalfEndpointOne : YuHalfEndpointOne := by
  intro N f ρ _hbal hbd hρ1
  rw [deficit_abs, hρ1]
  have hD1 : D |(1 : ℝ)| = 1 := by norm_num [D]
  have hcard : ∑ _x : Fin N → Bool, (1 : ℝ) = 2 ^ N := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hdef : deficit 1 f = (∑ x : Fin N → Bool, (D (f x) - 1)) / 2 ^ N := by
    unfold deficit expect
    rw [hD1]
    simp_rw [noiseOp_one, Finset.sum_sub_distrib, hcard]
    field_simp
  rw [hdef]
  have hpt_nn : ∀ x : Fin N → Bool, 0 ≤ D (f x) - 1 := fun x => by
    linarith [YuHalf.SpecSanity.one_le_D (f x)]
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => hpt_nn x) h2N.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left h2N.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hpt_nn x)]
  simp only [Finset.mem_univ, true_implies, sub_eq_zero]
  exact ⟨fun h x => (YuHalf.SpecSanity.D_eq_one_iff (hbd x)).mp (h x),
    fun h x => (YuHalf.SpecSanity.D_eq_one_iff (hbd x)).mpr (h x)⟩

/-! ## Overlap Inequality `9/10 < R_old` -/

/-- `9/10 = 0.90 < R_old ≈ 0.97058140`. -/
theorem nine_tenths_lt_R_old : (9 / 10 : ℝ) < QStab.Spec.R_old := by
  unfold QStab.Spec.R_old
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-! ## Core Positive-Correlation Boolean Contract (`9/10 ≤ ρ < 1`) and Headline Combinators -/

/-- Single core analytical contract proved by the Geometric-Mean / Cauchy–Schwarz duality modules:
for every `N ≥ 0`, balanced Boolean `f`, and `ρ ∈ [9/10, 1)`, `0 ≤ deficit ρ f`, and equality holds
only for dictators. -/
def HighRhoBooleanPosContract : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 9 / 10 ≤ ρ → ρ < 1 →
      0 ≤ deficit ρ f ∧ (deficit ρ f = 0 → IsDictator f)

/-- Reduction to **H1a (`YuHalfHighRhoBoolean`)**. -/
theorem highRhoBoolean_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfHighRhoBoolean := by
  intro N f ρ hbal hB h90 h1
  rcases h1.lt_or_eq with hlt | heq
  · rw [deficit_abs]
    exact (hGM N f |ρ| hbal hB h90 hlt).1
  · exact (yuHalfEndpointOne N f ρ hbal (isBounded_of_isBoolean hB) heq).1

/-- Reduction to **H1b (`YuHalfHighRhoBooleanEq`)**. -/
theorem highRhoBooleanEq_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfHighRhoBooleanEq := by
  intro N f ρ hbal hB h90 hlt
  refine ⟨fun hdef => ?_, fun hd => YuHalf.SpecSanity.deficit_dictator hd hlt.le⟩
  rw [deficit_abs] at hdef
  exact (hGM N f |ρ| hbal hB h90 hlt).2 hdef

/-- Reduction to **H1c (`YuHalfHighRhoBounded`)** via `QStab.hull_ineq`. -/
theorem highRhoBounded_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfHighRhoBounded := by
  have hBoolAll := highRhoBoolean_of_pos hGM
  intro N f ρ hbal hbd h90 h1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (YuHalf.SpecSanity.dim_zero_all_cases f hbal h1).1
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hbalE : QStab.E f = 0 := (QStab.spec_isBalanced_iff f).mp hbal
    have hBoolQ : ∀ g : (Fin N → Bool) → ℝ, QStab.IsBoolean g → QStab.E g = 0 →
        QStab.Spec.D |ρ| ≤ QStab.E (fun x => QStab.Spec.D (QStab.T ρ g x)) := by
      intro g hgB hgbal
      have hgbal' : IsBalanced g := (QStab.spec_isBalanced_iff g).mpr hgbal
      have h := hBoolAll N g ρ hgbal' hgB h90 h1
      rw [deficit_eq_qstab, QStab.Spec.deficit, QStab.spec_expect_eq] at h
      simp_rw [QStab.spec_noiseOp_eq] at h
      linarith
    have hhull := QStab.hull_ineq h1 hBoolQ hbd hbalE
    rw [deficit_eq_qstab, QStab.Spec.deficit, QStab.spec_expect_eq]
    simp_rw [QStab.spec_noiseOp_eq]
    linarith

/-- Reduction to **H1d (`YuHalfHighRhoBoundedEq`)** via `QStab.hull_strict`. -/
theorem highRhoBoundedEq_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfHighRhoBoundedEq := by
  have hBoolAll := highRhoBoolean_of_pos hGM
  have hBoolEq := highRhoBooleanEq_of_pos hGM
  intro N f ρ hbal hbd h90 hlt
  refine ⟨fun hdef => ?_, fun hd => YuHalf.SpecSanity.deficit_dictator hd hlt.le⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ((YuHalf.SpecSanity.dim_zero_all_cases f hbal hlt.le).2.2.1 (by linarith)).mp hdef
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    by_cases hfB : IsBoolean f
    · exact (hBoolEq N f ρ hbal hfB h90 hlt).mp hdef
    · have hbalE : QStab.E f = 0 := (QStab.spec_isBalanced_iff f).mp hbal
      have hρ0 : ρ ≠ 0 := by
        intro hr0; rw [hr0, abs_zero] at h90; norm_num at h90
      have hBoolQ : ∀ g : (Fin N → Bool) → ℝ, QStab.IsBoolean g → QStab.E g = 0 →
          QStab.Spec.D |ρ| ≤ QStab.E (fun x => QStab.Spec.D (QStab.T ρ g x)) := by
        intro g hgB hgbal
        have hgbal' : IsBalanced g := (QStab.spec_isBalanced_iff g).mpr hgbal
        have h := hBoolAll N g ρ hgbal' hgB h90 hlt.le
        rw [deficit_eq_qstab, QStab.Spec.deficit, QStab.spec_expect_eq] at h
        simp_rw [QStab.spec_noiseOp_eq] at h
        linarith
      have hstrict := QStab.hull_strict hlt.le hρ0 hBoolQ hbd hbalE hfB
      rw [deficit_eq_qstab, QStab.Spec.deficit, QStab.spec_expect_eq] at hdef
      simp_rw [QStab.spec_noiseOp_eq] at hdef
      linarith

/- The two full-range reductions (fullBounded_of_pos, fullBoolean_of_pos,
fullBoundedEq_of_pos, fullBooleanEq_of_pos) are omitted from this Lite variant:
they need QStab.halfOrderOld_both, whose upstream aggregator has a 255-module
import closure that does not fit the platform 300 s compilation cap. Every
other theorem of the upstream YuHalf/Bridge/Endpoint.lean is byte-identical. -/

end YuHalf.Bridge


