-- Prove2me | Definitions.hex_6d.hex_1f.Def_XQ9H_E805aR
-- name    : XQ9H_E805aR
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T18:47:35.528512+00:00
-- url     : https://prove2.me/theorems/6d1fdc3e-dffe-59cf-966a-706e4778b0f8

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_1e.hex_7d.Def_YuQ9_E798
import Definitions.hex_55.hex_d2.Def_XQ9H_E804R
import Definitions.hex_58.hex_4f.Def_YuHalf_C2003
import Definitions.hex_9a.hex_20.Def_YuHalf_C2006
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Bridge.Defs`: Bridges to `YuHalf` and `QStab`, `IsMonotone`, and `q = 1/2` / `L^2` Lifts

Provides:
1. Zero-overhead definitional equalities between `YuQ9.Spec` and `YuHalf.Spec` / `QStab.Spec` / `QStab`.
2. `IsMonotone` on the Boolean cube `Fin N → Bool`.
3. Basic properties of `expect`, `noiseOp`, sign-reflection symmetry, and dictator values for even
   potentials.
4. Direct lifts of the already-verified `q = 1/2` theorem (`YuHalf.yuHalfFullBoolean`,
   `YuHalf.yuHalfFullBooleanEq`, `YuHalf.yuHalfFullBounded`, `YuHalf.yuHalfFullBoundedEq`) into
   `YuQ9.Spec.Sq (1 / 2)` statements.
5. Strict `|T_ρ f(x)| < 1`, `W_1(f) < 1`, and `E[(T_ρ f)^2] < ρ^2` for balanced Boolean non-dictators
   at `0 < ρ < 1`.
-/

namespace YuQ9.Bridge

open YuQ9.Spec
open YuQ9.SpecSanity

/-! ## Monotonicity on the Boolean Cube -/

/-- `f` is monotone on the Boolean cube `{-1, 1}^N` (with `false < true`, corresponding to `-1 < +1`). -/
def IsMonotone {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  Monotone f

/-! ## Zero-Overhead Bridges `YuQ9.Spec` ↔ `YuHalf.Spec` -/

theorem expect_eq_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = YuHalf.Spec.expect f := rfl

theorem isBalanced_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ YuHalf.Spec.IsBalanced f := Iff.rfl

theorem isBoolean_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBoolean f ↔ YuHalf.Spec.IsBoolean f := Iff.rfl

theorem isBounded_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ YuHalf.Spec.IsBounded f := Iff.rfl

theorem isDictator_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ YuHalf.Spec.IsDictator f := Iff.rfl

theorem noiseKernel_eq_yuhalf {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y = YuHalf.Spec.noiseKernel ρ x y := rfl

theorem noiseOp_eq_yuhalf {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    noiseOp ρ f = YuHalf.Spec.noiseOp ρ f := rfl

/-! ## Zero-Overhead Bridges `YuQ9.Spec` ↔ `QStab.Spec` / `QStab` -/

theorem expect_eq_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = QStab.Spec.expect f := rfl

theorem isBalanced_iff_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ QStab.Spec.IsBalanced f := Iff.rfl

theorem isBounded_iff_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.Spec.IsBounded f := Iff.rfl

theorem isDictator_iff_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ QStab.Spec.IsDictator f := Iff.rfl

theorem noiseKernel_eq_qstab_spec {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y = QStab.Spec.noiseKernel ρ x y := rfl

theorem noiseOp_eq_qstab_spec {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    noiseOp ρ f = QStab.Spec.noiseOp ρ f := rfl

theorem expect_eq_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = QStab.E f :=
  QStab.spec_expect_eq f

theorem isBalanced_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ QStab.E f = 0 :=
  QStab.spec_isBalanced_iff f

theorem isBoolean_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBoolean f ↔ QStab.IsBoolean f := Iff.rfl

theorem isBounded_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.IsBounded f := Iff.rfl

theorem isDictator_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ QStab.IsDictator f :=
  QStab.spec_isDictator_iff f

theorem noiseOp_eq_qstab {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ f x = QStab.T ρ f x := rfl

/-! ## Basic Properties of `expect` and `noiseOp` -/

theorem isBounded_of_isBoolean {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBoolean f) :
    IsBounded f := by
  intro x
  rcases hf x with h | h <;> rw [h] <;> norm_num

theorem abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (Fin N → Bool) → ℝ}
    (hf : IsBounded f) (x : Fin N → Bool) : |noiseOp ρ f x| ≤ 1 :=
  QStab.abs_T_le_one hρ hf x

theorem expect_const {N : ℕ} (c : ℝ) : expect (fun _ : Fin N → Bool => c) = c := by
  rw [expect_eq_qstab, QStab.E_const]

theorem expect_add {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  rw [expect_eq_qstab, expect_eq_qstab, expect_eq_qstab, QStab.E_add]

theorem expect_smul {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  rw [expect_eq_qstab, expect_eq_qstab, QStab.E_smul]

theorem expect_sub {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  have h : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := by funext x; ring
  rw [h, expect_add, expect_smul]
  ring

theorem expect_neg {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect (fun x => -f x) = -expect f := by
  have h : (fun x => -f x) = fun x => (-1 : ℝ) * f x := by funext x; ring
  rw [h, expect_smul]; ring

theorem expect_mono {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    expect f ≤ expect g := by
  rw [expect_eq_qstab, expect_eq_qstab]
  exact QStab.E_mono h

theorem expect_lt_of_le_of_lt {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x ≤ g x)
    (x₀ : Fin N → Bool) (h₀ : f x₀ < g x₀) : expect f < expect g := by
  rw [expect_eq_qstab, expect_eq_qstab]
  exact QStab.E_lt_of_le_of_lt h x₀ h₀

/-- `(T_{-ρ} f)(x) = (T_ρ f)(-x)`. -/
theorem noiseOp_neg_rho {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ f (fun i => !x i) :=
  QStab.T_neg ρ f x

/-- Sign-reflection invariance: `E[Ψ(T_{-ρ} f)] = E[Ψ(T_ρ f)]` for any `Ψ : ℝ → ℝ`. -/
theorem expect_noiseOp_neg_rho {N : ℕ} (Ψ : ℝ → ℝ) (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => Ψ (noiseOp (-ρ) f x)) = expect (fun x => Ψ (noiseOp ρ f x)) := by
  rw [expect_eq_qstab, expect_eq_qstab]
  simp_rw [noiseOp_neg_rho]
  exact QStab.E_comp_not (fun x => Ψ (noiseOp ρ f x))

/-- Sign-reflection invariance with `|ρ|`: `E[Ψ(T_ρ f)] = E[Ψ(T_{|ρ|} f)]` for any `Ψ : ℝ → ℝ`. -/
theorem expect_noiseOp_abs_rho {N : ℕ} (Ψ : ℝ → ℝ) (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => Ψ (noiseOp ρ f x)) = expect (fun x => Ψ (noiseOp |ρ| f x)) := by
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, expect_noiseOp_neg_rho]

/-- Any dictator attains `E[Ψ(T_ρ f)] = Ψ(|ρ|)` for every even potential `Ψ` and every `ρ : ℝ`. -/
theorem expect_noiseOp_dictator {N : ℕ} {Ψ : ℝ → ℝ} (heven : ∀ t, Ψ (-t) = Ψ t)
    {f : (Fin N → Bool) → ℝ} (hf : IsDictator f) (ρ : ℝ) :
    expect (fun x => Ψ (noiseOp ρ f x)) = Ψ |ρ| := by
  have hfQ : QStab.IsDictator f := (isDictator_iff_qstab f).mp hf
  have hΨabs : Ψ |ρ| = Ψ ρ := by
    rcases le_or_gt 0 ρ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, heven]
  rw [hΨabs, expect_eq_qstab]
  obtain ⟨i, hi | hi⟩ := hfQ
  · have hfeq : f = fun y => QStab.sgn (y i) := funext hi
    rw [hfeq]
    have hpt : ∀ x, Ψ (noiseOp ρ (fun y => QStab.sgn (y i)) x) = Ψ ρ := by
      intro x
      rw [noiseOp_eq_qstab, QStab.T_sgn]
      cases x i <;> simp [QStab.sgn, heven]
    simp_rw [hpt]
    exact QStab.E_const (Ψ ρ)
  · have hfeq : f = fun y => (-1 : ℝ) * QStab.sgn (y i) := by
      funext y; rw [hi y]; ring
    rw [hfeq]
    have hpt : ∀ x, Ψ (noiseOp ρ (fun y => (-1 : ℝ) * QStab.sgn (y i)) x) = Ψ ρ := by
      intro x
      rw [noiseOp_eq_qstab, QStab.T_smul, QStab.T_sgn]
      cases x i <;> simp [QStab.sgn, heven]
    simp_rw [hpt]
    exact QStab.E_const (Ψ ρ)

/-! ## Strict Interior Bounds and Strict `L^2` Contraction for Balanced Boolean Non-Dictators -/

/-- Any balanced Boolean function takes both `+1` and `-1`. -/
theorem exists_pos_neg_of_balanced_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) :
    (∃ y₁, f y₁ = 1) ∧ (∃ y₂, f y₂ = -1) := by
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hcard : ∑ _x : Fin N → Bool, (1 : ℝ) = 2 ^ N := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∀ y, f y = -1 := fun y => (hB y).resolve_left (hno y)
    have hsum : ∑ y, f y = -(2 : ℝ) ^ N := by
      simp_rw [hall, Finset.sum_neg_distrib, hcard]
    rw [IsBalanced] at hbal
    linarith
  · by_contra hno
    push Not at hno
    have hall : ∀ y, f y = 1 := fun y => (hB y).resolve_right (hno y)
    have hsum : ∑ y, f y = (2 : ℝ) ^ N := by
      simp_rw [hall, hcard]
    rw [IsBalanced] at hbal
    linarith

/-- For any balanced Boolean `f` and `|ρ| < 1`, `|(T_ρ f)(x)| < 1` strictly at every `x`. -/
theorem abs_noiseOp_lt_one_of_balanced_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hρ : |ρ| < 1) (x : Fin N → Bool) :
    |noiseOp ρ f x| < 1 := by
  obtain ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := exists_pos_neg_of_balanced_boolean hbal hB
  have hρ' := abs_lt.mp hρ
  have hK : ∀ y : Fin N → Bool, 0 < noiseKernel ρ x y := by
    intro y
    unfold noiseKernel
    apply Finset.prod_pos
    intro i _
    split_ifs <;> linarith
  have hsumK : ∑ y, noiseKernel ρ x y = 1 := sum_noiseKernel ρ x
  have hbd : IsBounded f := isBounded_of_isBoolean hB
  rw [abs_lt]
  constructor
  · have hpos : 0 < 1 + noiseOp ρ f x := by
      rw [← hsumK, noiseOp, ← Finset.sum_add_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₁, Finset.mem_univ _, ?_⟩
      · have hfy := (abs_le.mp (hbd y)).1
        have : noiseKernel ρ x y + noiseKernel ρ x y * f y = noiseKernel ρ x y * (1 + f y) := by ring
        rw [this]
        exact mul_nonneg (hK y).le (by linarith)
      · rw [hy₁]; linarith [hK y₁]
    linarith
  · have hpos : 0 < 1 - noiseOp ρ f x := by
      rw [← hsumK, noiseOp, ← Finset.sum_sub_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₂, Finset.mem_univ _, ?_⟩
      · have hfy := (abs_le.mp (hbd y)).2
        have : noiseKernel ρ x y - noiseKernel ρ x y * f y = noiseKernel ρ x y * (1 - f y) := by ring
        rw [this]
        exact mul_nonneg (hK y).le (by linarith)
      · rw [hy₂]; linarith [hK y₂]
    linarith

/-- Level-1 Fourier weight `W_1(f) < 1` strictly for every balanced Boolean non-dictator `f`. -/
theorem W1_lt_one_of_not_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f) :
    QStab.W1 f < 1 := by
  have hparseval : ∑ S : Finset (Fin N), QStab.fc f S ^ 2 = 1 :=
    QStab.sum_fc_sq_of_isBoolean hB
  have hfc0 : QStab.fc f ∅ = 0 := by
    rw [QStab.fc_empty, ← isBalanced_iff_qstab]
    exact hbal
  have hW1_eq : QStab.W1 f = ∑ S ∈ (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N))),
      QStab.fc f S ^ 2 := by
    unfold QStab.W1
    symm
    refine Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)
  have hW1_le : QStab.W1 f ≤ 1 := by
    rw [hW1_eq, ← hparseval]
    exact Finset.sum_le_univ_sum_of_nonneg (fun S => sq_nonneg _)
  refine lt_of_le_of_ne hW1_le ?_
  intro hW1_one
  -- All Fourier coefficients with `|S| ≠ 1` must vanish.
  have hzero_nondeg1 : ∀ S : Finset (Fin N), S.card ≠ 1 → QStab.fc f S = 0 := by
    set singletons : Finset (Finset (Fin N)) :=
      (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N)))
    have hrest : ∑ S ∈ Finset.univ \ singletons, QStab.fc f S ^ 2 = 0 := by
      have hsplit := Finset.sum_sdiff (s₁ := singletons) (s₂ := Finset.univ)
        (f := fun S => QStab.fc f S ^ 2) (Finset.subset_univ _)
      rw [← hW1_eq, hW1_one, hparseval] at hsplit
      linarith
    intro S hScard
    have hSnot : S ∉ singletons := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
      exact hScard (Finset.card_singleton i)
    have hsq0 : QStab.fc f S ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => sq_nonneg _)).mp hrest S
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ S, hSnot⟩)
    exact sq_eq_zero_iff.mp hsq0
  -- Hence `f(x) = ∑ i, a_i * sgn (x i)`.
  have hlin : ∀ x : Fin N → Bool, f x = ∑ i : Fin N, QStab.fc f {i} * QStab.sgn (x i) := by
    intro x
    rw [QStab.fourier_expansion f x]
    set singletons : Finset (Finset (Fin N)) :=
      (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N)))
    have hsub : ∑ S : Finset (Fin N), QStab.fc f S * QStab.chi S x =
        ∑ S ∈ singletons, QStab.fc f S * QStab.chi S x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro S _ hSnot
      have hcard : S.card ≠ 1 := by
        intro hc
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
        exact hSnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      rw [hzero_nondeg1 S hcard, zero_mul]
    rw [hsub, Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QStab.chi_singleton]
  -- Evaluate at `x* i = decide (0 ≤ fc f {i})` to get `∑ |a_i| = 1`.
  let xstar : Fin N → Bool := fun i => decide (0 ≤ QStab.fc f {i})
  have hfxstar : f xstar = ∑ i : Fin N, |QStab.fc f {i}| := by
    rw [hlin xstar]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [xstar, QStab.sgn]
    by_cases hi : 0 ≤ QStab.fc f {i}
    · simp [hi, abs_of_nonneg hi]
    · simp [hi, abs_of_neg (lt_of_not_ge hi)]
  have hsum_abs_nn : 0 ≤ ∑ i : Fin N, |QStab.fc f {i}| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsum_abs_one : ∑ i : Fin N, |QStab.fc f {i}| = 1 := by
    rcases hB xstar with h1 | h1
    · linarith
    · linarith
  -- Compare `∑ |a_i| = 1` with `∑ |a_i|^2 = 1`: `∑ |a_i| (1 - |a_i|) = 0`.
  have hsum_sq_one : ∑ i : Fin N, |QStab.fc f {i}| ^ 2 = 1 := by
    unfold QStab.W1 at hW1_one
    simpa only [sq_abs] using hW1_one
  have hterm_nn : ∀ i : Fin N, 0 ≤ |QStab.fc f {i}| * (1 - |QStab.fc f {i}|) := by
    intro i
    have hle1 : |QStab.fc f {i}| ≤ 1 := by
      rw [← hsum_abs_one]
      exact Finset.single_le_sum (f := fun j : Fin N => |QStab.fc f {j}|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hle1)
  have hprod_sum0 : ∑ i : Fin N, |QStab.fc f {i}| * (1 - |QStab.fc f {i}|) = 0 := by
    have hrew : ∀ i : Fin N, |QStab.fc f {i}| * (1 - |QStab.fc f {i}|) =
        |QStab.fc f {i}| - |QStab.fc f {i}| ^ 2 := fun i => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, hsum_abs_one, hsum_sq_one, sub_self]
  have hzero_or_one : ∀ i : Fin N, |QStab.fc f {i}| = 0 ∨ |QStab.fc f {i}| = 1 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)).mp hprod_sum0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  -- Some `i₀` must have `|a_{i₀}| = 1`, and all other `j ≠ i₀` must have `a_j = 0`.
  have hex : ∃ i₀ : Fin N, |QStab.fc f {i₀}| = 1 := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ i : Fin N, |QStab.fc f {i}| = 0 := fun i => (hzero_or_one i).resolve_right (hall i)
    simp [hall0] at hsum_abs_one
  obtain ⟨i₀, hi₀⟩ := hex
  have hother0 : ∀ j : Fin N, j ≠ i₀ → QStab.fc f {j} = 0 := by
    intro j hj
    have hsum_er : ∑ k ∈ Finset.univ.erase i₀, |QStab.fc f {k}| = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin N => |QStab.fc f {k}|) (Finset.mem_univ i₀)
      linarith
    have habs0 : |QStab.fc f {j}| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg _)).mp hsum_er j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact abs_eq_zero.mp habs0
  have hfdict : QStab.IsDictator f := by
    refine ⟨i₀, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hi₀ with h1 | hm1
    · left
      intro x
      rw [hlin x, Finset.sum_eq_single i₀]
      · rw [h1, one_mul]
      · intro j _ hji; rw [hother0 j hji, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    · right
      intro x
      rw [hlin x, Finset.sum_eq_single i₀]
      · rw [hm1]; ring
      · intro j _ hji; rw [hother0 j hji, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  exact hnd ((isDictator_iff_qstab f).mpr hfdict)

/-- Strict `L^2` contraction: for every balanced Boolean non-dictator `f` and `0 < ρ < 1`,
`E[(T_ρ f)^2] < ρ^2`. -/
theorem expect_noiseOp_sq_lt_sq_of_not_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    expect (fun x => noiseOp ρ f x ^ 2) < ρ ^ 2 := by
  have hparseval_T : expect (fun x => noiseOp ρ f x ^ 2) =
      ∑ S : Finset (Fin N), (ρ ^ S.card) ^ 2 * QStab.fc f S ^ 2 := by
    rw [expect_eq_qstab]
    have hsq : (fun x => noiseOp ρ f x ^ 2) = fun x => QStab.T ρ f x * QStab.T ρ f x := by
      funext x; rw [noiseOp_eq_qstab, sq]
    rw [hsq, QStab.plancherel]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [QStab.fc_T]; ring
  have hparseval_f : ∑ S : Finset (Fin N), QStab.fc f S ^ 2 = 1 :=
    QStab.sum_fc_sq_of_isBoolean hB
  have hfc0 : QStab.fc f ∅ = 0 := by
    rw [QStab.fc_empty, ← isBalanced_iff_qstab]
    exact hbal
  have hW1_lt : QStab.W1 f < 1 := W1_lt_one_of_not_dictator hbal hB hnd
  -- There exists some `S₀` with `S₀.card ≥ 2` and `fc f S₀ ≠ 0`.
  set singletons : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N)))
  have hW1_eq : QStab.W1 f = ∑ S ∈ singletons, QStab.fc f S ^ 2 := by
    unfold QStab.W1
    symm
    refine Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)
  have hex_high : ∃ S₀ : Finset (Fin N), 2 ≤ S₀.card ∧ QStab.fc f S₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ S : Finset (Fin N), QStab.fc f S ^ 2 = ∑ S ∈ singletons, QStab.fc f S ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro S _ hSnot
      rcases Nat.lt_or_ge S.card 2 with hlt | hge
      · interval_cases hc : S.card
        · rw [Finset.card_eq_zero.mp hc, hfc0]; norm_num
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
          exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hSnot
      · rw [hall S hge]; norm_num
    rw [hparseval_f, ← hW1_eq] at hsum_eq
    linarith
  obtain ⟨S₀, hS₀_card, hS₀_ne⟩ := hex_high
  rw [hparseval_T]
  calc ∑ S : Finset (Fin N), (ρ ^ S.card) ^ 2 * QStab.fc f S ^ 2
      < ∑ S : Finset (Fin N), ρ ^ 2 * QStab.fc f S ^ 2 := by
        refine Finset.sum_lt_sum (fun S _ => ?_) ⟨S₀, Finset.mem_univ _, ?_⟩
        · rcases Nat.eq_zero_or_pos S.card with hc | hc
          · rw [Finset.card_eq_zero.mp hc, hfc0]; norm_num
          · have hpow : ρ ^ S.card ≤ ρ := by
              calc ρ ^ S.card ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0.le hρ1.le hc
                _ = ρ := pow_one ρ
            have hpow2 : (ρ ^ S.card) ^ 2 ≤ ρ ^ 2 :=
              pow_le_pow_left₀ (pow_nonneg hρ0.le _) hpow 2
            exact mul_le_mul_of_nonneg_right hpow2 (sq_nonneg _)
        · have hpow : ρ ^ S₀.card < ρ := by
            calc ρ ^ S₀.card ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0.le hρ1.le hS₀_card
              _ < ρ ^ 1 := pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 (by norm_num)
              _ = ρ := pow_one ρ
          have hpow2 : (ρ ^ S₀.card) ^ 2 < ρ ^ 2 := by
            have hnn : 0 ≤ ρ ^ S₀.card := pow_nonneg hρ0.le _
            nlinarith
          exact mul_lt_mul_of_pos_right hpow2 (sq_pos_of_ne_zero hS₀_ne)
    _ = ρ ^ 2 * ∑ S : Finset (Fin N), QStab.fc f S ^ 2 := by rw [← Finset.mul_sum]
    _ = ρ ^ 2 := by rw [hparseval_f, mul_one]

/-- In particular, for any balanced Boolean non-dictator `f` and `0 < ρ < 1`,
`|T_ρ f|` cannot equal `ρ` everywhere. -/
theorem exists_abs_noiseOp_ne_rho {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ x : Fin N → Bool, |noiseOp ρ f x| ≠ ρ := by
  by_contra hall
  push Not at hall
  have hsq : expect (fun x => noiseOp ρ f x ^ 2) = ρ ^ 2 := by
    have hpt : ∀ x, noiseOp ρ f x ^ 2 = ρ ^ 2 := fun x => by
      rw [← sq_abs, hall x]
    simp_rw [hpt]
    exact expect_const (ρ ^ 2)
  linarith [expect_noiseOp_sq_lt_sq_of_not_dictator hbal hB hnd hρ0 hρ1]

end YuQ9.Bridge
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Ell.Defs`: Abstract 2-Point Subsolution Predicate, Lorenz Functionals, and Elliptic-Cone Spec

Formalizes the core definitions and structural properties of Section 6.1 and Section 6.3 of
`refs/yu_q9_end_to_end_proof.tex`:

1. `twoPtOp r Φ a b h k`: the 2-point difference operator `Δ_r Φ(a, b; h, k)`.
2. `TwoPointValid r Φ`: boundary conditions on `∂([0, 1]²)` + global 2-point inequality
   `Δ_r Φ ≥ 0` on `[0, 1]⁴` (Proposition 6.1).
3. Direct structural consequences of `TwoPointValid` (via a self-contained Bernstein–Doetsch proof
   on `[0, 1]`): coordinatewise convexity, coordinatewise monotonicity, and `Φ(a, b) ≤ a * b`.
4. `SupermodularOn01`, `SeparatelyConvexOn01`, `CoordMonotoneOn01`, `CoordOneLipschitzOn01`,
   and anchor-correlation monotonicity (`TwoPointValid.of_supermodular_le`: `r' ∈ [0, r]` transfers
   `TwoPointValid r Φ → TwoPointValid r' Φ` for supermodular `Φ`).
5. Lorenz upper functionals `U_Phi`, `U_b1`, branch functional `lorenzBranchG` / `U_branch`,
   monotonicity of `μ ↦ U_Phi Φ τ μ`, and exact decoupling of `U_b1` into two 1D branches.
6. Closed-form elliptic-cone parameter structure `EllSpec` and correlation profile `ellRho`.
-/

namespace YuQ9.Ell

open Set Filter
open scoped Topology

/-! ## 1. 2-Point Difference Operator and `TwoPointValid` Predicate -/

/-- The 2-point difference operator `Δ_r Φ(a, b; h, k)` of Proposition 6.1 (Eq. `eq:2pt_ineq`):
`((1 + r) / 4) * (Φ(a + h, b + k) + Φ(a - h, b - k)) + ((1 - r) / 4) * (Φ(a + h, b - k) + Φ(a - h, b + k)) - Φ(a, b)`. -/
noncomputable def twoPtOp (r : ℝ) (Φ : ℝ → ℝ → ℝ) (a b h k : ℝ) : ℝ :=
  ((1 + r) / 4) * (Φ (a + h) (b + k) + Φ (a - h) (b - k)) +
  ((1 - r) / 4) * (Φ (a + h) (b - k) + Φ (a - h) (b + k)) -
  Φ a b

lemma twoPtOp_neg_steps (r : ℝ) (Φ : ℝ → ℝ → ℝ) (a b h k : ℝ) :
    twoPtOp r Φ a b (-h) (-k) = twoPtOp r Φ a b h k := by
  unfold twoPtOp
  have h1 : a + -h = a - h := by ring
  have h2 : a - -h = a + h := by ring
  have h3 : b + -k = b - k := by ring
  have h4 : b - -k = b + k := by ring
  rw [h1, h2, h3, h4]
  ring

lemma twoPtOp_zero_k (r : ℝ) (Φ : ℝ → ℝ → ℝ) (a b h : ℝ) :
    twoPtOp r Φ a b h 0 = (Φ (a + h) b + Φ (a - h) b) / 2 - Φ a b := by
  unfold twoPtOp
  simp only [add_zero, sub_zero]
  ring

lemma twoPtOp_zero_h (r : ℝ) (Φ : ℝ → ℝ → ℝ) (a b k : ℝ) :
    twoPtOp r Φ a b 0 k = (Φ a (b + k) + Φ a (b - k)) / 2 - Φ a b := by
  unfold twoPtOp
  simp only [add_zero, sub_zero]
  ring

/-- Abstract 2-point subsolution predicate (Proposition 6.1 of `yu_q9_end_to_end_proof.tex`):
`Φ : [0, 1]² → [0, 1]` satisfies the four edge boundary conditions and the global 2-point
inequality `Δ_r Φ(a, b; h, k) ≥ 0` whenever `a ± h, b ± k ∈ [0, 1]`. -/
structure TwoPointValid (r : ℝ) (Φ : ℝ → ℝ → ℝ) : Prop where
  mem_Icc : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, Φ a b ∈ Icc (0 : ℝ) 1
  zero_left : ∀ b ∈ Icc (0 : ℝ) 1, Φ 0 b = 0
  zero_right : ∀ a ∈ Icc (0 : ℝ) 1, Φ a 0 = 0
  one_left : ∀ b ∈ Icc (0 : ℝ) 1, Φ 1 b = b
  one_right : ∀ a ∈ Icc (0 : ℝ) 1, Φ a 1 = a
  twoPt_nonneg : ∀ a b h k : ℝ,
    a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
    b + k ∈ Icc (0 : ℝ) 1 → b - k ∈ Icc (0 : ℝ) 1 →
    0 ≤ twoPtOp r Φ a b h k

/-! ## 2. Self-Contained Bernstein–Doetsch Convexity on `[0, 1]` -/

section MidpointToConvex

private lemma dyadic_convex_of_midpoint {f : ℝ → ℝ}
    (hmid : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ∀ (n k : ℕ), k ≤ 2 ^ n →
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        f ((1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * y) ≤
          (1 - (k : ℝ) / (2 : ℝ) ^ n) * f x + ((k : ℝ) / (2 : ℝ) ^ n) * f y := by
  intro n
  induction n with
  | zero =>
    intro k hk x _ y _
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> simp
  | succ m ih =>
    intro k hk x hx y hy
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2succ : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    by_cases heven : Even k
    · obtain ⟨j, rfl⟩ := heven
      have hj : j ≤ 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      have hrat : ((j + j : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = (j : ℝ) / (2 : ℝ) ^ m := by
        push_cast; rw [h2succ]; field_simp [h2pos.ne']; ring
      rw [hrat]
      exact ih j hj x hx y hy
    · obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp heven
      have hj1 : j ≤ 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      have hj2 : j + 1 ≤ 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      set t1 : ℝ := (j : ℝ) / (2 : ℝ) ^ m
      set t2 : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
      set z1 : ℝ := (1 - t1) * x + t1 * y
      set z2 : ℝ := (1 - t2) * x + t2 * y
      have ht1_0 : 0 ≤ t1 := by positivity
      have ht1_1 : t1 ≤ 1 := by
        rw [div_le_one h2pos]; exact_mod_cast hj1
      have ht2_0 : 0 ≤ t2 := by positivity
      have ht2_1 : t2 ≤ 1 := by
        rw [div_le_one h2pos]; exact_mod_cast hj2
      have hz1 : z1 ∈ Icc (0 : ℝ) 1 := by
        constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
      have hz2 : z2 ∈ Icc (0 : ℝ) 1 := by
        constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
      have hrat : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = (t1 + t2) / 2 := by
        dsimp [t1, t2]; push_cast; rw [h2succ]; field_simp [h2pos.ne']; ring
      have hmid_pt : (1 - (t1 + t2) / 2) * x + ((t1 + t2) / 2) * y = (z1 + z2) / 2 := by
        dsimp [z1, z2]; ring
      rw [hrat, hmid_pt]
      have h1 := hmid z1 hz1 z2 hz2
      have h2 := ih j hj1 x hx y hy
      have h3 := ih (j + 1) hj2 x hx y hy
      dsimp [z1, z2, t1, t2] at h1
      linarith

private lemma continuousAt_Ioo_of_midpoint_bounded {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M)
    (hmid : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f ((x + y) / 2) ≤ (f x + f y) / 2)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : ContinuousAt f z := by
  have _ := hM
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δ : ℝ := min z (1 - z)
  have hδ : 0 < δ := lt_min hz0 (by linarith)
  have hδ_le_z : δ ≤ z := min_le_left _ _
  have hδ_le_1z : δ ≤ 1 - z := min_le_right _ _
  -- Pick `n` such that `(2 * M + 1) / 2 ^ n < ε`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 * M + 1) / (2 : ℝ) ^ n < ε := by
    have ht : Tendsto (fun n : ℕ => (2 * M + 1) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 := h0.const_mul (2 * M + 1)
      simp only [mul_zero] at h1
      refine h1.congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    exact (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨δ / (2 : ℝ) ^ n, by positivity, ?_⟩
  intro w hw
  rw [Real.dist_eq] at hw ⊢
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hz_mem : z ∈ Icc (0 : ℝ) 1 := ⟨hz0.le, hz1.le⟩
  have hw_mem : w ∈ Icc (0 : ℝ) 1 := by
    have hab : |w - z| ≤ δ := by
      calc |w - z| ≤ δ / (2 : ℝ) ^ n := hw.le
        _ ≤ δ / 1 := div_le_div_of_nonneg_left hδ.le zero_lt_one h2ge1
        _ = δ := div_one δ
    have h1 := abs_le.mp hab
    constructor <;> linarith
  have hdyad := dyadic_convex_of_midpoint hmid n 1 (Nat.one_le_two_pow)
  have h1mul : |w - z| * (2 : ℝ) ^ n < δ := (lt_div_iff₀ h2pos).mp hw
  -- Upper bound `f w - f z ≤ (2 M) / 2^n`: write `w = (1 - 2^{-n}) z + 2^{-n} u`.
  set u : ℝ := z + (2 : ℝ) ^ n * (w - z)
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := by
    have hdiff : |u - z| < δ := by
      have : u - z = (2 : ℝ) ^ n * (w - z) := by dsimp [u]; ring
      rw [this, abs_mul, abs_of_pos h2pos, mul_comm]; exact h1mul
    have h1 := abs_lt.mp hdiff
    constructor <;> linarith
  have hup : f w - f z ≤ (2 * M) / (2 : ℝ) ^ n := by
    have hw_eq : w = (1 - (1 : ℕ) / (2 : ℝ) ^ n) * z + ((1 : ℕ) / (2 : ℝ) ^ n) * u := by
      dsimp [u]; push_cast; field_simp [h2pos.ne']; ring
    have hconv := hdyad z hz_mem u hu_mem
    rw [← hw_eq] at hconv
    have hfu : f u ≤ M := (abs_le.mp (hbd u hu_mem)).2
    have hfz : -M ≤ f z := (abs_le.mp (hbd z hz_mem)).1
    have hsub : f w - f z ≤ (1 / (2 : ℝ) ^ n) * (f u - f z) := by
      push_cast at hconv; linarith
    calc f w - f z ≤ (1 / (2 : ℝ) ^ n) * (f u - f z) := hsub
      _ ≤ (1 / (2 : ℝ) ^ n) * (2 * M) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * M) / (2 : ℝ) ^ n := by ring
  -- Lower bound `f z - f w ≤ (2 M) / 2^n`: write `z = (1 - 2^{-n}) w + 2^{-n} v`.
  set v : ℝ := z - ((2 : ℝ) ^ n - 1) * (w - z)
  have hv_mem : v ∈ Icc (0 : ℝ) 1 := by
    have hdiff : |v - z| < δ := by
      have : v - z = -(((2 : ℝ) ^ n - 1) * (w - z)) := by dsimp [v]; ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ n - 1)]
      calc ((2 : ℝ) ^ n - 1) * |w - z| ≤ (2 : ℝ) ^ n * |w - z| := by
            nlinarith [abs_nonneg (w - z)]
        _ = |w - z| * (2 : ℝ) ^ n := mul_comm _ _
        _ < δ := h1mul
    have h1 := abs_lt.mp hdiff
    constructor <;> linarith
  have hlo : f z - f w ≤ (2 * M) / (2 : ℝ) ^ n := by
    have hz_eq : z = (1 - (1 : ℕ) / (2 : ℝ) ^ n) * w + ((1 : ℕ) / (2 : ℝ) ^ n) * v := by
      dsimp [v]; push_cast; field_simp [h2pos.ne']; ring
    have hconv := hdyad w hw_mem v hv_mem
    rw [← hz_eq] at hconv
    have hfv : f v ≤ M := (abs_le.mp (hbd v hv_mem)).2
    have hfw : -M ≤ f w := (abs_le.mp (hbd w hw_mem)).1
    have hsub : f z - f w ≤ (1 / (2 : ℝ) ^ n) * (f v - f w) := by
      push_cast at hconv; linarith
    calc f z - f w ≤ (1 / (2 : ℝ) ^ n) * (f v - f w) := hsub
      _ ≤ (1 / (2 : ℝ) ^ n) * (2 * M) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * M) / (2 : ℝ) ^ n := by ring
  have hlt : (2 * M) / (2 : ℝ) ^ n < ε := by
    have : (2 * M) / (2 : ℝ) ^ n < (2 * M + 1) / (2 : ℝ) ^ n :=
      div_lt_div_of_pos_right (by linarith) h2pos
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Any bounded midpoint-convex function on `[0, 1]` is convex on `[0, 1]`. -/
theorem convexOn_Icc_of_midpoint_bounded {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M)
    (hmid : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) f := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  rcases eq_or_lt_of_le ha with h1 | h1
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  have hb_lt1 : b < 1 := by linarith
  by_cases hxy : x = y
  · subst hxy; ring_nf; exact le_rfl
  -- Now `b ∈ (0, 1)` and `x ≠ y`, so `(1 - b) * x + b * y ∈ (0, 1)`.
  set z : ℝ := (1 - b) * x + b * y
  have hz0 : 0 < z := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have : 0 < b * (y - x) := mul_pos hb_pos (by linarith)
      dsimp [z]; linarith [hx.1]
    · have : 0 < (1 - b) * (x - y) := mul_pos (by linarith) (by linarith)
      dsimp [z]; linarith [hy.1]
  have hz1 : z < 1 := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have : 0 < (1 - b) * (y - x) := mul_pos (by linarith) (by linarith)
      dsimp [z]; linarith [hy.2]
    · have : 0 < b * (x - y) := mul_pos hb_pos (by linarith)
      dsimp [z]; linarith [hx.2]
  have hcont : ContinuousAt f z := continuousAt_Ioo_of_midpoint_bounded hM hbd hmid hz0 hz1
  -- Approximate `b` by dyadic rationals `t_n = ⌊2^n b⌋ / 2^n → b`.
  let k : ℕ → ℕ := fun n => Nat.floor ((2 : ℝ) ^ n * b)
  let t : ℕ → ℝ := fun n => (k n : ℝ) / (2 : ℝ) ^ n
  have hk_le : ∀ n, k n ≤ 2 ^ n := fun n => by
    apply Nat.floor_le_of_le
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have : (2 : ℝ) ^ n * b ≤ (2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hb_lt1.le h2
    simpa using this
  have ht_tendsto : Tendsto t atTop (𝓝 b) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => b - 1 / (2 : ℝ) ^ n) (h := fun _ => b) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => (1 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
        simpa only [one_div, inv_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.sub h0
    · intro n
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl : (2 : ℝ) ^ n * b - 1 < (k n : ℝ) := by
        have := Nat.lt_floor_add_one ((2 : ℝ) ^ n * b)
        dsimp [k]; linarith
      dsimp [t]
      rw [le_div_iff₀ h2pos]
      have : (b - 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = (2 : ℝ) ^ n * b - 1 := by
        field_simp [h2pos.ne']
      linarith
    · intro n
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl : (k n : ℝ) ≤ (2 : ℝ) ^ n * b := Nat.floor_le (by positivity)
      dsimp [t]
      rw [div_le_iff₀ h2pos]
      linarith
  have hz_tendsto : Tendsto (fun n => (1 - t n) * x + t n * y) atTop (𝓝 z) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tendsto).mul_const x).add (ht_tendsto.mul_const y)
  have hlhs : Tendsto (fun n => f ((1 - t n) * x + t n * y)) atTop (𝓝 (f z)) :=
    hcont.tendsto.comp hz_tendsto
  have hrhs : Tendsto (fun n => (1 - t n) * f x + t n * f y) atTop (𝓝 ((1 - b) * f x + b * f y)) :=
    ((tendsto_const_nhds.sub ht_tendsto).mul_const (f x)).add (ht_tendsto.mul_const (f y))
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n =>
    dyadic_convex_of_midpoint hmid n (k n) (hk_le n) x hx y hy)

end MidpointToConvex

/-! ## 3. Structural Consequences of `TwoPointValid` -/

namespace TwoPointValid

variable {r : ℝ} {Φ : ℝ → ℝ → ℝ}

lemma nonneg (hΦ : TwoPointValid r Φ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ Φ a b := (hΦ.mem_Icc a ha b hb).1

lemma le_one (hΦ : TwoPointValid r Φ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    Φ a b ≤ 1 := (hΦ.mem_Icc a ha b hb).2

/-- On `{0, 1}²`, `Φ(a, b) = a * b`. -/
lemma eq_mul_of_bool (hΦ : TwoPointValid r Φ) {a b : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : Φ a b = a * b := by
  have h01 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [hΦ.zero_left 0 h01]
  · simp [hΦ.zero_left 1 h11]
  · simp [hΦ.one_left 0 h01]
  · simp [hΦ.one_left 1 h11]

/-- On `{0, 1}²`, `Φ(a, b) = max 0 (a + b - 1)`. -/
lemma eq_max_of_bool (hΦ : TwoPointValid r Φ) {a b : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : Φ a b = max 0 (a + b - 1) := by
  rw [hΦ.eq_mul_of_bool ha hb]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

lemma midpoint_convex_left (hΦ : TwoPointValid r Φ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      Φ ((x + y) / 2) b ≤ (Φ x b + Φ y b) / 2 := by
  intro x hx y hy
  have h := hΦ.twoPt_nonneg ((x + y) / 2) b ((x - y) / 2) 0
    (by convert hx using 1; ring)
    (by convert hy using 1; ring)
    (by simpa using hb)
    (by simpa using hb)
  rw [twoPtOp_zero_k] at h
  have h1 : (x + y) / 2 + (x - y) / 2 = x := by ring
  have h2 : (x + y) / 2 - (x - y) / 2 = y := by ring
  rw [h1, h2] at h
  linarith

lemma midpoint_convex_right (hΦ : TwoPointValid r Φ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      Φ a ((x + y) / 2) ≤ (Φ a x + Φ a y) / 2 := by
  intro x hx y hy
  have h := hΦ.twoPt_nonneg a ((x + y) / 2) 0 ((x - y) / 2)
    (by simpa using ha)
    (by simpa using ha)
    (by convert hx using 1; ring)
    (by convert hy using 1; ring)
  rw [twoPtOp_zero_h] at h
  have h1 : (x + y) / 2 + (x - y) / 2 = x := by ring
  have h2 : (x + y) / 2 - (x - y) / 2 = y := by ring
  rw [h1, h2] at h
  linarith

/-- For fixed `b ∈ [0, 1]`, `a ↦ Φ(a, b)` is convex on `[0, 1]`. -/
theorem convexOn_left (hΦ : TwoPointValid r Φ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a => Φ a b) :=
  convexOn_Icc_of_midpoint_bounded (M := 1) zero_le_one
    (fun a ha => abs_le.mpr ⟨by linarith [hΦ.nonneg ha hb], hΦ.le_one ha hb⟩)
    (hΦ.midpoint_convex_left hb)

/-- For fixed `a ∈ [0, 1]`, `b ↦ Φ(a, b)` is convex on `[0, 1]`. -/
theorem convexOn_right (hΦ : TwoPointValid r Φ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun b => Φ a b) :=
  convexOn_Icc_of_midpoint_bounded (M := 1) zero_le_one
    (fun b hb => abs_le.mpr ⟨by linarith [hΦ.nonneg ha hb], hΦ.le_one ha hb⟩)
    (hΦ.midpoint_convex_right ha)

/-- For fixed `b ∈ [0, 1]`, `a ↦ Φ(a, b)` is nondecreasing on `[0, 1]`. -/
theorem monotoneOn_left (hΦ : TwoPointValid r Φ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun a => Φ a b) (Icc (0 : ℝ) 1) := by
  intro a₁ ha₁ a₂ ha₂ hle
  rcases eq_or_lt_of_le ha₂.1 with h0 | ha₂_pos
  · have : a₁ = 0 := le_antisymm (by linarith) ha₁.1
    rw [this, ← h0]
  · set t : ℝ := a₁ / a₂
    have ht0 : 0 ≤ t := div_nonneg ha₁.1 ha₂_pos.le
    have ht1 : t ≤ 1 := (div_le_one ha₂_pos).mpr hle
    have ha1_eq : (1 - t) * 0 + t * a₂ = a₁ := by
      dsimp [t]; field_simp [ha₂_pos.ne']; ring
    have hc := (hΦ.convexOn_left hb).2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) ha₂
      (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul, hΦ.zero_left b hb, mul_zero, zero_add] at hc
    rw [show t * a₂ = a₁ by linarith] at hc
    calc Φ a₁ b ≤ t * Φ a₂ b := hc
      _ ≤ 1 * Φ a₂ b := mul_le_mul_of_nonneg_right ht1 (hΦ.nonneg ha₂ hb)
      _ = Φ a₂ b := one_mul _

/-- For fixed `a ∈ [0, 1]`, `b ↦ Φ(a, b)` is nondecreasing on `[0, 1]`. -/
theorem monotoneOn_right (hΦ : TwoPointValid r Φ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun b => Φ a b) (Icc (0 : ℝ) 1) := by
  intro b₁ hb₁ b₂ hb₂ hle
  rcases eq_or_lt_of_le hb₂.1 with h0 | hb₂_pos
  · have : b₁ = 0 := le_antisymm (by linarith) hb₁.1
    rw [this, ← h0]
  · set t : ℝ := b₁ / b₂
    have ht0 : 0 ≤ t := div_nonneg hb₁.1 hb₂_pos.le
    have ht1 : t ≤ 1 := (div_le_one hb₂_pos).mpr hle
    have hb1_eq : (1 - t) * 0 + t * b₂ = b₁ := by
      dsimp [t]; field_simp [hb₂_pos.ne']; ring
    have hc := (hΦ.convexOn_right ha).2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) hb₂
      (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul, hΦ.zero_right a ha, mul_zero, zero_add] at hc
    rw [show t * b₂ = b₁ by linarith] at hc
    calc Φ a b₁ ≤ t * Φ a b₂ := hc
      _ ≤ 1 * Φ a b₂ := mul_le_mul_of_nonneg_right ht1 (hΦ.nonneg ha hb₂)
      _ = Φ a b₂ := one_mul _

/-- Upper bound `Φ(a, b) ≤ a * b` on `[0, 1]²` (immediate from convexity in `a` and boundary values). -/
theorem le_mul (hΦ : TwoPointValid r Φ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : Φ a b ≤ a * b := by
  have hc := (hΦ.convexOn_left hb).2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (by linarith [ha.2] : 0 ≤ 1 - a) ha.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hΦ.zero_left b hb, hΦ.one_left b hb] at hc
  exact hc

end TwoPointValid

/-! ## 4. Separate Convexity, Supermodularity, and Anchor Monotonicity -/

/-- `Ψ` is separately (coordinatewise) convex on `[0, 1]²`. -/
def SeparatelyConvexOn01 (Ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ b ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a => Ψ a b)) ∧
  (∀ a ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 1) (fun b => Ψ a b))

/-- `Ψ` is supermodular on `[0, 1]²`:
`Ψ(a', b') - Ψ(a', b) - Ψ(a, b') + Ψ(a, b) ≥ 0` for `0 ≤ a ≤ a' ≤ 1` and `0 ≤ b ≤ b' ≤ 1`. -/
def SupermodularOn01 (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ a a' b b' : ℝ,
    a ∈ Icc (0 : ℝ) 1 → a' ∈ Icc (0 : ℝ) 1 → a ≤ a' →
    b ∈ Icc (0 : ℝ) 1 → b' ∈ Icc (0 : ℝ) 1 → b ≤ b' →
    0 ≤ Ψ a' b' - Ψ a' b - Ψ a b' + Ψ a b

/-- `Ψ` is coordinatewise nondecreasing on `[0, 1]²`. -/
def CoordMonotoneOn01 (Ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ b ∈ Icc (0 : ℝ) 1, MonotoneOn (fun a => Ψ a b) (Icc (0 : ℝ) 1)) ∧
  (∀ a ∈ Icc (0 : ℝ) 1, MonotoneOn (fun b => Ψ a b) (Icc (0 : ℝ) 1))

/-- `Ψ` is coordinatewise `1`-Lipschitz (and nondecreasing) on `[0, 1]²`:
`0 ≤ Ψ(a', b) - Ψ(a, b) ≤ a' - a` and `0 ≤ Ψ(a, b') - Ψ(a, b) ≤ b' - b`. -/
def CoordOneLipschitzOn01 (Ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ a a' b : ℝ, a ∈ Icc (0 : ℝ) 1 → a' ∈ Icc (0 : ℝ) 1 → a ≤ a' → b ∈ Icc (0 : ℝ) 1 →
    0 ≤ Ψ a' b - Ψ a b ∧ Ψ a' b - Ψ a b ≤ a' - a) ∧
  (∀ a b b' : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → b' ∈ Icc (0 : ℝ) 1 → b ≤ b' →
    0 ≤ Ψ a b' - Ψ a b ∧ Ψ a b' - Ψ a b ≤ b' - b)

lemma TwoPointValid.separatelyConvexOn01 {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ) :
    SeparatelyConvexOn01 Φ :=
  ⟨fun _ hb => hΦ.convexOn_left hb, fun _ ha => hΦ.convexOn_right ha⟩

lemma TwoPointValid.coordMonotoneOn01 {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ) :
    CoordMonotoneOn01 Φ :=
  ⟨fun _ hb => hΦ.monotoneOn_left hb, fun _ ha => hΦ.monotoneOn_right ha⟩

/-- **Anchor monotonicity (Section 6.1 & Lemma 6.3 Step 2):**
If `Φ` is supermodular on `[0, 1]²` and satisfies `TwoPointValid r_anc Φ`, then `Φ` also satisfies
`TwoPointValid r' Φ` for every `0 ≤ r' ≤ r_anc`. -/
theorem TwoPointValid.of_supermodular_le {r' r_anc : ℝ} {Φ : ℝ → ℝ → ℝ}
    (hr'0 : 0 ≤ r') (hr'le : r' ≤ r_anc)
    (hΦ : TwoPointValid r_anc Φ) (hsup : SupermodularOn01 Φ) :
    TwoPointValid r' Φ where
  mem_Icc := hΦ.mem_Icc
  zero_left := hΦ.zero_left
  zero_right := hΦ.zero_right
  one_left := hΦ.one_left
  one_right := hΦ.one_right
  twoPt_nonneg := by
    intro a b h k hahp hahm hbkp hbkm
    -- Reduce to `h ≥ 0` via `(h, k) ↦ (-h, -k)`.
    suffices hnonneg : ∀ (h' k' : ℝ), 0 ≤ h' →
        a + h' ∈ Icc (0 : ℝ) 1 → a - h' ∈ Icc (0 : ℝ) 1 →
        b + k' ∈ Icc (0 : ℝ) 1 → b - k' ∈ Icc (0 : ℝ) 1 →
        0 ≤ twoPtOp r' Φ a b h' k' by
      rcases le_total 0 h with hh | hh
      · exact hnonneg h k hh hahp hahm hbkp hbkm
      · rw [← twoPtOp_neg_steps]
        exact hnonneg (-h) (-k) (by linarith)
          (by simpa [sub_eq_add_neg] using hahm)
          (by simpa [sub_neg_eq_add] using hahp)
          (by simpa [sub_eq_add_neg] using hbkm)
          (by simpa [sub_neg_eq_add] using hbkp)
    intro h' k' hh' hahp' hahm' hbkp' hbkm'
    set l : ℝ := |k'|
    have hl : 0 ≤ l := abs_nonneg k'
    have hblp : b + l ∈ Icc (0 : ℝ) 1 := by
      rcases le_total 0 k' with hk | hk
      · simpa [l, abs_of_nonneg hk] using hbkp'
      · simpa [l, abs_of_nonpos hk, sub_eq_add_neg] using hbkm'
    have hblm : b - l ∈ Icc (0 : ℝ) 1 := by
      rcases le_total 0 k' with hk | hk
      · simpa [l, abs_of_nonneg hk] using hbkm'
      · simpa [l, abs_of_nonpos hk, sub_neg_eq_add] using hbkp'
    set D : ℝ := Φ (a + h') (b + l) + Φ (a - h') (b - l) - Φ (a + h') (b - l) - Φ (a - h') (b + l)
    have hD : 0 ≤ D := by
      have hs := hsup (a - h') (a + h') (b - l) (b + l)
        hahm' hahp' (by linarith) hblm hblp (by linarith)
      dsimp [D]; linarith
    have hneg_l : 0 ≤ twoPtOp r' Φ a b h' (-l) := by
      have hanc := hΦ.twoPt_nonneg a b h' (-l) hahp' hahm'
        (by simpa [sub_eq_add_neg] using hblm) (by simpa [sub_neg_eq_add] using hblp)
      have hdiff : twoPtOp r' Φ a b h' (-l) - twoPtOp r_anc Φ a b h' (-l) =
          ((r_anc - r') / 4) * D := by
        unfold twoPtOp
        have h1 : b + -l = b - l := by ring
        have h2 : b - -l = b + l := by ring
        rw [h1, h2]; dsimp [D]; ring
      nlinarith
    rcases le_total 0 k' with hk | hk
    · have hk_eq : k' = l := (abs_of_nonneg hk).symm
      rw [hk_eq]
      have hpos_l : twoPtOp r' Φ a b h' l = twoPtOp r' Φ a b h' (-l) + (r' / 2) * D := by
        unfold twoPtOp
        have h1 : b + -l = b - l := by ring
        have h2 : b - -l = b + l := by ring
        rw [h1, h2]; dsimp [D]; ring
      rw [hpos_l]
      nlinarith
    · have hk_eq : k' = -l := by
        have : l = -k' := abs_of_nonpos hk
        linarith
      rw [hk_eq]
      exact hneg_l

/-! ## 5. Lorenz Upper Functionals `U_Phi`, `U_b1`, and Branch Decomposition -/

/-- 1-function Lorenz objective `(1 - τ) α - Φ(1 - μ, α)` (Proposition 6.1(a)). -/
def lorenzObj (Φ : ℝ → ℝ → ℝ) (τ μ α : ℝ) : ℝ :=
  (1 - τ) * α - Φ (1 - μ) α

/-- 1-function Lorenz upper functional `U_Φ(τ; μ) = sup_{α ∈ [0, 1]} ((1 - τ) α - Φ(1 - μ, α))`. -/
noncomputable def U_Phi (Φ : ℝ → ℝ → ℝ) (τ μ : ℝ) : ℝ :=
  sSup (lorenzObj Φ τ μ '' Icc (0 : ℝ) 1)

/-- Separable 1-step objective (Proposition 6.1(b)) with `1 - μ_± = (1 ∓ β)/2`. -/
noncomputable def lorenzB1Obj (r : ℝ) (Φ : ℝ → ℝ → ℝ) (τ β α_p α_m : ℝ) : ℝ :=
  (1 - τ) * ((α_p + α_m) / 2) -
    ((1 + r) / 4) * (Φ ((1 - β) / 2) α_p + Φ ((1 + β) / 2) α_m) -
    ((1 - r) / 4) * (Φ ((1 - β) / 2) α_m + Φ ((1 + β) / 2) α_p)

/-- Separable 1-step Lorenz upper functional `U_{b,1}(τ; β)` (Proposition 6.1(b)). -/
noncomputable def U_b1 (r : ℝ) (Φ : ℝ → ℝ → ℝ) (τ β : ℝ) : ℝ :=
  sSup { z : ℝ | ∃ α_p ∈ Icc (0 : ℝ) 1, ∃ α_m ∈ Icc (0 : ℝ) 1, z = lorenzB1Obj r Φ τ β α_p α_m }

/-- Single branch objective `G(β, α) = ((1 - τ)/2) α - w_a Φ((1 + β)/2, α) - w_b Φ((1 - β)/2, α)`
of Section 6.3 (`certify_U_b1_ell_arb`). -/
noncomputable def lorenzBranchG (wa wb : ℝ) (Φ : ℝ → ℝ → ℝ) (τ β α : ℝ) : ℝ :=
  ((1 - τ) / 2) * α - wa * Φ ((1 + β) / 2) α - wb * Φ ((1 - β) / 2) α

/-- Single branch supremum `sup_{α ∈ [0, 1]} G(β, α)`. -/
noncomputable def U_branch (wa wb : ℝ) (Φ : ℝ → ℝ → ℝ) (τ β : ℝ) : ℝ :=
  sSup (lorenzBranchG wa wb Φ τ β '' Icc (0 : ℝ) 1)

/-- Algebraic decoupling of `lorenzB1Obj` into the two branches `lorenzBranchG` (Section 6.3). -/
lemma lorenzB1Obj_eq_add_branches (r : ℝ) (Φ : ℝ → ℝ → ℝ) (τ β α_p α_m : ℝ) :
    lorenzB1Obj r Φ τ β α_p α_m =
      lorenzBranchG ((1 - r) / 4) ((1 + r) / 4) Φ τ β α_p +
      lorenzBranchG ((1 + r) / 4) ((1 - r) / 4) Φ τ β α_m := by
  unfold lorenzB1Obj lorenzBranchG
  ring

lemma bddAbove_lorenzObj {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    (τ : ℝ) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    BddAbove (lorenzObj Φ τ μ '' Icc (0 : ℝ) 1) := by
  refine ⟨max (1 - τ) 0, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  unfold lorenzObj
  have h1m : 1 - μ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
  have hnn := hΦ.nonneg h1m hα
  have hmul : (1 - τ) * α ≤ max (1 - τ) 0 := by
    calc (1 - τ) * α ≤ max (1 - τ) 0 * α := mul_le_mul_of_nonneg_right (le_max_left _ _) hα.1
      _ ≤ max (1 - τ) 0 * 1 := mul_le_mul_of_nonneg_left hα.2 (le_max_right _ _)
      _ = max (1 - τ) 0 := mul_one _
  linarith

lemma lorenzObj_le_U_Phi {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    (τ : ℝ) {μ α : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) 1) :
    lorenzObj Φ τ μ α ≤ U_Phi Φ τ μ :=
  le_csSup (bddAbove_lorenzObj hΦ τ hμ) ⟨α, hα, rfl⟩

/-- `μ ↦ U_Φ(τ; μ)` is nondecreasing on `[0, 1]` (Proposition 6.1(a)). -/
theorem monotoneOn_U_Phi {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ) (τ : ℝ) :
    MonotoneOn (U_Phi Φ τ) (Icc (0 : ℝ) 1) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  change sSup (lorenzObj Φ τ μ₁ '' Icc (0 : ℝ) 1) ≤ U_Phi Φ τ μ₂
  refine csSup_le ⟨_, ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  have h1m1 : 1 - μ₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hμ₁.2], by linarith [hμ₁.1]⟩
  have h1m2 : 1 - μ₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hμ₂.2], by linarith [hμ₂.1]⟩
  have hΦle : Φ (1 - μ₂) α ≤ Φ (1 - μ₁) α := hΦ.monotoneOn_left hα h1m2 h1m1 (by linarith)
  have hobj : lorenzObj Φ τ μ₁ α ≤ lorenzObj Φ τ μ₂ α := by
    unfold lorenzObj; linarith
  exact hobj.trans (lorenzObj_le_U_Phi hΦ τ hμ₂ hα)

lemma bddAbove_lorenzBranchG {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {wa wb : ℝ} (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (τ : ℝ) {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    BddAbove (lorenzBranchG wa wb Φ τ β '' Icc (0 : ℝ) 1) := by
  refine ⟨max ((1 - τ) / 2) 0, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  unfold lorenzBranchG
  have hp : (1 + β) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hm : (1 - β) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have h1 := mul_nonneg hwa (hΦ.nonneg hp hα)
  have h2 := mul_nonneg hwb (hΦ.nonneg hm hα)
  have h3 : ((1 - τ) / 2) * α ≤ max ((1 - τ) / 2) 0 := by
    calc ((1 - τ) / 2) * α ≤ max ((1 - τ) / 2) 0 * α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hα.1
      _ ≤ max ((1 - τ) / 2) 0 * 1 := mul_le_mul_of_nonneg_left hα.2 (le_max_right _ _)
      _ = max ((1 - τ) / 2) 0 := mul_one _
  linarith

lemma bddAbove_lorenzB1Obj {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hr : |r| ≤ 1) (hΦ : TwoPointValid r Φ)
    (τ : ℝ) {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    BddAbove { z : ℝ | ∃ α_p ∈ Icc (0 : ℝ) 1, ∃ α_m ∈ Icc (0 : ℝ) 1, z = lorenzB1Obj r Φ τ β α_p α_m } := by
  have hr' := abs_le.mp hr
  have hw1 : 0 ≤ (1 - r) / 4 := by linarith
  have hw2 : 0 ≤ (1 + r) / 4 := by linarith
  obtain ⟨M1, hM1⟩ := bddAbove_lorenzBranchG hΦ hw1 hw2 τ hβ
  obtain ⟨M2, hM2⟩ := bddAbove_lorenzBranchG hΦ hw2 hw1 τ hβ
  refine ⟨M1 + M2, ?_⟩
  rintro _ ⟨α_p, hαp, α_m, hαm, rfl⟩
  rw [lorenzB1Obj_eq_add_branches]
  exact add_le_add (hM1 ⟨α_p, hαp, rfl⟩) (hM2 ⟨α_m, hαm, rfl⟩)

lemma lorenzB1Obj_le_U_b1 {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hr : |r| ≤ 1) (hΦ : TwoPointValid r Φ)
    (τ : ℝ) {β α_p α_m : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1)
    (hαp : α_p ∈ Icc (0 : ℝ) 1) (hαm : α_m ∈ Icc (0 : ℝ) 1) :
    lorenzB1Obj r Φ τ β α_p α_m ≤ U_b1 r Φ τ β :=
  le_csSup (bddAbove_lorenzB1Obj hr hΦ τ hβ) ⟨α_p, hαp, α_m, hαm, rfl⟩

/-- Exact branch decoupling of `U_{b,1}(τ; β)`:
`U_{b,1}(τ; β) = U_branch ((1-r)/4) ((1+r)/4) Φ τ β + U_branch ((1+r)/4) ((1-r)/4) Φ τ β`. -/
theorem U_b1_eq_add_branches {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hr : |r| ≤ 1) (hΦ : TwoPointValid r Φ)
    (τ : ℝ) {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    U_b1 r Φ τ β =
      U_branch ((1 - r) / 4) ((1 + r) / 4) Φ τ β +
      U_branch ((1 + r) / 4) ((1 - r) / 4) Φ τ β := by
  have hr' := abs_le.mp hr
  have hw1 : 0 ≤ (1 - r) / 4 := by linarith
  have hw2 : 0 ≤ (1 + r) / 4 := by linarith
  have hbdd1 := bddAbove_lorenzBranchG hΦ hw1 hw2 τ hβ
  have hbdd2 := bddAbove_lorenzBranchG hΦ hw2 hw1 τ hβ
  have hne1 : (lorenzBranchG ((1 - r) / 4) ((1 + r) / 4) Φ τ β '' Icc (0 : ℝ) 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hne2 : (lorenzBranchG ((1 + r) / 4) ((1 - r) / 4) Φ τ β '' Icc (0 : ℝ) 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  apply le_antisymm
  · unfold U_b1 U_branch
    refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨α_p, hαp, α_m, hαm, rfl⟩
    rw [lorenzB1Obj_eq_add_branches]
    exact add_le_add (le_csSup hbdd1 ⟨α_p, hαp, rfl⟩) (le_csSup hbdd2 ⟨α_m, hαm, rfl⟩)
  · have hstep : ∀ z₁ ∈ lorenzBranchG ((1 - r) / 4) ((1 + r) / 4) Φ τ β '' Icc (0 : ℝ) 1,
        ∀ z₂ ∈ lorenzBranchG ((1 + r) / 4) ((1 - r) / 4) Φ τ β '' Icc (0 : ℝ) 1,
        z₁ + z₂ ≤ U_b1 r Φ τ β := by
      rintro _ ⟨α_p, hαp, rfl⟩ _ ⟨α_m, hαm, rfl⟩
      rw [← lorenzB1Obj_eq_add_branches]
      exact lorenzB1Obj_le_U_b1 hr hΦ τ hβ hαp hαm
    have h1 : ∀ z₁ ∈ lorenzBranchG ((1 - r) / 4) ((1 + r) / 4) Φ τ β '' Icc (0 : ℝ) 1,
        U_branch ((1 + r) / 4) ((1 - r) / 4) Φ τ β ≤ U_b1 r Φ τ β - z₁ := by
      intro z₁ hz₁
      unfold U_branch
      exact csSup_le hne2 fun z₂ hz₂ => by linarith [hstep z₁ hz₁ z₂ hz₂]
    have h2 : U_branch ((1 - r) / 4) ((1 + r) / 4) Φ τ β ≤
        U_b1 r Φ τ β - U_branch ((1 + r) / 4) ((1 - r) / 4) Φ τ β := by
      change sSup (lorenzBranchG ((1 - r) / 4) ((1 + r) / 4) Φ τ β '' Icc (0 : ℝ) 1) ≤ _
      exact csSup_le hne1 fun z₁ hz₁ => by linarith [h1 z₁ hz₁]
    linarith

/-! ## 6. Elliptic-Cone Anchor Specification (Section 6.1, Eq. `eq:ell_rho`) -/

/-- Closed-form elliptic-cone anchor parameters matching Table 1 / `anchors/*.json`. -/
structure EllSpec where
  r : ℝ
  r_ell0 : ℝ
  r_ell1 : ℝ
  r_sb : ℝ
  c_ell : ℝ
  a_u : ℝ
  a_v : ℝ
  d_ell : ℝ
  eps : ℝ

/-- Variable correlation profile `ρ(x, y)` in Gaussian coordinates (Eq. `eq:ell_rho`). -/
noncomputable def ellRho (sp : EllSpec) (x y : ℝ) : ℝ :=
  sp.r_ell0 + (sp.r_ell1 - sp.r_ell0) *
    Real.exp (-(Real.sqrt (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2) - sp.d_ell))

lemma ellRho_mem_Icc {sp : EllSpec} (hord : sp.r_ell0 ≤ sp.r_ell1)
    (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v) (hd : 0 ≤ sp.d_ell) (x y : ℝ) :
    ellRho sp x y ∈ Icc sp.r_ell0 sp.r_ell1 := by
  unfold ellRho
  set R : ℝ := Real.sqrt (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2)
  have hRge : sp.d_ell ≤ R := by
    dsimp [R]
    calc sp.d_ell = Real.sqrt (sp.d_ell ^ 2) := (Real.sqrt_sq hd).symm
      _ ≤ Real.sqrt (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)])
  have hexp_pos : 0 ≤ Real.exp (-(R - sp.d_ell)) := (Real.exp_pos _).le
  have hexp_le1 : Real.exp (-(R - sp.d_ell)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor <;> nlinarith

end YuQ9.Ell
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Ell.Tensor`: 2-Point Tensorization to Box-Uniform, Separable, and 4-Hinge `f`-Channel Bounds

Formalizes Proposition 6.1 of `refs/yu_q9_end_to_end_proof.tex`:

1. **Correlated Expectation `corrExpect r F`** and `Option`-splitting (`corrExpect_option`).
2. **2-Point Tensorization (`two_point_tensor_corr`, `two_point_tensor_mul`)**:
   via `QStab.HC.cube_induction`, any `TwoPointValid r Φ` (`|r| ≤ 1`) satisfies
   `Φ (E A) (E B) ≤ corrExpect r (fun x y => Φ (A x) (B y)) ≤ E (fun x => A x * T r B x)`
   for all `[0, 1]`-valued `A, B : (ι → Bool) → ℝ`.
3. **Proposition 6.1(a) — 1-function Lorenz bound (`lorenz_one_func`, `lorenz_one_func_box`)**
   and all four single-step channels (`b`, `1 - b`, half-weight reflected `u`, half-weight
   reflected `v`).
4. **Proposition 6.1(b) — Separable 1-step bound `U_{b,1}(τ; β)` (`lorenz_separable_one_step`)**.
5. **Proposition 6.1(c) — Quarter-weighted 4-hinge `f`-channel cut (`lorenz_f_channel_four_hinge`)**,
   including the degenerate `r_box = 0` endpoint, partial-noise Jensen, cube reflection
   preserving `β`, and full-cube Markov contraction.
-/

namespace YuQ9.Ell

open Finset Set QStab QStab.HC

universe u v

/-! ## 1. Correlated Expectation `corrExpect` -/

section CorrExpect

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Correlated expectation `E_{(X, Y) ~ r}[F(X, Y)]` on the Boolean cube `α → Bool`. -/
noncomputable def corrExpect (r : ℝ) (F : (α → Bool) → (α → Bool) → ℝ) : ℝ :=
  E (fun x => ∑ y : α → Bool, (∏ i, kfac r (x i) (y i)) * F x y)

lemma corrExpect_mul (r : ℝ) (A B : (α → Bool) → ℝ) :
    corrExpect r (fun x y => A x * B y) = E (fun x => A x * T r B x) := by
  unfold corrExpect T
  congr 1; funext x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

lemma corrExpect_mono {r : ℝ} (hr : |r| ≤ 1) {F G : (α → Bool) → (α → Bool) → ℝ}
    (hFG : ∀ x y, F x y ≤ G x y) : corrExpect r F ≤ corrExpect r G := by
  have hk_nn : ∀ a b : Bool, 0 ≤ kfac r a b := by
    intro a b
    have hr' := abs_le.mp hr
    unfold kfac; split_ifs <;> linarith
  unfold corrExpect
  apply E_mono
  intro x
  refine Finset.sum_le_sum fun y _ => ?_
  exact mul_le_mul_of_nonneg_left (hFG x y) (Finset.prod_nonneg fun i _ => hk_nn _ _)

lemma corrExpect_of_isEmpty [IsEmpty α] (r : ℝ) (F : (α → Bool) → (α → Bool) → ℝ)
    (x₀ : α → Bool) : corrExpect r F = F x₀ x₀ := by
  unfold corrExpect
  rw [E_of_isEmpty _ x₀, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1
  exact Subsingleton.elim _ _

lemma corrExpect_comp_equiv {β : Type v} [Fintype β] [DecidableEq β] (e : α ≃ β)
    (r : ℝ) (F : (β → Bool) → (β → Bool) → ℝ) :
    corrExpect r (fun x y : α → Bool => F (x ∘ e.symm) (y ∘ e.symm)) = corrExpect r F := by
  unfold corrExpect
  have hinner : ∀ x : α → Bool,
      ∑ y : α → Bool, (∏ i, kfac r (x i) (y i)) * F (x ∘ e.symm) (y ∘ e.symm) =
      ∑ y : β → Bool, (∏ j, kfac r ((x ∘ e.symm) j) (y j)) * F (x ∘ e.symm) y := by
    intro x
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun y => ?_
    congr 1
    exact (Equiv.prod_comp e.symm (fun i => kfac r (x i) (y i))).symm
  simp_rw [hinner]
  exact E_comp_equiv e (fun x : β → Bool => ∑ y : β → Bool, (∏ j, kfac r (x j) (y j)) * F x y)

/-- Splitting `corrExpect` on `Option α` over the new coordinate `none`. -/
lemma corrExpect_option (r : ℝ) (F : (Option α → Bool) → (Option α → Bool) → ℝ) :
    corrExpect r F =
      ((1 + r) / 4) * (corrExpect r (fun x y => F (ocons true x) (ocons true y)) +
                       corrExpect r (fun x y => F (ocons false x) (ocons false y))) +
      ((1 - r) / 4) * (corrExpect r (fun x y => F (ocons true x) (ocons false y)) +
                       corrExpect r (fun x y => F (ocons false x) (ocons true y))) := by
  unfold corrExpect
  rw [E_option]
  have hsplit : ∀ (c : Bool) (x : α → Bool),
      ∑ y : Option α → Bool, (∏ i, kfac r (ocons c x i) (y i)) * F (ocons c x) y =
      kfac r c true * (∑ y : α → Bool, (∏ i, kfac r (x i) (y i)) * F (ocons c x) (ocons true y)) +
      kfac r c false * (∑ y : α → Bool, (∏ i, kfac r (x i) (y i)) * F (ocons c x) (ocons false y)) := by
    intro c x
    rw [sum_cube_option]
    simp only [Fintype.prod_option, ocons_none, ocons_some, mul_assoc, ← Finset.mul_sum]
  simp_rw [hsplit, E_add, E_smul]
  simp only [kfac, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false]
  ring

end CorrExpect

/-! ## 2. General 2-Point Tensorization (`cube_induction`) -/

/-- **2-Point Tensorization (Correlated Form):**
For `|r| ≤ 1`, any `TwoPointValid r Φ`, and any `[0, 1]`-valued `A, B : (ι → Bool) → ℝ`,
`Φ (E A) (E B) ≤ E_{(X, Y) ~ r}[Φ(A(X), B(Y))]`. -/
theorem two_point_tensor_corr {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : |r| ≤ 1) {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {A B : (ι → Bool) → ℝ} (hA : ∀ x, A x ∈ Icc (0 : ℝ) 1) (hB : ∀ x, B x ∈ Icc (0 : ℝ) 1) :
    Φ (E A) (E B) ≤ corrExpect r (fun x y => Φ (A x) (B y)) := by
  suffices h : ∀ (A B : (ι → Bool) → ℝ),
      (∀ x, A x ∈ Icc (0 : ℝ) 1) → (∀ x, B x ∈ Icc (0 : ℝ) 1) →
      Φ (E A) (E B) ≤ corrExpect r (fun x y => Φ (A x) (B y)) from h A B hA hB
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (A B : (α → Bool) → ℝ), (∀ x, A x ∈ Icc (0 : ℝ) 1) → (∀ x, B x ∈ Icc (0 : ℝ) 1) →
      Φ (E A) (E B) ≤ corrExpect r (fun x y => Φ (A x) (B y))) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα A B hA hB
    have h1 := hα (fun x => A (x ∘ e.symm)) (fun x => B (x ∘ e.symm))
      (fun x => hA _) (fun x => hB _)
    rw [E_comp_equiv e A, E_comp_equiv e B,
      corrExpect_comp_equiv e r (fun x y => Φ (A x) (B y))] at h1
    exact h1
  · intro α _ _ _ A B _ _
    let x₀ : α → Bool := fun i => IsEmpty.elim ‹IsEmpty α› i
    rw [E_of_isEmpty A x₀, E_of_isEmpty B x₀, corrExpect_of_isEmpty r _ x₀]
  · intro α _ _ ih A B hA hB
    set AT : (α → Bool) → ℝ := fun x => A (ocons true x)
    set AF : (α → Bool) → ℝ := fun x => A (ocons false x)
    set BT : (α → Bool) → ℝ := fun x => B (ocons true x)
    set BF : (α → Bool) → ℝ := fun x => B (ocons false x)
    have hAT : ∀ x, AT x ∈ Icc (0 : ℝ) 1 := fun x => hA _
    have hAF : ∀ x, AF x ∈ Icc (0 : ℝ) 1 := fun x => hA _
    have hBT : ∀ x, BT x ∈ Icc (0 : ℝ) 1 := fun x => hB _
    have hBF : ∀ x, BF x ∈ Icc (0 : ℝ) 1 := fun x => hB _
    have hE_Icc : ∀ (f : (α → Bool) → ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) → E f ∈ Icc (0 : ℝ) 1 := by
      intro f hf
      exact ⟨E_nonneg_of fun x => (hf x).1, by simpa [E_const] using E_mono fun x => (hf x).2⟩
    have hr' := abs_le.mp hr
    have hw1 : 0 ≤ (1 + r) / 4 := by linarith
    have hw2 : 0 ≤ (1 - r) / 4 := by linarith
    have hTT := ih AT BT hAT hBT
    have hFF := ih AF BF hAF hBF
    have hTF := ih AT BF hAT hBF
    have hFT := ih AF BT hAF hBT
    have h2pt := hΦ.twoPt_nonneg
      ((E AT + E AF) / 2) ((E BT + E BF) / 2)
      ((E AT - E AF) / 2) ((E BT - E BF) / 2)
      (by convert hE_Icc AT hAT using 1; ring)
      (by convert hE_Icc AF hAF using 1; ring)
      (by convert hE_Icc BT hBT using 1; ring)
      (by convert hE_Icc BF hBF using 1; ring)
    unfold twoPtOp at h2pt
    have ha1 : (E AT + E AF) / 2 + (E AT - E AF) / 2 = E AT := by ring
    have ha2 : (E AT + E AF) / 2 - (E AT - E AF) / 2 = E AF := by ring
    have hb1 : (E BT + E BF) / 2 + (E BT - E BF) / 2 = E BT := by ring
    have hb2 : (E BT + E BF) / 2 - (E BT - E BF) / 2 = E BF := by ring
    rw [ha1, ha2, hb1, hb2] at h2pt
    rw [E_option A, E_option B, corrExpect_option]
    calc Φ ((E AT + E AF) / 2) ((E BT + E BF) / 2)
        ≤ ((1 + r) / 4) * (Φ (E AT) (E BT) + Φ (E AF) (E BF)) +
          ((1 - r) / 4) * (Φ (E AT) (E BF) + Φ (E AF) (E BT)) := by linarith
      _ ≤ ((1 + r) / 4) * (corrExpect r (fun x y => Φ (AT x) (BT y)) +
                           corrExpect r (fun x y => Φ (AF x) (BF y))) +
          ((1 - r) / 4) * (corrExpect r (fun x y => Φ (AT x) (BF y)) +
                           corrExpect r (fun x y => Φ (AF x) (BT y))) := by
          gcongr

/-- **2-Point Tensorization (Bilinear / Product Form):**
For `|r| ≤ 1`, any `TwoPointValid r Φ`, and any `[0, 1]`-valued `A, B : (ι → Bool) → ℝ`,
`Φ (E A) (E B) ≤ E[A · T_r B]`. -/
theorem two_point_tensor_mul {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : |r| ≤ 1) {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {A B : (ι → Bool) → ℝ} (hA : ∀ x, A x ∈ Icc (0 : ℝ) 1) (hB : ∀ x, B x ∈ Icc (0 : ℝ) 1) :
    Φ (E A) (E B) ≤ E (fun x => A x * T r B x) := by
  calc Φ (E A) (E B)
      ≤ corrExpect r (fun x y => Φ (A x) (B y)) := two_point_tensor_corr hr hΦ hA hB
    _ ≤ corrExpect r (fun x y => A x * B y) :=
        corrExpect_mono hr fun x y => hΦ.le_mul (hA x) (hB y)
    _ = E (fun x => A x * T r B x) := corrExpect_mul r A B

/-! ## 3. Self-Adjointness and Markov Hinge Contraction Helpers -/

section Helpers

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

private lemma E_sub_fn (f g : (ι → Bool) → ℝ) : E (fun x => f x - g x) = E f - E g := by
  have : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := funext fun x => by ring
  rw [this, E_add, E_smul]; ring

private lemma T_sub_fn (r : ℝ) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T r (fun y => f y - g y) x = T r f x - T r g x := by
  have : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := funext fun y => by ring
  rw [this, T_add, T_smul]; ring

private lemma E_mul_T_selfAdj (r : ℝ) (f g : (ι → Bool) → ℝ) :
    E (fun x => f x * T r g x) = E (fun x => T r f x * g x) := by
  rw [plancherel, plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, fc_T]; ring

private lemma T_zero_eq_E (f : (ι → Bool) → ℝ) (x : ι → Bool) : T 0 f x = E f := by
  rw [T_eq_sum_fc]
  rw [Finset.sum_eq_single ∅]
  · simp [fc_empty, chi_empty]
  · intro S _ hS
    rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]
    ring
  · intro h; exact absurd (Finset.mem_univ ∅) h

/-- Jensen's inequality for the convex hinge `x ↦ max (x - τ) 0` under `T_ρ` (`|ρ| ≤ 1`). -/
lemma E_hinge_T_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : (ι → Bool) → ℝ) (τ : ℝ) :
    E (fun x => max (T ρ f x - τ) 0) ≤ E (fun x => max (f x - τ) 0) := by
  have hk_nn : ∀ (x y : ι → Bool), 0 ≤ ∏ i, kfac ρ (x i) (y i) := fun x y =>
    Finset.prod_nonneg fun i _ => by
      have h := abs_le.mp hρ; unfold kfac; split_ifs <;> linarith
  have hpt : ∀ x : ι → Bool, max (T ρ f x - τ) 0 ≤ T ρ (fun y => max (f y - τ) 0) x := by
    intro x
    unfold T
    apply max_le
    · calc (∑ y : ι → Bool, (∏ i, kfac ρ (x i) (y i)) * f y) - τ
          = (∑ y : ι → Bool, (∏ i, kfac ρ (x i) (y i)) * f y) - (∑ y : ι → Bool, ∏ i, kfac ρ (x i) (y i)) * τ := by
              rw [kernel_sum_one, one_mul]
        _ = ∑ y : ι → Bool, (∏ i, kfac ρ (x i) (y i)) * (f y - τ) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ ∑ y : ι → Bool, (∏ i, kfac ρ (x i) (y i)) * max (f y - τ) 0 := by
              refine Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (le_max_left _ _) (hk_nn x y)
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (hk_nn x y) (le_max_right _ _)
  calc E (fun x => max (T ρ f x - τ) 0)
      ≤ E (T ρ (fun y => max (f y - τ) 0)) := E_mono hpt
    _ = E (fun x => max (f x - τ) 0) := E_T ρ _

/-- Markov contraction monotonicity: for `0 ≤ r' ≤ r ≤ 1`,
`E[(T_{r'} h - τ)_+] ≤ E[(T_r h - τ)_+]`. -/
lemma E_hinge_T_mono_r {r' r : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    (h : (ι → Bool) → ℝ) (τ : ℝ) :
    E (fun x => max (T r' h x - τ) 0) ≤ E (fun x => max (T r h x - τ) 0) := by
  rcases eq_or_lt_of_le (le_trans hr'0 hrr) with rfl | hr_pos
  · have hr'eq : r' = 0 := le_antisymm hrr hr'0
    subst hr'eq; exact le_rfl
  · have hratio : |r' / r| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hr'0 hr_pos.le)]
      exact (div_le_one hr_pos).mpr hrr
    have hcomp : (fun x => max (T r' h x - τ) 0) =
        fun x => max (T (r' / r) (T r h) x - τ) 0 := by
      funext x; rw [T_T, div_mul_cancel₀ r' hr_pos.ne']
    rw [hcomp]
    exact E_hinge_T_le hratio (T r h) τ

end Helpers

/-! ## 4. Proposition 6.1(a): 1-Function Lorenz Bound and Channel Corollaries -/

/-- **Proposition 6.1(a) — 1-Function Lorenz Tail Bound:**
For `0 ≤ r' ≤ r ≤ 1`, `TwoPointValid r Φ`, any `[0, 1]`-valued `h : (ι → Bool) → ℝ`, and `τ ∈ ℝ`:
`E[(T_{r'} h - τ)_+] ≤ U_Φ(τ; E[h])`. -/
theorem lorenz_one_func {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r' r : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {h : (ι → Bool) → ℝ} (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    E (fun x => max (T r' h x - τ) 0) ≤ U_Phi Φ τ (E h) := by
  have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  have hEh : E h ∈ Icc (0 : ℝ) 1 :=
    ⟨E_nonneg_of fun x => (hh x).1, by simpa [E_const] using E_mono fun x => (hh x).2⟩
  -- Step 1: reduce `r'` to `r` by Markov contraction.
  refine (E_hinge_T_mono_r hr'0 hrr hr1 h τ).trans ?_
  -- Step 2: indicator `ψ = 1_{T_r h > τ}` with mean `α = E[ψ] ∈ [0, 1]`.
  let ψ : (ι → Bool) → ℝ := fun x => if τ < T r h x then 1 else 0
  have hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x => by
    dsimp [ψ]; split_ifs <;> norm_num
  have hEψ : E ψ ∈ Icc (0 : ℝ) 1 :=
    ⟨E_nonneg_of fun x => (hψ x).1, by simpa [E_const] using E_mono fun x => (hψ x).2⟩
  have hhinge : (fun x => max (T r h x - τ) 0) = fun x => (T r h x - τ) * ψ x := by
    funext x; dsimp [ψ]
    split_ifs with hlt
    · rw [mul_one, max_eq_left (by linarith)]
    · rw [mul_zero, max_eq_right (by linarith)]
  have hrewrite : E (fun x => (T r h x - τ) * ψ x) =
      (1 - τ) * E ψ - E (fun x => (1 - h x) * T r ψ x) := by
    have h1 : (fun x => (T r h x - τ) * ψ x) = fun x => T r h x * ψ x - τ * ψ x :=
      funext fun x => by ring
    have h2 : (fun x => (1 - h x) * T r ψ x) = fun x => T r ψ x - h x * T r ψ x :=
      funext fun x => by ring
    rw [h1, E_sub_fn, E_smul, ← E_mul_T_selfAdj r h ψ, h2, E_sub_fn, E_T]
    ring
  have h1mh : ∀ x, (1 - h x) ∈ Icc (0 : ℝ) 1 := fun x => ⟨by linarith [(hh x).2], by linarith [(hh x).1]⟩
  have hE1mh : E (fun x => 1 - h x) = 1 - E h := by
    rw [E_sub_fn, E_const]
  have htensor := two_point_tensor_mul hr_abs hΦ h1mh hψ
  rw [hE1mh] at htensor
  rw [hhinge, hrewrite]
  have hobj : (1 - τ) * E ψ - E (fun x => (1 - h x) * T r ψ x) ≤ lorenzObj Φ τ (E h) (E ψ) := by
    unfold lorenzObj; linarith
  exact hobj.trans (lorenzObj_le_U_Phi hΦ τ hEh hEψ)

/-- Box-uniform 1-function Lorenz bound: if `E[h] ≤ μ_hi ≤ 1`, then
`E[(T_{r'} h - τ)_+] ≤ U_Φ(τ; μ_hi)`. -/
theorem lorenz_one_func_box {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r' r : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {h : (ι → Bool) → ℝ} (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    {μ_hi : ℝ} (hμ_le : E h ≤ μ_hi) (hμ_hi1 : μ_hi ≤ 1) (τ : ℝ) :
    E (fun x => max (T r' h x - τ) 0) ≤ U_Phi Φ τ μ_hi := by
  have hEh : E h ∈ Icc (0 : ℝ) 1 :=
    ⟨E_nonneg_of fun x => (hh x).1, by simpa [E_const] using E_mono fun x => (hh x).2⟩
  have hμ_mem : μ_hi ∈ Icc (0 : ℝ) 1 := ⟨le_trans hEh.1 hμ_le, hμ_hi1⟩
  exact (lorenz_one_func hr'0 hrr hr1 hΦ hh τ).trans (monotoneOn_U_Phi hΦ τ hEh hμ_mem hμ_le)

section Channels

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **`b`-channel Lorenz bound** (Proposition 6.1(a)):
`E[(b - τ)_+] ≤ U_Φ(τ; B_hi)` for `b = T_{r'} d`, `d ∈ {0, 1}`, `E[d] ≤ B_hi ≤ 1`. -/
theorem lorenz_channel_b {r' r B_hi : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {d : (ι → Bool) → ℝ} (hd : ∀ z, d z ∈ Icc (0 : ℝ) 1)
    (hB_hi : E d ≤ B_hi) (hB_hi1 : B_hi ≤ 1) (τ : ℝ) :
    E (fun z => max (T r' d z - τ) 0) ≤ U_Phi Φ τ B_hi :=
  lorenz_one_func_box hr'0 hrr hr1 hΦ hd hB_hi hB_hi1 τ

/-- **`(1 - b)`-channel Lorenz bound** (Proposition 6.1(a)):
`E[(1 - b - τ)_+] ≤ U_Φ(τ; 1 - B_lo)` for `b = T_{r'} d`, `0 ≤ B_lo ≤ E[d]`. -/
theorem lorenz_channel_one_sub_b {r' r B_lo : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {d : (ι → Bool) → ℝ} (hd : ∀ z, d z ∈ Icc (0 : ℝ) 1)
    (hB_lo0 : 0 ≤ B_lo) (hB_lo : B_lo ≤ E d) (τ : ℝ) :
    E (fun z => max (1 - T r' d z - τ) 0) ≤ U_Phi Φ τ (1 - B_lo) := by
  have h1md : ∀ z, 1 - d z ∈ Icc (0 : ℝ) 1 := fun z => ⟨by linarith [(hd z).2], by linarith [(hd z).1]⟩
  have hT : ∀ z, T r' (fun y => 1 - d y) z = 1 - T r' d z := fun z => by
    rw [T_sub_fn, T_const]
  have hE : E (fun z => 1 - d z) = 1 - E d := by rw [E_sub_fn, E_const]
  have hrew : (fun z => max (1 - T r' d z - τ) 0) = fun z => max (T r' (fun y => 1 - d y) z - τ) 0 :=
    funext fun z => by rw [hT z]
  rw [hrew]
  exact lorenz_one_func_box hr'0 hrr hr1 hΦ h1md (by linarith) (by linarith) τ

/-- **Reflection-invariant `u`-channel Lorenz bound** (Proposition 6.1(a)):
`E[((u₁ - τ)_+ + (u₂ - τ)_+) / 2] ≤ U_Φ(τ; (1 - B_lo) / 2)`,
where `u₁ = (1 - b + a)/2`, `u₂ = (1 - b - a)/2`, `a = T_{r'} c`, `b = T_{r'} d`. -/
theorem lorenz_channel_u {r' r B_lo : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {c d : (ι → Bool) → ℝ}
    (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : E c = 0) (hB_lo0 : 0 ≤ B_lo) (hB_lo : B_lo ≤ E d) (τ : ℝ) :
    E (fun z => (max ((1 - T r' d z + T r' c z) / 2 - τ) 0 +
                 max ((1 - T r' d z - T r' c z) / 2 - τ) 0) / 2) ≤
      U_Phi Φ τ ((1 - B_lo) / 2) := by
  let u1_src : (ι → Bool) → ℝ := fun z => (1 - d z + c z) / 2
  let u2_src : (ι → Bool) → ℝ := fun z => (1 - d z - c z) / 2
  have hu1_mem : ∀ z, u1_src z ∈ Icc (0 : ℝ) 1 := fun z => by
    have hab := abs_le.mp (le_trans (le_add_of_nonneg_right (hd0 z)) (hcd_abs z))
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [u1_src]; constructor <;> linarith [hd0 z]
  have hu2_mem : ∀ z, u2_src z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [u2_src]; constructor <;> linarith [hd0 z]
  have hTu1 : ∀ z, T r' u1_src z = (1 - T r' d z + T r' c z) / 2 := fun z => by
    have h : u1_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y - d y) + c y) :=
      funext fun y => by dsimp [u1_src]; ring
    rw [h, T_smul, T_add, T_sub_fn, T_const]; ring
  have hTu2 : ∀ z, T r' u2_src z = (1 - T r' d z - T r' c z) / 2 := fun z => by
    have h : u2_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y - d y) - c y) :=
      funext fun y => by dsimp [u2_src]; ring
    rw [h, T_smul, T_sub_fn, T_sub_fn, T_const]; ring
  have hEu1 : E u1_src = (1 - E d) / 2 := by
    have h : u1_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y - d y) + c y) :=
      funext fun y => by dsimp [u1_src]; ring
    rw [h, E_smul, E_add, E_sub_fn, E_const, hc_bal]; ring
  have hEu2 : E u2_src = (1 - E d) / 2 := by
    have h : u2_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y - d y) - c y) :=
      funext fun y => by dsimp [u2_src]; ring
    rw [h, E_smul, E_sub_fn, E_sub_fn, E_const, hc_bal]; ring
  have hb1 := lorenz_one_func_box (μ_hi := (1 - B_lo) / 2) hr'0 hrr hr1 hΦ hu1_mem (by linarith) (by linarith) τ
  have hb2 := lorenz_one_func_box (μ_hi := (1 - B_lo) / 2) hr'0 hrr hr1 hΦ hu2_mem (by linarith) (by linarith) τ
  simp_rw [hTu1] at hb1
  simp_rw [hTu2] at hb2
  rw [← E_half_add]
  linarith

/-- **Reflection-invariant `v`-channel Lorenz bound** (Proposition 6.1(a)):
`E[((v₁ - τ)_+ + (v₂ - τ)_+) / 2] ≤ U_Φ(τ; (1 + B_hi) / 2)`,
where `v₁ = (1 + b + a)/2`, `v₂ = (1 + b - a)/2`, `a = T_{r'} c`, `b = T_{r'} d`. -/
theorem lorenz_channel_v {r' r B_hi : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {c d : (ι → Bool) → ℝ}
    (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : E c = 0) (hB_hi : E d ≤ B_hi) (hB_hi1 : B_hi ≤ 1) (τ : ℝ) :
    E (fun z => (max ((1 + T r' d z + T r' c z) / 2 - τ) 0 +
                 max ((1 + T r' d z - T r' c z) / 2 - τ) 0) / 2) ≤
      U_Phi Φ τ ((1 + B_hi) / 2) := by
  let v1_src : (ι → Bool) → ℝ := fun z => (1 + d z + c z) / 2
  let v2_src : (ι → Bool) → ℝ := fun z => (1 + d z - c z) / 2
  have hv1_mem : ∀ z, v1_src z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [v1_src]; constructor <;> linarith [hd0 z]
  have hv2_mem : ∀ z, v2_src z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [v2_src]; constructor <;> linarith [hd0 z]
  have hTv1 : ∀ z, T r' v1_src z = (1 + T r' d z + T r' c z) / 2 := fun z => by
    have h : v1_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + d y) + c y) :=
      funext fun y => by dsimp [v1_src]; ring
    rw [h, T_smul, T_add, T_add, T_const]; ring
  have hTv2 : ∀ z, T r' v2_src z = (1 + T r' d z - T r' c z) / 2 := fun z => by
    have h : v2_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + d y) - c y) :=
      funext fun y => by dsimp [v2_src]; ring
    rw [h, T_smul, T_sub_fn, T_add, T_const]; ring
  have hEv1 : E v1_src = (1 + E d) / 2 := by
    have h : v1_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + d y) + c y) :=
      funext fun y => by dsimp [v1_src]; ring
    rw [h, E_smul, E_add, E_add, E_const, hc_bal]; ring
  have hEv2 : E v2_src = (1 + E d) / 2 := by
    have h : v2_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + d y) - c y) :=
      funext fun y => by dsimp [v2_src]; ring
    rw [h, E_smul, E_sub_fn, E_add, E_const, hc_bal]; ring
  have hb1 := lorenz_one_func_box (μ_hi := (1 + B_hi) / 2) hr'0 hrr hr1 hΦ hv1_mem (by linarith) (by linarith) τ
  have hb2 := lorenz_one_func_box (μ_hi := (1 + B_hi) / 2) hr'0 hrr hr1 hΦ hv2_mem (by linarith) (by linarith) τ
  simp_rw [hTv1] at hb1
  simp_rw [hTv2] at hb2
  rw [← E_half_add]
  linarith

end Channels

/-! ## 5. Proposition 6.1(b): Separable 1-Step Bound `U_{b,1}(τ; β)` -/

/-- Lift of a section pair `(c, d)` on `ι → Bool` to `g(x₁, z) = c(z) + x₁ d(z)` on `Option ι → Bool`. -/
def sectionLift {ι : Type u} (c d : (ι → Bool) → ℝ) (x : Option ι → Bool) : ℝ :=
  c (fun i => x (some i)) + sgn (x none) * d (fun i => x (some i))

/-- Positive indicator `g_+(x) = (1 + g(x)) / 2` for `g(x₁, z) = c(z) + x₁ d(z)`. -/
noncomputable def sectionLiftPlus {ι : Type u} (c d : (ι → Bool) → ℝ) (x : Option ι → Bool) : ℝ :=
  (1 + sectionLift c d x) / 2

lemma T_sectionLift {ι : Type u} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (c d : (ι → Bool) → ℝ) (x₁ : Bool) (z : ι → Bool) :
    T r (sectionLift c d) (ocons x₁ z) = T r c z + r * sgn x₁ * T r d z := by
  rw [T_option]
  have h1 : (fun y => (sectionLift c d (ocons true y) + sectionLift c d (ocons false y)) / 2) = c := by
    funext y; simp [sectionLift, sgn]; ring
  have h2 : (fun y => (sectionLift c d (ocons true y) - sectionLift c d (ocons false y)) / 2) = d := by
    funext y; simp [sectionLift, sgn]
  rw [h1, h2]

lemma T_sectionLiftPlus {ι : Type u} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (c d : (ι → Bool) → ℝ) (x₁ : Bool) (z : ι → Bool) :
    T r (sectionLiftPlus c d) (ocons x₁ z) = (1 + T r c z + r * sgn x₁ * T r d z) / 2 := by
  have h : sectionLiftPlus c d = fun y => (1 / 2 : ℝ) * ((fun _ => (1 : ℝ)) y + sectionLift c d y) :=
    funext fun y => by dsimp [sectionLiftPlus]; ring
  rw [h, T_smul, T_add, T_const, T_sectionLift]; ring

/-- **Proposition 6.1(b) — Separable 1-Step Lorenz Bound:**
For `0 ≤ r' ≤ r ≤ 1`, `TwoPointValid r Φ`, and section functions `c, d` with `|c| + d ≤ 1`,
`0 ≤ d`, `E[c] = 0`, `β = E[d]`:
`E[(T_{r'} g_+ - τ)_+] ≤ U_{b,1}(τ; β)`. -/
theorem lorenz_separable_one_step {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r' r : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {c d : (ι → Bool) → ℝ}
    (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : E c = 0) (τ : ℝ) :
    E (fun x => max (T r' (sectionLiftPlus c d) x - τ) 0) ≤ U_b1 r Φ τ (E d) := by
  have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  have hr' := abs_le.mp hr_abs
  have hw1 : 0 ≤ (1 + r) / 4 := by linarith
  have hw2 : 0 ≤ (1 - r) / 4 := by linarith
  -- Step 1: Markov contraction reduces `r'` to `r`.
  refine (E_hinge_T_mono_r hr'0 hrr hr1 (sectionLiftPlus c d) τ).trans ?_
  -- Step 2: indicator `ψ = 1_{T_r g_+ > τ}`.
  set gP : (Option ι → Bool) → ℝ := sectionLiftPlus c d
  let ψ : (Option ι → Bool) → ℝ := fun x => if τ < T r gP x then 1 else 0
  have hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x => by dsimp [ψ]; split_ifs <;> norm_num
  set ψT : (ι → Bool) → ℝ := fun z => ψ (ocons true z)
  set ψF : (ι → Bool) → ℝ := fun z => ψ (ocons false z)
  set α_p : ℝ := E ψT
  set α_m : ℝ := E ψF
  have hψT : ∀ z, ψT z ∈ Icc (0 : ℝ) 1 := fun z => hψ _
  have hψF : ∀ z, ψF z ∈ Icc (0 : ℝ) 1 := fun z => hψ _
  have hαp : α_p ∈ Icc (0 : ℝ) 1 :=
    ⟨E_nonneg_of fun z => (hψT z).1, by simpa [E_const] using E_mono fun z => (hψT z).2⟩
  have hαm : α_m ∈ Icc (0 : ℝ) 1 :=
    ⟨E_nonneg_of fun z => (hψF z).1, by simpa [E_const] using E_mono fun z => (hψF z).2⟩
  -- Express `E[(T_r g_+ - τ)_+] = (1 - τ) (α_+ + α_-)/2 - E[(1 - g_+) T_r ψ]`.
  have hhinge : (fun x => max (T r gP x - τ) 0) = fun x => (T r gP x - τ) * ψ x := by
    funext x; dsimp [ψ]
    split_ifs with hlt
    · rw [mul_one, max_eq_left (by linarith)]
    · rw [mul_zero, max_eq_right (by linarith)]
  have hEψ : E ψ = (α_p + α_m) / 2 := E_option ψ
  have hrewrite : E (fun x => (T r gP x - τ) * ψ x) =
      (1 - τ) * ((α_p + α_m) / 2) - E (fun x => (1 - gP x) * T r ψ x) := by
    have h1 : (fun x => (T r gP x - τ) * ψ x) = fun x => T r gP x * ψ x - τ * ψ x :=
      funext fun x => by ring
    have h2 : (fun x => (1 - gP x) * T r ψ x) = fun x => T r ψ x - gP x * T r ψ x :=
      funext fun x => by ring
    rw [h1, E_sub_fn, E_smul, ← E_mul_T_selfAdj r gP ψ, h2, E_sub_fn, E_T, hEψ]
    ring
  -- Step 3: Condition on `(x₁, y₁)` and apply `(n - 1)`-dim tensorization to the fibers of `1 - g_+`.
  set A : (Option ι → Bool) → ℝ := fun x => 1 - gP x
  set AT : (ι → Bool) → ℝ := fun z => A (ocons true z)
  set AF : (ι → Bool) → ℝ := fun z => A (ocons false z)
  have hAT_mem : ∀ z, AT z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [AT, A, gP, sectionLiftPlus, sectionLift, sgn]
    constructor <;> linarith [hd0 z]
  have hAF_mem : ∀ z, AF z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [AF, A, gP, sectionLiftPlus, sectionLift, sgn]
    constructor <;> linarith [hd0 z]
  have hEAT : E AT = (1 - E d) / 2 := by
    have h : AT = fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z - d z) - c z) :=
      funext fun z => by dsimp [AT, A, gP, sectionLiftPlus, sectionLift, sgn]; ring
    rw [h, E_smul, E_sub_fn, E_sub_fn, E_const, hc_bal]; ring
  have hEAF : E AF = (1 + E d) / 2 := by
    have h : AF = fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + d z) - c z) :=
      funext fun z => by dsimp [AF, A, gP, sectionLiftPlus, sectionLift, sgn]; ring
    rw [h, E_smul, E_sub_fn, E_add, E_const, hc_bal]; ring
  have hcorr : E (fun x => A x * T r ψ x) =
      ((1 + r) / 4) * (E (fun z => AT z * T r ψT z) + E (fun z => AF z * T r ψF z)) +
      ((1 - r) / 4) * (E (fun z => AT z * T r ψF z) + E (fun z => AF z * T r ψT z)) := by
    rw [← corrExpect_mul, corrExpect_option]
    simp only [corrExpect_mul]; rfl
  have hTT := two_point_tensor_mul hr_abs hΦ hAT_mem hψT
  have hFF := two_point_tensor_mul hr_abs hΦ hAF_mem hψF
  have hTF := two_point_tensor_mul hr_abs hΦ hAT_mem hψF
  have hFT := two_point_tensor_mul hr_abs hΦ hAF_mem hψT
  rw [hEAT] at hTT hTF
  rw [hEAF] at hFF hFT
  have hlower :
      ((1 + r) / 4) * (Φ ((1 - E d) / 2) α_p + Φ ((1 + E d) / 2) α_m) +
      ((1 - r) / 4) * (Φ ((1 - E d) / 2) α_m + Φ ((1 + E d) / 2) α_p) ≤
      E (fun x => A x * T r ψ x) := by
    rw [hcorr]
    gcongr
  have hβ_mem : E d ∈ Icc (-1 : ℝ) 1 := by
    have hd0' : 0 ≤ E d := E_nonneg_of hd0
    have hd1' : E d ≤ 1 := by
      simpa [E_const] using E_mono (g := fun _ => (1 : ℝ)) fun z => by linarith [abs_nonneg (c z), hcd_abs z]
    exact ⟨by linarith, hd1'⟩
  rw [hhinge, hrewrite]
  have hobj : (1 - τ) * ((α_p + α_m) / 2) - E (fun x => (1 - gP x) * T r ψ x) ≤
      lorenzB1Obj r Φ τ (E d) α_p α_m := by
    unfold lorenzB1Obj; linarith
  exact hobj.trans (lorenzB1Obj_le_U_b1 hr_abs hΦ τ hβ_mem hαp hαm)

/-! ## 6. Proposition 6.1(c): Quarter-Weighted 4-Hinge `f`-Channel Cut -/

/-- **Proposition 6.1(c) — Quarter-Weighted 4-Hinge `f`-Channel Cut (including `r_box = 0`):**
For `0 ≤ r' ≤ r_box ≤ r ≤ 1`, `TwoPointValid r Φ`, and section functions `c, d` with
`|c| + d ≤ 1`, `0 ≤ d`, `E[c] = 0`, setting
`f₁(z) = (1 + T_{r'} c(z) + r_box T_{r'} d(z)) / 2` and
`f₂(z) = (1 + T_{r'} c(z) - r_box T_{r'} d(z)) / 2`, we have:
`E[((f₁ - τ)_+ + (1 - f₁ - τ)_+ + (f₂ - τ)_+ + (1 - f₂ - τ)_+) / 4] ≤ min (U_Φ(τ; 1/2)) (U_{b,1}(τ; E[d]))`. -/
theorem lorenz_f_channel_four_hinge {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r' r_box r : ℝ} (hr'0 : 0 ≤ r') (hr'box : r' ≤ r_box) (hboxr : r_box ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {c d : (ι → Bool) → ℝ}
    (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : E c = 0) (τ : ℝ) :
    let f1 : (ι → Bool) → ℝ := fun z => (1 + T r' c z + r_box * T r' d z) / 2
    let f2 : (ι → Bool) → ℝ := fun z => (1 + T r' c z - r_box * T r' d z) / 2
    E (fun z => (max (f1 z - τ) 0 + max (1 - f1 z - τ) 0 +
                 max (f2 z - τ) 0 + max (1 - f2 z - τ) 0) / 4) ≤
      min (U_Phi Φ τ (1 / 2)) (U_b1 r Φ τ (E d)) := by
  intro f1 f2
  -- Helper: bound for `g_+` (both `U_Φ(τ; 1/2)` and `U_{b,1}(τ; E d)`) at any `r'' ∈ [0, r]`.
  have hg_bounds : ∀ (c' : (ι → Bool) → ℝ),
      (∀ z, |c' z| + d z ≤ 1) → E c' = 0 →
      ∀ (r'' : ℝ), 0 ≤ r'' → r'' ≤ r →
        E (fun x => max (T r'' (sectionLiftPlus c' d) x - τ) 0) ≤
          min (U_Phi Φ τ (1 / 2)) (U_b1 r Φ τ (E d)) := by
    intro c' hc'd hc'_bal r'' hr''0 hr''r
    have hgP_mem : ∀ x, sectionLiftPlus c' d x ∈ Icc (0 : ℝ) 1 := fun x => by
      have h1 := abs_le.mp (show |c' (fun i => x (some i))| ≤ 1 - d (fun i => x (some i))
        by linarith [hc'd (fun i => x (some i))])
      dsimp [sectionLiftPlus, sectionLift]
      cases x none <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;>
        constructor <;> linarith [hd0 (fun i => x (some i))]
    have hEgP : E (sectionLiftPlus c' d) = 1 / 2 := by
      rw [E_option]
      have hT : (fun z => sectionLiftPlus c' d (ocons true z)) =
          fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + c' z) + d z) :=
        funext fun z => by dsimp [sectionLiftPlus, sectionLift, sgn]; ring
      have hF : (fun z => sectionLiftPlus c' d (ocons false z)) =
          fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + c' z) - d z) :=
        funext fun z => by dsimp [sectionLiftPlus, sectionLift, sgn]; ring
      rw [hT, hF, E_smul, E_smul, E_add, E_add, E_sub_fn, E_add, E_const, hc'_bal]
      ring
    apply le_min
    · have h1 := lorenz_one_func hr''0 hr''r hr1 hΦ hgP_mem τ
      rwa [hEgP] at h1
    · exact lorenz_separable_one_step hr''0 hr''r hr1 hΦ hc'd hd0 hc'_bal τ
  -- Degenerate endpoint `r_box = 0`: `r' = 0`, `f₁ = f₂ = 1/2 = T_0 g_+`.
  rcases eq_or_lt_of_le (le_trans hr'0 hr'box) with rfl | hbox_pos
  · have hr'eq : r' = 0 := le_antisymm hr'box hr'0
    subst hr'eq
    have hf1 : ∀ z, f1 z = 1 / 2 := fun z => by
      dsimp [f1]; rw [T_zero_eq_E, hc_bal]; ring
    have hf2 : ∀ z, f2 z = 1 / 2 := fun z => by
      dsimp [f2]; rw [T_zero_eq_E, hc_bal]; ring
    have hlhs : E (fun z => (max (f1 z - τ) 0 + max (1 - f1 z - τ) 0 +
                             max (f2 z - τ) 0 + max (1 - f2 z - τ) 0) / 4) =
        max (1 / 2 - τ) 0 := by
      have hconst : (fun z => (max (f1 z - τ) 0 + max (1 - f1 z - τ) 0 +
                               max (f2 z - τ) 0 + max (1 - f2 z - τ) 0) / 4) =
          fun _ => max (1 / 2 - τ) 0 := by
        funext z; rw [hf1 z, hf2 z]; ring_nf
      rw [hconst, E_const]
    have hT0g : E (fun x => max (T 0 (sectionLiftPlus c d) x - τ) 0) = max (1 / 2 - τ) 0 := by
      have hEgP : E (sectionLiftPlus c d) = 1 / 2 := by
        rw [E_option]
        have hT : (fun z => sectionLiftPlus c d (ocons true z)) =
            fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + c z) + d z) :=
          funext fun z => by dsimp [sectionLiftPlus, sectionLift, sgn]; ring
        have hF : (fun z => sectionLiftPlus c d (ocons false z)) =
            fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + c z) - d z) :=
          funext fun z => by dsimp [sectionLiftPlus, sectionLift, sgn]; ring
        rw [hT, hF, E_smul, E_smul, E_add, E_add, E_sub_fn, E_add, E_const, hc_bal]; ring
      have hpt : (fun x => max (T 0 (sectionLiftPlus c d) x - τ) 0) = fun _ => max (1 / 2 - τ) 0 :=
        funext fun x => by rw [T_zero_eq_E, hEgP]
      rw [hpt, E_const]
    rw [hlhs, ← hT0g]
    exact hg_bounds c hcd_abs hc_bal 0 le_rfl (le_trans hr'0 (le_trans hr'box hboxr))
  -- Non-degenerate case `0 < r_box ≤ r`: 3-step proof (partial-noise Jensen + reflection + contraction).
  have hratio : |r' / r_box| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hr'0 hbox_pos.le)]
    exact (div_le_one hbox_pos).mpr hr'box
  -- Step 1a: `E[((f₁ - τ)_+ + (f₂ - τ)_+)/2] ≤ E[(T_{r_box} g_+ - τ)_+]`.
  have hpart_pos : E (fun z => (max (f1 z - τ) 0 + max (f2 z - τ) 0) / 2) ≤
      E (fun x => max (T r_box (sectionLiftPlus c d) x - τ) 0) := by
    rw [← E_half_add, E_option]
    have h1 : ∀ z, f1 z = T (r' / r_box) (fun y => T r_box (sectionLiftPlus c d) (ocons true y)) z := by
      intro z
      have hinner : (fun y => T r_box (sectionLiftPlus c d) (ocons true y)) =
          fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + T r_box c y) + r_box * T r_box d y) :=
        funext fun y => by rw [T_sectionLiftPlus]; simp [sgn]; ring
      rw [hinner, T_smul, T_add, T_add, T_const, T_smul, T_T, T_T, div_mul_cancel₀ r' hbox_pos.ne']
      dsimp [f1]; ring
    have h2 : ∀ z, f2 z = T (r' / r_box) (fun y => T r_box (sectionLiftPlus c d) (ocons false y)) z := by
      intro z
      have hinner : (fun y => T r_box (sectionLiftPlus c d) (ocons false y)) =
          fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + T r_box c y) + (-r_box) * T r_box d y) :=
        funext fun y => by rw [T_sectionLiftPlus]; simp [sgn]; ring
      rw [hinner, T_smul, T_add, T_add, T_const, T_smul, T_T, T_T, div_mul_cancel₀ r' hbox_pos.ne']
      dsimp [f2]; ring
    have hJ1 := E_hinge_T_le hratio (fun y => T r_box (sectionLiftPlus c d) (ocons true y)) τ
    have hJ2 := E_hinge_T_le hratio (fun y => T r_box (sectionLiftPlus c d) (ocons false y)) τ
    simp_rw [← h1] at hJ1
    simp_rw [← h2] at hJ2
    linarith
  -- Step 1b + Step 2: reflection `c̃ = -c`, so `1 - f₁ = f₂(c̃)` and `1 - f₂ = f₁(c̃)`.
  let nc : (ι → Bool) → ℝ := fun z => -c z
  have hnc_abs : ∀ z, |nc z| + d z ≤ 1 := fun z => by dsimp [nc]; rw [abs_neg]; exact hcd_abs z
  have hnc_bal : E nc = 0 := by
    have : nc = fun z => (-1 : ℝ) * c z := funext fun z => by dsimp [nc]; ring
    rw [this, E_smul, hc_bal, mul_zero]
  have hTnc : ∀ (ρ : ℝ) (z : ι → Bool), T ρ nc z = -T ρ c z := fun ρ z => by
    have : nc = fun y => (-1 : ℝ) * c y := funext fun y => by dsimp [nc]; ring
    rw [this, T_smul]; ring
  have hpart_neg : E (fun z => (max (1 - f1 z - τ) 0 + max (1 - f2 z - τ) 0) / 2) ≤
      E (fun x => max (T r_box (sectionLiftPlus nc d) x - τ) 0) := by
    rw [← E_half_add, E_option]
    have h1 : ∀ z, 1 - f1 z = T (r' / r_box) (fun y => T r_box (sectionLiftPlus nc d) (ocons false y)) z := by
      intro z
      have hinner : (fun y => T r_box (sectionLiftPlus nc d) (ocons false y)) =
          fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + T r_box nc y) + (-r_box) * T r_box d y) :=
        funext fun y => by rw [T_sectionLiftPlus]; simp [sgn]; ring
      rw [hinner, T_smul, T_add, T_add, T_const, T_smul, T_T, T_T, div_mul_cancel₀ r' hbox_pos.ne', hTnc]
      dsimp [f1]; ring
    have h2 : ∀ z, 1 - f2 z = T (r' / r_box) (fun y => T r_box (sectionLiftPlus nc d) (ocons true y)) z := by
      intro z
      have hinner : (fun y => T r_box (sectionLiftPlus nc d) (ocons true y)) =
          fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + T r_box nc y) + r_box * T r_box d y) :=
        funext fun y => by rw [T_sectionLiftPlus]; simp [sgn]; ring
      rw [hinner, T_smul, T_add, T_add, T_const, T_smul, T_T, T_T, div_mul_cancel₀ r' hbox_pos.ne', hTnc]
      dsimp [f2]; ring
    have hJ1 := E_hinge_T_le hratio (fun y => T r_box (sectionLiftPlus nc d) (ocons false y)) τ
    have hJ2 := E_hinge_T_le hratio (fun y => T r_box (sectionLiftPlus nc d) (ocons true y)) τ
    simp_rw [← h1] at hJ1
    simp_rw [← h2] at hJ2
    linarith
  -- Step 3: combine via `hg_bounds` at `r'' = r_box ≤ r`.
  have hB1 := hg_bounds c hcd_abs hc_bal r_box hbox_pos.le hboxr
  have hB2 := hg_bounds nc hnc_abs hnc_bal r_box hbox_pos.le hboxr
  have havg : E (fun z => (max (f1 z - τ) 0 + max (1 - f1 z - τ) 0 +
                           max (f2 z - τ) 0 + max (1 - f2 z - τ) 0) / 4) =
      (E (fun z => (max (f1 z - τ) 0 + max (f2 z - τ) 0) / 2) +
       E (fun z => (max (1 - f1 z - τ) 0 + max (1 - f2 z - τ) 0) / 2)) / 2 := by
    rw [E_half_add]
    congr 1; funext z; ring
  rw [havg]
  linarith

end YuQ9.Ell


