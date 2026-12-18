-- Prove2me | Definitions.hex_af.hex_54.Def_YuQ9_E805b
-- name    : YuQ9_E805b
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T01:57:33.591486+00:00
-- url     : https://prove2.me/theorems/af547901-ffc0-5cd9-ae0f-b84b73609bfa
-- title:
--   YuQ9.E805b: the five Direct Lifts of the q=1/2 theorem into YuQ9.Spec.Sq (1/2)
-- statement:
--   The clean rebuild of the E-chain gate. The body is the five Direct-Lift theorems from upstream browse/YuQ9/Bridge/Defs.lean lines 191-240, byte-identical to the vetted v9 body (only the |rho| notation is rewritten as bare (abs rho)), preceded by the three helpers expect_eq_yuhalf, isBounded_of_isBoolean and abs_noiseOp_le_one. The import header is the whole change: Definitions.Def_YuQ9_SpecLite (13 KB) replaces Definitions.Def_YuQ9_E798 (118 KB); Definitions.Def_YuQ9_SpecSanityLite (24 KB) replaces Definitions.Def_YuQ9_E804 (57 KB); Definitions.Def_QStab_Fourier_Basic supplies QStab.abs_T_le_one and the QStab vocabulary, and is the same card the certified chain already imports, so no namespace is declared twice; the two Proved theorem modules supply the full-range q=1/2 fact.

import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
import Definitions.hex_f2.hex_e9.Def_YuQ9_SpecSanityLite
import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Theorems.hex_9e.hex_b7.Thm_YuHalf_yuHalfFullBounded
import Theorems.hex_a7.hex_dc.Thm_YuHalf_yuHalfFullBoundedEq

namespace YuQ9.Bridge

open YuQ9.Spec
open YuQ9.SpecSanity

/-! ## Zero-Overhead Bridge `YuQ9.Spec` to `YuHalf.Spec` -/

theorem expect_eq_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = YuHalf.Spec.expect f := rfl

/-! ## Basic Properties of `expect` and `noiseOp` -/

theorem isBounded_of_isBoolean {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBoolean f) :
    IsBounded f := by
  intro x
  rcases hf x with h | h <;> rw [h] <;> norm_num

theorem abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} (hρ : (abs ρ) ≤ 1) {f : (Fin N → Bool) → ℝ}
    (hf : IsBounded f) (x : Fin N → Bool) : (abs (noiseOp ρ f x)) ≤ 1 :=
  QStab.abs_T_le_one hρ hf x

/-! ## Direct Lifts of `YuHalf` (`q = 1/2`) into `YuQ9.Spec.Sq (1 / 2)` -/

/-- For any bounded `f` and `(abs ρ) ≤ 1`, `E[S_{1/2}(T_ρ f)] - S_{1/2}((abs ρ)) = YuHalf.Spec.deficit ρ f`. -/
theorem expect_Sq_half_sub_eq_deficit {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBounded f)
    {ρ : ℝ} (hρ : (abs ρ) ≤ 1) :
    expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) - Sq (1 / 2) (abs ρ) =
      YuHalf.Spec.deficit ρ f := by
  unfold YuHalf.Spec.deficit
  rw [Sq_half_eq_D (by rwa [abs_abs]), expect_eq_yuhalf]
  congr 1
  unfold YuHalf.Spec.expect
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Sq_half_eq_D (abs_noiseOp_le_one hρ hf x)

/-- Lift of `YuHalf.yuHalfFullBounded` to `YuQ9.Spec.Sq (1 / 2)`. -/
theorem sq_half_le_expect_bounded {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbd : IsBounded f) (hρ : (abs ρ) ≤ 1) :
    Sq (1 / 2) (abs ρ) ≤ expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) := by
  have h := YuHalf.yuHalfFullBounded N f ρ hbal hbd hρ
  linarith [expect_Sq_half_sub_eq_deficit hbd hρ]

/-- Lift of `YuHalf.yuHalfFullBoolean` to `YuQ9.Spec.Sq (1 / 2)`. -/
theorem sq_half_le_expect_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hρ : (abs ρ) ≤ 1) :
    Sq (1 / 2) (abs ρ) ≤ expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) :=
  sq_half_le_expect_bounded hbal (isBounded_of_isBoolean hB) hρ

/-- Lift of `YuHalf.yuHalfFullBoundedEq` to `YuQ9.Spec.Sq (1 / 2)`. -/
theorem sq_half_eq_iff_dictator_bounded {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbd : IsBounded f) (hρ0 : 0 < (abs ρ)) (hρ1 : (abs ρ) < 1) :
    expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) = Sq (1 / 2) (abs ρ) ↔ IsDictator f := by
  have h := YuHalf.yuHalfFullBoundedEq N f ρ hbal hbd hρ0 hρ1
  rw [← expect_Sq_half_sub_eq_deficit hbd hρ1.le, sub_eq_zero] at h
  exact h

/-- Lift of `YuHalf.yuHalfFullBooleanEq`: for a balanced Boolean non-dictator `f` and
`0 < ρ < 1`, `S_{1/2}(ρ) < E[S_{1/2}(T_ρ f)]` strictly. -/
theorem sq_half_lt_expect_boolean_of_not_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Sq (1 / 2) ρ < expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) := by
  have habs : (abs ρ) = ρ := abs_of_pos hρ0
  have hle := sq_half_le_expect_boolean hbal hB (by rw [habs]; exact hρ1.le)
  have hne : expect (fun x => Sq (1 / 2) (noiseOp ρ f x)) ≠ Sq (1 / 2) (abs ρ) := by
    intro heq
    exact hnd ((sq_half_eq_iff_dictator_bounded hbal (isBounded_of_isBoolean hB)
      (by rwa [habs]) (by rwa [habs])).mp heq)
  rw [habs] at hle hne
  exact lt_of_le_of_ne hle hne.symm


end YuQ9.Bridge


