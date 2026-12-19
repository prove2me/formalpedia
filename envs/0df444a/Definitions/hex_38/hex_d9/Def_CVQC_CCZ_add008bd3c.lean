-- Prove2me | Definitions.hex_38.hex_d9.Def_CVQC_CCZ_add008bd3c
-- name    : CVQC_CCZ_add008bd3c
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:21:17.53318+00:00
-- url     : https://prove2.me/theorems/38d9e795-7d36-561c-8d7c-f02bb27dbb56
-- title:
--   CCZ Native Original Normalized Parent
-- statement:
--   - **CCZ Native Original Normalized Parent.** The normalized local retained parent. A zero local branch carries a zero column and receives zero incoming weight.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNormalizedParent](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNormalizedParent.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNormalizedParent.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_e3.hex_6b.Def_CVQC_CCZ_c77108addd



set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 5900

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical Matrix

private theorem plainMass_nonneg {A : Type*} [Fintype A] (ψ : A → ℂ) : 0 ≤ nativePlainMass ψ :=
  Finset.sum_nonneg fun x _ => sq_nonneg ‖ψ x‖

private theorem plainMass_smul {A : Type*} [Fintype A] (c : ℂ) (ψ : A → ℂ) :
    nativePlainMass (c • ψ) = ‖c‖ ^ 2 * nativePlainMass ψ := by
  simp only [nativePlainMass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem plainMass_eq_zero {A : Type*} [Fintype A] (ψ : A → ℂ) (h : nativePlainMass ψ = 0) : ψ = 0 := by
  funext x
  have hx : ‖ψ x‖ ^ 2 ≤ nativePlainMass ψ :=
    Finset.single_le_sum (f := fun y => ‖ψ y‖ ^ 2) (fun y _ => sq_nonneg ‖ψ y‖) (Finset.mem_univ x)
  rw [h] at hx
  have hn : ‖ψ x‖ = 0 := by nlinarith
  exact norm_eq_zero.mp hn

/-- The normalized local retained parent. A zero local branch carries
a zero column and receives zero incoming weight. -/
noncomputable def originalNormalizedParent {A : Type*} [Fintype A] (ψ : A → ℂ) : A → ℂ :=
  ((Real.sqrt (nativePlainMass ψ) : ℂ)⁻¹) • ψ

/-- Pull the exact squared norm of an arbitrary retained parent out
of its positive dyad before advancing the original physical frontier. -/
theorem originalNormalizedParent_factor {A : Type*} [Fintype A] (ψ : A → ℂ) :
    let w := nativePlainMass ψ
    let c : ℂ := Real.sqrt w
    ψ = c • originalNormalizedParent ψ ∧
      ‖c‖ ^ 2 = w ∧ nativePlainMass (originalNormalizedParent ψ) ≤ 1 := by
  intro w c
  have hn := plainMass_nonneg ψ
  have hw : ‖c‖ ^ 2 = w := by
    change ‖((Real.sqrt w : ℝ) : ℂ)‖ ^ 2 = w
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hn]
  refine ⟨?_,hw,?_⟩
  · by_cases h : w = 0
    · rw [plainMass_eq_zero ψ h]
      simp [originalNormalizedParent]
    · have hc : c ≠ 0 := by
        intro e
        apply h
        simpa only [e,norm_zero,zero_pow (by decide : 2 ≠ 0)] using hw.symm
      change ψ = c • (c⁻¹ • ψ)
      rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  · unfold originalNormalizedParent
    rw [plainMass_smul,norm_inv,inv_pow,hw]
    change w⁻¹ * w ≤ 1
    by_cases h : w = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]

/-- Keep every intermediate clear parent normalized. A zero branch
may use a fixed normalized fallback because its carried weight is zero. -/
noncomputable def originalUnitParent {A : Type*} [Fintype A] (ψ fallback : A → ℂ) : A → ℂ :=
  if nativePlainMass ψ = 0 then fallback else originalNormalizedParent ψ

theorem originalUnitParent_factor {A : Type*} [Fintype A] (ψ fallback : A → ℂ)
    (hFallback : nativePlainMass fallback = 1) :
    let w := nativePlainMass ψ
    let c : ℂ := Real.sqrt w
    let φ := originalUnitParent ψ fallback
    ψ = c • φ ∧ ‖c‖^2 = w ∧ nativePlainMass φ = 1 := by
  intro w c φ
  obtain ⟨hψ,hc,_⟩ := originalNormalizedParent_factor ψ
  refine ⟨?_,hc,?_⟩
  · by_cases h : nativePlainMass ψ = 0
    · have hZero : ψ = 0 := plainMass_eq_zero ψ h
      have hC : c = 0 := by dsimp only [c,w]; rw [h,Real.sqrt_zero,Complex.ofReal_zero]
      rw [hC,zero_smul,hZero]
    · simpa only [φ,originalUnitParent,if_neg h] using hψ
  · by_cases h : nativePlainMass ψ = 0
    · simpa only [φ,originalUnitParent,if_pos h] using hFallback
    · rw [show φ = originalNormalizedParent ψ from if_neg h]
      unfold originalNormalizedParent
      rw [plainMass_smul,norm_inv,inv_pow,hc]
      exact inv_mul_cancel₀ h

end QSampVerif.TriorthogonalCCZ


