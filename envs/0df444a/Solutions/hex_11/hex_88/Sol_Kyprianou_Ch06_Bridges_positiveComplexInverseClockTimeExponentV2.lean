-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.positiveComplexInverseClockTimeExponentV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:58:27.64808+00:00
-- url     : https://prove2.me/submissions/2d8e64ac-84ad-4354-b4e0-5ae8e54a6cb1

import Theorems.hex_2c.hex_76.Thm_Kyprianou_Ch06_realExponentOfNonnegativeExponential
import Theorems.hex_0c.hex_d8.Thm_Kyprianou_Ch06_finiteClockPositiveDiscountExponent
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The killed inverse-clock exponent at a strictly positive real discount is positive real. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (L : NNReal → Omega → NNReal)
    (hmono : ∀ᵐ w ∂P, Monotone (fun t => L t w))
    (p : ℝ) (hp : 0 < p) (k : ℂ)
    (hLaw : ∀ s : NNReal,
      (∫ w, let t := inverseLocalTime L s w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(p:ℂ)*(((t.untopD 0:NNReal):ℝ):ℂ)) ∂P) =
      Complex.exp (-((s:ℝ):ℂ)*k)) :
    k = (k.re:ℂ) ∧ 0 < k.re := by
  let r (s : NNReal) (w : Omega) : ℝ :=
    let t := inverseLocalTime L s w
    if t = ⊤ then 0 else Real.exp (-p*((t.untopD 0:NNReal):ℝ))
  have he (s : NNReal) : Complex.exp (-((s:ℝ):ℂ)*k) =
      Complex.ofReal (∫ w, r s w ∂P) := by
    rw [← hLaw s]
    have hI : (∫ w, (r s w : ℂ) ∂P) = Complex.ofReal (∫ w, r s w ∂P) := integral_ofReal
    rw [← hI]
    apply integral_congr_ae
    filter_upwards with w
    dsimp [r]
    split_ifs
    · simp
    · rw [Complex.ofReal_exp]
      push_cast
      rfl
  have hn (s : NNReal) : 0 ≤ ∫ w, r s w ∂P := by
    apply integral_nonneg
    intro w
    dsimp [r]
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hk := realExponentOfNonnegativeExponential k
    (fun t => ⟨∫ w, r t w ∂P, hn t, he t⟩)
  refine ⟨hk, finiteClockPositiveDiscountExponent P L hmono p k.re hp (fun t => ?_)⟩
  have ht := he t
  rw [hk, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp] at ht
  exact Complex.ofReal_injective ht.symm
