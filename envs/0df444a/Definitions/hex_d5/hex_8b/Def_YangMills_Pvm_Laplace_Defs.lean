-- Prove2me | Definitions.hex_d5.hex_8b.Def_YangMills_Pvm_Laplace_Defs
-- name    : YangMills_Pvm_Laplace_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:59:56.544931+00:00
-- url     : https://prove2.me/theorems/d58bf845-4d0b-5ef4-b8f1-9a400f5fbd2e
-- title:
--   Laplace kernel on the nonnegative spectral sector
-- statement:
--   For time $t$ and a spectral coordinate $r$, define the nonnegative-sector Laplace kernel by $$k_t(r)=\begin{cases}e^{-tr},&r\ge0,\\0,&r<0.\end{cases}$$
--
--   The cutoff makes $k_t$ bounded on the whole real line when $t\ge0$. The bundle establishes its measurability and the uniform estimate $\lVert k_t(r)\rVert\le1$. It makes no boundedness assertion for the unmodified exponential on the negative real line.
-- source:
--   Indicator-sector specialization for the bounded spectral integral identity of Ezzeri Esa, lean-spectral-theory, `PVM.inner_integral_self`: https://github.com/savarin/lean-spectral-theory/blob/d19e279f0ab244657f02ce678e8d67fa69e2f407/Spectral/PVM/Unbounded.lean#L175-L181 . The cutoff kernel and its two elementary interface lemmas are the local adapter; no transfer-semigroup result is attributed to that source.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

namespace YangMills.SpectralAudit.PvmBridge

open MeasureTheory Set

/-- The Laplace kernel cut off to the nonnegative spectral sector. The cutoff
makes the function globally bounded; no boundedness is asserted for the raw
exponential on the negative real line. -/
noncomputable def nonnegativeLaplaceKernel (t : ℝ) : ℝ → ℂ :=
  (Ici 0).indicator (fun r : ℝ => (Real.exp (-t * r) : ℂ))

/-- The nonnegative-sector Laplace kernel is measurable. -/
theorem measurable_nonnegativeLaplaceKernel (t : ℝ) :
    Measurable (nonnegativeLaplaceKernel t) := by
  apply Measurable.indicator _ measurableSet_Ici
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable

/-- For nonnegative physical time, the cutoff Laplace kernel has norm at most one. -/
theorem norm_nonnegativeLaplaceKernel_le_one {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    ‖nonnegativeLaplaceKernel t r‖ ≤ 1 := by
  by_cases hr : r ∈ Ici (0 : ℝ)
  · rw [nonnegativeLaplaceKernel, Set.indicator_of_mem hr, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hr)
  · rw [nonnegativeLaplaceKernel, Set.indicator_of_notMem hr, norm_zero]
    exact zero_le_one

end YangMills.SpectralAudit.PvmBridge


