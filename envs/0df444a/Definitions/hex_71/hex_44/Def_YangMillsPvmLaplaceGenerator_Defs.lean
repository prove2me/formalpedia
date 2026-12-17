-- Prove2me | Definitions.hex_71.hex_44.Def_YangMillsPvmLaplaceGenerator_Defs
-- name    : YangMillsPvmLaplaceGenerator_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:49:15.673141+00:00
-- url     : https://prove2.me/theorems/714461ae-4286-5efc-a2d7-4be61a413efe
-- title:
--   Spectral Laplace and positive-coordinate derivative objects
-- statement:
--   This bundle gives the bounded spectral operator determined by the nonnegative-sector Laplace kernel, the positive real coordinate, and its right derivative quotient. For $h>0$, the quotient is $(k_0-k_h)/h$, where $k_t(r)=\mathbf 1_{[0,\infty)}(r)e^{-tr}$. The derivative-quotient operator is assigned zero outside positive time, where only its right-sided limit will be used.
--
--   These are functional-calculus objects. They are not an identification with a physical Yang–Mills transfer operator.
-- source:
--   Definitions are a local specialization of the bounded PVM integral in Ezzeri Esa, `lean-spectral-theory`, revision d19e279f0ab244657f02ce678e8d67fa69e2f407: https://github.com/savarin/lean-spectral-theory/tree/d19e279f0ab244657f02ce678e8d67fa69e2f407/Spectral/PVM . The nonnegative Laplace kernel is the already published interface `Definitions.Def_YangMills_Pvm_Laplace_Defs`; the positive coordinate, quotient, and conditional operator are additional local adapters, not claims quoted as original upstream theorems.

import Definitions.hex_d5.hex_8b.Def_YangMills_Pvm_Laplace_Defs
import Definitions.hex_b7.hex_91.Def_Spectral_PVM_Integral

namespace YangMills.SpectralAudit.PvmBridge

open MeasureTheory Set Filter Function Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The bounded nonnegative-sector Laplace spectral operator. -/
noncomputable def spectralLaplace [CompleteSpace E]
    (E_pvm : PVM E) (t : ℝ) (ht : 0 ≤ t) : E →L[ℂ] E :=
  E_pvm.integral (nonnegativeLaplaceKernel t)
    (measurable_nonnegativeLaplaceKernel t)
    ⟨1, norm_nonnegativeLaplaceKernel_le_one ht⟩

/-- Projection of the real coordinate onto the nonnegative spectral sector. -/
noncomputable def nonnegativeCoordinate : ℝ → ℂ :=
  (Ici 0).indicator (fun r : ℝ => (r : ℂ))

/-- The positive coordinate is measurable. -/
theorem nonnegativeCoordinate_measurable : Measurable nonnegativeCoordinate :=
  Complex.continuous_ofReal.measurable.indicator measurableSet_Ici

/-- Right-difference quotient of the nonnegative-sector Laplace kernel at zero. -/
noncomputable def laplaceDifferenceQuotient (h r : ℝ) : ℂ :=
  (nonnegativeLaplaceKernel 0 r - nonnegativeLaplaceKernel h r) / (h : ℂ)

/-- The right-difference quotient is measurable. -/
theorem laplaceDifferenceQuotient_measurable (h : ℝ) :
    Measurable (laplaceDifferenceQuotient h) :=
  ((measurable_nonnegativeLaplaceKernel 0).sub
    (measurable_nonnegativeLaplaceKernel h)).div_const _

/-- Each positive step makes the right-difference quotient globally bounded. -/
theorem laplaceDifferenceQuotient_bounded {h : ℝ} (hh : 0 < h) :
    ∃ C, ∀ r, ‖laplaceDifferenceQuotient h r‖ ≤ C := by
  refine ⟨2 / h, fun r => ?_⟩
  calc
    ‖laplaceDifferenceQuotient h r‖ =
        ‖nonnegativeLaplaceKernel 0 r - nonnegativeLaplaceKernel h r‖ / h := by
      rw [laplaceDifferenceQuotient, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hh]
    _ ≤ 2 / h := (div_le_div_iff_of_pos_right hh).mpr (by
      calc
        _ ≤ ‖nonnegativeLaplaceKernel 0 r‖ + ‖nonnegativeLaplaceKernel h r‖ :=
          norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add
          (norm_nonnegativeLaplaceKernel_le_one (le_refl 0) r)
          (norm_nonnegativeLaplaceKernel_le_one hh.le r)
        _ = 2 := by norm_num)

/-- The derivative-quotient operator, assigned zero outside positive time. -/
noncomputable def laplaceDerivativeOperator [CompleteSpace E]
    (E_pvm : PVM E) (h : ℝ) : E →L[ℂ] E :=
  if hh : 0 < h then
    E_pvm.integral (laplaceDifferenceQuotient h)
      (laplaceDifferenceQuotient_measurable h)
      (laplaceDifferenceQuotient_bounded hh)
  else 0

end YangMills.SpectralAudit.PvmBridge


