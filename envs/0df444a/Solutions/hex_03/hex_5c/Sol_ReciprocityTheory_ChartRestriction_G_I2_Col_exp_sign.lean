-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.exp_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:38:37.218235+00:00
-- url     : https://prove2.me/submissions/0a406fce-2b18-43d7-87f1-09fc60f482ff

import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Definitions.hex_3e.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropASt
import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (q : ℕ) (k : ℤ) :
    cexp (-(Real.pi * q * (k : ℝ)) * I) = (((-1 : ℝ) ^ k : ℝ) : ℂ) ^ q := by
  have e1 : (-(Real.pi * q * (k : ℝ)) * I : ℂ) = ((-(Real.pi * q * k) : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : Real.pi * q * k = ((q * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [e1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, e2,
    Real.cos_int_mul_pi, Real.sin_int_mul_pi, neg_zero, Complex.ofReal_zero, zero_mul, add_zero,
    ← Complex.ofReal_pow]
  congr 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm]
end ReciprocityTheory.ChartRestriction.G.I2.Col
