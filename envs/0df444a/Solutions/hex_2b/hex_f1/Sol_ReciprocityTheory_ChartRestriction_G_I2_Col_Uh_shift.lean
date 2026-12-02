-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.Uh_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:05:49.103874+00:00
-- url     : https://prove2.me/submissions/ba7b6aa9-24be-471a-8dd6-25d146f15478

import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift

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
theorem _root_.solution (X : PT E) (q : ℕ) (a : Vsp X.dim) (G : Vsp X.dim → ℂ) (v : Vsp X.dim) :
    Uh X q a G (v + a) = (X.eps a : ℂ) ^ q * cexp (q * Real.pi * Hf v a + q * Real.pi * Hf a a / 2) * G v := by
  have hH : Hf (v + a) a = Hf v a + Hf a a := by
    simp only [Hf, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  simp only [Uh, Uq, add_sub_cancel_right, hH]
  have he : (q : ℂ) * Real.pi * (Hf v a + Hf a a) - q * Real.pi * Hf a a / 2 =
      q * Real.pi * Hf v a + q * Real.pi * Hf a a / 2 := by ring
  rw [he]; ring
end ReciprocityTheory.ChartRestriction.G.I2.Col
