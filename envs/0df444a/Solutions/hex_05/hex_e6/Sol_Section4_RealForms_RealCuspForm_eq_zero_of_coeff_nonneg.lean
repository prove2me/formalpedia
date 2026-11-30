-- Prove2me | solution 1 for Section4.RealForms.RealCuspForm.eq_zero_of_coeff_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:32.639816+00:00
-- url     : https://prove2.me/submissions/6fbb2120-bc46-44f1-8657-a05d194e520b

import Definitions.hex_f8.hex_1a.Def_Section4_LSeriesPositivity
import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.LFunction
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Theorems.hex_c0.hex_62.Thm_Section4_RealForms_RealCuspForm_exists_coeff_neg

set_option autoImplicit false
open Filter Set
open scoped ComplexOrder MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms Section4.RealForms.RealCuspForm
variable {k : ℤ}
namespace Section4.RealForms.RealCuspForm
theorem _root_.solution (hk : 0 < k) (f : RealCuspForm k)
    (hnonneg : ∀ n, 0 ≤ coeff f n) :
    f = 0 := by
  by_contra hf
  obtain ⟨n, _, hn⟩ := exists_coeff_neg hk f hf
  exact (not_lt_of_ge (hnonneg n)) hn
end Section4.RealForms.RealCuspForm
