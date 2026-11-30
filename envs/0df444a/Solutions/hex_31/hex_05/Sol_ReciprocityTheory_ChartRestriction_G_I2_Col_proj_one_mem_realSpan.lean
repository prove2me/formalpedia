-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.proj_one_mem_realSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:58:31.330658+00:00
-- url     : https://prove2.me/submissions/9dd823d8-b1da-4d49-b39c-6ea89c64ae39

import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Theorems.hex_ce.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_z_im_Ip
import Theorems.hex_6a.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_e_mem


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
variable (X : PT E) (I : Submodule ℤ (Vsp X.dim))
variable {X I}
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {x : Vsp X.dim} (hx : x ∈ Ip X I) : p1 (IR I) x ∈ IR I := by
  refine Submodule.sum_mem _ fun k _ => ?_
  have : z (IR I) k x = ((z (IR I) k x).re : ℂ) := by
    apply Complex.ext <;> simp [z_im_Ip hx]
  rw [this, Complex.coe_smul]
  exact Submodule.smul_mem _ _ (e_mem _ k)
end ReciprocityTheory.ChartRestriction.G.I2.Col
