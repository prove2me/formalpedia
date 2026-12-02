-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.thetaSectionPointwiseNormSq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:21:06.323233+00:00
-- url     : https://prove2.me/submissions/32238f93-b55d-4901-b9c3-baa6c4d921d5

import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Definitions.hex_c9.hex_96.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThetaSectionPointwiseNormSqEq
import Theorems.hex_5d.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_norm_uc_sq
import Theorems.hex_01.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_norm_sq_alt
import Theorems.hex_86.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_self_re
import Theorems.hex_95.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_hK_of
import Theorems.hex_30.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_sq_decomp
import Theorems.hex_1c.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_I2_HC_one
import Theorems.hex_72.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_self_re
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) (s : (Fin 1 → Vsp X.dim) → ℂ) (v : Vsp X.dim) :
    X.ptN2 1 s (fun _ => v) = ‖zmG I s v‖ ^ 2 *
      Real.exp (-(2 * Real.pi) * ‖uc (IR I) v‖ ^ 2 - Real.pi * ‖p2 (IR I) v‖ ^ 2) := by
  have hK := hK_of hI
  rw [PT.ptN2, HC_one, Hf_self_re, zmG, norm_mul, Complex.norm_exp, mul_pow, mul_assoc,
    ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  have hA := norm_sq_decomp hK v
  simp only [norm_sq_alt, Finset.sum_add_distrib] at hA
  have hB : (-(Real.pi / 2 : ℂ) * S (IR I) v).re =
      -(Real.pi / 2) * (∑ k, (z (IR I) k v).re ^ 2 - ∑ k, (z (IR I) k v).im ^ 2) := by
    rw [S, ← Finset.sum_sub_distrib, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Complex.mul_re, pow_two]
  rw [hB, norm_uc_sq hI v, hA]
  push_cast
  ring
end ReciprocityTheory.ChartRestriction.G.I2.ZM
