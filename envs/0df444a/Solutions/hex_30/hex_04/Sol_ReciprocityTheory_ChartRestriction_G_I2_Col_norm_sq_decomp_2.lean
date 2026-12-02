-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.Col.norm_sq_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:22:23.342074+00:00
-- url     : https://prove2.me/submissions/b789ae73-d9ad-49ae-8408-606d029a917e

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_86.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_self_re
import Theorems.hex_24.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {ι : Type} [Fintype ι]
variable (K : Submodule ℝ (EuclideanSpace ℂ ι))
variable {K}
variable (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
include hK
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ k, ‖z K k v‖ ^ 2 + ‖p2 K v‖ ^ 2 := by
  have h := congrArg Complex.re (Hf_decomp hK v v)
  rw [Hf_self_re, Complex.add_re, Hf_self_re, Complex.re_sum] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
end ReciprocityTheory.ChartRestriction.G.I2.Col
