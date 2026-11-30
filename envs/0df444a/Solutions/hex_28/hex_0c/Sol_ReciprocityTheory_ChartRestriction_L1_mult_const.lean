-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.mult_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T22:29:05.380103+00:00
-- url     : https://prove2.me/submissions/af859371-ea57-4c5d-8520-c16463b82c40

import Mathlib
import Definitions.hex_eb.hex_0c.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgDefs
import Definitions.hex_83.hex_08.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CoeffOneSubstOfConstantCoeffEqZero
import Theorems.hex_57.hex_ce.Thm_ReciprocityTheory_ChartRestriction_L1_uSer_const
import Theorems.hex_ad.hex_64.Thm_ReciprocityTheory_ChartRestriction_L1_constantCoeff_C_mul_weierstrassLog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
variable {K : Type} [Field K] (g2 g3 : K)
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (b : K) : constantCoeff ((uSer g2 g3).subst (C b * lgS g2 g3)) = 0 := by
  have hs := constantCoeff_C_mul_weierstrassLog g2 g3 b
  have ha : HasSubst (C b * lgS g2 g3) := HasSubst.of_constantCoeff_zero hs
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' ha, finsum_eq_single _ 0]
  · simp [uSer_const]
  · intro d hd
    simp [map_pow, hs, zero_pow hd]
end ReciprocityTheory.ChartRestriction.L1
