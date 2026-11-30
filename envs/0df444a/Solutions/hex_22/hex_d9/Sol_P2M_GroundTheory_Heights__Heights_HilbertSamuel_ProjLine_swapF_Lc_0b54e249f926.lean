-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_swapF_Lc_0b54e249f926
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:45:38.149274+00:00
-- url     : https://prove2.me/submissions/eaee6090-a4fd-4eee-b6cf-9677a7d27841

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
import Theorems.hex_9c.hex_89.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_uF_ne_zero_b4955b87c003
import Theorems.hex_ef.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_swapF_uF_d0a4b633f3df
import Theorems.hex_4d.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_aeval_Lc_zero_66938292c603
import Theorems.hex_a4.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_aeval_Lc_one_30487fb9fd8f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
theorem _root_.solution (j : Fin 2) : swapF (aeval y (Lc j)) = (uF ^ 2)⁻¹ * aeval y (Lc j) := by
  have hu := uF_ne_zero
  fin_cases j
  · show swapF (aeval y (Lc 0)) = _ * aeval y (Lc 0)
    rw [aeval_Lc_zero, swapF_uF]
    field_simp
  · show swapF (aeval y (Lc 1)) = _ * aeval y (Lc 1)
    rw [aeval_Lc_one, map_add, map_one, map_pow, swapF_uF]
    field_simp
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
