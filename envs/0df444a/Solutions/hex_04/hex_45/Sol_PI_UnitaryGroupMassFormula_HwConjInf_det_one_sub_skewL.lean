-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.det_one_sub_skewL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:50:50.954854+00:00
-- url     : https://prove2.me/submissions/884dccfa-228f-4f34-bf36-52aace83cf43

import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
import Definitions.hex_6b.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensitySecondBound
import Definitions.hex_c6.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensityFirstBound
import Theorems.hex_a4.hex_cb.Thm_PI_UnitaryGroupMassFormula_HwConjInf_det_mapMatrix
import Theorems.hex_90.hex_6c.Thm_PI_UnitaryGroupMassFormula_HwConjInf_map_skewL
import Theorems.hex_9f.hex_85.Thm_PI_UnitaryGroupMassFormula_HwConjInf_isUnit_det_one_sub
import Theorems.hex_b4.hex_e0.Thm_PI_UnitaryGroupMassFormula_HwConjInf_skewOf_skew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
variable [IsCMField L]
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution (b : Matrix (Fin n) (Fin n) L) : (1 - skewL b).det ≠ 0 := by
  intro h0
  let w0 : InfinitePlace L := Classical.arbitrary _
  apply (isUnit_det_one_sub (skewOf_skew (zOf b) w0)).ne_zero
  rw [← map_skewL, ← map_one w0.embedding.mapMatrix, ← map_sub, det_mapMatrix, h0, map_zero]
end PI.UnitaryGroupMassFormula.HwConjInf
