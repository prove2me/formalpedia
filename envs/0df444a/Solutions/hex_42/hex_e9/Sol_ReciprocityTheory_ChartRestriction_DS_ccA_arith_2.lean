-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.ccA_arith
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:25:55.17057+00:00
-- url     : https://prove2.me/submissions/295b8f0d-9496-4441-965e-429af267ed35

import Definitions.hex_af.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefEmbed
import Definitions.hex_32.hex_a2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_PoleMatch
import Definitions.hex_21.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsDSSigLam
import Definitions.hex_29.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumIrr
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CcARatioZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open MeasureTheory
theorem solution {a b r r₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a / b ≤ r) (h2 : b / a ≤ r₂)
    (hm : r * r₂ = 1) : a / b = r := by 
  have hr2 : 0 < r₂ := lt_of_lt_of_le (div_pos hb ha) h2
  have hprod : (a / b) * (b / a) = 1 := by field_simp
  have hle1 : 1 ≤ (a / b) * r₂ := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left h2 (div_nonneg ha.le hb.le)
  have hle2 : (a / b) * r₂ ≤ 1 := by
    rw [← hm]
    exact mul_le_mul_of_nonneg_right h1 hr2.le
  exact mul_right_cancel₀ hr2.ne' (by linarith)
