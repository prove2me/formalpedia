-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.dSW_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:59:23.24591+00:00
-- url     : https://prove2.me/submissions/bc3c8053-2f7f-4f29-bf25-250babfc03d2

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_65.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_KsetMulConj
import Theorems.hex_d3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_dSW_cons
import Theorems.hex_d2.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_dS_smul_vec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution (c : ℂ) (w : List (Matrix (Fin n) (Fin n) ℂ)) (v : H) :
    dSW σ w (c • v) = c • dSW σ w v := by
  induction w with
  | nil => rfl
  | cons X w ih => rw [dSW_cons, dSW_cons, ih, dS_smul_vec]
end ReciprocityTheory.ChartRestriction.DS.DecInf
