-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.szc_conj_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:17:09.83759+00:00
-- url     : https://prove2.me/submissions/61de9b89-043a-4a89-ab95-33683fcb00f3

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_45.hex_94.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayleyA
import Definitions.hex_5e.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayley
import Theorems.hex_fc.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_szc_Kset_UJ
import Theorems.hex_80.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_szc_Kset_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
  {U V : Matrix (Fin n) (Fin n) ℂ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) (hU : U ∈ Formalism.REAL.Kset ε)
    (hV : V ∈ Formalism.REAL.Kset ε) (hVU : V * U = 1) {t : Matrix (Fin n) (Fin n) ℂ}
    (ht : t ∈ Formalism.REAL.Kset ε) (v : H) : σ (U * t * V) (σ U v) = σ U (σ t v) := by
  have hUtV : U * t * V ∈ Formalism.REAL.Kset ε := szc_Kset_mul (szc_Kset_mul hU ht) hV
  have e : U * t * V * U = U * t := by rw [Matrix.mul_assoc (U * t), hVU, Matrix.mul_one]
  calc σ (U * t * V) (σ U v) = σ (U * t * V * U) v := by
        rw [hσ.1.2 _ (szc_Kset_UJ hUtV) U (szc_Kset_UJ hU), ContinuousLinearMap.comp_apply]
    _ = σ (U * t) v := by rw [e]
    _ = σ U (σ t v) := by
        rw [hσ.1.2 U (szc_Kset_UJ hU) t (szc_Kset_UJ ht), ContinuousLinearMap.comp_apply]
end ReciprocityTheory.ChartRestriction.DS
