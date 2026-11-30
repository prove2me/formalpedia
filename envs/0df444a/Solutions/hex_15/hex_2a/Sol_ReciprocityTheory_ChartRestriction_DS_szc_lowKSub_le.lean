-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.szc_lowKSub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:29.714132+00:00
-- url     : https://prove2.me/submissions/60f0771e-a67d-4c8f-a899-ef971dabc382

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_45.hex_94.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayleyA
import Definitions.hex_5e.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayley
import Theorems.hex_cb.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_szc_kType_conj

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
    (hV : V ∈ Formalism.REAL.Kset ε) (hUV : U * V = 1) (hVU : V * U = 1) (lam : Fin n → ℝ) :
    Formalism.MainNotions.S.lowKSub ε lam (fun g => σ (U * g * V)) ≤ Formalism.MainNotions.S.lowKSub ε lam σ := by
  unfold Formalism.MainNotions.S.lowKSub
  exact sSup_le_sSup (fun S hS => szc_kType_conj hσ hU hV hUV hVU hS)
end ReciprocityTheory.ChartRestriction.DS
