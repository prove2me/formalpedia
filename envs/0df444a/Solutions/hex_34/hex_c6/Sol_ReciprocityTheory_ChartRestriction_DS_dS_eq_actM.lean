-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.dS_eq_actM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T14:29:11.021637+00:00
-- url     : https://prove2.me/submissions/1dbc382e-253e-48d2-bfed-f5dbc58be98c

import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS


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
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hD : IsDerivedOn ε σ D E) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (v : D) :
    dS σ X v = ((actM E X v : D) : H) := by
  unfold dS
  exact (hD.deriv X hX v).deriv
end ReciprocityTheory.ChartRestriction.DS
