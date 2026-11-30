-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.fhTau_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:41:57.165421+00:00
-- url     : https://prove2.me/submissions/f7b88ec0-383e-4991-acbc-4025929f3d7b

import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a6.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution [FiniteDimensional ℂ H] (π : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H))
    (hU : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k)) π) : Continuous (fhTau π hU) := by
  apply continuous_induced_rng.2
  change Continuous fun g : KG (fun _ : Fin k => true) => π (toMK g)
  rw [continuous_clm_apply]
  intro v
  have hc : Continuous fun g : KG (fun _ : Fin k => true) => toMK g :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact (hU.2.2 v).comp_continuous hc (fun g => g.1.2)
end ReciprocityTheory.ChartRestriction.DS.HW
