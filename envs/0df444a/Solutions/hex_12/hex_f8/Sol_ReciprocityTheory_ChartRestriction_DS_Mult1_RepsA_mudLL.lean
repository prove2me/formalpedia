-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.mudLL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:34:31.583171+00:00
-- url     : https://prove2.me/submissions/8466d6fd-1c58-46c7-a19e-1d7b4cf278a3

import Definitions.hex_a0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepsA
import Definitions.hex_df.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepsB
import Theorems.hex_d6.hex_0c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_zero_ne_last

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
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k : ℕ}
variable (hk : 1 ≤ k) (d : ℂ)
include hk
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
theorem _root_.solution : mud k d (Fin.last k) (Fin.last k) = d := by
  have h0 := zero_ne_last hk
  unfold mud
  rw [if_neg (fun h => h0 h.1.symm), if_neg (fun h => h0 h.2.symm), if_neg (fun h => h0 h.1.symm),
    if_pos ⟨rfl, rfl⟩]
end ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
