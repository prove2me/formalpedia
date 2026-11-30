-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.MFix.gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:17:21.560446+00:00
-- url     : https://prove2.me/submissions/bea934d7-f013-423e-b228-aaeb537fd7db

import Definitions.hex_03.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_L2BoundedOnSmooth
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Definitions.hex_93.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConv
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
import Definitions.hex_08.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PhiIntegrable
import Theorems.hex_83.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MFix_nR_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open ReciprocityTheory.ChartRestriction.DS.Mult1.MFix
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.MFix
theorem _root_.solution (hk : 1 ≤ k) (X : SigData k r) (ha : aM k r ≤ X.a) : AS k r + 1 ≤ min X.a X.a - AG k r - 1 := by
  have hn := nR_ge (r := r) hk
  unfold aM at ha
  unfold AS AG
  rw [min_self]
  have h2 : nR k r ^ 2 * 2 ≤ nR k r ^ 3 := by nlinarith [sq_nonneg (nR k r)]
  have h3 : (4 : ℝ) ≤ nR k r ^ 2 := by nlinarith
  nlinarith
end ReciprocityTheory.ChartRestriction.DS.Mult1.MFix
