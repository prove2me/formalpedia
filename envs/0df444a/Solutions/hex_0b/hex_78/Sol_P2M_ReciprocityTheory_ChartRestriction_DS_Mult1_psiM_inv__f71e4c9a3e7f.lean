-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_psiM_inv__f71e4c9a3e7f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:43.886935+00:00
-- url     : https://prove2.me/submissions/51c17926-c621-4f1f-ba38-391d0b7a67cd

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
import Definitions.hex_91.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroup
import Definitions.hex_4e.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDicho
import Definitions.hex_51.hex_a9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoG
import Theorems.hex_49.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_psiM_mul
import Theorems.hex_1c.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_psiM_one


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
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution {k r : ℕ} (u : Formalism.REAL.UJ (epsG k r)) : psiM k r u⁻¹ = (psiM k r u)⁻¹ := by
  exact (Matrix.inv_eq_right_inv (by rw [← psiM_mul, mul_inv_cancel, psiM_one])).symm
end ReciprocityTheory.ChartRestriction.DS.Mult1
