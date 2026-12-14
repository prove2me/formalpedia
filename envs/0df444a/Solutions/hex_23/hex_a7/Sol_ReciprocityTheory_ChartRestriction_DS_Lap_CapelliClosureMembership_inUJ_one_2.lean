-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership.inUJ_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:52.138754+00:00
-- url     : https://prove2.me/submissions/3a1f0e7e-8540-461b-8828-692650c03392

import Mathlib
import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_4b.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_WhittakerZeroStatement
import Definitions.hex_50.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferA
import Definitions.hex_8e.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_TopContDiffOn
import Definitions.hex_c3.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapValA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) : inUJ ε (1 : Matrix (Fin n) (Fin n) ℂ) := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
