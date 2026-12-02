-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.lowestKType_shift_inv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:14:26.883044+00:00
-- url     : https://prove2.me/submissions/c716e758-0576-4336-a534-6e7b68ee7831

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
theorem _root_.solution (ε : Fin n → Bool) (ν : Fin n → ℝ) : lowK ε (ν + rhoC ε - rhoN ε) = ν  := by
  unfold ReciprocityTheory.ChartRestriction.DS.lowK
  abel

