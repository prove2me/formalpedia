-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.expand_sign_cycleRange_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:11.853869+00:00
-- url     : https://prove2.me/submissions/b2e392db-d649-4483-b4d9-4b9c817dc801

import Definitions.hex_d9.hex_2a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_RowCol
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
open ReciprocityTheory.ChartRestriction.DS
variable {𝒰 : Type*} [Ring 𝒰] [Algebra ℂ 𝒰] {m : ℕ} (E : Fin (m + 1) → Fin (m + 1) → 𝒰)
theorem solution (c : Fin (m + 1)) :
    (((Equiv.Perm.sign (Fin.cycleRange c).symm : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ (c : ℕ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
