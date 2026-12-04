-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.jInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:12:20.165363+00:00
-- url     : https://prove2.me/submissions/f1a81d19-14ce-4516-be57-055873df105d

import Mathlib
import Definitions.hex_cb.hex_27.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_Interface
import Definitions.hex_44.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_IsIntegralOfRoot
import Definitions.hex_c9.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormLeOneOfIntegralInt
import Definitions.hex_59.hex_e4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJInt
import Theorems.hex_0d.hex_b6.Thm_ReciprocityTheory_ChartRestriction_L1_norm_le_one_of_root
import Theorems.hex_e4.hex_bb.Thm_ReciprocityTheory_ChartRestriction_L1_cm1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.Th1.CM
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution : JInt := by
  intro d L hsf hd hL l _ ι
  obtain ⟨P, hm, hP⟩ := cm1 d L hsf hd hL
  refine norm_le_one_of_root P hm ?_
  have h := congrArg (ι : ℂ →+* ℂ_[l]) hP
  rw [Polynomial.hom_eval₂, map_zero] at h
  rw [← h]
  congr 1
  exact Subsingleton.elim _ _
end ReciprocityTheory.ChartRestriction.L1
