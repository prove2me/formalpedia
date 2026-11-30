-- Prove2me | solution 1 for P2M_ThreeSum_TernaryCoverRegularity_reindex_symm__dc387cbb7851
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:00:56.248938+00:00
-- url     : https://prove2.me/submissions/57e12f69-7064-4a39-a460-afdbfc987364

import Definitions.hex_83.hex_52.Def_Submission_ThreeSum_TernaryCoverLocal
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic
import Definitions.hex_8f.hex_c6.Def_Submission_ThreeSum_TernaryCoverRegularity
import Theorems.hex_5e.hex_f7.Thm_ThreeSum_TernaryCoverRegularity_left_mapEdge
import Theorems.hex_d6.hex_19.Thm_ThreeSum_TernaryCoverRegularity_right_mapEdge
import Theorems.hex_e2.hex_12.Thm_ThreeSum_TernaryCoverRegularity_output_mapEdge
import Theorems.hex_e8.hex_07.Thm_ThreeSum_TernaryCoverRegularity_reindex_symm
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
attribute [local simp] ThreeSum.HashFamily.hashMap_apply


attribute [local simp] ThreeSum.TernaryCoverRegularity.left_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.right_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.output_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.reindex_symm

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryCoverRegularity
open Finset TernaryJointType TernaryCoverLocal
variable {L : ℕ}
namespace ThreeSum.TernaryCoverRegularity
theorem _root_.solution (σ : Equiv.Perm (Fin L)) (w : TritWord L) :
    reindex σ (reindex σ.symm w) = w := by
  funext i
  simp [reindex]
end ThreeSum.TernaryCoverRegularity
