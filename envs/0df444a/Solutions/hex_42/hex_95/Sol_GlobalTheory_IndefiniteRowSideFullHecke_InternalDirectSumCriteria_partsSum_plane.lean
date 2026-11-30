-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.partsSum_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:07:17.928908+00:00
-- url     : https://prove2.me/submissions/d7b169ff-321e-4c21-96f4-d45792e54244

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
open Formalism.BasicNotions
universe u v
namespace GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
theorem _root_.solution (R : Ranks) :
    PartsSum R (fun _ => ℂ × ℂ)
      (fun _ (b : Bool) => cond b (LinearMap.range (LinearMap.inl ℂ ℂ ℂ)) (LinearMap.range (LinearMap.inr ℂ ℂ ℂ))) := by
  intro j _ _
  have h := LinearMap.isCompl_range_inl_inr (R := ℂ) (M := ℂ) (M₂ := ℂ)
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_pair (i := true) (j := false) (by simp) (by intro k; cases k <;> simp)]
    exact h.disjoint
  · rw [iSup_bool_eq]
    exact h.sup_eq_top
end GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
