-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FSInv_measurable_lineOf_fe8aef0ef799
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:54:42.212392+00:00
-- url     : https://prove2.me/submissions/a05201c9-8ef2-4117-a02a-b9e44a4ace7e

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_19.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PAmbChart
import Theorems.hex_66.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_CP_lineOf_of_ne_f95b1b2080c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ENNReal
open MeasureTheory Set
noncomputable section
open GroundTheory.Heights₂.Heights.FSInv
open CP
variable {N : ℕ}
namespace GroundTheory.Heights₂.Heights.FSInv
theorem _root_.solution : Measurable (lineOf (N := N)) := by
  refine measurable_of_continuousOn_compl_singleton 0 ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict ({0}ᶜ : Set (Fin (N + 1) → ℂ)) (lineOf (N := N)) =
      Projectivization.mk' ℂ ∘ (fun v : ({0}ᶜ : Set (Fin (N + 1) → ℂ)) =>
        (⟨v.1, v.2⟩ : {v : Fin (N + 1) → ℂ // v ≠ 0})) := by
    funext v
    exact lineOf_of_ne v.2
  rw [this]
  exact ProjTopology.continuous_mk'.comp (continuous_subtype_val.subtype_mk _)
end GroundTheory.Heights₂.Heights.FSInv
