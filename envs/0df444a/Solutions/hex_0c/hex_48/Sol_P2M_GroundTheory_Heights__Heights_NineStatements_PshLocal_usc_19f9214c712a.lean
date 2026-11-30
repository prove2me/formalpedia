-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_usc_19f9214c712a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:45:37.174075+00:00
-- url     : https://prove2.me/submissions/e7bb2b93-6aa9-4bc1-a9da-197484fdda36

import Mathlib
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_ca.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StPshLocal
import Definitions.hex_f8.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPshLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology Set Real
noncomputable section
variable {D : ℕ} {U : Set (Fin D → ℂ)} {φ : (Fin D → ℂ) → ℝ}
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace PshLocal
theorem _root_.solution
    (hloc : ∀ p ∈ U, ∃ W : Set (Fin D → ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ IsPsh W φ) :
    UpperSemicontinuousOn φ U := by
  intro x hx y hy
  obtain ⟨W, hWo, hxW, -, hW⟩ := hloc x hx
  have h := hW.1 x hxW y hy
  rw [hWo.nhdsWithin_eq hxW] at h
  exact nhdsWithin_le_nhds h
end PshLocal
end GroundTheory.Heights₂.Heights.NineStatements
