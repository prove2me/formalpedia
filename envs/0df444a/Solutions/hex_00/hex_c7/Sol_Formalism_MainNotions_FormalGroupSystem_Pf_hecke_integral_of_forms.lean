-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.hecke_integral_of_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:28:59.554246+00:00
-- url     : https://prove2.me/submissions/a9321742-83a3-46c5-ba7e-0e7e32e8cefa

import Definitions.hex_09.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RelativePresentationOfD7
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
import Theorems.hex_c8.hex_77.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sum_ite_single
import Theorems.hex_51.hex_4c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_form_of_place

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
variable {X Y}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hF : FormB X Y) (hE : EntCondition X Y) (h2U : VolumeRatio₂ D X Y) : MassRatio₂ D X := by
  classical
  unfold MassRatio₂
  intro v j hj G hG
  have hP : ∀ v', PlaceB X Y j v' 0
      (if v' = v then X.gv v (j + 1) - X.alEven v else X.g0v v' (j + 1)) := by
    intro v'
    by_cases hv : v' = v
    · subst hv
      rw [if_pos rfl]
      exact Or.inl ⟨rfl, Or.inr le_rfl⟩
    · rw [if_neg hv]
      exact Or.inl ⟨rfl, Or.inl (h2U v' j hj)⟩
  have h := form_of_place hF hE j hj (fun _ => 0) []
    (fun v' => if v' = v then X.gv v (j + 1) - X.alEven v else X.g0v v' (j + 1)) List.nodup_nil
    (fun _ => Nat.zero_le _) (fun _ _ => rfl) hP G hG
  beta_reduce at h
  rw [sum_ite_single] at h
  exact h
end Formalism.MainNotions.FormalGroupSystem.Pf
