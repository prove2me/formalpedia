-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.RK_or
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:11:15.43127+00:00
-- url     : https://prove2.me/submissions/ff47a9c9-cf4a-40f9-b539-6875fcd37ef2

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
import Theorems.hex_0d.hex_d8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_RK_val
import Theorems.hex_0a.hex_9e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_dvd_of_not_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
include Y
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (x : X.G.Kf) : x ∈ RK X ∨ ∃ o : X.G.O, x⁻¹ = vpK X * algebraMap X.G.O X.G.Kf o := by
  rcases RK_val Y x with h | h
  · exact Or.inl h
  · by_cases hx : x ∈ RK X
    · exact Or.inl hx
    · right
      obtain ⟨o', ho'⟩ := h
      have hnu : ¬ IsUnit o' := by
        rintro ⟨w, rfl⟩
        apply hx
        refine ⟨↑w⁻¹, ?_⟩
        rw [map_units_inv, ho', inv_inv]
      obtain ⟨o, rfl⟩ := dvd_of_not_unit hnu
      exact ⟨o, by rw [← ho', map_mul]⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
