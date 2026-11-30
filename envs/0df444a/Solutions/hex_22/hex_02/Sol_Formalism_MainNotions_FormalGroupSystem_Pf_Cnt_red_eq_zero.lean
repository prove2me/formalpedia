-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.red_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:11:46.648497+00:00
-- url     : https://prove2.me/submissions/844f29a1-a37d-4bf3-9768-36491346a3cf

import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Theorems.hex_d0.hex_8b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_red_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
variable {π : W}
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
theorem _root_.solution (h : Res π F) (w : Fin n → W) : red F n w = 0 ↔ ∃ w' : Fin n → W, w = π • w' := by
  constructor
  · intro h0
    have : ∀ i, π ∣ w i := fun i => (h.ker _).1 (congrFun h0 i)
    choose w' hw' using this
    exact ⟨w', funext hw'⟩
  · rintro ⟨w', rfl⟩
    funext i
    rw [red_apply]
    exact (h.ker _).2 ⟨w' i, rfl⟩
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
