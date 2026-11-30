-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RelativeIndexFlags.xflag_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:09:43.094996+00:00
-- url     : https://prove2.me/submissions/d23e7bfc-3919-432b-8f18-389d3183ff06

import Mathlib
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
import Definitions.hex_c5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_XflagEqMap
import Theorems.hex_05.hex_f1.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_e_of_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r : ℕ}
variable {T' : E} {F₁ F₂ : LFlag S r T'} {g : S.V ≃ₗ[E] S.V}
namespace Formalism.L2.SG.Pf.RelativeIndexFlags
theorem _root_.solution (hfr : ∀ a, frame F₂ a = g (frame F₁ a)) (j : ℕ) :
    Xflag F₂ j = (Xflag F₁ j).map (g : S.V →ₗ[E] S.V) := by
  have he : F₂.fl.e = fun i => g (F₁.fl.e i) := funext (e_of_frame hfr)
  show Submodule.span E (F₂.fl.e '' _) = (Submodule.span E (F₁.fl.e '' _)).map _
  rw [Submodule.map_span, Set.image_image, he]
  rfl
end Formalism.L2.SG.Pf.RelativeIndexFlags
