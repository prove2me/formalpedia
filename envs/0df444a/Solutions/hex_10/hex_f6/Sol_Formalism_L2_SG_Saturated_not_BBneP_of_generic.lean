-- Prove2me | solution 1 for Formalism.L2.SG.Saturated.not_BBneP_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:32:28.938322+00:00
-- url     : https://prove2.me/submissions/89e7c648-116f-48e4-97ba-b28b9772eb66

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}
namespace Formalism.L2.SG.Saturated
theorem _root_.solution {g : ℕ} {F' : LFlag S r T'} (h : IsGeneric Λ g F F')
    (P : HeightOneSpectrum (𝓞 E)) : ¬ BBneP Λ g F F' P := by
  rintro ⟨h1, h2⟩
  obtain ⟨ξ, hξ, hP⟩ := h
  by_cases hg : ((g : 𝓞 E) ∈ P.asIdeal)
  · exact h1 hg ξ hξ ((hP P).1 hg)
  · exact h2 hg ((hP P).2 hg)
end Formalism.L2.SG.Saturated
