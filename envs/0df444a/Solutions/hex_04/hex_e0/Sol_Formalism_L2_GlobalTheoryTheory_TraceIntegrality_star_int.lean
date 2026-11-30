-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.star_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:35.03177+00:00
-- url     : https://prove2.me/submissions/ef5bc4a3-655d-4afd-abb3-444284149a6e

import Definitions.hex_f5.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTie
import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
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
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (a : 𝓞 E) : star (a : E) ∈ (algebraMap (𝓞 E) E).range := by
  exact ⟨RingOfIntegers.mapRingHom (starRingEnd E) a, rfl⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
