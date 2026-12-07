-- Prove2me | solution 2 for Formalism.MainNotions.DIV.Inh.XT.symm_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:12:46.641967+00:00
-- url     : https://prove2.me/submissions/086f32d2-d190-41ed-8baf-b17ab5c1ac5b

import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField Formalism.MainNotions
theorem solution (D : D7) {Y : Type} [AddCommGroup Y] [Module (𝓞 D.host.E) Y] (c : 𝓞 D.host.E) (χ : XT D Y) :
    (XT.mk D Y).symm (c • χ) = integersConjugation D c • (XT.mk D Y).symm χ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
