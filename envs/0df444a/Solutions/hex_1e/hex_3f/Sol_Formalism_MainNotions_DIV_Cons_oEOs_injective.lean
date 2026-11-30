-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Cons.oEOs_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:55:50.607908+00:00
-- url     : https://prove2.me/submissions/f8f73996-bf7e-4939-b039-1ed8d88cc67d

import Mathlib
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
variable (D : D7) (hinj : Function.Injective D.what₂.OtoLL)
namespace Formalism.MainNotions.DIV.Cons
theorem _root_.solution : Function.Injective (oEOs D hinj) := by
  intro x y hxy
  have h : D.what₂.OtoLL (oEOsFun D x) = D.what₂.OtoLL (oEOsFun D y) := by
    change D.what₂.OtoLL (oEOs D hinj x) = D.what₂.OtoLL (oEOs D hinj y)
    rw [hxy]
  rw [oEOsFun_spec, oEOsFun_spec, RingHom.comp_apply, RingHom.comp_apply] at h
  exact FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E (D.embE.injective h)
end Formalism.MainNotions.DIV.Cons
