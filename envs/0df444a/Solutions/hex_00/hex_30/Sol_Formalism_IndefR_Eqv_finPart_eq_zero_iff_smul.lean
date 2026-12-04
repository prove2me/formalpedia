-- Prove2me | solution 1 for Formalism.IndefR.Eqv.finPart_eq_zero_iff_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:20:22.961311+00:00
-- url     : https://prove2.me/submissions/73f29735-b943-4b65-8350-33818489221c

import Definitions.hex_9d.hex_d8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaSquareIntegrable
import Mathlib
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_7a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobFrame
import Theorems.hex_8b.hex_7f.Thm_Formalism_IndefR_Eqv_finPart_eq_zero_iff
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (x : AE D) : finPart D x = 0 ↔ eInf D • x = x := by
  rw [finPart_eq_zero_iff, ← (cED D).injective.eq_iff, map_smul]
  constructor
  · intro h
    funext a
    show eInf D * cED D x a = cED D x a
    exact Prod.ext (show 1 * (cED D x a).1 = (cED D x a).1 from one_mul _)
      (show 0 * (cED D x a).2 = (cED D x a).2 by rw [h a, zero_mul])
  · intro h a
    have h2 : 0 * (cED D x a).2 = (cED D x a).2 := congrArg Prod.snd (congrFun h a)
    rw [zero_mul] at h2
    exact h2.symm
end Formalism.IndefR.Eqv
