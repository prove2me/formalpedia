-- Prove2me | solution 1 for Formalism.IndefR.Eqv.infPart_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:12:07.601314+00:00
-- url     : https://prove2.me/submissions/59dc2a70-6348-47ae-ab92-2740430b225e

import Definitions.hex_9d.hex_d8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaSquareIntegrable
import Mathlib
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_7a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobFrame
import Theorems.hex_8f.hex_d1.Thm_Formalism_IndefR_Eqv_cEi_infPart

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
theorem _root_.solution (x : AE D) : infPart D x = 0 ↔ ∀ a, (cED D x a).1 = 0 := by
  rw [← (cEi D).map_eq_zero_iff (x := infPart D x), cEi_infPart]
  constructor
  · intro h a
    exact congrFun h a
  · intro h
    funext a
    exact h a
end Formalism.IndefR.Eqv
