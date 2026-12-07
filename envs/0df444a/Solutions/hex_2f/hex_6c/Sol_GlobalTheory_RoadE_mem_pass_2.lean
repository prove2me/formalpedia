-- Prove2me | solution 2 for GlobalTheory.RoadE.mem_pass
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:06:21.555486+00:00
-- url     : https://prove2.me/submissions/aaf485b3-cea7-4109-a817-c748077ce21e

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CMVal
open GlobalTheory GlobalTheory.RoadE
variable {E : Type} [Field E] [NumberField E]
theorem solution (t : E) (c : Ideal (OF E)) (y : (Af E)ˣ) (x : Fin 2 → maximalRealSubfield E) :
    x ∈ pass t c y ↔ ptE t x ∈ lattice c y := by 
  exact Iff.rfl
