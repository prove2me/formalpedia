-- Prove2me | solution 3 for GlobalTheory.RoadE.mem_pass
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:39.347454+00:00
-- url     : https://prove2.me/submissions/1332e364-e5bd-4e80-bf84-87ae2be5fbab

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold pass; try unfold ptE; try unfold lattice; first | tauto | simp_all | grind | aesop)
