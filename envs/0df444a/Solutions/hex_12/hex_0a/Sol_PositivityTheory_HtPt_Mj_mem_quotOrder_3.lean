-- Prove2me | solution 3 for PositivityTheory.HtPt.Mj.mem_quotOrder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:01:00.921862+00:00
-- url     : https://prove2.me/submissions/edeb6c05-3984-443b-bf99-2297ae220aa0

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_a3.hex_60.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MjBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mj
variable {R : Type} [CommRing R]
variable {X Y Z : Type}
variable {T H : Type} [CommGroup T] [CommGroup H]
theorem solution {π : T →* H} {A : Subalgebra R (T → R)} {g : H → R} :
    g ∈ quotOrder π A ↔ (fun t => g (π t)) ∈ A := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold quotOrder; first | tauto | simp_all | grind | aesop)
