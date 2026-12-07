-- Prove2me | solution 2 for PositivityTheory.HtPt.Mj.mem_quotOrder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:09.378663+00:00
-- url     : https://prove2.me/submissions/ef991828-10ce-41e5-8390-a6cec82d14bc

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
  exact Iff.rfl
