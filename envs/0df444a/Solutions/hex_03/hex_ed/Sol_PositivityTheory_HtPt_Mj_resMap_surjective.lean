-- Prove2me | solution 1 for PositivityTheory.HtPt.Mj.resMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:45:21.425213+00:00
-- url     : https://prove2.me/submissions/80bf5138-168b-495c-b150-49665acd3b08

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
namespace PositivityTheory.HtPt.Mj
theorem _root_.solution (ι : H →* T) (A : Subalgebra R (T → R)) : Function.Surjective (resMap ι A) := by
  rintro ⟨_, f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩
end PositivityTheory.HtPt.Mj
