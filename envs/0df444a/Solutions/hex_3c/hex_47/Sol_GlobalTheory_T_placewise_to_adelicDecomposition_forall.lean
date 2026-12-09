-- Prove2me | solution 1 for GlobalTheory.T.placewise_to_adelicDecomposition_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:41:40.804247+00:00
-- url     : https://prove2.me/submissions/d4688952-9b0e-4b51-8122-09be1c2eb234

import Mathlib
import Definitions.hex_21.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacewiseToAdelicDecompositionForall
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_4f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacewiseToAdelicDecompositionForallStatement
import Theorems.hex_60.hex_cc.Thm_GlobalTheory_FinPl_placesToAdeles_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.PlacesToAdeles D := by
  first | exact @GlobalTheory.FinPl.placesToAdeles_all | exact GlobalTheory.FinPl.placesToAdeles_all | (intros; apply GlobalTheory.FinPl.placesToAdeles_all <;> assumption)
end _root_.GlobalTheory.T
