-- Prove2me | solution 1 for GlobalTheory.MomOne.cmLatticeHermitianForm_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:39:48.706522+00:00
-- url     : https://prove2.me/submissions/c4f6a44f-5f17-44ba-a80a-ff3a393b267f

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_67.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne
namespace GlobalTheory.MomOne
theorem _root_.solution (d : ℕ) (x y z : ℂ) : h1 d (x + y) z = h1 d x z + h1 d y z := by
  simp only [h1]; ring
end GlobalTheory.MomOne
