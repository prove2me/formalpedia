-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_CycleCount__pow_eig_1ef2485255d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:51:28.732853+00:00
-- url     : https://prove2.me/submissions/4839a579-a66e-49bb-919f-a59d98351137

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8c.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowEig
import Definitions.hex_ed.hex_b1.Def_Development_EtaleCohomology_DivisorCycles_CycleCount2
import Theorems.hex_84.hex_de.Thm_UpperTheory_Reformulated_B_Qp8_pow_eig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycleCount₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
namespace LateralTheory.DivDb.CycleCount₂
theorem _root_.solution (y : Mat C N) (l : C) (w : Fin N → C) (h : y *ᵥ w = l • w) (m : ℕ) :
    (y ^ m) *ᵥ w = l ^ m • w :=
  _root_.UpperTheory.Reformulated.B.Qp8.pow_eig y l w h m
end LateralTheory.DivDb.CycleCount₂
