-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.E_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:48.316813+00:00
-- url     : https://prove2.me/submissions/474b2bc8-4e05-4261-a418-9726780bf739

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable (p : Fin n → Mat C N) (E : Fin n → Fin n → Mat C N)
variable {p E}
namespace LateralTheory.DivDb.RepPf
theorem _root_.solution {R : Subalgebra C (Mat C N)} (hp : Sys p) (hM : MUnits R p E) (i j : Fin n) :
    E i j * p j = E i j := by
  calc E i j * p j = (p i * E i j * p j) * p j := by rw [hM.2.2.1 i j]
    _ = p i * E i j * (p j * p j) := by simp only [mul_assoc]
    _ = E i j := by rw [(hp.1.idem j).eq, hM.2.2.1 i j]
end LateralTheory.DivDb.RepPf
