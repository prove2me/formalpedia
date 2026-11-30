-- Prove2me | solution 1 for LateralTheory.DivDb.ChainPf.dAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:51:39.290351+00:00
-- url     : https://prove2.me/submissions/83e44870-13df-4d58-8280-b0522e921822

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ChainPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N M : ℕ}
namespace LateralTheory.DivDb.ChainPf
theorem _root_.solution (f g : MP C N) (x Y : Mat C N) :
    dAt (f * g) x Y = ev x f * dAt g x Y + ev x g * dAt f x Y := by
  simp only [dAt, Derivation.leibniz, smul_eq_mul, ev, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]
end LateralTheory.DivDb.ChainPf
