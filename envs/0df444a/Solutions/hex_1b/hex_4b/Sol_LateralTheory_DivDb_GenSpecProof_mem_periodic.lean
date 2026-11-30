-- Prove2me | solution 1 for LateralTheory.DivDb.GenSpecProof.mem_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:50:58.956129+00:00
-- url     : https://prove2.me/submissions/79856042-b647-4c06-bff6-a22f982f2d65

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GenSpecProof
open LateralTheory.DivDb Finset
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.GenSpecProof
theorem _root_.solution (π : Equiv.Perm (Fin n)) (k : Fin n) : k ∈ Function.periodicPts π :=
  Function.mk_mem_periodicPts (orderOf_pos π) (by
    show (π^[orderOf π]) k = k
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl)
end LateralTheory.DivDb.GenSpecProof
