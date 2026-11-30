-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_CycleCount__move_7f5427a4680f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:54:18.185137+00:00
-- url     : https://prove2.me/submissions/2d1b4199-9b04-4a7c-9db0-f7afa6a4f200

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8c.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowEig
import Definitions.hex_ed.hex_b1.Def_Development_EtaleCohomology_DivisorCycles_CycleCount2
import Theorems.hex_a7.hex_95.Thm_P2M_LateralTheory_DivDb_CycleCount__intertw_27b1bc4eb29d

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
theorem _root_.solution {n : ℕ} (p : Fin n → Mat C N) (y : Mat C N) (π : Equiv.Perm (Fin n))
    (hπ : ∀ j, y * p j = p (π j) * y) (m : ℕ) (j : Fin n) (v : Fin N → C) (hv : p j *ᵥ v = v) :
    p ((π ^ m) j) *ᵥ (y ^ m *ᵥ v) = y ^ m *ᵥ v := by
  conv_rhs => rw [← hv]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, intertw p y π hπ]
end LateralTheory.DivDb.CycleCount₂
