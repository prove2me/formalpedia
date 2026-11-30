-- Prove2me | solution 1 for LateralTheory.DivDb.ChainPf.chain_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:57:31.468665+00:00
-- url     : https://prove2.me/submissions/02d794ad-3143-4995-a557-281229c43de9

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Theorems.hex_0b.hex_3a.Thm_LateralTheory_DivDb_ChainPf_ev_lin
import Theorems.hex_6c.hex_fa.Thm_LateralTheory_DivDb_ChainPf_dAt_lin
import Theorems.hex_9c.hex_bc.Thm_LateralTheory_DivDb_ChainPf_ev_bind
import Theorems.hex_fc.hex_30.Thm_LateralTheory_DivDb_ChainPf_dAt_add
import Theorems.hex_20.hex_8c.Thm_LateralTheory_DivDb_ChainPf_dAt_mul
import Theorems.hex_d8.hex_55.Thm_LateralTheory_DivDb_ChainPf_dAt_C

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
theorem _root_.solution : Chain := by
  intro C _ N M φ f
  refine ⟨bind₁ (lin φ) f, fun x => ?_, ?_⟩
  · exact ev_bind φ x f
  · induction f using MvPolynomial.induction_on with
    | C a => intro x Y; simp [dAt_C]
    | add f g hf hg => intro x Y; rw [map_add, dAt_add, dAt_add, hf, hg]
    | mul_X f q hf =>
      intro x Y
      rw [map_mul, bind₁_X_right, dAt_mul, dAt_mul, hf, dAt_lin, ev_lin]
      rw [ev_bind]
      simp [dAt, ev, pderiv_X, Pi.single_apply]
end LateralTheory.DivDb.ChainPf
