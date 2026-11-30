-- Prove2me | solution 1 for GlobalTheory.PsCo.DMComm.dM_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:53:09.897698+00:00
-- url     : https://prove2.me/submissions/5dd4903e-0bb2-40c9-bc87-c4566044cdf9

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_20.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarMSingle
import Theorems.hex_c0.hex_10.Thm_GlobalTheory_PsCo_DMComm_dM_comm_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.DMComm
variable {n : ℕ}
namespace GlobalTheory.PsCo.DMComm
theorem _root_.solution : GlobalTheory.PsCo.Cw2a.T_dM_comm := by
  intro n ε w x P
  have h : ⁅dM ε w, dM ε x⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro v
    rw [Derivation.commutator_apply, dM_comm_X, sub_self]
    rfl
  have h2 := congrArg (fun D : Derivation ℂ (Poly n) (Poly n) => D P) h
  simpa [Derivation.commutator_apply, sub_eq_zero] using h2
end GlobalTheory.PsCo.DMComm
