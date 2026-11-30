-- Prove2me | solution 1 for GlobalTheory.LocGL.ProjLine.ballFn_eq_ballFn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:49:38.042997+00:00
-- url     : https://prove2.me/submissions/2917b5c0-6309-4051-9db1-773c9fb56568

import Mathlib
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
import Theorems.hex_e0.hex_8d.Thm_GlobalTheory_LocGL_ProjLine_ballFn_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel OnePoint GlobalTheory.LocGL.ProjLine
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k]
namespace GlobalTheory.LocGL.ProjLine
theorem _root_.solution {a r : k} (h : valuation k a ≤ valuation k r) : ballFn a r = ballFn 0 r := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    rw [ballFn_coe, ballFn_coe, sub_zero]
    congr 1
    refine propext ⟨fun hx => ?_, fun hx => (valuation k).map_sub_le hx h⟩
    have := (valuation k).map_add_le hx h
    rwa [sub_add_cancel] at this
end GlobalTheory.LocGL.ProjLine
