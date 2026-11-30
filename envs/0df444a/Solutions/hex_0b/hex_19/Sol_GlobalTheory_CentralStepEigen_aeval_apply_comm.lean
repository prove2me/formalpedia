-- Prove2me | solution 1 for GlobalTheory.CentralStepEigen.aeval_apply_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:42.944518+00:00
-- url     : https://prove2.me/submissions/0a227880-a593-4bb6-8e28-61ef97a2011a

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_59.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharacterIsolate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
noncomputable section
open GlobalTheory
open GlobalTheory.CentralStepEigen
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CentralStepEigen
theorem _root_.solution (T U : Module.End ℂ V) (h : U * T = T * U) (f : Polynomial ℂ) (v : V) :
    Polynomial.aeval T f (U v) = U (Polynomial.aeval T f v) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    have hc : Commute U (T ^ n) := (Commute.pow_right h n)
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, ← Module.End.mul_apply,
      ← Module.End.mul_apply, hc.eq]
end GlobalTheory.CentralStepEigen
