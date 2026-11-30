-- Prove2me | solution 1 for BipartiteVRM.Competitive.execution_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:17:25.596842+00:00
-- url     : https://prove2.me/submissions/fe41b0ae-d58d-4154-8723-9525e1d26b78

import Theorems.hex_b7.hex_31.Thm_BipartiteVRM_Competitive_Proof_exec_correct
import Theorems.hex_3f.hex_ff.Thm_BipartiteVRM_Competitive_Proof_causal

set_option autoImplicit false

universe uVRMproperties

open BipartiteVRM.Competitive

theorem solution (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) :
    Causal.{uVRMproperties, uVRMproperties} γ tie ∧ ∀ {X : Type uVRMproperties} [MetricSpace X] (I : Input X),
      ExecutionCorrect I γ tie :=
  ⟨Proof.causal γ hγ tie, fun I => Proof.exec_correct I γ hγ tie⟩
