-- Prove2me | solution 1 for V7.deterministicFiniteHorizonImpossibility
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:19:46.38366+00:00
-- url     : https://prove2.me/submissions/22f37ad4-fcb6-491b-9c4d-f4190d45d19c

import Definitions.hex_28.hex_ce.Def_V7_Proofs_Stage6StrictDeterministic_Indistinguishability
import Definitions.hex_3c.hex_be.Def_V7_Proofs_Stage6StrictDeterministic_Closure
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_60.hex_db.Thm_V7_Stage6StrictDeterministic_affineTrace_runConsistent
import Theorems.hex_71.hex_81.Thm_V7_Stage6StrictDeterministic_all_queries_fail_of_left
import Theorems.hex_e6.hex_9b.Thm_V7_Stage6StrictDeterministic_finite_output_fails_of_left
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_90.hex_b5.Thm_V7_Stage6StrictDeterministic_hard_runConsistent_of_affine
import Theorems.hex_99.hex_2a.Thm_V7_Stage6StrictDeterministic_output_displacement_lt_postTranscriptH
import Theorems.hex_6a.hex_06.Thm_V7_Stage6StrictDeterministic_postTranscriptH_pos
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_e8.hex_1b.Thm_V7_Stage6StrictDeterministic_strictHardInstance
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
import Theorems.hex_f2.hex_ff.Thm_V7_Stage6StrictDeterministic_trace_displacement_lt_postTranscriptH
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.hardMinimizer_apply
attribute [local simp] V7.Stage6StrictDeterministic.scalarPairingCLM_apply
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil



set_option autoImplicit true
open V7
open Stage6StrictDeterministic
namespace V7
theorem _root_.solution :
    DeterministicFiniteHorizonImpossibilityStatement := by
  intro p eps hp heps method heq N hN
  let trace : StrictTranscript := affineTrace method eps N
  have hlen : trace.length = N := by
    dsimp [trace]
    exact affineTrace_length method eps N
  have haffine : StrictRunConsistent method (strictAffineOracle eps method.x0) trace := by
    dsimp [trace]
    exact affineTrace_runConsistent method eps N
  refine ⟨trace, hlen, haffine, ?_⟩
  let H : ℝ := postTranscriptH method N trace
  have hH : 0 < H := postTranscriptH_pos method N trace
  have htrace : ∀ obs ∈ trace, obs.point 0 - method.x0 0 < H :=
    trace_displacement_lt_postTranscriptH method N trace
  have houtput : method.output N trace 0 - method.x0 0 < H :=
    output_displacement_lt_postTranscriptH method N trace
  refine ⟨H, (2 * eps) / H, 2 * H, hardOracle eps method.x0 H,
    hardMinimizer method.x0 H, htrace, houtput, ?_, ?_, ?_, ?_⟩
  · exact strictHardInstance eps method.x0 H heps hH
  · exact hard_runConsistent_of_affine haffine htrace
  · exact all_queries_fail_of_left heps method.x0 hlen htrace
  · exact finite_output_fails_of_left heps heq trace N houtput
end V7
