-- Prove2me | Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
-- name    : V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T18:48:26.270118+00:00
-- url     : https://prove2.me/theorems/3bb3fefa-e0a8-4e8f-b6d6-645b241fa1db
-- title:
--   Completed Trace
-- statement:
--   Definitions and structural lemmas for Completed Trace, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletedTrace.lean

import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope
noncomputable def unitTrace (p : ℝ) (d T : ℕ)
    (algorithm : DeterministicExactPairAlgorithm d) (hT : 1 ≤ T) (hTd : T ≤ d) :
    List (Observation d) :=
  let data := unitCompletionData p d T algorithm hT hTd
  (List.range T).map fun s => data.completedOracle.observe (data.queries s)
end V7.Stage5AboveTwoLowerS5F


