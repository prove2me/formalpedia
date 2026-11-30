-- Prove2me | Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
-- name    : V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T16:00:17.022454+00:00
-- url     : https://prove2.me/theorems/74c0b472-5fd5-55de-a375-b5cf9b500ed8
-- title:
--   Exact Pair Completion
-- statement:
--   Definitions and structural lemmas for Exact Pair Completion, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ExactPairCompletion.lean

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
def piece (data : LowerCompletionData p d T) (i : ℕ) (x : Point d) : ℝ :=
  data.xi i * x (data.sigma i) - (i : ℝ) * data.delta
end V7.Stage5AboveTwoLowerS5A2Envelope


