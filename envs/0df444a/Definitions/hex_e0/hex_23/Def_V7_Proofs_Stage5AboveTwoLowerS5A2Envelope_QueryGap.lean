-- Prove2me | Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
-- name    : V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T16:01:03.771579+00:00
-- url     : https://prove2.me/theorems/e0239c64-2548-5cd2-85d5-71258a717f61
-- title:
--   Query Gap
-- statement:
--   Definitions and structural lemmas for Query Gap, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
noncomputable def adversarialPoint (data : LowerCompletionData p d T) : Point d :=
  (Finset.range T).sum fun i =>
    (-data.Delta * data.xi i) • coordinateUnit (data.sigma i)
end V7.Stage5AboveTwoLowerS5A2Envelope


