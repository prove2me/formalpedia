-- Prove2me | Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
-- name    : V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T18:12:07.056461+00:00
-- url     : https://prove2.me/theorems/e6fd0958-d018-55c8-8bca-c4fa6e975f00
-- title:
--   Completion Data
-- statement:
--   Definitions and structural lemmas for Completion Data, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletionData.lean

import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope
noncomputable def completedOracle (P : PrefixParameters p d T) : PairOracle d :=
  { value := fun x => P.beta *
      (P.kernel.smooth P.chi (partialH P (T - 1))).value x
    gradient := fun x => P.beta •
      (P.kernel.smooth P.chi (partialH P (T - 1))).gradient x }
noncomputable def completionData (P : PrefixParameters p d T) (Delta : ℝ) :
    LowerCompletionData p d T :=
  { algorithm := P.algorithm
    x0 := 0
    kernel := P.kernel
    Delta := Delta
    delta := P.delta
    chi := P.chi
    beta := P.beta
    partialG := partialG P
    partialH := partialH P
    partialOracle := partialOracle P
    completedOracle := completedOracle P
    queries := query P
    sigma := sigma P
    xi := xi P }
end V7.Stage5AboveTwoLowerS5F


