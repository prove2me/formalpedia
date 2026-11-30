-- Prove2me | Definitions.hex_23.hex_9a.Def_V7_Proofs_Stage8Main_Main
-- name    : V7_Proofs_Stage8Main_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:56:38.195055+00:00
-- url     : https://prove2.me/theorems/239aa984-ae8b-541c-b4a1-0e2426f4be66
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Main.lean

import Definitions.hex_d3.hex_c8.Def_V7_Proofs_Stage8Main_MainExecution
import Definitions.hex_82.hex_bb.Def_V7_MainStatement
set_option autoImplicit true
namespace V7.Stage8Main
noncomputable def universalMainConstant : ℝ :=
  1 + O3.anchorLogConstant + euclideanConstant * amortUniversal
noncomputable def regimeMainConstant (p : ℝ) (hp : 1 < p) : ℝ :=
  if hp2 : p < 2 then
    1 + O3.anchorLogConstant +
      (4 / Real.sqrt (p - 1) + 2) * amortFor p hp
  else if heq : p = 2 then 1
  else
    1 + O3.anchorLogConstant +
      aboveConstant p (lt_of_le_of_ne (le_of_not_gt hp2) (Ne.symm heq)) *
        amortFor p hp
end V7.Stage8Main
namespace V7
end V7


