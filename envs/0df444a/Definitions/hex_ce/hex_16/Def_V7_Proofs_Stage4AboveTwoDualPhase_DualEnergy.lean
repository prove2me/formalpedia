-- Prove2me | Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
-- name    : V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:51:00.007682+00:00
-- url     : https://prove2.me/theorems/ce1630ee-ccc9-5f96-9a06-0cab8290139e
-- title:
--   Dual Energy
-- statement:
--   Definitions and structural lemmas for Dual Energy, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/DualEnergy.lean

import Definitions.hex_43.hex_ed.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_Closure
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage4AboveTwoDualPhase
noncomputable def freeX (b : ScalarMatrix)
    (B : VectorSeq d) : VectorSeq d :=
  fun k ↦ Nat.rec (B 0)
    (fun j previous ↦ previous - weightedSum (j + 2) (b (j + 1)) B) k
end V7.Stage4AboveTwoDualPhase
namespace V7
end V7


