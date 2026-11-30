-- Prove2me | Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
-- name    : V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:36:46.50366+00:00
-- url     : https://prove2.me/theorems/eb0365b5-c893-59ea-a751-269bef49a24f
-- title:
--   Semantics
-- statement:
--   Definitions and structural lemmas for Semantics, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Semantics.lean

import Definitions.hex_36.hex_a9.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Shapes
set_option autoImplicit true
namespace V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
noncomputable local instance semanticsPropDecidable (q : Prop) : Decidable q :=
  Classical.propDecidable q
end V7.Stage4AboveTwoFinalTrial


