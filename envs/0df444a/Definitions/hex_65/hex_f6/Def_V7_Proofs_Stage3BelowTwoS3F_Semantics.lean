-- Prove2me | Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
-- name    : V7_Proofs_Stage3BelowTwoS3F_Semantics
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:21:41.134296+00:00
-- url     : https://prove2.me/theorems/65f6dd0b-5985-4c91-bacf-940478988844
-- title:
--   Semantics
-- statement:
--   Definitions and structural lemmas for Semantics, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Semantics.lean

import Definitions.hex_19.hex_a4.Def_V7_Proofs_Stage3BelowTwoS3F_Shapes
set_option autoImplicit true
namespace V7.Stage3BelowTwoS3F
noncomputable local instance semanticsPropDecidable (q : Prop) : Decidable q :=
  Classical.propDecidable q
end V7.Stage3BelowTwoS3F


