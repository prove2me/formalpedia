-- Prove2me | Definitions.hex_af.hex_db.Def_V7_Proofs_Stage1E03_Certificate
-- name    : V7_Proofs_Stage1E03_Certificate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:33:36.107799+00:00
-- url     : https://prove2.me/theorems/afdbdd20-ab53-5801-b440-8d142505df51
-- title:
--   Certificate
-- statement:
--   Definitions and structural lemmas for Certificate, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Certificate.lean

import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
set_option autoImplicit true
namespace V7
namespace Stage1E03
noncomputable local instance certificatePropDecidable (q : Prop) : Decidable q :=
  Classical.propDecidable q
end Stage1E03
end V7


