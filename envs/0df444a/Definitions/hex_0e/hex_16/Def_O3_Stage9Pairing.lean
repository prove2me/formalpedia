-- Prove2me | Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
-- name    : O3_Stage9Pairing
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:12:36.382055+00:00
-- url     : https://prove2.me/theorems/0e16743f-9e79-4ef8-982c-022ade8bb5a1
-- title:
--   Stage9 Pairing
-- statement:
--   Definitions and structural lemmas for Stage9 Pairing, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Pairing.lean

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
set_option autoImplicit true
open scoped BigOperators
namespace O3
noncomputable def stage9PairTerm {d : ℕ} (g v : ℕ → Vec d)
    (i j : ℕ) : ℝ := pairing (g j) (v i - v j)
end O3


