-- Prove2me | Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
-- name    : O3_Stage11RConditionBar
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:13:08.541068+00:00
-- url     : https://prove2.me/theorems/7299d028-7318-5d9f-ac88-0f9b71ad886d
-- title:
--   Stage11 RCondition Bar
-- statement:
--   Definitions and structural lemmas for Stage11 RCondition Bar, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
set_option autoImplicit true
namespace O3
noncomputable def anchorLogConstant : ℝ := 2 + 1 / Real.log 2
noncomputable def anchorPrefixConstant : ℝ := 1 + anchorLogConstant
end O3


