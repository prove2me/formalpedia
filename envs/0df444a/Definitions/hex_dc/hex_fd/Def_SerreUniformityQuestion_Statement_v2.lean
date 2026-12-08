-- Prove2me | Definitions.hex_dc.hex_fd.Def_SerreUniformityQuestion_Statement_v2
-- name    : SerreUniformityQuestion_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:31.77979+00:00
-- url     : https://prove2.me/theorems/dcfdbb5c-3f4b-590f-b3d2-1ad6fe078a46
-- title:
--   Serre uniformity question package
-- statement:
--   The conjunction of the large image statement, strong uniformity, Serre uniformity over number fields, and Serre uniformity over the rationals with an explicit bound.
-- source:
--   alpo.ge/statements_only, SerreUniformityQuestion.lean:105

import Mathlib
import Definitions.hex_e2.hex_7f.Def_SerreUniformityQuestion_LargeImageAbove_v2
import Definitions.hex_02.hex_df.Def_SerreUniformityQuestion_SerreUniformity_v2
import Definitions.hex_67.hex_85.Def_SerreUniformityQuestion_SerreUniformityRatAbove_v2
import Definitions.hex_7d.hex_2b.Def_SerreUniformityQuestion_StrongUniformity_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SerreUniformityQuestion

def Statement : Prop :=
  LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧
  StrongUniformity ∧
  SerreUniformity ∧
  SerreUniformityRatAbove (2 ^ 2 ^ 161)


