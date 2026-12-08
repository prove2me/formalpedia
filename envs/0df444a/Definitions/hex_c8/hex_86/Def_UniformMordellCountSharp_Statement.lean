-- Prove2me | Definitions.hex_c8.hex_86.Def_UniformMordellCountSharp_Statement
-- name    : UniformMordellCountSharp_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:04.194702+00:00
-- url     : https://prove2.me/theorems/c886acd4-de1c-530c-8db6-fe3b51c6382a
-- title:
--   Sharp uniform Mordell statement
-- statement:
--   The conjunction of the sharp point count statement and the model statement.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:113

import Mathlib
import Definitions.hex_af.hex_6b.Def_UniformMordellCountSharp_Count
import Definitions.hex_93.hex_35.Def_UniformMordellCountSharp_Model

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp

def Statement : Prop :=
  Count ∧ Model


