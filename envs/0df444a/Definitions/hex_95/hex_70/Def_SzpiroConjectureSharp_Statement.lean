-- Prove2me | Definitions.hex_95.hex_70.Def_SzpiroConjectureSharp_Statement
-- name    : SzpiroConjectureSharp_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:55.393723+00:00
-- url     : https://prove2.me/theorems/9570ec08-3193-57f3-86c0-eb8603501b8d
-- title:
--   Sharp Szpiro conjecture statement
-- statement:
--   The conjunction of the sharp number field version and the sharp version over the rationals.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:249

import Mathlib
import Definitions.hex_1a.hex_b0.Def_SzpiroConjectureSharp_OverField
import Definitions.hex_fb.hex_0c.Def_SzpiroConjectureSharp_OverRationals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp

def Statement : Prop :=
  OverField ∧
  OverRationals


