-- Prove2me | Definitions.hex_a8.hex_f8.Def_DedekindConjecture_Statement_v2
-- name    : DedekindConjecture_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:24.170288+00:00
-- url     : https://prove2.me/theorems/a8f88087-85de-5ecd-afe6-8c89c779aff0
-- title:
--   Dedekind conjecture statement
-- statement:
--   The conjunction of the quotient statement and the compositum statement.
-- source:
--   alpo.ge/statements_only, DedekindConjecture.lean:22

import Mathlib
import Definitions.hex_6e.hex_dc.Def_DedekindConjecture_Compositum_v2
import Definitions.hex_3a.hex_e6.Def_DedekindConjecture_Quotient_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace DedekindConjecture
open NumberField

def Statement : Prop := Quotient ∧ Compositum


