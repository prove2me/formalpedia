-- Prove2me | Definitions.hex_1a.hex_b0.Def_SzpiroConjectureSharp_OverField
-- name    : SzpiroConjectureSharp_OverField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:52.64183+00:00
-- url     : https://prove2.me/theorems/1ab096a9-0674-5e3c-9fa4-ec4c97961297
-- title:
--   Sharp Szpiro inequalities over number fields
-- statement:
--   For a specific explicit constant function, asserts the Szpiro field inequality, the j-invariant height inequality and the generalised Szpiro inequality.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:236

import Mathlib
import Definitions.hex_6c.hex_65.Def_SzpiroConjectureSharp_Corollaries_GeneralisedSzpiroFieldSharpWith_v2
import Definitions.hex_88.hex_56.Def_SzpiroConjectureSharp_Corollaries_JInvariantHeightFieldSharpWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp

open Corollaries in
def OverField : Prop :=
  ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    Common.Corollaries.SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C


