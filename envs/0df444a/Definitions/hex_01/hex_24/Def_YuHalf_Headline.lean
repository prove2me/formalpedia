-- Prove2me | Definitions.hex_01.hex_24.Def_YuHalf_Headline
-- name    : YuHalf_Headline
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T05:58:52.959206+00:00
-- url     : https://prove2.me/theorems/01247bb3-6fc5-526a-ab89-e3eec3b8209c

import Definitions.hex_34.hex_ce.Def_YuHalf_Bridge_EndpointH2
import Definitions.hex_09.hex_5a.Def_YuHalf_Bridge_ContractPos
import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_a7.hex_9c.Def_YuHalf_SpecSanity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt

/-!
# `YuHalf.Headline`: the four H2 (`q = 1/2`, full-range) headline theorems

Reduced port of upstream `YuHalf/Headline.lean`: only `yuHalfFullBoolean`,
`yuHalfFullBooleanEq`, `yuHalfFullBounded` and `yuHalfFullBoundedEq` are kept.
The H0/H1 headlines are already published as `Definitions.Def_YuHalf_HeadlineLite`.
The bodies below are byte-identical to the upstream ones.

-/

set_option autoImplicit false

namespace YuHalf

open YuHalf.Spec
open YuHalf.Bridge

/-- **H2a:** Full unconditional Yu `q = 1/2` balanced Boolean inequality across all `ρ ∈ [-1, 1]`. -/
theorem yuHalfFullBoolean : YuHalfFullBoolean :=
  fullBoolean_of_pos highRho_boolean_pos
/-- **H2b:** Full unconditional Yu `q = 1/2` balanced Boolean equality cases across all `0 < |ρ| < 1`. -/
theorem yuHalfFullBooleanEq : YuHalfFullBooleanEq :=
  fullBooleanEq_of_pos highRho_boolean_pos
/-- **H2c:** Full unconditional Yu `q = 1/2` balanced bounded inequality across all `ρ ∈ [-1, 1]`. -/
theorem yuHalfFullBounded : YuHalfFullBounded :=
  fullBounded_of_pos highRho_boolean_pos
/-- **H2d:** Full unconditional Yu `q = 1/2` balanced bounded equality cases across all `0 < |ρ| < 1`. -/
theorem yuHalfFullBoundedEq : YuHalfFullBoundedEq :=
  fullBoundedEq_of_pos highRho_boolean_pos

end YuHalf


