-- Prove2me | Definitions.hex_65.hex_b4.Def_YuHalf_HeadlineLite
-- name    : YuHalf_HeadlineLite
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T13:22:26.062926+00:00
-- url     : https://prove2.me/theorems/65b413cf-8ca3-5eaa-9992-6eedfa6273ed
-- title:
--   Five of the nine YuHalf headlines: the H0 endpoint and the four high-correlation statements H1a-H1d
-- statement:
--   The endpoint theorem yuHalfEndpointOne (|rho| = 1) and the four high-correlation theorems yuHalfHighRhoBoolean, yuHalfHighRhoBooleanEq, yuHalfHighRhoBounded and yuHalfHighRhoBoundedEq (9/10 <= |rho| <= 1), discharged from the published reducers of YuHalf_Bridge_EndpointLite and the published contract YuHalf_Bridge_ContractPos. The remaining four full-range theorems (H2a-H2d) need the R_old bound and are deliberately not claimed here.

import Definitions.hex_11.hex_e0.Def_YuHalf_Bridge_EndpointLite
import Definitions.hex_09.hex_5a.Def_YuHalf_Bridge_ContractPos

/-!
# Card B - `YuHalf_HeadlineLite`

Five of the nine `YuHalf` headlines, discharged from the Lite's own reducers
and Card A's contract.  The five theorem statements are copied verbatim from
upstream `browse/YuHalf/Headline.lean` (Apache-2.0, Google Research), so the
bodies are known-good Lean; only the imports differ.

* `yuHalfEndpointOne`      - H0, already in the Lite.
* `yuHalfHighRhoBoolean`   - H1a, via `highRhoBoolean_of_pos`.
* `yuHalfHighRhoBooleanEq` - H1b, via `highRhoBooleanEq_of_pos`.
* `yuHalfHighRhoBounded`   - H1c, via `highRhoBounded_of_pos`.
* `yuHalfHighRhoBoundedEq` - H1d, via `highRhoBoundedEq_of_pos`.

The remaining four (H2a-H2d, the full-range `|ρ| ≤ 1` statements) need the
`R_old` bound `QStab.halfOrderOld_both`, which is **not** on the platform in
any name - see Card C.  They are deliberately absent here rather than stated
with a hole.

Note for the campaign owner: `YuQ9_E805b` consumes
`YuHalf.yuHalfFullBounded` (H2c), so the E-chain still waits on Card C.
-/

set_option autoImplicit false
noncomputable section

namespace YuHalf

open YuHalf.Spec
open YuHalf.Bridge

/-- **H0 (`|ρ| = 1` endpoint):** `0 ≤ deficit ρ f` and `deficit ρ f = 0 ↔ IsBoolean f`
for balanced bounded `f`. -/
theorem yuHalfEndpointOne : YuHalfEndpointOne :=
  YuHalf.Bridge.yuHalfEndpointOne

/-- **H1a:** high-correlation (`9/10 ≤ |ρ| ≤ 1`) balanced Boolean inequality. -/
theorem yuHalfHighRhoBoolean : YuHalfHighRhoBoolean :=
  YuHalf.Bridge.highRhoBoolean_of_pos YuHalf.Bridge.highRho_boolean_pos

/-- **H1b:** high-correlation (`9/10 ≤ |ρ| < 1`) balanced Boolean dictator-only equality. -/
theorem yuHalfHighRhoBooleanEq : YuHalfHighRhoBooleanEq :=
  YuHalf.Bridge.highRhoBooleanEq_of_pos YuHalf.Bridge.highRho_boolean_pos

/-- **H1c:** high-correlation (`9/10 ≤ |ρ| ≤ 1`) balanced bounded inequality. -/
theorem yuHalfHighRhoBounded : YuHalfHighRhoBounded :=
  YuHalf.Bridge.highRhoBounded_of_pos YuHalf.Bridge.highRho_boolean_pos

/-- **H1d:** high-correlation (`9/10 ≤ |ρ| < 1`) balanced bounded dictator-only equality. -/
theorem yuHalfHighRhoBoundedEq : YuHalfHighRhoBoundedEq :=
  YuHalf.Bridge.highRhoBoundedEq_of_pos YuHalf.Bridge.highRho_boolean_pos

end YuHalf


