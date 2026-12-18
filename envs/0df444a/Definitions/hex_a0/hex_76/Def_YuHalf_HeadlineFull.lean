-- Prove2me | Definitions.hex_a0.hex_76.Def_YuHalf_HeadlineFull
-- name    : YuHalf_HeadlineFull
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T22:25:14.201585+00:00
-- url     : https://prove2.me/theorems/a0761736-c6f4-5fe9-b4d2-b806b27668b8
-- title:
--   All nine YuHalf headlines (H0, H1a-d, H2a-d)
-- statement:
--   Upstream browse/YuHalf/Headline.lean, bodies unchanged. The five headlines already published in YuHalf_HeadlineLite, plus the four full-range ones H2a-H2d that need the R_old band.

import Definitions.hex_11.hex_e0.Def_YuHalf_Bridge_EndpointLite
import Definitions.hex_09.hex_5a.Def_YuHalf_Bridge_ContractPos
import Definitions.hex_1b.hex_b3.Def_YuHalf_Bridge_FullReducers

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License.  You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0  Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.  See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# Card H - YuHalf_HeadlineFull: all nine YuHalf headlines

Bodies copied verbatim from upstream browse/YuHalf/Headline.lean (Apache-2.0,
Google Research).  The upstream reducers are supplied by the campaign's Lite
(H0 + H1a-d) and Card C (H2a-d), and the contract by Card A2
(YuHalf_Bridge_ContractPos).  Upstream's YuHalf.Induction.Main is not needed:
Card A2 discharges highRho_boolean_pos directly from the Proved
SymQStab.Half.regime4 / highRhoBoundedEq.
-/
set_option autoImplicit false
noncomputable section

namespace YuHalf

open YuHalf.Spec
open YuHalf.Bridge

/-- **H0 (|ρ| = 1 endpoint):** 0 ≤ deficit ρ f and deficit ρ f = 0 ↔ IsBoolean f for balanced bounded f. -/
theorem yuHalfEndpointOne : YuHalfEndpointOne :=
  YuHalf.Bridge.yuHalfEndpointOne

/-- **H1a:** High-correlation (9/10 ≤ |ρ| ≤ 1) balanced Boolean inequality. -/
theorem yuHalfHighRhoBoolean : YuHalfHighRhoBoolean :=
  highRhoBoolean_of_pos YuHalf.Bridge.highRho_boolean_pos

/-- **H1b:** High-correlation (9/10 ≤ |ρ| < 1) balanced Boolean dictator-only equality. -/
theorem yuHalfHighRhoBooleanEq : YuHalfHighRhoBooleanEq :=
  highRhoBooleanEq_of_pos YuHalf.Bridge.highRho_boolean_pos

/-- **H1c:** High-correlation (9/10 ≤ |ρ| ≤ 1) balanced bounded inequality. -/
theorem yuHalfHighRhoBounded : YuHalfHighRhoBounded :=
  highRhoBounded_of_pos YuHalf.Bridge.highRho_boolean_pos

/-- **H1d:** High-correlation (9/10 ≤ |ρ| < 1) balanced bounded dictator-only equality. -/
theorem yuHalfHighRhoBoundedEq : YuHalfHighRhoBoundedEq :=
  highRhoBoundedEq_of_pos YuHalf.Bridge.highRho_boolean_pos

/-- **H2a:** Full unconditional Yu q = 1/2 balanced Boolean inequality across all ρ ∈ [-1, 1]. -/
theorem yuHalfFullBoolean : YuHalfFullBoolean :=
  fullBoolean_of_pos YuHalf.Bridge.highRho_boolean_pos

/-- **H2b:** Full unconditional Yu q = 1/2 balanced Boolean equality cases across all 0 < |ρ| < 1. -/
theorem yuHalfFullBooleanEq : YuHalfFullBooleanEq :=
  fullBooleanEq_of_pos YuHalf.Bridge.highRho_boolean_pos

/-- **H2c:** Full unconditional Yu q = 1/2 balanced bounded inequality across all ρ ∈ [-1, 1]. -/
theorem yuHalfFullBounded : YuHalfFullBounded :=
  fullBounded_of_pos YuHalf.Bridge.highRho_boolean_pos

/-- **H2d:** Full unconditional Yu q = 1/2 balanced bounded equality cases across all 0 < |ρ| < 1. -/
theorem yuHalfFullBoundedEq : YuHalfFullBoundedEq :=
  fullBoundedEq_of_pos YuHalf.Bridge.highRho_boolean_pos

end YuHalf


