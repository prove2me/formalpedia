-- Prove2me | Definitions.hex_55.hex_36.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialTemplate_Parameters
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialTemplate_Parameters
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T08:36:26.359471+00:00
-- url     : https://prove2.me/theorems/5536efd6-fdce-5020-b0cc-a64c514367b8
-- title:
--   Shared rational local-trial parameters
-- statement:
--   Exactly the original six rational fields and constructive equality derivation; no template reasoning or certificate conclusion.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/LocalTrialTemplate.lean; Git blob 524aabce521c558e318ab267c2b8b974ecd8ae73; source SHA-256 05311ba56132ed657269b4d3581e41feedc2c7840d2f120681e652d29cddbb69; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exactly the original six rational fields and constructive equality derivation; no template reasoning or certificate conclusion.

import Mathlib.Data.Rat.Defs

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
structure Parameters where
  e : ℚ
  E : ℚ
  A : ℚ
  B : ℚ
  l : ℚ
  u : ℚ
  deriving DecidableEq
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate


