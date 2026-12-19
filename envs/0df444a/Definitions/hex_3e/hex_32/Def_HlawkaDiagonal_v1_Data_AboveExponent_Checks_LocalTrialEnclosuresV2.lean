-- Prove2me | Definitions.hex_3e.hex_32.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialEnclosuresV2
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialEnclosuresV2
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T07:56:09.781787+00:00
-- url     : https://prove2.me/theorems/3e32afba-5cfb-5a80-a32a-7524bb4f489c
-- title:
--   Arithmetic checker interface: LocalTrialEnclosuresV2
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosuresV2. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/LocalTrialEnclosuresV2.lean; Git blob c6db096d209da0a522ac13c2bc8f007cbd093e75; source SHA-256 c215822ec7ec40b78c47db3fda7db80afd91053277a153bed45b375421e51748; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Tactic.Linarith

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
noncomputable def trialNorm (m n x p : ℝ) : ℝ := (m + n * x ^ p) ^ (1 / p)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures


