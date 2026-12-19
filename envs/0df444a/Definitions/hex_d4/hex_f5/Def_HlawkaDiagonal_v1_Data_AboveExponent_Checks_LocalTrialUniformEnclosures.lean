-- Prove2me | Definitions.hex_d4.hex_f5.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialUniformEnclosures
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialUniformEnclosures
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T07:56:30.966762+00:00
-- url     : https://prove2.me/theorems/d4f588b1-a4fd-5cd7-814c-e1859129fc9c
-- title:
--   Arithmetic checker interface: LocalTrialUniformEnclosures
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.LocalTrialUniformEnclosures. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/LocalTrialUniformEnclosures.lean; Git blob 46b89f2b8d5d7f06c88704604633d6e6581f3040; source SHA-256 eff95ba7a0075c31a5e9dfb9941a1f0e34f3f0557da33f8ed279146c6fb92d1e; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_3e.hex_32.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialEnclosuresV2
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Tactic.Positivity

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
noncomputable def trialGamma (p : ℝ) : ℝ := (3 : ℝ) ^ (1 / p) / 3

noncomputable def trialM (t p : ℝ) : ℝ := trialNorm 2 1 t p

noncomputable def trialN (t p : ℝ) : ℝ := trialNorm 1 2 ((1-t)/2) p

noncomputable def trialX (t p : ℝ) : ℝ := (t / trialM t p) ^ (p-1)

noncomputable def trialY (t p : ℝ) : ℝ := (((1-t)/2) / trialN t p) ^ (p-1)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures


