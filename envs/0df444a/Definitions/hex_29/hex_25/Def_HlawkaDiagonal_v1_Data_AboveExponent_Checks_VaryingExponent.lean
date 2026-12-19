-- Prove2me | Definitions.hex_29.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingExponent
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingExponent
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T03:52:46.441684+00:00
-- url     : https://prove2.me/theorems/2925b85e-0bf5-50e0-b282-d081db53db92
-- title:
--   Arithmetic checker interface: VaryingExponent
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.VaryingExponent. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/VaryingExponent.lean; Git blob 3b297b392748a1d999c8c5cafa13ff383f0491a3; source SHA-256 90df467456305a533232c9797fd55cfcc0e4e4c0684504e5a1ce748c2e84af70; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaSchatten.BelowExponent.Vertex

open RationalInterval

/-- The interval hull of two exact rational intervals. -/
def joined (A B : RatBounds) : RatBounds :=
  ⟨min A.lo B.lo, max A.hi B.hi⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower


