-- Prove2me | Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T03:54:00.137142+00:00
-- url     : https://prove2.me/theorems/67c4ca24-f962-545a-ad00-1f526949d604
-- title:
--   Arithmetic checker interface: ExtraGraphGuardsV2
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuardsV2. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/ExtraGraphGuardsV2.lean; Git blob b2713077c8e84b880ca9a7197c90e6c2d636b9d8; source SHA-256 f1d58165bfb6c0b59c32109da461f5a16b4f42daba3f5ecf274ba545c7ffb452; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
open HlawkaSchatten.BelowExponent.Vertex

open RationalInterval ArithmeticGraph

structure Guard where
  strict : Bool
  node : ℕ

def check (bounds : List RatBounds) (g : Guard) : Bool :=
  match bounds[g.node]? with
  | none => false
  | some I => validCheck I && decide (if g.strict then 0 < I.lo else 0 ≤ I.lo)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards


