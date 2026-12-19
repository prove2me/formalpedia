-- Prove2me | Definitions.hex_81.hex_41.Def_HlawkaDiagonal_v1_MainGeometryFinal_LowCell13_Vertices
-- name    : HlawkaDiagonal_v1_MainGeometryFinal_LowCell13_Vertices
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-14T23:23:03.899205+00:00
-- url     : https://prove2.me/theorems/8141bc34-0786-5322-b247-03609111734f
-- title:
--   Eight vertices for MAIN low cell 13
-- statement:
--   The eight exact rational vertices, represented as real triples, of original MAIN low cell 13. This bundle defines only the source vertex table.
-- source:
--   Ezzeri Esa, Hlawka diagonal, source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainGeometryFinal/LowCell13Final.lean; Git blob ab93232ebf134b725f67cdb8d132dfabf511ce62; SHA-256 a4a152a025c76c02ba6c159a106f8c040d860e3653872829b6fefd16446f7b63. Port target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Only module/public-import syntax and namespace adapted. Original closed-cell bounds, vertices and coverage claim retained; twelve original private proof helpers remain local.

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(7 / 50 : ℝ), (7 / 50 : ℝ), (18 / 25 : ℝ)], ![(27 / 100 : ℝ), (27 / 100 : ℝ), (23 / 50 : ℝ)], ![(7 / 25 : ℝ), (0 : ℝ), (18 / 25 : ℝ)], ![(2 / 5 : ℝ), (0 : ℝ), (3 / 5 : ℝ)], ![(2 / 5 : ℝ), (57 / 1250 : ℝ), (18 / 25 : ℝ)], ![(2 / 5 : ℝ), (7 / 50 : ℝ), (23 / 50 : ℝ)], ![(2 / 5 : ℝ), (2 / 5 : ℝ), (23 / 50 : ℝ)], ![(2 / 5 : ℝ), (2 / 5 : ℝ), (18 / 25 : ℝ)]]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13


