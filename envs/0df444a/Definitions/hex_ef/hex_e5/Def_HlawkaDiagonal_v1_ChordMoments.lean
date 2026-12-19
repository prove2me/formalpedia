-- Prove2me | Definitions.hex_ef.hex_e5.Def_HlawkaDiagonal_v1_ChordMoments
-- name    : HlawkaDiagonal_v1_ChordMoments
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T01:34:53.17268+00:00
-- url     : https://prove2.me/theorems/efe5c87d-225d-56dc-84f2-619071f5a343
-- title:
--   Signed scalar chord moment
-- statement:
--   The original signed scalar chord moment integral on the fixed interval [0,1], for arbitrary real v, a, z and natural k.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/ChordMoments.lean; Git blob 6f016087106688138503e216ffc9ff34e7589089; SHA-256 2086596c816815e0cba1f0b157c31cc9f6a7726e5b02977973d4bdc5de8a9804. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original types and signed integral definition retained under HlawkaDiagonal_v1; only module/public syntax and namespace packaging adapted. No exact existing public signedChordMoment definition was found in the recorded environment search.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
open MeasureTheory Set
noncomputable def signedChordMoment (v a : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * t ^ k * (1 - t * z) ^ a
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus


