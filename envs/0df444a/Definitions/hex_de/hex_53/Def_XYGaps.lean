-- Prove2me | Definitions.hex_de.hex_53.Def_XYGaps
-- name    : XYGaps
-- status  : Definition
-- author  : @orz
-- created : 2026-12-15T19:39:01.975236+00:00
-- url     : https://prove2.me/theorems/de53315d-d2e3-5364-86a6-820b58a6d460
-- title:
--   Residuals after subtracting representatives
-- statement:
--   At each round each gap loses the current residual of its chosen representative.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace XYSort

def residual {m : ℕ} (d : Fin m → ℝ) (rep : ℕ → Fin m → Fin m) : ℕ → Fin m → ℝ
  | 0 => d
  | t + 1 => fun i => residual d rep t i - residual d rep t (rep t i)

end XYSort


