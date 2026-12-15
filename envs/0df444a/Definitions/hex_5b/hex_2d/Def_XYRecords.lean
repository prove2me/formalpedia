-- Prove2me | Definitions.hex_5b.hex_2d.Def_XYRecords
-- name    : XYRecords
-- status  : Definition
-- author  : @orz
-- created : 2026-12-15T19:39:17.695517+00:00
-- url     : https://prove2.me/theorems/5b2d2f15-989e-5811-8103-b6baa4ebae8f
-- title:
--   Scale retention in rows and columns
-- statement:
--   Count every occurrence in the records, including repetitions, against the threshold for retention.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Definitions.hex_20.hex_9f.Def_XYMatching
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace XYSort
def kept {n : ℕ} (records : Cell n → List ℕ) (r : ℕ) (e : Cell n) (s : ℕ) : Prop :=
  n ≤ 4 * r^2 * (∑ j : Fin n, (records (e.1,j)).count s) ∨
  n ≤ 4 * r^2 * (∑ i : Fin n, (records (i,e.2)).count s)
end XYSort


