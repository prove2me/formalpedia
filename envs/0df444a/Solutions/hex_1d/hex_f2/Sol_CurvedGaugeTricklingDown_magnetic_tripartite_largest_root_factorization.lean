-- Prove2me | solution 1 for CurvedGaugeTricklingDown.magnetic_tripartite_largest_root_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:09:44.592894+00:00
-- url     : https://prove2.me/submissions/2322f894-0734-4d6d-b1ad-6e2ba2529cdb

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D c lam : Int) :
    (-2 * c * lam * lam + D * D * lam + D * D * c) *
      (-2 * c * lam * lam + D * D * lam + D * D * c)
      - 4 * (D * D - c * c) * lam * lam * (D * D - lam * lam)
      = D * D * (4 * lam * lam * lam - 3 * D * D * lam - D * D * c) * (lam - c) := by
  have h1 : (-2 * c * lam * lam + D * D * lam + D * D * c) *
      (-2 * c * lam * lam + D * D * lam + D * D * c)
      = 4 * c * c * lam * lam * lam * lam - 4 * D * D * c * lam * lam * lam
        + D * D * (D * D - 4 * c * c) * lam * lam + 2 * D * D * D * D * c * lam
        + D * D * D * D * c * c := by grind
  have h2 : 4 * (D * D - c * c) * lam * lam * (D * D - lam * lam)
      = 4 * D * D * (D * D - c * c) * lam * lam
        - 4 * (D * D - c * c) * lam * lam * lam * lam := by grind
  have h3 : D * D * (4 * lam * lam * lam - 3 * D * D * lam - D * D * c) * (lam - c)
      = 4 * D * D * lam * lam * lam * lam - 4 * D * D * c * lam * lam * lam
        - 3 * D * D * D * D * lam * lam + 2 * D * D * D * D * c * lam
        + D * D * D * D * c * c := by grind
  rw [h1, h2, h3]
  grind
