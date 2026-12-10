-- Prove2me | solution 1 for CurvedGaugeTricklingDown.magnetic_tripartite_arc_lhs_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:10:17.929558+00:00
-- url     : https://prove2.me/submissions/ed07c3eb-8a48-446d-8bcb-355cae6235df

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D c lam : Int)
    (hc : D * D * c = 4 * lam * lam * lam - 3 * D * D * lam) :
    -2 * (D * D * c) * lam * lam + D * D * D * D * lam + D * D * (D * D * c)
      = 2 * lam * (D * D - lam * lam) * (4 * lam * lam - D * D) := by
  rw [hc]
  have h1 : 2 * lam * (D * D - lam * lam) * (4 * lam * lam - D * D)
      = -8 * lam * lam * lam * lam * lam + 10 * D * D * lam * lam * lam
        - 2 * D * D * D * D * lam := by grind
  rw [h1]
  grind
