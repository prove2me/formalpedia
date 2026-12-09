-- Prove2me | solution 1 for CanonicalStiefelLieSync.su_d_center_scalar_trace_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:24:58.71081+00:00
-- url     : https://prove2.me/submissions/39d43543-df7a-46d1-8e72-f2e5ee59fd9c

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_59.hex_1e.Thm_CanonicalStiefelLieSync_expr4_eq_of_norm

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (d c M : Int) :
    (d * d) * ((d * M - d * c) * (d * M - d * c) - (d * d) * (M * M - c * c)) +
      (2 * (d * ((d * c) * M)) + 2 * ((d * c) * (d * c))
       - 2 * (d * (d * (2 * (c * c) - M * M))) - 2 * ((d * d) * (M * M))) =
    (d * d) * ((-2) * ((d * d - 1) * (c * (M - c)))) :=
  expr4_eq_of_norm suCenter_lhs suCenter_rhs rfl d c M 0
