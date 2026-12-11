-- Prove2me | solution 2 for BarbaEhlichWojtas.t22_hadamard_core_orthogonality_quad
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:53:08.782638+00:00
-- url     : https://prove2.me/submissions/6ecdfa3d-a1df-460e-8109-de001d5ecb17

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_d1.hex_59.Thm_BarbaEhlichWojtas_poly_close

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (r : Int) :
    let s := r * r
    let N := 4 * s - 1;
    -(N * N) - 2 * N * (1 - 2 * r) + N * (1 - 2 * r) * (1 - 2 * r) = 0 := by
  intro s N
  dsimp only [s, N]
  apply poly_close r 0 0 0
    (.add (.sub (.neg (.mul (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1))
                            (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1))))
                (.mul (.mul (.const 2) (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1)))
                      (.sub (.const 1) (.mul (.const 2) (.var 0)))))
          (.mul (.mul (.sub (.mul (.const 4) (.mul (.var 0) (.var 0))) (.const 1))
                      (.sub (.const 1) (.mul (.const 2) (.var 0))))
                (.sub (.const 1) (.mul (.const 2) (.var 0)))))
    (.const 0) <;> rfl
