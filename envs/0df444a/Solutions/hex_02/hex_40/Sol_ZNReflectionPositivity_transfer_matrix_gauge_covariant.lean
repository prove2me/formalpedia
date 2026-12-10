-- Prove2me | solution 1 for ZNReflectionPositivity.transfer_matrix_gauge_covariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:25:53.721981+00:00
-- url     : https://prove2.me/submissions/34352603-48e3-4544-a134-b744384cc8b5

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (n : Nat) (D : Fin n → Int) (K : Fin n → Fin n → Int)
    (act : Fin n → Fin n)
    (hD : ∀ x, D (act x) = D x) (hK : ∀ x y, K (act x) (act y) = K x y) (x y : Fin n) :
    D (act x) * K (act x) (act y) * D (act y) = D x * K x y * D y := by
  rw [hD x, hD y, hK x y]
