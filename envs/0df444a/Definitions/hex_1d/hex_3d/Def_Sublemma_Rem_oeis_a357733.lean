-- Prove2me | Definitions.hex_1d.hex_3d.Def_Sublemma_Rem_oeis_a357733
-- name    : Sublemma_Rem_oeis_a357733
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:58.071237+00:00
-- url     : https://prove2.me/theorems/1d3d2a1e-2a2e-585d-baba-b6b0b4422e2a
-- title:
--   Helpers for oeis:a357733
-- statement:
--   Lean definitions for The side lengths of Domashenko's regular hexagons.
--
--   Source: https://oeis.org/A357733
-- source:
--   https://oeis.org/A357733

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

def pell : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => let q := pell n; (2*q.1+3*q.2,q.1+2*q.2)

def side : ℕ → ℤ
  | 0 => 0
  | n+1 =>
    let q := pell (2*(n/2)+1)
    q.1 * (3*q.2 + (if n%2=0 then -1 else 1)) / 4

def Statement : Prop :=
  (∀ n : ℕ, 8 < n →
    side n = 208*side (n-2) - 2718*side (n-4) + 208*side (n-6) - side (n-8)) ∧
  (let z : PowerSeries ℤ := X
   mk side * ((z^2+4*z+1)*(z^2-4*z+1)*(z^2-14*z+1)*(z^2+14*z+1)) =
     z*(1+z)*(z^6+z^5+77*z^4-194*z^3+77*z^2+z+1))

end Problem


