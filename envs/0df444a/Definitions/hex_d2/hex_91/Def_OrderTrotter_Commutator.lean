-- Prove2me | Definitions.hex_d2.hex_91.Def_OrderTrotter_Commutator
-- name    : OrderTrotter_Commutator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:25.28591+00:00
-- url     : https://prove2.me/theorems/d291a989-ac74-5342-88c8-bc6fc89ddf9c
-- title:
--   Commutators and right-nested commutators $[x_0,[x_1,\dots,[x_{m-1},x_m]]]$
-- statement:
--   In a ring, $[a,b]=ab-ba$, and the right-nested commutator of $x_0,\dots,x_m$ is $[x_0,[x_1,\dots,[x_{m-1},x_m]]]$ (for $m=0$ it is $x_0$).
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Section III, p. 6; Appendix A, p. 23

import Mathlib

set_option autoImplicit false

/-!
Commutators and right-nested commutators (Liu–Wei–Foss-Feig–Gorshkov–Childs, *Ordering-Aware
Theory of Trotter Error*, arXiv:2610.03672v1, Section III, p. 6 and Appendix A, p. 23).
-/

namespace OrderTrotter

/-- The commutator `[a, b] = a b − b a` in a ring. -/
def comm {R : Type*} [Ring R] (a b : R) : R := a * b - b * a

/-- The right-nested commutator `[x₀, [x₁, …, [x_{m−1}, x_m]]]` of `m + 1` elements of a ring
(for `m = 0` it is `x₀`). -/
def nestedComm {R : Type*} [Ring R] : {m : ℕ} → (Fin (m + 1) → R) → R
  | 0, x => x 0
  | _ + 1, x => comm (x 0) (nestedComm (Fin.tail x))

end OrderTrotter


