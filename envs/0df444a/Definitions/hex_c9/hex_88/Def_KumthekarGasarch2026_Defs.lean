-- Prove2me | Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
-- name    : KumthekarGasarch2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:00:42.87439+00:00
-- url     : https://prove2.me/theorems/c9888f9d-058a-5d80-a837-771cfa99b5aa
-- title:
--   Monochromatic solutions, Rado numbers and polynomial van der Waerden numbers
-- statement:
--   A 2-colouring is $f:\mathbb N\to\{\text{true},\text{false}\}$.
--
--   1. `HasMonoSol a P N f`: there are $x,y,z$ with $1\le y$, $1\le z\le N$, $x\le N$, $x=y+aP(z)$ and $f(x)=f(y)=f(z)$.
--   2. `rado2 a P` $=R_2(x-y=aP(z))$: the least $N$ such that every $f$ has a monochromatic solution in $[1,N]$ (Definition 1.1; `sInf`, junk value $0$ if no such $N$).
--   3. `HasMonoDiff Q N f`: there are $1\le u<v\le N$ and $t\ge1$ with $v=u+Q(t)$ and $f(u)=f(v)$.
--   4. `vdW2 Q` $=W(Q(z),2)$: the least $N$ such that every $f$ has such a pair in $[1,N]$ (Definition 1.3).
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 pp. 1-2, Definitions 1.1 and 1.3

import Mathlib

/-!
# Definitions for Kumthekar and Gasarch (2026), "Exact Rado Numbers for Polynomial Difference
Equations" (arXiv:2611.40205)

A 2-colouring is a function `f : ℕ → Bool`; only its values on `[1, N]` matter. `P : ℕ → ℕ` plays
the role of the integer-valued polynomial `P(z)` of the paper.
-/

namespace KumthekarGasarch2026

/-- A colouring `f` of `[1, N]` has a monochromatic solution of `x - y = a P(z)`. -/
def HasMonoSol (a : ℕ) (P : ℕ → ℕ) (N : ℕ) (f : ℕ → Bool) : Prop :=
  ∃ x y z, 1 ≤ y ∧ 1 ≤ z ∧ x ≤ N ∧ z ≤ N ∧ x = y + a * P z ∧ f x = f y ∧ f y = f z

/-- `R₂(x - y = a P(z))`: the least `N` such that every 2-colouring of `[1, N]` has a monochromatic
solution. -/
noncomputable def rado2 (a : ℕ) (P : ℕ → ℕ) : ℕ := sInf {N | ∀ f : ℕ → Bool, HasMonoSol a P N f}

/-- A colouring `f` of `[1, N]` has two integers `u < v` of the same colour with `v - u = Q t`,
`t ≥ 1`. -/
def HasMonoDiff (Q : ℕ → ℕ) (N : ℕ) (f : ℕ → Bool) : Prop :=
  ∃ u v t, 1 ≤ u ∧ u < v ∧ v ≤ N ∧ 1 ≤ t ∧ v = u + Q t ∧ f u = f v

/-- The 2-colour polynomial van der Waerden number `W(Q(z), 2)` (Definition 1.3). -/
noncomputable def vdW2 (Q : ℕ → ℕ) : ℕ := sInf {N | ∀ f : ℕ → Bool, HasMonoDiff Q N f}

end KumthekarGasarch2026


