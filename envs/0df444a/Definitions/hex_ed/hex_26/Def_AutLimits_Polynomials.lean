-- Prove2me | Definitions.hex_ed.hex_26.Def_AutLimits_Polynomials
-- name    : AutLimits_Polynomials
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:21.698946+00:00
-- url     : https://prove2.me/theorems/ed26d29d-df57-537c-a734-d76e7e85a37d
-- title:
--   Polynomials over $\mathbb F_2$: multiplicity $\nu_f$, reciprocal $f^*$, order $\mathrm{ord}(f)$, $\mathrm{ord}_p(2)$
-- statement:
--   $\nu_f(g)$ is the multiplicity of $f$ in $g$ (Mathlib `multiplicity`, Definition 27); $f^*=x^{\deg f}f(1/x)$ is `Polynomial.reverse` (Definition 32), $f$ self-reciprocal iff $f^*=f$; $\mathrm{ord}(f)$ is the least $r\ge1$ with $f\mid x^r-1$ (Definition 30); $\mathrm{ord}_p(2)$ is the multiplicative order of $2$ in $\mathbb Z/p$. Characteristic polynomials are Mathlib's `charpoly`; cyclotomic polynomials `Polynomial.cyclotomic m (ZMod 2)` (Definition 31).
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Appendices A-E (pp. 21-104)

import Mathlib

set_option autoImplicit false

open Polynomial

/-!
# Polynomials over `F₂`

Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Definitions 27-32 (pp. 32-33).
Characteristic polynomials are Mathlib's `Matrix.charpoly` / `LinearMap.charpoly`
(`det(x I - T)`), cyclotomic polynomials `Polynomial.cyclotomic m (ZMod 2)`, and irreducibility
`Irreducible`.
-/

namespace AutLimits

/-- `ν_f(g)`: the largest `m ≥ 0` with `f^m ∣ g`, for irreducible `f` and nonzero `g`
(Definition 27, p. 32); Mathlib's `multiplicity`, finite in that case. -/
noncomputable def nu (f g : (ZMod 2)[X]) : ℕ := multiplicity f g

/-- The reciprocal polynomial `f*(x) = x^{deg f} f(1/x)` (Definition 32, Eq. (A44), p. 33),
Mathlib's `Polynomial.reverse`, for `f(0) ≠ 0`. -/
noncomputable def recip (f : (ZMod 2)[X]) : (ZMod 2)[X] := f.reverse

/-- `f` is self-reciprocal: `f* = f` (Definition 32). -/
def IsSelfReciprocal (f : (ZMod 2)[X]) : Prop := f.reverse = f

/-- The order `ord(f)` of `f ∈ F₂[x]` with `f(0) ≠ 0`: the least `r ≥ 1` with `f ∣ x^r - 1`
(Definition 30, p. 32). -/
noncomputable def polyOrder (f : (ZMod 2)[X]) : ℕ := sInf {r : ℕ | 1 ≤ r ∧ f ∣ X ^ r - 1}

/-- The multiplicative order `ord_p(2)` of `2` modulo `p` (Definition 30). -/
noncomputable def ord2 (p : ℕ) : ℕ := orderOf (2 : ZMod p)

end AutLimits


