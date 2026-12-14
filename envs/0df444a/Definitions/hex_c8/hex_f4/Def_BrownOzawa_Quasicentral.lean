-- Prove2me | Definitions.hex_c8.hex_f4.Def_BrownOzawa_Quasicentral
-- name    : BrownOzawa_Quasicentral
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T21:57:01.958772+00:00
-- url     : https://prove2.me/theorems/c8f4f621-5325-5678-8150-8474638675f0
-- title:
--   Commutator constant of a polynomial
-- statement:
--   For a real polynomial $p(t)=\sum_{k=0}^{d}p_k t^k$, `commConst p` is the number
--   $$C(p)=\sum_{k=0}^{d}k\,|p_k|.$$
--
--   It is the constant in the “standard estimate” from the proof of Proposition 1.2.2: if $e$ is a contraction in a C$^*$-algebra, then $\|p(e)x-xp(e)\|\le C(p)\,\|ex-xe\|$ for every $x$. The proof of Proposition 1.2.2 uses it to show that polynomials, and then all continuous functions, of a quasicentral net asymptotically commute with every element.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Proof of Proposition 1.2.2, p. 2. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Mathlib

/-!
# Quasicentral approximate units and approximate decompositions (Brown–Ozawa, Proposition 1.2.2)

Let `A` be a unital C⋆-algebra and `(eᵢ)` a net of positive contractions which is asymptotically
central: `‖eᵢ x - x eᵢ‖ → 0` for every `x ∈ A`. If `a, b ∈ A` and `(a - b) eᵢ → a - b` (which holds
when `a - b` lies in an ideal `I` and `(eᵢ) ⊆ I` is an approximate unit for `I`), then

  `‖a - ((1 - eᵢ)^{1/2} b (1 - eᵢ)^{1/2} + eᵢ^{1/2} a eᵢ^{1/2})‖ → 0`.

This is `BrownOzawa.tendsto_quasicentral_decomposition`. The main step, as in the book, is that
`‖f(eᵢ) x - x f(eᵢ)‖ → 0` for every continuous `f` on `[0, 1]`
(`BrownOzawa.tendsto_cfc_mul_sub_mul_cfc`), first for polynomials and then by Weierstrass
approximation. The book's second step uses `limᵢ ‖(1 - eᵢ) x‖ = ‖x + I‖`; here it is replaced by
the estimate `‖y (1 - eᵢ)^{1/2}‖² ≤ ‖y - y eᵢ‖ ‖y‖`, so no quotient algebra is needed.

Theorem 1.2.1 (existence of quasicentral approximate units) is not formalised.
-/

open scoped Polynomial
open Filter Topology Polynomial

noncomputable section

namespace BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! ### Positive contractions -/





/-! ### Commutators with functions of `e` -/



/-- The constant in the commutator bound for a polynomial. -/
def commConst (p : ℝ[X]) : ℝ := ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * k







/-! ### Square roots -/











/-! ### Proposition 1.2.2 -/



end BrownOzawa


