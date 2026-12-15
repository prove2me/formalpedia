-- Prove2me | Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41
-- name    : BrownOzawa_BrownOzawa41
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:28.549799+00:00
-- url     : https://prove2.me/theorems/939c9d68-7bec-5e4c-81b6-f506768960cf
-- title:
--   Skew group ring adjoint, expectation and Fourier models
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms (`MulSemiringAction`), and let $A[G]$ be the skew group ring (`SkewMonoidAlgebra A G`), i.e. the finite sums $\sum_g a_g u_g$ with $u_g a = (g \cdot a) u_g$. Here $x^\dagger$ (`adj x`) is $\sum_g g \cdot a_{g^{-1}}^* \, u_g$, and $E(x)$ (`expect x`) is the coefficient $a_1$ of $x$ at the identity. `M : FourierModel G A B` is an abstract completion of $A[G]$: a C\*-algebra $B$, a dense-range ring homomorphism $j : A[G] \to B$ with $j(x^\dagger) = j(x)^*$, and continuous linear maps $c_g : B \to A$ (Fourier coefficients) with $c_g(j(x)) = a_g$, the $g$-th coefficient of $x$. Then $E := c_1 : B \to A$. Nothing is assumed about positivity or faithfulness of $E$. The bundle also contains the simp lemmas `adj_coeff`, `adj_add`, `adj_single`, `FourierModel.eval` and `FourierModel.retract`.
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Section 4.1 (the canonical conditional expectation on a discrete crossed product). Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Section 4.1

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
namespace BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]

def adj (x : SkewMonoidAlgebra A G) : SkewMonoidAlgebra A G :=
  x.sum fun g a => single g⁻¹ (g⁻¹ • star a)

def expect (x : SkewMonoidAlgebra A G) : A := x.coeff 1

@[simp] theorem adj_coeff (x : SkewMonoidAlgebra A G) (g : G) :
    (adj x).coeff g = g • star (x.coeff g⁻¹) := by
  classical
  rw [adj, coeff_sum, sum_def', Finset.sum_eq_single g⁻¹]
  · simp
  · intro b _ hb
    have ne : b⁻¹ ≠ g := fun he => hb (by rw [← he, inv_inv])
    simp [ne]
  · intro h
    simp [show x.coeff g⁻¹ = 0 by simpa [mem_support_iff] using h]

@[simp] theorem adj_add (x y : SkewMonoidAlgebra A G) : adj (x+y) = adj x + adj y := by
  ext g
  simp [adj_coeff]

@[simp] theorem adj_single (g : G) (a : A) :
    adj (single g a) = single g⁻¹ (g⁻¹ • star a) := by
  rw [adj, sum_single_index (by simp)]

section Order
variable [PartialOrder A] [StarOrderedRing A]

end Order
section Completion
variable {B : Type*} [CStarAlgebra B]

/-- Fourier data for a completion. No positivity or faithfulness of the
identity coefficient is assumed. -/
structure FourierModel (G A B : Type*) [Group G] [CStarAlgebra A] [MulSemiringAction G A]
    [CStarAlgebra B] where
  j : SkewMonoidAlgebra A G →+* B
  dense : DenseRange j
  adjoint : ∀ x, j (adj x) = star (j x)
  c : G → B →L[ℂ] A
  coeff : ∀ g x, c g (j x) = x.coeff g

namespace FourierModel
variable (M : FourierModel G A B)

def E := M.c 1

@[simp] theorem eval (x : SkewMonoidAlgebra A G) : M.E (M.j x) = expect x := M.coeff 1 x

@[simp] theorem retract (a : A) : M.E (M.j (single 1 a)) = a := by
  simp [expect]

variable [PartialOrder A] [StarOrderedRing A]

variable [PartialOrder B] [StarOrderedRing B]

end FourierModel
end Completion
end BrownOzawa41


