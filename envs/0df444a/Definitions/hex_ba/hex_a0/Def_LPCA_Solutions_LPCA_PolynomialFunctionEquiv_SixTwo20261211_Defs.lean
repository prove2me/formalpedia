-- Prove2me | Definitions.hex_ba.hex_a0.Def_LPCA_Solutions_LPCA_PolynomialFunctionEquiv_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_PolynomialFunctionEquiv_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:47:55.514275+00:00
-- url     : https://prove2.me/theorems/baa088e5-04b4-58f1-a55e-ce7ef5659f7e
-- title:
--   Polynomial Function Equiv — Theorem 2.5 and 6.2 development
-- statement:
--   Selected constructions and results for polynomial function equiv, part of the development underlying the vertex-prime (Theorem 2.5) and coordinate-prime (Theorem 6.2) structure theorems. The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   Mutually inverse functions f, g between two modules over k[x_w : w ∈ W], with f additive and commuting with multiplication by every constant and every variable x_w, form a k[x_w : w ∈ W]-linear equivalence with underlying functions f and g.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_PolynomialFunctionEquiv.lean, selected declarations in lines 13–36; source SHA-256 80b78d6ccfefaf63cd37e4db3d9484d481ed266797250f0a4ecf834f028fe8ee; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Definitions.hex_da.hex_27.Def_LPCA_Solutions_LPCA_PolynomialLinearity_SixOne20261024_Defs

set_option autoImplicit false

namespace LPCA

universe u

variable {k W M N : Type u} [CommRing k]
variable [AddCommGroup M] [Module (MvPolynomial W k) M]
variable [AddCommGroup N] [Module (MvPolynomial W k) N]

/-- Upgrade specified inverse functions, with their additive and actual
generator-action equations. No action or function is transported. -/
def polynomialLinearEquivOfFunctions (f : M → N) (g : N → M)
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hC : ∀ c x, f ((MvPolynomial.C c : MvPolynomial W k) • x) =
      (MvPolynomial.C c : MvPolynomial W k) • f x)
    (hX : ∀ j x, f ((MvPolynomial.X j : MvPolynomial W k) • x) =
      (MvPolynomial.X j : MvPolynomial W k) • f x) : M ≃ₗ[MvPolynomial W k] N where
  toFun := f
  invFun := g
  left_inv := hleft
  right_inv := hright
  map_add' := hadd
  map_smul' := by
    intro p x
    have hp : ∀ x : M, f (p • x) = p • f x := by
      refine MvPolynomial.induction_on
        (motive := fun p => ∀ x : M, f (p • x) = p • f x) p hC ?_ ?_
      · intro p q hp hq x
        rw [add_smul, hadd, hp, hq, add_smul]
      · intro p j hp x
        rw [mul_smul, hp, hX, mul_smul]
    exact hp x



end LPCA


