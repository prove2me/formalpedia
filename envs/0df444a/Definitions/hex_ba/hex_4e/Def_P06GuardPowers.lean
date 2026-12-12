-- Prove2me | Definitions.hex_ba.hex_4e.Def_P06GuardPowers
-- name    : P06GuardPowers
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T05:38:22.022853+00:00
-- url     : https://prove2.me/theorems/ba4e8539-cd72-5685-b96c-fc181f2bb6d5
-- title:
--   Ordinary multiway guard certificates over the affine hyperplane in characteristic two
-- statement:
--   For guard exponents $a_i$, use an arbitrary finite support of monomials, each divisible by some $P_i^{a_i}$ and of weight at most the given bound. Its sum must be one for all substitutions into commutative $\mathbb F_2$-algebras satisfying $\sum P_i=1$. This is formal polynomial equality on the hyperplane, without Boolean equations. A carry-free allocation distributes the one-bits of an integer among coordinates; Bad means there is an allocation strictly below every exponent cap.
-- source:
--   Multiway guard powers, ordinary certificate degree, December 2026. Carry-free support is proved by the binary Frobenius expansion.

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace GuardPower
open MvPolynomial
abbrev Vector (r : Nat) := Fin r →₀ ℕ
abbrev Poly (r : Nat) := MvPolynomial (Fin r) (ZMod 2)
variable {r : Nat}

def weight (e : Vector r) := ∑ i : Fin r, e i

def term (e : Vector r) : Poly r := monomial e 1

/-- Each one-bit of m is assigned to exactly one coordinate. Recursion
    shifts earlier allocations left, putting the low bit into one bucket
    only when m is odd. Thus there is no carry between the coordinates. -/
def Allocate (m : Nat) (e : Vector r) : Prop :=
  if h : m = 0 then e = 0 else
    if m % 2 = 0 then ∃ f, Allocate (m/2) f ∧ e = f + f
    else ∃ f, Allocate (m/2) f ∧ ∃ i : Fin r, e = f + f + Finsupp.single i 1
termination_by m
decreasing_by all_goals omega

def Bad (a : Fin r → Nat) (m : Nat) := ∃ e : Vector r, Allocate m e ∧ ∀ i, e i < a i

/-- An arbitrary expanded ordinary polynomial combination of the powers
    P_i^(a_i), with a degree bound before imposing the sole relation ΣP=1.
    The identity ranges over all algebras, not Boolean points. -/
def Certificate (a : Fin r → Nat) (m : Nat) :=
  ∃ L : Finset (Vector r), (∀ e ∈ L, weight e ≤ m ∧ ∃ i, a i ≤ e i) ∧
    ∀ (R : Type) [CommRing R] (f : ZMod 2 →+* R) (v : Fin r → R),
      (∑ i, v i) = 1 → ∑ e ∈ L, eval₂Hom f v (term e) = 1

end GuardPower
end


