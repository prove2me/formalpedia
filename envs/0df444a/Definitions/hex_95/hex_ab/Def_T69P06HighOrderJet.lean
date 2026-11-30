-- Prove2me | Definitions.hex_95.hex_ab.Def_T69P06HighOrderJet
-- name    : T69P06HighOrderJet
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:04:25.297902+00:00
-- url     : https://prove2.me/theorems/95ab3973-ecd8-55d3-9492-c6edf82285c7
-- title:
--   Frobenius jet residual over a Boolean ideal power
-- statement:
--   Def.lean uses coefficients in F₂[u₁,…,u_l] and transformed variables x₁,…,x_k, defines the Boolean generators B_i=x_i²+x_i and their generated ideal I, and implements the fixed truncated Frobenius substitution as a polynomial in t. The residual sums the coefficients below t^(2^r). ExactCutoffStatement states the universal finite-variable iff cutoff, including the necessary direction over an appropriately chosen finite variable count.
-- source:
--   NOTE:115, source commit 15559b4cbf7a5ccad3f588ef66a09e04fb357492

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Bits
import Mathlib.Data.ZMod.Basic

noncomputable section

open scoped BigOperators

namespace Full

abbrev F2 := ZMod 2
abbrev Coeff (l : ℕ) := MvPolynomial (Fin l) F2
abbrev Poly (k l : ℕ) := MvPolynomial (Fin k) (Coeff l)

def booleanGenerator {k l : ℕ} (i : Fin k) : Poly k l :=
  (MvPolynomial.X i) ^ 2 + MvPolynomial.X i

def booleanIdeal (k l : ℕ) : Ideal (Poly k l) :=
  Ideal.span (Set.range (booleanGenerator (k := k) (l := l)))

def jetSubstitution {k l r : ℕ} (i : Fin k) : Polynomial (Poly k l) :=
  Polynomial.C (MvPolynomial.X i) +
    ∑ h : Fin r,
      Polynomial.X ^ (2 ^ h.val) *
        Polynomial.C ((booleanGenerator i) ^ (2 ^ h.val))

def jetPolynomial {k l r : ℕ} (p : Poly k l) : Polynomial (Poly k l) :=
  MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (jetSubstitution (k := k) (l := l) (r := r)) p

def frobeniusJetResidual {k l r : ℕ} (p : Poly k l) : Poly k l :=
  ∑ j ∈ Finset.range (2 ^ r), (jetPolynomial (k := k) (l := l) (r := r) p).coeff j

def lowZeroCount (a r : ℕ) : ℕ :=
  (Finset.univ.filter fun h : Fin r => Nat.testBit (a - 1) h.val = false).card

def ExactCutoffStatement : Prop :=
  ∀ a e : ℕ, 1 ≤ a → 2 * a ≤ e →
    ∀ r : ℕ,
      ((∀ k l : ℕ, ∀ p : Poly k l,
          p ∈ (booleanIdeal k l) ^ a →
          MvPolynomial.totalDegree p ≤ e →
          frobeniusJetResidual (k := k) (l := l) (r := r) p = 0) ↔
        lowZeroCount a r > e - 2 * a)


end Full


