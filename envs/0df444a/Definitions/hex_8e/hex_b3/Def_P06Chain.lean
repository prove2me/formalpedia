-- Prove2me | Definitions.hex_8e.hex_b3.Def_P06Chain
-- name    : P06Chain
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-27T11:57:57.542406+00:00
-- url     : https://prove2.me/theorems/8eb3165e-6fde-4729-b7a3-1a2f0f6797c8
-- title:
--   Boolean-chain IPS certificates
-- statement:
--   Let $n\geq 1$ be an integer and let $K=\mathbb{F}_2$. Work in the polynomial ring $K[x_1,\ldots,x_n,y,z]$, where all listed letters are independent formal indeterminates. Define the chain polynomials $F_i\in K[x_1,\ldots,x_n]$ by
--   $$
--   F_1=1-x_1,\qquad F_i=x_{i-1}(1-x_i)\ (2\leq i\leq n),\qquad F_{n+1}=x_n,
--   $$
--   and define $B_i=x_i^2-x_i$ for $1\leq i\leq n$. Let $F=(F_1,\ldots,F_{n+1})$ and $B=(B_1,\ldots,B_n)$, with these entries substituted into the corresponding $y$- and $z$-variables.
--
--   A certificate is any polynomial $C\in K[x_1,\ldots,x_n,y_1,\ldots,y_{n+1},z_1,\ldots,z_n]$ satisfying both formal polynomial identities
--   $$
--   C(x,0,0)=0,\qquad C(x,F,B)=1.
--   $$
--   There is no restriction that $C$ be linear in $y,z$; nonlinear dependence is allowed and essential to the intended quantifier. Both equations mean equality in the polynomial ring, not equality only on Boolean assignments or after reduction modulo the Boolean equations. The degree is the ordinary total degree of $C$ before substitution, counting every $x_i,y_j,z_k$ as degree one; it is not a degree assigned after substitution or after quotienting by an ideal.
-- source:
--   Standalone P06 candidate: see Setting and Formalization targets of this proposal. The original P06 formulation has not been identified with this candidate.

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic

/-!
Formal model for the P06 chained nonlinear IPS candidate.
Variables have `n` x-indices, `n + 1` y-indices, and `n` z-indices;
certificates are arbitrary multivariate polynomials over `ZMod 2`.
-/

namespace P06Chain

noncomputable section

abbrev Vars (n : Nat) := Fin n ⊕ (Fin (n + 1) ⊕ Fin n)
abbrev Poly (n : Nat) := MvPolynomial (Vars n) (ZMod 2)

def xVar {n : Nat} (i : Fin n) : Poly n :=
  MvPolynomial.X (Sum.inl i)

def yVar {n : Nat} (i : Fin (n + 1)) : Poly n :=
  MvPolynomial.X (Sum.inr (Sum.inl i))

def zVar {n : Nat} (i : Fin n) : Poly n :=
  MvPolynomial.X (Sum.inr (Sum.inr i))

/-- Access an x-variable by a natural index; callers use indices below `n`. -/
def xAt {n : Nat} (hn : 0 < n) (j : Nat) : Poly n :=
  xVar ⟨j % n, Nat.mod_lt j hn⟩

/-- The chain equations, indexed from zero: `F₁, …, Fₙ₊₁`. -/
def chainF {n : Nat} (hn : 0 < n) (i : Fin (n + 1)) : Poly n :=
  let j := i.val
  if hzero : j = 0 then
    1 - xAt hn 0
  else if hlast : j = n then
    xAt hn (n - 1)
  else
    xAt hn (j - 1) * (1 - xAt hn j)

def chainB {n : Nat} (i : Fin n) : Poly n :=
  xVar i ^ 2 - xVar i

/-- Substitute zero for all y and z variables, leaving x variables formal. -/
def substituteZero {n : Nat} (C : Poly n) : Poly n :=
  C.eval₂ (MvPolynomial.C : ZMod 2 →+* Poly n)
    (fun v => match v with
      | Sum.inl i => xVar i
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr _) => 0)

/-- Substitute the chain equations for y and the Boolean equations for z. -/
def substituteEquations {n : Nat} (hn : 0 < n) (C : Poly n) : Poly n :=
  C.eval₂ (MvPolynomial.C : ZMod 2 →+* Poly n)
    (fun v => match v with
      | Sum.inl i => xVar i
      | Sum.inr (Sum.inl i) => chainF hn i
      | Sum.inr (Sum.inr i) => chainB i)

def IsCertificate {n : Nat} (hn : 0 < n) (C : Poly n) : Prop :=
  substituteZero C = 0 ∧ substituteEquations hn C = 1

/-- The proposed exact degree, expressed as `floor(log₂(n + 2))`. -/
def proposedDegree (n : Nat) : Nat := Nat.log2 (n + 2)

end

end P06Chain


