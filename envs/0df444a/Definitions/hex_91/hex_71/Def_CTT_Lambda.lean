-- Prove2me | Definitions.hex_91.hex_71.Def_CTT_Lambda
-- name    : CTT_Lambda
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T17:08:17.526129+00:00
-- url     : https://prove2.me/theorems/917122e3-939a-5b6d-a27c-69829f9697cf
-- title:
--   The untyped $\lambda$-calculus and $\lambda$-definability of partial functions
-- statement:
--   The first formal model of computation, defined entirely independently of Turing machines (Church 1932–36) — the canonical non-circular candidate for the $\mathrm{Eff}$ parameter:
--
--   1. `CTT.Lam` is the inductive type of untyped $\lambda$-terms with numbered variables: `var : ℕ → Lam`, `app : Lam → Lam → Lam`, `lam : ℕ → Lam → Lam` (abstraction binding variable $x$).
--   2. `CTT.Lam.subst` is substitution $t[x := s]$, defined by recursion on $t$ with the standard capture-allowing convention for the untyped calculus.
--   3. `CTT.Lam.Step` is one-step $\beta$-reduction: the $\beta$-axiom $\mathrm{Step}\;((\lambda x.\,t)\;s)\;(t[x:=s])$ plus the three congruence rules (in the function position, in the argument position, under a binder).
--   4. `CTT.Lam.Steps t u` is `Relation.ReflTransGen Step t u`: zero or more $\beta$-reduction steps.
--   5. `CTT.Lam.church n` is the Church numeral of $n$: $\mathbf{c}_n = \lambda f\,x.\, f^n\,x$, built by `Nat.rec` iteration.
--   6. `CTT.LambdaComputable (f : ℕ →. ℕ)` says there is a term $t$ such that for all $n, m$: $t\,\mathbf{c}_n \twoheadrightarrow \mathbf{c}_m$ if and only if $f\,n = m$. Consequently, when $f\,n$ is undefined, $t\,\mathbf{c}_n$ has no Church numeral as a reduct — divergence is expressed without mentioning Turing machines.
--
--   **Formalization Note.** No $\lambda$-calculus existed in Mathlib: terms, substitution, reduction, and Church numerals are all new here. Substitution is capture-allowing (no $\alpha$-equivalence quotient), which suffices for the statements; a full proof of the bridges would add $\alpha$-renaming lemmas.
-- source:
--   A. Church, "An unsolvable problem of elementary number theory", American Journal of Mathematics 58 (1936), 345-363, https://doi.org/10.2307/2371045. — the $\lambda$-calculus and $\lambda$-definability; A. M. Turing, "Computability and lambda-definability", Journal of Symbolic Logic 2 (1937), 153-163, https://doi.org/10.2307/2268811. — the equivalence with machine computability.

import Mathlib
import Definitions.hex_98.hex_c7.Def_CTT_Effective

/-!
# Lambda-definability of partial functions

The untyped lambda calculus (Church, 1932-1936) is the historically first
formal model of computation, defined entirely independently of Turing
machines. This file formalizes:

* untyped lambda terms `CTT.Lam` (de Bruijn-free, with named binders);
* capture-allowing substitution `CTT.Lam.subst`;
* one-step beta-reduction `CTT.Lam.Step` with congruence rules;
* multi-step reduction as the reflexive-transitive closure `CTT.Lam.Steps`;
* Church numerals `CTT.Lam.church : ℕ → Lam` encoding `n` as
  `λf x. fⁿ x`;
* lambda-definability `CTT.LambdaComputable (f : ℕ →. ℕ)`: there is a term
  `t` that, applied to the Church numeral of `n`, reduces to the Church
  numeral of `m` exactly when `f n = some m`, and diverges (never reduces to
  a Church numeral) when `f n = none`.

`CTT.LambdaComputable` is the canonical example of a *non-circular*
candidate for the `Eff` parameter of `CTT.ChurchTuringThesis`: it mentions
only lambda terms and reduction, no Turing machines.
-/

namespace CTT

/-- Untyped lambda terms with named variables and named binders. -/
inductive Lam : Type where
  /-- a variable -/
  | var : ℕ → Lam
  /-- application -/
  | app : Lam → Lam → Lam
  /-- abstraction binding the variable named `x` -/
  | lam : ℕ → Lam → Lam

/-- Capture-allowing substitution `t[x := s]` (the standard convention for
the untyped calculus, where alpha-conversion is handled at the level of
reduction syntax). -/
def Lam.subst : Lam → ℕ → Lam → Lam
  | Lam.var y, x, s => if y = x then s else Lam.var y
  | Lam.app t u, x, s => Lam.app (Lam.subst t x s) (Lam.subst u x s)
  | Lam.lam y t, x, s => Lam.lam y (Lam.subst t x s)

/-- One-step beta-reduction: the beta axiom plus the three congruence rules. -/
inductive Step : Lam → Lam → Prop where
  /-- the beta axiom -/
  | beta {x : ℕ} {t s : Lam} : Step (Lam.app (Lam.lam x t) s) (Lam.subst t x s)
  /-- reduction in the function position -/
  | appL {t t' s : Lam} : Step t t' → Step (Lam.app t s) (Lam.app t' s)
  /-- reduction in the argument position -/
  | appR {t s s' : Lam} : Step s s' → Step (Lam.app t s) (Lam.app t s')
  /-- reduction under a binder -/
  | lamS {x : ℕ} {t t' : Lam} : Step t t' → Step (Lam.lam x t) (Lam.lam x t')

/-- Multi-step (zero or more) beta-reduction. -/
def Lam.Steps (t u : Lam) : Prop := Relation.ReflTransGen Step t u

/-- The Church numeral of `n`: `λf x. fⁿ x`. -/
def Lam.church (n : ℕ) : Lam :=
  Lam.lam 0 (Lam.lam 1
    (Nat.rec (Lam.var 1) (fun _ acc => Lam.app (Lam.var 0) acc) n))

/-- Lambda-definability of a partial function: some term `t` applied to the
Church numeral of `n` beta-reduces to the Church numeral of `m` exactly when
`f n = some m`, and has no Church numeral as a reduct exactly when
`f n = none` (divergence). -/
def LambdaComputable (f : ℕ →. ℕ) : Prop :=
  ∃ t : Lam, ∀ n m : ℕ,
    Lam.Steps (Lam.app t (Lam.church n)) (Lam.church m) ↔ f n = some m

end CTT


