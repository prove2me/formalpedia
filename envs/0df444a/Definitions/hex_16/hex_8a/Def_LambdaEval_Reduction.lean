-- Prove2me | Definitions.hex_16.hex_8a.Def_LambdaEval_Reduction
-- name    : LambdaEval_Reduction
-- status  : Definition
-- author  : @LeeeeT
-- created : 2026-12-11T14:01:52.902904+00:00
-- url     : https://prove2.me/theorems/168a31c0-c608-5abd-acef-17ffd7941a80
-- title:
--   Full $\beta$-reduction, normal forms and reduction sequences of fixed length
-- statement:
--   This definition fixes β-reduction on de Bruijn terms.
--
--   1. A renaming $\rho : \mathbb N \to \mathbb N$ acts on the free indices of a term. Under a binder it is lifted to fix $0$ and send $n+1$ to $\rho(n)+1$. The shift $t\uparrow^{\delta}_{c}$ adds $\delta$ to every free index $\ge c$.
--   2. The substitution $b[s/j]$ replaces $\mathsf{var}\,j$ by $s$, keeps indices $< j$, and decrements indices $> j$. Under a binder it continues with $j+1$ and $s\uparrow^1_0$.
--   3. A **β-step** $t \to_\beta t'$ contracts one redex anywhere in the term, including under abstractions:
--   $$(\lambda.\,b)\,a \to_\beta b[a/0],$$
--   closed under $\lambda.\,(-)$ and under both sides of an application.
--   4. A term is **normal** if it has no β-step.
--   5. For a relation $R$ on terms, $t \to_R^L t'$ means a sequence of exactly $L$ $R$-steps from $t$ to $t'$, and $t$ **normalizes in $L$ $R$-steps to $\mathit{nf}$** if $t \to_R^L \mathit{nf}$ and $\mathit{nf}$ is β-normal.
-- source:
--   Formalization written for this mission. EAL is the affine variant of elementary linear logic (Girard, Light linear logic, Inf. Comput. 143, 1998, https://doi.org/10.1006/inco.1998.2700). The typing rules are a Curry-style presentation intended to type the same pure terms as the natural-deduction system NEAL (Coppola, Dal Lago, Ronchi Della Rocca, Light logics and the call-by-value lambda calculus, LMCS 4(4:5), 2008, https://arxiv.org/abs/0809.0195, Section 3, Table 1), with an explicit box-depth bound. This correspondence is argued informally, not formalized.

import Definitions.hex_25.hex_0c.Def_LambdaEval_Term

namespace LambdaEval
namespace Term

/-- Lift a variable renaming under one `lam` binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => ρ n + 1

/-- Apply a de Bruijn variable renaming to a term. -/
def rename (ρ : Nat → Nat) : Term → Term
  | var n   => var (ρ n)
  | lam b   => lam (b.rename (liftRen ρ))
  | app f a => app (f.rename ρ) (a.rename ρ)

/-- Renaming that shifts all indices `≥ cutoff` up by `delta`. -/
def shiftRen (delta cutoff : Nat) (n : Nat) : Nat :=
  if n < cutoff then n else n + delta

/-- Shift all free de Bruijn indices `≥ cutoff` up by `delta`. -/
def shift (t : Term) (delta cutoff : Nat) : Term :=
  t.rename (shiftRen delta cutoff)

/-- Capture-avoiding β-substitution at depth `j`:
in `t`, replaces `var j` with `s`, leaves bound indices `< j` unchanged,
and decrements outer free indices `> j` by `1` (accounting for the eliminated `lam`). -/
def substBeta : Term → Nat → Term → Term
  | var n, j, s =>
    if n < j then var n
    else if n = j then s
    else var (n - 1)
  | lam b,   j, s => lam (b.substBeta (j + 1) (s.shift 1 0))
  | app f a, j, s => app (f.substBeta j s) (a.substBeta j s)

end Term

/-- One step of full β-reduction (a redex may be contracted anywhere, including under `lam`). -/
inductive BetaStep : Term → Term → Prop where
  | beta (body arg : Term) :
      BetaStep (.app (.lam body) arg) (body.substBeta 0 arg)
  | lam {b b' : Term} :
      BetaStep b b' → BetaStep (.lam b) (.lam b')
  | appL {f f' a : Term} :
      BetaStep f f' → BetaStep (.app f a) (.app f' a)
  | appR {f a a' : Term} :
      BetaStep a a' → BetaStep (.app f a) (.app f a')

/-- `t` is in full β-normal form: no β-redex exists anywhere inside `t`. -/
def IsNormal (t : Term) : Prop :=
  ∀ t', ¬ BetaStep t t'

/-- `StepsIn R L t t'` means `t` reaches `t'` in exactly `L` steps of the relation `R`. -/
inductive StepsIn (R : Term → Term → Prop) : Nat → Term → Term → Prop where
  | refl (t : Term) :
      StepsIn R 0 t t
  | step {L : Nat} {t₁ t₂ t₃ : Term} :
      R t₁ t₂ → StepsIn R L t₂ t₃ → StepsIn R (L + 1) t₁ t₃

/-- `t` reaches the β-normal form `nf` in exactly `L` steps of `R`. -/
def NormalizesIn (R : Term → Term → Prop) (L : Nat) (t nf : Term) : Prop :=
  StepsIn R L t nf ∧ IsNormal nf

end LambdaEval


