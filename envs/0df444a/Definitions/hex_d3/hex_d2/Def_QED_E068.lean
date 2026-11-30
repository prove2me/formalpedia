-- Prove2me | Definitions.hex_d3.hex_d2.Def_QED_E068
-- name    : QED_E068
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T10:53:38.6931+00:00
-- url     : https://prove2.me/theorems/d3d2db84-8d52-4758-8a0b-b80c4f5b6549
-- title:
--   QED-E068 statement definitions
-- statement:
--   Definitions for the QED problem QED-E068, ending with the proposition `Claim`.
--
--   Let $X_n=\{\operatorname{per}_n=0\}\subset\mathbb A^{n^2}_{\mathbb C}$ and let $\tilde\alpha(X_n)$ be Saito's minimal exponent (the smallest root of $b_{\operatorname{per}_n}(-s)/(1-s)$), so that $\operatorname{lct}(\mathbb A^{n^2},X_n)=\min\{1,\tilde\alpha(X_n)\}$ and $X_n$ has rational singularities iff $\tilde\alpha(X_n)>1$, i.e. iff $b_{\operatorname{per}_n}(s)=(s+1)q(s)$ with every root of $q$ less than $-1$. For $n=2$, $X_2$ is a nondegenerate quadric cone in $\mathbb A^4$ and $\tilde\alpha=2$. For $\det_n$ the Bernstein--Sato polynomial is $\prod_{i=1}^n(s+i)$, so $\tilde\alpha(\{\det_n=0\})=2$ for all $n$. Claim: for every $n\ge1$, $X_n$ has rational singularities; formally, some $b(s)=(s+1)q(s)$ with $q\ne0$ and all roots of $q$ of real part $<-1$ satisfies $P(s)\operatorname{per}_n^{s+1}=b(s)\operatorname{per}_n^s$ for some $P(s)\in D_{n^2}[s]$. Prove or disprove (a disproof is an $n$ with $\tilde\alpha(X_n)\le1$). Note: restricting to a generic linear subspace of dimension $r=\operatorname{codim}\operatorname{Sing}(X_n)$ gives an isolated homogeneous singularity, so $\tilde\alpha(X_n)\ge r/n$. Since $6\le r\le 2n$ is known and $r=2n$ is conjectured, that conjecture would give $\tilde\alpha(X_n)\ge2$ and rational singularities. Further questions (not part of the formal claim): determine $\tilde\alpha(X_n)$ for all $n\ge3$ (in particular for $n=3$); is $\tilde\alpha(X_n)=2$ for all $n$, or does $\tilde\alpha(X_n)\to\infty$?
-- source:
--   QED open problem QED-E068, https://floration.github.io/QED/#QED-E068

import Mathlib
/-! QED-E068: Singularities of the permanental hypersurface
The hypersurface where the n×n determinant vanishes has rational singularities. Decide whether the
hypersurface where the n×n permanent vanishes has rational singularities for every n (and compute
its minimal exponent).
Informal statement: Let X_n = {per_n = 0} ⊂ 𝔸^{n²}_ℂ and α̃(X_n) Saito's minimal exponent (the
smallest root of b_{per_n}(−s)/(1−s)). X_n has rational singularities iff α̃(X_n) > 1. Decide whether
X_n has rational singularities for every n (Claim: yes). Known: α̃(X_2) = 2; for det_n,
b(s) = ∏_{i=1}^n (s+i), so α̃ = 2. The sharper questions (exact value of α̃(X_n), e.g. n = 3; is
α̃(X_n) = 2 for all n?) are not part of Claim.
Formalization notes: The Bernstein–Sato polynomial b_f is the monic generator of the ideal of
b ∈ ℂ[s] for which there is an operator P(s) = ∑_{j,α} s^j c_{j,α}(x) ∂^α in D_n[s] with
P(s) f^{s+1} = b(s) f^s. Because the evaluation s ↦ m, f^s ↦ f^m is a D-module map to ℂ[x]_f and a
polynomial identity in s holding at all m ∈ ℕ holds identically, this functional identity is
equivalent to the polynomial identities ∑ m^j c_{j,α} ∂^α(f^{m+1}) = b(m) f^m for all m ∈ ℕ, which
is how `IsBMultiple` is stated (∂^α via iterated `MvPolynomial.pderiv`). Saito: rational
singularities ⇔ α̃ > 1 ⇔ b_f(s) = (s+1)q(s) with every root of q < −1. Since b_f divides every
admissible b and (s+1) | b_f, this is equivalent to: some admissible b has the form (s+1)q with q ≠ 0
and all roots of q having real part < −1 (roots of b-functions are negative rationals). n = 0 is
excluded (per_0 = 1 is a unit).
Proving `Claim` = per_n has rational singularities for all n ≥ 1 (exhibit such operators).
Proving `¬Claim` = for some n, α̃(per_n) ≤ 1 (non-rational singularities).
-/
namespace OpenProblems.QEDE068

/-- The n×n permanent as a polynomial in the n² entries. -/
noncomputable def per (n : ℕ) : MvPolynomial (Fin n × Fin n) ℂ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, MvPolynomial.X (i, π i)

/-- Iterated partial derivative `∂^α g` (the partials commute, so the order is irrelevant). -/
noncomputable def iterPDeriv {σ : Type*} [Fintype σ] [DecidableEq σ] (α : σ →₀ ℕ)
    (g : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  (Finset.univ : Finset σ).toList.foldr
    (fun i acc => (⇑(MvPolynomial.pderiv i : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)))^[α i] acc) g

/-- `b` lies in the Bernstein–Sato ideal of `f`: some `P(s) = ∑ s^j c_{j,α} ∂^α` satisfies
`P(s) f^{s+1} = b(s) f^s`, written via the equivalent identities at every `s = m ∈ ℕ`. -/
def IsBMultiple {σ : Type*} [Fintype σ] [DecidableEq σ] (f : MvPolynomial σ ℂ)
    (b : Polynomial ℂ) : Prop :=
  ∃ (S : Finset (ℕ × (σ →₀ ℕ))) (c : ℕ × (σ →₀ ℕ) → MvPolynomial σ ℂ),
    ∀ m : ℕ,
      ∑ jα ∈ S, MvPolynomial.C ((m : ℂ) ^ jα.1) * c jα * iterPDeriv jα.2 (f ^ (m + 1)) =
        MvPolynomial.C (b.eval (m : ℂ)) * f ^ m

def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ q : Polynomial ℂ, q ≠ 0 ∧ (∀ r : ℂ, q.IsRoot r → r.re < -1) ∧
    IsBMultiple (per n) ((Polynomial.X + 1) * q)

end OpenProblems.QEDE068


