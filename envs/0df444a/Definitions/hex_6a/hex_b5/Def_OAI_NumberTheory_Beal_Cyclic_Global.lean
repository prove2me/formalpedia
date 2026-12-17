-- Prove2me | Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
-- name    : OAI_NumberTheory_Beal_Cyclic_Global
-- status  : Definition
-- author  : @Tariolle
-- created : 2026-12-17T00:52:30.924408+00:00
-- url     : https://prove2.me/theorems/6ab52024-0825-5fb3-af74-2ace73399502
-- title:
--   The global cyclic height inequality (statement)
-- statement:
--   Write $\overline{\mathbb Q}$ for an algebraic closure of $\mathbb Q$. For a function $g$ on primes with finite support put $\Sigma(g)=\sum_p g(p)\log p$, and for $q>1$ let
--
--   $$\operatorname{budget}(q)=2\log q+2\Bigl(\tfrac{q}{q-1}\log q-\log(q-1)\Bigr)-4.83.$$
--
--   A finite set $R\subset\overline{\mathbb Q}$ is **inverse-stable** for $w$ when every automorphism $\sigma$ of $\overline{\mathbb Q}$ maps $R$ into $R$ if $\sigma w=w$ and into $R^{-1}$ otherwise. For a shape $s$ and $a,b$ in a $p$-adic field let $\operatorname{padMin}_s(a,b)=\tfrac{2}{n_s}\min(v_p(a),v_p(b))$.
--
--   Given a *local predicate* $\mathcal L(s,p,q,x,d)$, the proposition $\operatorname{Global}(\mathcal L)$ asserts: for every shape $s$, every root $w\in\overline{\mathbb Q}$ of $s$, every inverse-stable finite set $R$ avoiding $0,1,-1$, every nonempty finite family $(a_i,b_i)$ in $\overline{\mathbb Q}$ with $a_i/b_i\in R$, every $q>1$, every real $A$ and all finitely supported $g,\mathrm{cap}$, if
--
--   1. $\log\bigl(|\sigma a_i|^{2/n_s}+|\sigma b_i|^{2/n_s}\bigr)\le A$ for every $i$ and every embedding $\sigma:\overline{\mathbb Q}\to\mathbb C$;
--   2. for every prime $p$ and every embedding $\sigma$ of $\overline{\mathbb Q}$ into $\overline{\mathbb Q}_p$ there are reals $d_i$ with $\mathcal L(s,p,q,\sigma a_i/\sigma b_i,d_i)$, $\operatorname{padMin}_s(\sigma a_i,\sigma b_i)\le\mathrm{cap}(p)$ and $|I|\,g(p)\le\sum_i\bigl(d_i+\operatorname{padMin}_s(\sigma a_i,\sigma b_i)\bigr)$;
--   3. $9+\Sigma(\mathrm{cap})\le A$,
--
--   then
--
--   $$\Sigma(g)\le A+\delta_s+\max\Bigl(0,\ \log\frac{n_s\,|R|}{2}+\operatorname{budget}(q)\Bigr).$$
--
--   This is the interface between the spectral (analytic) part of the cyclic method and its arithmetic applications: applications only need the local estimates, and the global inequality converts them into a height bound.
--
--   **Formalization Note** The constant $-4.83$ is a numerical upper bound for $-2\gamma-2\log(2\pi)$. The definition only states the property; it is asserted nowhere in this file.
-- source:
--   https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Global.lean#L38-L59

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.FiniteSupport.Basic

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

abbrev Qbar := AlgebraicClosure ℚ

def primeSum (g : Nat.Primes → ℝ) : ℝ :=
  ∑ᶠ p : Nat.Primes, g p * log p.val

/-- Budget, ex δ and frame size. Uses numerical upper bound
−2γ − 2 log (2π) < −4.83. -/
def budget (q : ℝ) : ℝ :=
  2 * log q + 2 * (q / (q-1) * log q - log (q-1)) - 4.83

abbrev LocalPred :=
  Shape → (p : Nat.Primes) → ℝ → PadicAlgCl p.val → ℝ → Prop

def inverseStable (w : Qbar) (R : Finset Qbar) : Prop :=
  ∀ t ∈ R, ∀ σ : Qbar →+* Qbar,
    (σ w = w → σ t ∈ R) ∧ (σ w ≠ w → (σ t)⁻¹ ∈ R)

def padVal {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) : ℝ :=
  -log ‖x‖ / log p

def Shape.padMin (s : Shape) {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) : ℝ :=
  2 / s.n * min (padVal a) (padVal b)

def Global (Local : LocalPred) : Prop :=
  ∀ (s : Shape) (w : Qbar) (R : Finset Qbar)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (a b : ι → Qbar) (q A : ℝ) (g cap : Nat.Primes → ℝ),
    s.Root w →
    inverseStable w R →
    (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) →
    (∀ i, a i / b i ∈ R) →
    1 < q →
    g.HasFiniteSupport → cap.HasFiniteSupport →
    (∀ i (σ : Qbar →+* ℂ),
      log (‖σ (a i)‖ ^ ((2:ℝ)/s.n) + ‖σ (b i)‖ ^ ((2:ℝ)/s.n)) ≤ A) →
    (∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ,
        (∀ i, Local s p q (σ (a i) / σ (b i)) (d i) ∧
          s.padMin (σ (a i)) (σ (b i)) ≤ cap p) ∧
        Fintype.card ι * g p ≤
          ∑ i, (d i + s.padMin (σ (a i)) (σ (b i)))) →

    9 + primeSum cap ≤ A →
    primeSum g ≤
      A + s.delta + max 0 (log ((s.n : ℝ) * R.card / 2) + budget q)

end OAI.NumberTheory.Beal.Cyclic


