-- Prove2me | Definitions.hex_27.hex_9c.Def_RestrictedAP_Counting_SeminormX
-- name    : RestrictedAP_Counting_SeminormX
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-04T05:45:47.30787+00:00
-- url     : https://prove2.me/theorems/279c2d97-5b73-595b-b01c-3a54284704ee
-- title:
--   The seminorm $\|\cdot\|_{\nu,\alpha}$ over distributions on $\Sigma^3$ whose $x$-marginal is $\nu$
-- statement:
--   For a distribution $\nu$ on a finite alphabet $\Sigma$ and $\alpha>0$, let $\mathcal M^{x}_{\nu,\alpha}$ be the set of distributions $\mu$ on $\Sigma^3$ that are pairwise connected, have no $(\mathbb Z,+)$-embedding, have every atom of probability at least $\alpha$, and whose **$x$-marginal** is $\nu$. For $f:\Sigma^n\to\mathbb C$ define
--   $$\|f\|_{\nu,\alpha}=\sup_{\mu\in\mathcal M^{x}_{\nu,\alpha}}\|f\|_\mu,\qquad \|f\|_\mu=\sup_{g,h\ 1\text{-bounded}}\Big|\mathop{\mathbb E}_{(x,y,z)\sim\mu^{\otimes n}}[f(x)g(y)h(z)]\Big| .$$
--   These are `MSetX` and `nuNormX`.
--
--   **Formalization Note** Definition 2.18 of the paper as printed asks that *one of* the three marginals of $\mu$ be $\nu$ ("$\mu_x=\nu$ or $\mu_y=\nu$ or $\mu_z=\nu$"); that set is `MSet`, with norm `nuNorm`. Since $f$ sits on the $x$-coordinate of $\|f\|_\mu$, a $\mu$ whose $y$-marginal is $\nu$ may have an $x$-marginal $\nu'\neq\nu$, and then $\|f\|_\mu$ is not bounded by the $L^2(\nu^{\otimes n})$ norm of $f$: for $\mu=\nu'\otimes\nu\otimes\nu$ one has $\|f\|_\mu\ge|\mathbb E_{\nu'^{\otimes n}}f|$. So the inequality $\|g\|_\nu\le\|g\|_2$ used in the proof of Lemma 4.4 (p. 27) fails for the printed definition, and Lemmas 4.1 and 4.4 appear to fail with it for large $n$ (argument of dbenbenn, not machine-checked). The definition here is the reading under which the proofs and every later use are correct: in Section 5 all three marginals equal $\nu$. One has $\mathcal M^x_{\nu,\alpha}\subseteq\mathcal M_{\nu,\alpha}$.
-- source:
--   Bhangale, Khot, Liu, Minzer, A Counting Lemma for Somewhat Restricted 3-APs, arXiv:2608.17365 (copy sha256 de0b96c1…), p. 12, Definitions 2.18–2.19; p. 27, proof of Lemma 4.4

import Mathlib
import Definitions.hex_1a.hex_07.Def_RestrictedAP_Counting_Distributions
import Definitions.hex_da.hex_0c.Def_RestrictedAP_Counting_Seminorms

namespace RestrictedAP.Counting

/-!
# The seminorm `‖·‖_{ν,α}` over distributions whose `x`-marginal is `ν`

Bhangale, Khot, Liu, Minzer, *A Counting Lemma for Somewhat Restricted 3-APs*,
arXiv:2608.17365 (copy sha256 de0b96c1…), p. 12, Definitions 2.18–2.19; p. 27, proof of
Lemma 4.4: "the trivial `‖g‖_ν ≤ ‖g‖₂`".

**Formalization Note.** Definition 2.18 as printed lets `μ ∈ M_ν` have *any one* of its three
marginals equal to `ν` ("`μ_x = ν` or `μ_y = ν` or `μ_z = ν`"). In `‖f‖_μ` the function `f` sits on
the `x`-coordinate, so a `μ` whose `y`-marginal is `ν` may have an `x`-marginal `ν' ≠ ν`, and
then `‖f‖_μ` is not controlled by the `L²(ν^{⊗n})` norm of `f`: the inequality `‖g‖_ν ≤ ‖g‖₂`
used on p. 27 fails (take `μ = ν' ⊗ ν ⊗ ν`), and Lemmas 4.1 and 4.4 appear to fail with it for
large `n` (argument of dbenbenn, not machine-checked). The reading under which the proofs and every later use (Section 5, where all three
marginals are `ν`) are correct is `μ_x = ν`. `MSetX` and `nuNormX` are Definitions 2.18 and 2.19
with that reading; everything else is as in `MSet` and `nuNorm`.
-/

/-- `M_{ν,α}` with the `x`-marginal equal to `ν`: pairwise connected distributions `μ` on `Sig^3`
with no `(ℤ,+)`-embedding, with `μ_x = ν`, all of whose atoms have probability `≥ α`. -/
def MSetX {Sig : Type*} [Fintype Sig] [DecidableEq Sig] (ν : Sig → ℝ) (α : ℝ) :
    Set (Sig × Sig × Sig → ℝ) :=
  {μ | IsDist μ ∧ PairwiseConnected μ ∧ ¬ DistHasEmbedding ℤ μ ∧ marginal μ 0 = ν ∧
    AtomsAtLeast μ α}

/-- `‖f‖_{ν,α} = sup_{μ ∈ M_{ν,α}, μ_x = ν} ‖f‖_μ`. When the set is empty the real `sSup` is `0`,
the supremum of the empty family of nonnegative numbers. -/
noncomputable def nuNormX {Sig : Type*} [Fintype Sig] [DecidableEq Sig] {n : ℕ}
    (ν : Sig → ℝ) (α : ℝ) (f : (Fin n → Sig) → ℂ) : ℝ :=
  sSup ((fun μ => muSeminorm μ f) '' MSetX ν α)

end RestrictedAP.Counting


