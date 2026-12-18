-- Prove2me | Definitions.hex_de.hex_93.Def_ChaosAutobid_LiYorke
-- name    : ChaosAutobid_LiYorke
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:48:08.89788+00:00
-- url     : https://prove2.me/theorems/de93dda0-178f-50ae-9641-2202cf59cb92
-- title:
--   Li–Yorke chaos (the conclusion of Theorem A.1)
-- statement:
--   A map $F$ of a set $J \subseteq \mathbb R$ into itself **exhibits Li–Yorke chaos** if it satisfies the conclusion of Theorem A.1 (Li and Yorke, 1975): for every $t = 1, 2, \dots$ there is a point of $J$ that is periodic with least period $t$, and there is an uncountable set $S \subseteq J$ containing no periodic points such that (1) for all $p \ne q$ in $S$, $\limsup_t |F^t(p) - F^t(q)| > 0$ and $\liminf_t |F^t(p) - F^t(q)| = 0$, and (2) for all $p \in S$ and every periodic point $q \in J$, $\limsup_t |F^t(p) - F^t(q)| > 0$.
--
--   **Formalization Note** Periods are Mathlib's `Function.minimalPeriod`. For the nonnegative sequences involved, $\limsup > 0$ is written "there is $\delta > 0$ with $|F^t(p) - F^t(q)| \ge \delta$ for infinitely many $t$" and $\liminf = 0$ "for every $\delta > 0$, $|F^t(p) - F^t(q)| < \delta$ for infinitely many $t$" (equivalent, and free of Lean's junk `limsup` of unbounded sequences).
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Appendix A.1, Theorem A.1 and the sentence after it, p. 26 (PDF 28)

import Mathlib

namespace ChaosAutobid

open Filter

/-- Li–Yorke chaos (Appendix A.1, p. 26, PDF 28): a map `F` of the interval `J` into itself exhibits
Li–Yorke chaos if it satisfies the conclusion of Theorem A.1 (Li and Yorke, 1975):

* for every `t = 1, 2, …` there is a point of `J` that is periodic with (least) period `t`;
* there is an uncountable set `S ⊆ J` containing no periodic points such that
  1. for all `p ≠ q` in `S`, `limsup_t |F^t(p) − F^t(q)| > 0` and `liminf_t |F^t(p) − F^t(q)| = 0`;
  2. for every `p ∈ S` and every periodic point `q ∈ J`, `limsup_t |F^t(p) − F^t(q)| > 0`.

**Formalization Note** `F` is a map `ℝ → ℝ` with `F(J) ⊆ J`; only its values on `J` matter. A point
is periodic with period `t` when `Function.minimalPeriod F x = t` (`F^t(x) = x` and `F^s(x) ≠ x` for
`0 < s < t`), and periodic when it lies in `Function.periodicPts F`. `limsup_t a_t > 0` for the
nonnegative sequence `a_t = |F^t(p) − F^t(q)|` is written `∃ δ > 0, a_t ≥ δ` for infinitely many `t`,
and `liminf_t a_t = 0` is written `∀ δ > 0, a_t < δ` for infinitely many `t`; this avoids Lean's
junk value of `limsup` for unbounded sequences and is equivalent to the paper's conditions. -/
def LiYorkeChaotic (F : ℝ → ℝ) (J : Set ℝ) : Prop :=
  Set.MapsTo F J J ∧
  (∀ t : ℕ, 0 < t → ∃ x ∈ J, Function.minimalPeriod F x = t) ∧
  ∃ S : Set ℝ, S ⊆ J ∧ ¬ S.Countable ∧ (∀ p ∈ S, p ∉ Function.periodicPts F) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      (∃ δ > (0 : ℝ), ∃ᶠ t in atTop, δ ≤ |F^[t] p - F^[t] q|) ∧
      (∀ δ > (0 : ℝ), ∃ᶠ t in atTop, |F^[t] p - F^[t] q| < δ)) ∧
    (∀ p ∈ S, ∀ q ∈ J, q ∈ Function.periodicPts F →
      ∃ δ > (0 : ℝ), ∃ᶠ t in atTop, δ ≤ |F^[t] p - F^[t] q|)

end ChaosAutobid


