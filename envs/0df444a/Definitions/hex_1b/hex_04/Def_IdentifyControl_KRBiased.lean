-- Prove2me | Definitions.hex_1b.hex_04.Def_IdentifyControl_KRBiased
-- name    : IdentifyControl_KRBiased
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T10:50:05.326488+00:00
-- url     : https://prove2.me/theorems/1b04cd22-7e2b-5c52-8828-590d28a7dade
-- title:
--   Biased measure $\mu^S_p$ and influence $\mathrm{Inf}_p$
-- statement:
--   Biased measures and influences from Section 2.2 of Khot and Regev.
--
--   **Biased measure on a finite universe.** Let $S$ be a finite set and $p\in\mathbb R$. For a family $\mathcal H$ of finite sets,
--
--   $$
--   \mu^S_p(\mathcal H)=\sum_{H\in\mathcal H,\ H\subseteq S}p^{|H|}(1-p)^{|S|-|H|}.
--   $$
--
--   For $0\le p\le1$ this is the probability that a random subset of $S$, containing each element independently with probability $p$, lies in $\mathcal H$. For $S=[N]$ it is the measure $\mu_p$ of `IdentifyControl_StrongUGC`.
--
--   **Influence.** For a family $\mathcal F$ of subsets of $[N]$ and $i\in[N]$,
--
--   $$
--   \mathrm{Inf}_p(\mathcal F;i)=\mu_p\bigl(\{F\subseteq[N] : \text{exactly one of } F\cup\{i\},\ F\setminus\{i\} \text{ lies in } \mathcal F\}\bigr).
--   $$
--
--   The average sensitivity of $\mathcal F$ is $\mathrm{as}_p(\mathcal F)=\sum_i\mathrm{Inf}_p(\mathcal F;i)$. These notions enter the soundness analysis of the Khot–Regev reduction through Friedgut's theorem and Lemma 2.7.
--
--   **Formalization Note** `muS p S 𝓗` ignores the members of $\mathcal H$ that are not subsets of $S$, so families of subsets of a larger ground set can be measured on a sub-universe.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 2.2 (pp. 4-5: the measure mu_p^R of a set and of a family, the influence Inf_p^R(F; sigma) and the average sensitivity as_p)

import Mathlib
import Definitions.hex_e8.hex_e9.Def_IdentifyControl_StrongUGC

set_option autoImplicit false

/-!
# Biased measures and influences on a finite universe (Khot–Regev, Section 2.2)
-/

namespace IdentifyControl.KR

/-- The `p`-biased measure of a family `𝓗` of subsets of a finite universe `S`: the sum of
`p ^ |H| (1 - p) ^ (|S| - |H|)` over the members `H ⊆ S` of `𝓗` (members that are not subsets of `S`
do not count). -/
noncomputable def muS {α : Type} [DecidableEq α] (p : ℝ) (S : Finset α) (𝓗 : Finset (Finset α)) : ℝ :=
  ∑ H ∈ 𝓗.filter (· ⊆ S), p ^ H.card * (1 - p) ^ (S.card - H.card)

/-- The influence of the element `i` on a family `𝓕` of subsets of `[N]` under the `p`-biased
measure: the measure of the sets `F` for which exactly one of `F ∪ {i}`, `F \ {i}` lies in `𝓕`. -/
noncomputable def inflP {N : ℕ} (p : ℝ) (𝓕 : Finset (Finset (Fin N))) (i : Fin N) : ℝ :=
  muP p (Finset.univ.filter fun F => xor (decide (insert i F ∈ 𝓕)) (decide (F.erase i ∈ 𝓕)) = true)

end IdentifyControl.KR


