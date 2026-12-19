-- Prove2me | Definitions.hex_66.hex_2f.Def_PosNegVotes_BaseEJR
-- name    : PosNegVotes_BaseEJR
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:42.645918+00:00
-- url     : https://prove2.me/theorems/662fa9bc-1521-5257-8439-788f011504dd
-- title:
--   Feasible outcomes $\mathcal F$ (4), Definition 6 (Base EJR cohesiveness), $\mathrm{claim}(S)$ and Formula (7)
-- statement:
--   **Feasible outcomes (4).** $\mathcal F = \{P \subseteq C \cup \neg C : |P \cap C| \le k,\ \neg(P \cap C) \cap (P \cap \neg C) = \emptyset\}$.
--
--   **Definition 6.** For a positive integer $\ell$, $S$ is **$\ell$-cohesive (Base EJR)** if for each $T \in \mathcal F$ either there is a set $X \subseteq A_S \cup \neg D_S$ with $|X| \ge \ell$ and $T \cup X \in \mathcal F$, or $|S|/n > \ell/(|T| + \ell)$.
--
--   **claim(S).** With $s = |S|$, $a = |A_S|$, $d = |D_S|$, the cases tested in order:
--   $$\mathrm{claim}(S) = \begin{cases} d - k & \text{if } \frac{n}{n-s}k \le d,\\ \frac{s}{2n-s}(d + k) & \text{if } \frac{n-s}{n}k \le d \le \frac{n}{n-s}k \text{ and } \frac{2n-s}{n}a + \frac{n-s}{n}d \ge k,\\ \frac{s}{n}k & \text{if } a + d \ge k,\ d \le \frac{n-s}{n}k,\ a \le m - \frac{n-s}{n}k,\\ a + k - m & \text{if } a + d \ge k,\ d \le \frac{n-s}{n}k,\ m - \frac{n-s}{n}k \le a,\ a + k - m \le \frac{s}{n}(a + d),\\ \frac{s}{n}(d + a) & \text{otherwise.}\end{cases}$$
--
--   **Formula (7).** For $T = T^+ \cup T^-$, $|D_S| + |T^+ \setminus D_S| + \min(|A_S|, k - |T^+| + |T^-|) - |T|$.
--
--   **Case 4 admissible sets.** $T = T^+ \cup T^-$ with $D_S \subseteq T^+$, $T^+ \cap A_S = \emptyset$, $|T^+| \le k$, $T^- \subseteq \neg A_S$ and $|T| \le \frac{n - |S|}{|S|}\mathrm{claim}(S)$.
--
--   **Formalization Note** Definition 6 is printed with $X \subseteq A_S$ and "$\ell/|T|+\ell$"; in the symmetric model the commonly approved items of $S$ are $A_S \cup \neg D_S$, as the proof of Proposition 10 uses throughout, and the fraction is $\ell/(|T|+\ell)$ (notation repairs). Negative parts $T^-$ are given by the set of $c$ with $\neg c \in T^-$.
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Appendix A.3, (4), Definition 6, Proposition 10, Formula (7), PDF pp. 27–31

import Mathlib
import Definitions.hex_c6.hex_9f.Def_PosNegVotes_Election

namespace PosNegVotes

namespace Election

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
variable (E : Election V C)

/-- The feasible outcomes `F` of Formula (4) (Appendix A.3, PDF p. 27):
`F = {W ⊆ C ∪ ¬C : |W ∩ C| ⩽ k and ¬(W ∩ C) ∩ (W ∩ ¬C) = ∅}`.

**Formalization Note** `C ∪ ¬C` is `C ⊕ C` (`Sum.inr c = ¬c`); `P.toLeft = P ∩ C` and
`P.toRight` is the set of `c` with `¬c ∈ P`. -/
def IsFeasibleOutcome (P : Finset (C ⊕ C)) : Prop :=
  P.toLeft.card ≤ E.k ∧ Disjoint P.toLeft P.toRight

/-- **Definition 6** (Base EJR cohesiveness, Appendix A.3, PDF p. 27): for a positive integer
`ℓ`, `S` is `ℓ`-cohesive (in the sense of Base EJR) if for each feasible `T ∈ F` either there is
a set `X ⊆ A_S ∪ ¬D_S` with `|X| ⩾ ℓ` such that `T ∪ X` is feasible, or `|S|/n > ℓ/(|T| + ℓ)`.
(`ℓ ≥ 1` is imposed where it is used.)

**Formalization Note** The page prints `X ⊆ A_S` and `ℓ/|T|+ℓ`; in the symmetric model the
commonly approved items of `S` in `C ∪ ¬C` are `A_S ∪ ¬D_S` (used throughout the proof of
Proposition 10, PDF pp. 28–34), and the fraction is `ℓ/(|T| + ℓ)` (PDF p. 28, "Formula (5)"). -/
def IsBaseCohesive (S : Finset V) (ℓ : ℕ) : Prop :=
  ∀ T : Finset (C ⊕ C), E.IsFeasibleOutcome T →
    (∃ X ⊆ (E.commonApproved S).disjSum (E.commonDisapproved S),
        ℓ ≤ X.card ∧ E.IsFeasibleOutcome (T ∪ X)) ∨
      (ℓ : ℝ) / ((T.card : ℝ) + ℓ) < (S.card : ℝ) / (Fintype.card V : ℝ)

/-- `claim(S)`, the five-case bound of **Proposition 10** (PDF p. 27), with `n = |V|`,
`m = |C|`, `s = |S|`, `a = |A_S|`, `d = |D_S|`; the cases are tested in the printed order:

* `d − k` if `n/(n−s)·k ⩽ d`;
* `s/(2n−s)·(d + k)` if `(n−s)/n·k ⩽ d ⩽ n/(n−s)·k` and `(2n−s)/n·a + (n−s)/n·d ⩾ k`;
* `s/n·k` if `a + d ⩾ k`, `d ⩽ (n−s)/n·k` and `a ⩽ m − (n−s)/n·k`;
* `a + k − m` if `a + d ⩾ k`, `d ⩽ (n−s)/n·k`, `m − (n−s)/n·k ⩽ a` and `a + k − m ⩽ s/n·(a + d)`;
* `s/n·(d + a)` otherwise. -/
noncomputable def baseClaim (S : Finset V) : ℝ :=
  let n : ℝ := Fintype.card V
  let m : ℝ := Fintype.card C
  let s : ℝ := S.card
  let k : ℝ := E.k
  let a : ℝ := (E.commonApproved S).card
  let d : ℝ := (E.commonDisapproved S).card
  if n / (n - s) * k ≤ d then d - k
  else if (n - s) / n * k ≤ d ∧ d ≤ n / (n - s) * k ∧ (2 * n - s) / n * a + (n - s) / n * d ≥ k then
    s / (2 * n - s) * (d + k)
  else if a + d ≥ k ∧ d ≤ (n - s) / n * k ∧ a ≤ m - (n - s) / n * k then s / n * k
  else if a + d ≥ k ∧ d ≤ (n - s) / n * k ∧ m - (n - s) / n * k ≤ a ∧ a + k - m ≤ s / n * (a + d)
  then a + k - m
  else s / n * (d + a)

/-- **Formula (7)** (proof of Proposition 10, PDF p. 29): for `T = T⁺ ∪ T⁻` with positive part
`T⁺` (`Tp`) and negative part `T⁻ = ¬Tn`,
`|D_S| + |T⁺ ∖ D_S| + min(|A_S|, k − |T⁺| + |T⁻|) − |T|`. -/
noncomputable def formula7 (S : Finset V) (Tp Tn : Finset C) : ℝ :=
  ((E.commonDisapproved S).card : ℝ) + ((Tp \ E.commonDisapproved S).card : ℝ) +
    min ((E.commonApproved S).card : ℝ) ((E.k : ℝ) - Tp.card + Tn.card) - (Tp.card + Tn.card)

/-- The sets `T = T⁺ ∪ ¬Tn` over which Formula (7) is minimised in Case 4 of the proof of
Proposition 10 (PDF pp. 28–31): `D_S ⊆ T⁺`, `T⁺ ∩ A_S = ∅`, `|T⁺| ⩽ k`, `T⁻ ⊆ ¬A_S`, and
`|T| ⩽ (n − |S|)/|S| · claim(S)` (Formula (5)). -/
def IsCase4Admissible (S : Finset V) (Tp Tn : Finset C) : Prop :=
  E.commonDisapproved S ⊆ Tp ∧ Disjoint Tp (E.commonApproved S) ∧ Tp.card ≤ E.k ∧
    Tn ⊆ E.commonApproved S ∧
    ((Tp.card + Tn.card : ℕ) : ℝ) ≤
      ((Fintype.card V : ℝ) - S.card) / (S.card : ℝ) * E.baseClaim S

end Election

end PosNegVotes


