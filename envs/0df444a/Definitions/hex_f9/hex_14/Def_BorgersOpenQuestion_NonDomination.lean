-- Prove2me | Definitions.hex_f9.hex_14.Def_BorgersOpenQuestion_NonDomination
-- name    : BorgersOpenQuestion_NonDomination
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:01.700699+00:00
-- url     : https://prove2.me/theorems/f9147382-84f5-5b11-aab0-de24d90f8b71
-- title:
--   The non-domination property of a product set of strategies
-- statement:
--   Given a stochastic mechanism $M=\langle S,g\rangle$ and a cardinal state $u$, a product set $\tilde S=\times_{j\in I}\tilde S_j\subseteq S$ satisfies the **non-domination property** at $u$ (Section 5.1.2, p. 13) iff for every agent $i$ and every $s_i\in\tilde S_i$, $s_i$ is not strictly dominated on $\tilde S$ (the dominator ranges over the full $S_i$, the opponents over $\tilde S_{-i}$; strict dominance as on p. 5). Equivalently, for all $(s_i,s_i')\in\tilde S_i\times S_i$ there is $s_{-i}\in\tilde S_{-i}$ with $U_i[g(s_i,s_{-i})]\ge U_i[g(s_i',s_{-i})]$.
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Section 5.1.2, p. 13

import Mathlib
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance

namespace BorgersOpenQuestion

/-!
# The non-domination property

Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Section 5.1.2, p. 13.

**Formalization Note.**
* A product set `S̃ = ×_j S̃_j ⊆ S` is given by its factors `T : (i : I) → Set (S i)`.
* `HasNonDominationProperty g u T` is the paper's "`S̃` satisfies the non-domination property at the
  cardinal state `u`" (p. 13): for every `i ∈ I` and every `s_i ∈ S̃_i`, `s_i` is not strictly
  dominated on `S̃` (`StrictlyDominatedOn`, p. 5: the dominator ranges over the full `S_i`, the
  opponents over `S̃_{-i}`). The page's "or equivalently" display is the negation of strict
  dominance written out; the primary wording is used.
-/

variable {I Z : Type*} [DecidableEq I] [Fintype Z]

/-- `S̃ = ×_j T j` satisfies the non-domination property at `u` (p. 13): no `s_i ∈ T i` is strictly
dominated on `×_j T j` in `M = ⟨S, g⟩` at `u`. -/
def HasNonDominationProperty {S : I → Type*} (g : ((i : I) → S i) → Lottery Z)
    (u : I → Z → ℝ) (T : (i : I) → Set (S i)) : Prop :=
  ∀ i, ∀ si ∈ T i, ¬ StrictlyDominatedOn g u T i si

end BorgersOpenQuestion


