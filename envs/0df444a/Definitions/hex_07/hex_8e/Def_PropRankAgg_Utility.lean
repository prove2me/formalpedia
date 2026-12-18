-- Prove2me | Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility
-- name    : PropRankAgg_Utility
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:22.576109+00:00
-- url     : https://prove2.me/theorems/078e7b04-eba4-5bd2-a0f5-b28eb7937901
-- title:
--   Utility $u(\succ, \rhd)$, candidate utility $u(\succ, x, X)$, swap distance, pair sets $A(\succ)$ and Borda score $U(b, x, X)$
-- statement:
--   * $u(\succ, \rhd) = |\{(x,y) \in C^2 : x \succ y \text{ and } x \rhd y\}|$;
--   * $u(\succ, x, X) = |\{y \in X \setminus \{x\} : x \succ y\}|$;
--   * $\mathrm{swap}(\succ, \rhd) = |\{(x,y) \in C^2 : x \succ y \wedge y \rhd x\}|$;
--   * $A(\succ) = \{(x_i, x_j) \in C \times C : x_i \succ x_j\}$;
--   * $U(b, x, X) = \sum_{\succ \in \mathcal R} b(\succ)\, u(\succ, x, X)$ for budgets $b : \mathcal R \to \mathbb R$.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, §2, p. 5 (PDF 6); §4, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_e0.hex_d5.Def_PropRankAgg_laterCands

open ManipPotential

namespace PropRankAgg

/-- The **utility** of an input ranking `≻` for an output ranking `▷` (arXiv:2508.16177v2, §2,
p. 5, PDF 6): `u(≻, ▷) = |{(x, y) ∈ C² : x ≻ y and x ▷ y}|`, the number of ordered pairs on which the
two rankings agree. -/
def util {m : ℕ} (p o : Ranking m) : ℕ :=
  (Finset.univ.filter (fun xy : Fin m × Fin m => p.Prefers xy.1 xy.2 ∧ o.Prefers xy.1 xy.2)).card

/-- The utility of candidate `x` within the set `X` for the ranking `≻` (its Borda score in `X`)
(arXiv:2508.16177v2, §2, p. 5): `u(≻, x, X) = |{y ∈ X \ {x} : x ≻ y}|`. -/
def candUtil {m : ℕ} (p : Ranking m) (x : Fin m) (X : Finset (Fin m)) : ℕ :=
  ((X.erase x).filter (fun y => p.Prefers x y)).card

/-- The **swap distance** (arXiv:2508.16177v2, §2, p. 5):
`swap(≻, ▷) = |{(x, y) ∈ C² : x ≻ y ∧ y ▷ x}|`. -/
def swapDist {m : ℕ} (p o : Ranking m) : ℕ :=
  (Finset.univ.filter (fun xy : Fin m × Fin m => p.Prefers xy.1 xy.2 ∧ o.Prefers xy.2 xy.1)).card

/-- The pair set of a ranking (arXiv:2508.16177v2, §2, p. 5):
`A(≻) = {(xᵢ, xⱼ) ∈ C × C : xᵢ ≻ xⱼ}`. -/
def pairSet {m : ℕ} (p : Ranking m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun xy : Fin m × Fin m => p.Prefers xy.1 xy.2)

/-- The **Borda score** of `x` in `X` with respect to budgets `b : ℛ → ℝ` (arXiv:2508.16177v2, §4,
p. 9, PDF 10): `U(b, x, X) = ∑_{≻ ∈ ℛ} b(≻) · u(≻, x, X)`. -/
def borda {m : ℕ} (b : Ranking m → ℝ) (x : Fin m) (X : Finset (Fin m)) : ℝ :=
  ∑ p, b p * (candUtil p x X : ℝ)

end PropRankAgg


