-- Prove2me | Definitions.hex_f5.hex_24.Def_NSWUGHard_Balanced
-- name    : NSWUGHard_Balanced
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:49.140954+00:00
-- url     : https://prove2.me/theorems/f524ffa7-9cce-5ed4-be5b-7b7c1a2bc110
-- title:
--   Balanced and pairwise independent distributions
-- statement:
--   A probability distribution $\eta$ on $[q]_0^k$ is balanced if $\Pr_{w\sim\eta}[w_i=j]=1/(q+1)$ for every coordinate $i$ and value $j$, and pairwise independent if $\Pr_{w\sim\eta}[w_{i_1}=j_1,w_{i_2}=j_2]=1/(q+1)^2$ for all distinct coordinates $i_1\ne i_2$ and all values $j_1,j_2$. Both predicates include that $\eta$ is a probability distribution (nonnegative, total mass $1$).
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Definition 2.5, p. 9 (PDF 9)

import Mathlib

noncomputable section
open Classical

namespace NSWUGHard

/-- `η` is a probability distribution on `[q]_0^k` (the probability space `([q]_0^k, η)` of
Definition 2.5, arXiv:2605.27098v2, p. 9). -/
def IsProbDist {q k : ℕ} (η : (Fin k → Fin (q + 1)) → ℝ) : Prop :=
  (∀ w, 0 ≤ η w) ∧ ∑ w, η w = 1

/-- **Balanced** (Definition 2.5, p. 9): `([q]_0^k, η)` is a probability space and
`Pr_{w∼η}[w_i = j] = 1/(q+1)` for every coordinate `i` and value `j`. -/
def IsBalanced {q k : ℕ} (η : (Fin k → Fin (q + 1)) → ℝ) : Prop :=
  IsProbDist η ∧
    ∀ (i : Fin k) (j : Fin (q + 1)),
      ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin (q + 1) => w i = j), η w = 1 / ((q : ℝ) + 1)

/-- **Pairwise independent** (Definition 2.5, p. 9): `([q]_0^k, η)` is a probability space and
`Pr_{w∼η}[w_{i₁} = j₁, w_{i₂} = j₂] = 1/(q+1)²` for all distinct coordinates `i₁ ≠ i₂` and all
values `j₁, j₂`. -/
def IsPairwiseIndependent {q k : ℕ} (η : (Fin k → Fin (q + 1)) → ℝ) : Prop :=
  IsProbDist η ∧
    ∀ (i₁ i₂ : Fin k), i₁ ≠ i₂ → ∀ (j₁ j₂ : Fin (q + 1)),
      ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin (q + 1) => w i₁ = j₁ ∧ w i₂ = j₂), η w =
        1 / ((q : ℝ) + 1) ^ 2

end NSWUGHard


