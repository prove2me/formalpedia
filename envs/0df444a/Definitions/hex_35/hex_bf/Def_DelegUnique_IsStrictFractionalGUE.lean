-- Prove2me | Definitions.hex_35.hex_bf.Def_DelegUnique_IsStrictFractionalGUE
-- name    : DelegUnique_IsStrictFractionalGUE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:22.703482+00:00
-- url     : https://prove2.me/theorems/35bfed58-4e8a-571a-bc53-580402ff98a3
-- title:
--   Guaranteed utility equilibrium (GUE) and strict fractional GUE
-- statement:
--   - **GUE** (p. 41, after Csóka, Pongrácz and Rodivilov 2024): a pure profile $a^*$ that is Pareto optimal among pure profiles and such that each player secures its payoff unilaterally, $u_i(a^*_i, a_{-i}) \ge u_i(a^*)$ for all $i$ and $a_{-i}$.
--   - **Strict fractional GUE** (p. 42): (i) no lottery $\mu \in \Delta(A)$ gives every player at least $u_i(a^*)$ and some player more; (ii) no lottery other than $\delta_{a^*}$ gives the utility vector $u(a^*)$; (iii) each player secures $u_i(a^*)$ unilaterally by playing $a^*_i$.
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Appendix D, pp. 41–42

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE

/-!
# Guaranteed utility equilibria (Appendix D)

Sandomirskiy and Wincelberg, arXiv:2602.21470v1, Appendix D, pp. 41–42: guaranteed utility
equilibrium (GUE) of Csóka, Pongrácz and Rodivilov (2024), and the paper's strict fractional GUE.
-/

namespace DelegUnique

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- **GUE** (p. 41): the pure profile `a*` is Pareto optimal among pure profiles (no `a` with
`u_i(a) ≥ u_i(a*)` for all `i` and `>` for some `i`) and each player secures its payoff at `a*`
unilaterally: `u_i(a*_i, a_{-i}) ≥ u_i(a*)` for every `i` and `a_{-i}`. -/
def IsGUE (u : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i) : Prop :=
  (¬ ∃ a : ∀ i, A i, (∀ i, u i aStar ≤ u i a) ∧ ∃ i, u i aStar < u i a) ∧
    ∀ (i : ι) (a : ∀ j, A j), u i aStar ≤ u i (Function.update a i (aStar i))

/-- **Strict fractional GUE** (p. 42): (i) `a*` is Pareto optimal among lotteries over `A` (no
`μ ∈ Δ(A)` with `∑_a μ(a) u_i(a) ≥ u_i(a*)` for all `i` and `>` for some `i`); (ii) no other
lottery leads to the same utility profile (`μ ∈ Δ(A)` with `∑_a μ(a) u(a) = u(a*)` forces
`μ = δ_{a*}`); (iii) each player secures its payoff at `a*` unilaterally. -/
def IsStrictFractionalGUE (u : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i) : Prop :=
  (¬ ∃ μ : (∀ i, A i) → ℝ, IsDist μ ∧ (∀ i, u i aStar ≤ expU u μ i) ∧
      ∃ i, u i aStar < expU u μ i) ∧
    (∀ μ : (∀ i, A i) → ℝ, IsDist μ → (∀ i, expU u μ i = u i aStar) → μ = pureDist aStar) ∧
    ∀ (i : ι) (a : ∀ j, A j), u i aStar ≤ u i (Function.update a i (aStar i))

end

end DelegUnique


