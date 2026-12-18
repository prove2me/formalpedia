-- Prove2me | Definitions.hex_92.hex_ac.Def_SelDisclosure_finWeight
-- name    : SelDisclosure_finWeight
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:40.883859+00:00
-- url     : https://prove2.me/theorems/92ac8718-69c3-5fb8-98dd-2dc8fc9a406c
-- title:
--   Finite-data game 𝒢_N: types, count law G_N and the joint prior
-- statement:
--   In the finite-data game $\mathcal G_N$, nature draws the state $\theta_j\sim\beta_0$, then the number of observations $n\sim G_N$ on $\{0,\dots,N\}$, then $n$ i.i.d. observations from $f_j$. The type is the count vector $c=(t_1,\dots,t_D)$ (dataset $c/N$), with $\sum_d t_d\le N$; the message space equals the type space. The joint probability of state $j$ and type $c$ is $\beta_0(\theta_j)G_N(n(c))\frac{n(c)!}{\prod_d t_d!}\prod_d f_j(d)^{t_d}$, and $q_N(c)$ is its sum over $j$.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 6, p. 23 (PDF 24)

import Mathlib
import Definitions.hex_68.hex_dd.Def_SelDisclosure_Game

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

/-- The type (and message) space `𝒯_N = ℳ_N` of the finite-data game `𝒢_N` (Gao,
arXiv:2204.07191v3, Section 6, p. 23 (PDF 24)): count vectors `c = (t_1, …, t_D)` with
`∑_d t_d ≤ N`; the dataset is the empirical mass function `c / N`. -/
def countTypes (D : Type*) [Fintype D] [DecidableEq D] (N : ℕ) : Finset (D → ℕ) :=
  (Fintype.piFinset fun _ : D => Finset.range (N + 1)).filter (fun c => ∑ d, c d ≤ N)

/-- `G_N` is a distribution of the number of observations `n` on `{0, …, N}`. -/
def IsDataCountLaw (N : ℕ) (GN : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ GN n) ∧ (∀ n, N < n → GN n = 0) ∧ ∑ n ∈ Finset.range (N + 1), GN n = 1

/-- The joint probability of the state `θ_j` and the count vector `c` in `𝒢_N` (Section 6,
p. 23 (PDF 24)): `β₀(θ_j) G_N(n(c)) · n(c)!/∏_d t_d! · ∏_d f_j(d)^{t_d}`, with
`n(c) = ∑_d t_d`. Nature draws the state from `β₀`, then `n` from `G_N`, then `n` i.i.d.
observations from `f_j`. -/
noncomputable def finWeight (G : Game J D) (GN : ℕ → ℝ) (c : D → ℕ) (j : Fin J) : ℝ :=
  (Nat.multinomial Finset.univ c : ℝ) * G.prior j * GN (∑ d, c d) * ∏ d, G.f j d ^ c d

/-- The prior `q_N(c) = ∑_j finWeight c j` of the type `c` in `𝒢_N` (Section 6, p. 23
(PDF 24)). -/
noncomputable def finPrior (G : Game J D) (GN : ℕ → ℝ) (c : D → ℕ) : ℝ :=
  ∑ j, finWeight G GN c j

end SelDisclosure


