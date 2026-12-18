-- Prove2me | Definitions.hex_9a.hex_d6.Def_SelDisclosure_typeLaw
-- name    : SelDisclosure_typeLaw
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:13.505753+00:00
-- url     : https://prove2.me/theorems/9ad6df98-4f37-516d-97f2-5bbb681b53b6
-- title:
--   Prior over sender types q(μ f_j) = β₀(θ_j) g_j(μ)
-- statement:
--   A sender of type $(\mu,j)$ observes the state $\theta_j$ and holds the complete dataset $\mu f_j$. The receiver's prior over types has density $q(\mu f_j)=\beta_0(\theta_j)\,g_j(\mu)$ (eq. (2); $g_j=g$ in the main text).
--
--   **Formalization Note** The prior is the measure $\sum_j\beta_0(\theta_j)\cdot(\text{law of }\mu\text{ under }g_j)$ placed on the slice $\{(\mu,j)\}$ of $\mathbb R\times\{1,\dots,J\}$. Types are pairs $(\mu,j)$ rather than datasets, because distinct states can share a dataset (when $f_j=f_k$, and always at $\mu=0$).
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 2, eq. (2), p. 5 (PDF 6)

import Mathlib
import Definitions.hex_68.hex_dd.Def_SelDisclosure_Game

open MeasureTheory

namespace SelDisclosure

/-- The receiver's prior over sender types (Gao, arXiv:2204.07191v3, Section 2, eq. (2),
p. 5 (PDF 6), and Appendix A for state-contingent densities). A type is the pair `(μ, j)` of a
data mass `μ` and a state index `j`; it holds the dataset `μ f_j`. The prior has density
`q(μ f_j) = β₀(θ_j) g_j(μ)`, i.e. it is the measure on `ℝ × Fin J`
`∑_j β₀(θ_j) · (law of μ under state j, placed on the slice {(μ, j)})`.
Types with `μ ∉ [0,1]` have prior mass zero (`Game.g_support`). -/
noncomputable def typeLaw {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) :
    Measure (ℝ × Fin J) :=
  ∑ j : Fin J, ENNReal.ofReal (G.prior j) •
    (volume.withDensity (fun μ => ENNReal.ofReal (G.g j μ))).map (fun μ : ℝ => (μ, j))

end SelDisclosure


