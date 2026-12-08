-- Prove2me | Definitions.hex_60.hex_f3.Def_LocalInfoDeficit_LocalDephasing
-- name    : LocalInfoDeficit_LocalDephasing
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:34.922784+00:00
-- url     : https://prove2.me/theorems/60f361ce-fbbd-55ae-bf5b-94fc8a543d6a
-- title:
--   Local dephasing by one party with orthogonal projections
-- statement:
--   Let $X$ be a party and $\{P_k\}$ a family of orthogonal projections on $\mathcal H_X$ (of any rank) with $\sum_kP_k=1$. The **local dephasing** is $\Lambda(\rho)=\sum_k(P_k\otimes1)\rho(P_k\otimes1)$. It is the average of the local unitaries $U_s=\sum_ks_kP_k$, $s_k=\pm1$ (eqs. (35)-(36)).
--
--   **Formalization Note** `IsProjFamily` requires $P_k^\dagger=P_k=P_k^2$ and $\sum_kP_k=1$, which together force $P_kP_l=0$ for $k\ne l$.
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Lemma 2 and eqs. (35)-(36), p. 15; closed operations (ii), p. 5

import Mathlib
import Definitions.hex_1c.hex_bd.Def_LocalInfoDeficit_Config

open Matrix

namespace LocalInfoDeficit

/-!
# Local dephasing (Lemma 2)

arXiv:quant-ph/0410090v1, Lemma 2 and its proof, eqs. (35)-(36), p. 15; the closed operations
(ii), p. 5.

For a party `X` and a family `{P_k}` of orthogonal projections on party `X`'s space with
`Σ_k P_k = 1` (projectors of any rank), the **local dephasing** is
`Λ(ρ) = Σ_k (P_k ⊗ 1) ρ (P_k ⊗ 1)`. `IsProjFamily Pr` says that each `P_k` is an orthogonal
projection (`P_k† = P_k = P_k²`) and that they sum to the identity (which forces `P_k P_l = 0` for
`k ≠ l`).
-/

/-- `{P_k}` is a family of orthogonal projections summing to the identity. -/
def IsProjFamily {K ι : Type} [Fintype K] [Fintype ι] [DecidableEq ι] (Pr : K → Matrix ι ι ℂ) :
    Prop :=
  (∀ k, (Pr k)ᴴ = Pr k ∧ Pr k * Pr k = Pr k) ∧ ∑ k, Pr k = 1

variable {J : Type} [Fintype J] [DecidableEq J] {P : Type} [Fintype P] [DecidableEq P]

/-- The local dephasing `Λ(ρ) = Σ_k (P_k ⊗ 1) ρ (P_k ⊗ 1)` by party `X`. -/
def localDephase {d : J → ℕ} (own : J → P) (X : P) {K : Type} [Fintype K]
    (Pr : K → Matrix (Loc d own X) (Loc d own X) ℂ) (ρ : Matrix (Sp d) (Sp d) ℂ) :
    Matrix (Sp d) (Sp d) ℂ :=
  ∑ k, embedOn (owned own X) (Pr k) * ρ * embedOn (owned own X) (Pr k)

end LocalInfoDeficit


