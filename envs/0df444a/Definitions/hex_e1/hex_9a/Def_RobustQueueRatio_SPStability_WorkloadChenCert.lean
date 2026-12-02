-- Prove2me | Definitions.hex_e1.hex_9a.Def_RobustQueueRatio_SPStability_WorkloadChenCert
-- name    : RobustQueueRatio_SPStability_WorkloadChenCert
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T08:55:41.343824+00:00
-- url     : https://prove2.me/theorems/e19aa444-ee88-5fc0-bbbd-d155e29be22d
-- title:
--   Chen certificate in workload coordinates
-- statement:
--   Let $B$ be a real $J\times J$ matrix, $p\in\mathbb R^J$ and $h\in\mathbb R^J$. We say that $h$ is a **Chen certificate for $(B,p)$ in workload coordinates** if for every nonempty $a\subseteq\{1,\dots,J\}$ and every $y\in\mathbb R^J$ such that
--   1. $y_i=0$ for $i\notin a$,
--   2. $(By)_i=p_i$ for $i\in a$, and
--   3. $(By)_i\ge p_i$ for $i\notin a$,
--
--   one has
--   $$
--   \sum_{i=1}^J h_i\,y_i<0 .
--   $$
--
--   When $B$ is invertible with $R=B^{-1}$ and $\theta=Rp$, the change of variables $y=\theta+Ru$ (with $u=By-p\ge0$ supported on $b=a^{\mathrm c}$) turns these vectors $y$ into exactly the vectors $\theta_a+R_{ab}u$, $u\in\{v\ge0:\theta_b+R_{bb}v=0\}$, that appear in Chen's inequality (2.8) of Definition 5 in the source. So for $R=(CMQ\Delta)^{-1}$, $B=CMQ\Delta$ and $p=\rho-e$, a positive $h$ is a certificate in this sense exactly when it witnesses that $(R_\Delta,\theta_\Delta)$ is Chen-$\mathcal S$ (given completely-$\mathcal S$). The point of the workload form is that $B=R^{-1}$ enters linearly, which makes it convenient along segments of ratio matrices, where $R_\Delta^{-1}$ changes in a single column.
--
--   **Formalization Note** No positivity of $h$ is built into the definition; Chen-$\mathcal S$ additionally requires $h>0$ and completely-$\mathcal S$.
-- source:
--   Zhao, Gurvich & Hasenbein, A Hierarchical Approach to Robust Stability of Multiclass Queueing Networks, arXiv:2303.17746v3, p. 10, Definition 5 (Chen-S, inequality (2.8)), rewritten in the coordinates y = θ + R u.

import Mathlib

namespace RobustQueueRatio.SPStability

open Matrix

/-- **Chen certificate in workload coordinates.** For a square matrix `B` (playing the role of
`R⁻¹ = CMQΔ`), a vector `p` (playing the role of `ρ - e`) and a weight vector `h`, the vector `h`
certifies Chen's inequality (2.8) of Zhao, Gurvich & Hasenbein (arXiv:2303.17746v3, p. 10,
Definition 5) written in the coordinates `y = θ + R u`: for every nonempty `a` and every `y`
vanishing off `a` with `(B y)_i = p_i` for `i ∈ a` and `(B y)_i ≥ p_i` for `i ∉ a`, one has
`∑ h_i y_i < 0`. -/
def IsWorkloadChenCert {J : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (p : Fin J → ℝ)
    (h : Fin J → ℝ) : Prop :=
  ∀ a : Finset (Fin J), a.Nonempty → ∀ y : Fin J → ℝ, (∀ i, i ∉ a → y i = 0) →
    (∀ i, i ∈ a → (B *ᵥ y) i = p i) → (∀ i, i ∉ a → p i ≤ (B *ᵥ y) i) →
    ∑ i, h i * y i < 0

end RobustQueueRatio.SPStability


