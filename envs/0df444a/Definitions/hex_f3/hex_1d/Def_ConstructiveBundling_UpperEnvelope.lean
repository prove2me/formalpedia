-- Prove2me | Definitions.hex_f3.hex_1d.Def_ConstructiveBundling_UpperEnvelope
-- name    : ConstructiveBundling_UpperEnvelope
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:43.361643+00:00
-- url     : https://prove2.me/theorems/f31deb99-8703-5b3d-a901-e9f2d1c4afb5
-- title:
--   Problem (UE) and its (minimal) optimal menus
-- statement:
--   Problem (UE) is $E[\max_{b \in B} \varphi(b,t)]$; a menu of (UE) is a set of bundles obtained by picking a bundle from $\arg\max_{b \in B} \varphi(b,t)$ for each $t$.
--
--   **Formalization Note** A menu $M \subseteq B$ is optimal for (UE) if it contains a maximizer of $\varphi(\cdot, t)$ for every $t \in T$, and minimal optimal if no proper subset is optimal for (UE). The minimal such sets are exactly the minimal ranges of argmax selections.
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, §3.1, p. 7 (PDF p. 9)

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model

namespace ConstructiveBundling

/-- `b ∈ argmax_{b′ ∈ B} ϕ(b′, t)`: the bundle `b` maximizes the virtual value at type `t`
(arXiv:2502.07863v4, problem (UE), p. 7). -/
def IsVirtualMaximizer {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (b : Bundle n)
    (t : ℝ) : Prop :=
  ∀ b' : Bundle n, virtualValue tlo thi f v b' t ≤ virtualValue tlo thi f v b t

/-- An **optimal menu of problem (UE)** `E[max_{b∈B} ϕ(b, t)]` (arXiv:2502.07863v4, §3.1, p. 7): "a
menu of problem (UE) is a set of bundles obtained through picking a bundle from
`argmax_{b∈B} ϕ(b, t)` for each `t`".

**Formalization Note** A menu `M ⊆ B` is optimal for (UE) when it meets `argmax_b ϕ(b, t)` at every
`t ∈ T`. The minimal such sets (below) are exactly the minimal ranges of argmax selections: a
selection's range meets every argmax, and a set meeting every argmax contains the range of a
selection. -/
def IsOptimalMenuUE {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (M : Finset (Bundle n)) : Prop :=
  ∀ t ∈ typeSpace tlo thi, ∃ b ∈ M, IsVirtualMaximizer tlo thi f v b t

/-- A **minimal optimal menu of problem (UE)** (arXiv:2502.07863v4, §3.1, p. 7): an optimal menu of
(UE) none of whose proper subsets is an optimal menu of (UE). -/
def IsMinimalOptimalMenuUE {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (M : Finset (Bundle n)) : Prop :=
  IsOptimalMenuUE tlo thi f v M ∧ ∀ M' : Finset (Bundle n), M' ⊂ M → ¬ IsOptimalMenuUE tlo thi f v M'

end ConstructiveBundling


