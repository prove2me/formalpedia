-- Prove2me | Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
-- name    : ZeroCapacityChannels_privateInfo
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:21.988876+00:00
-- url     : https://prove2.me/theorems/2fe5d6b1-d077-58ec-a598-e31ab8b49c80
-- title:
--   Finite ensembles, $I(X;B)-I(X;E)$, the private information $P^{(1)}$ and the regularized private capacity $P$
-- statement:
--   An **ensemble** $\{p_x,\rho^A_x\}$ is a finite family, $x\in\{0,\dots,k-1\}$ with any $k$, of probabilities $p_x\ge0$ with $\sum_xp_x=1$ and density matrices $\rho_x$ on the input. Sending it through $\mathcal N$ gives
--   $$\rho^{XBE}=\sum_xp_x|x\rangle\langle x|^X\otimes\rho^{BE}_x .$$
--   The quantity $I(X;B)-I(X;E)$ is evaluated on its marginals $\sum_xp_x|x\rangle\langle x|\otimes\mathcal N(\rho_x)$ and $\sum_xp_x|x\rangle\langle x|\otimes\rho^E_x$ (SOM p. 1). The **private information** (Eq. (2), p. 5) is
--   $$P^{(1)}(\mathcal N)=\max_{X,\rho^A_x}\big(I(X;B)-I(X;E)\big),$$
--   and the **private capacity** is its regularization $P(\mathcal N)=\lim_n\tfrac1nP^{(1)}(\mathcal N^{\otimes n})=\sup_{n\ge1}\tfrac1nP^{(1)}(\mathcal N^{\otimes n})$ (ref 10).
--
--   **Formalization Note** $P^{(1)}$ is the real supremum over ensembles of every finite alphabet size, with no cap on $k$. The values are bounded by $\log_2|B|$. The environment state is the one of the Kraus-built Stinespring isometry. $P$ is the supremum over $n\ge1$, which equals the limit by superadditivity. If the input type is empty there is no ensemble, and the value is the junk $0$.
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Eq. (2), p. 5 (PDF 5); SOM p. 1 (PDF 15)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics

/-!
Smith, Yard, *Quantum Communication With Zero-Capacity Channels*, arXiv:0807.4935v2:
private information, Eq. (2), p. 5 (PDF 5): "The private capacity `P(N)` … was shown (10) to equal
the regularization of the 'private information': `P^(1)(N) = max_{X, ρ^A_x} (I(X;B) − I(X;E))`,
where the maximization is over classical random variables `X` and quantum states `ρ^A_x` on the
input of `N` depending on the value `x` of `X`"; SOM p. 1 (PDF 15): "the mutual informations are
evaluated on the state `ρ^{XBE} = ∑_x p_x |x⟩⟨x|^X ⊗ ρ^{BE}_x`".
-/

open Matrix

namespace ZeroCapacityChannels

/-- A finite ensemble `{p_x, ρ^A_x}`, `x ∈ Fin k` (any finite alphabet size `k`): probabilities
`p_x ≥ 0` summing to `1` and density matrices `ρ_x` on the input `A`. -/
structure Ensemble (a : Type) [Fintype a] where
  /-- The alphabet size of `X`. -/
  k : ℕ
  /-- The probabilities `p_x`. -/
  p : Fin k → ℝ
  /-- The states `ρ^A_x`. -/
  ρ : Fin k → Matrix a a ℂ
  p_nonneg : ∀ x, 0 ≤ p x
  p_sum : ∑ x, p x = 1
  ρ_density : ∀ x, IsDensity (ρ x)

open Classical in
/-- `I(X;B) − I(X;E)` for the ensemble `E` sent through `N`: the mutual informations are evaluated
on the classical–quantum states `∑_x p_x |x⟩⟨x| ⊗ N(ρ_x)` (the `XB` part of `ρ^{XBE}`) and
`∑_x p_x |x⟩⟨x| ⊗ ρ^E_x` (its `XE` part), with the environment of the Kraus-built Stinespring
isometry. -/
noncomputable def privInfoEnsemble {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (N : WildeQIT.QChannel a b) (E : Ensemble a) : ℝ :=
  qMutualInfo (cqState E.p fun x => N.apply (E.ρ x)) -
    qMutualInfo (cqState E.p fun x => envApply N (E.ρ x))

/-- The private information `P^(1)(N) = max_{X, ρ_x} (I(X;B) − I(X;E))` (Eq. (2), p. 5): the real
supremum over all finite ensembles of any alphabet size (the values are bounded by `log₂ |B|`). -/
noncomputable def P1 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) : ℝ :=
  ⨆ E : Ensemble a, privInfoEnsemble N E

/-- The private capacity in its regularized form (p. 5, ref 10):
`P(N) = lim_{n→∞} (1/n) P^(1)(N^{×n})`, written as `sup_{n ≥ 1} (1/n) P^(1)(N^{×n})` (the sequence
is superadditive, so the limit exists and equals the supremum). -/
noncomputable def P {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) : ℝ :=
  ⨆ n : ℕ, P1 (tensorPow N (n + 1)) / (n + 1 : ℝ)

end ZeroCapacityChannels


