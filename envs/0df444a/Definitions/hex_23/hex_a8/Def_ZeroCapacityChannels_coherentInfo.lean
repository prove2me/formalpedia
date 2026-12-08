-- Prove2me | Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
-- name    : ZeroCapacityChannels_coherentInfo
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:22.590249+00:00
-- url     : https://prove2.me/theorems/23a8e6fb-09cf-5f91-951d-c60f9940cc5b
-- title:
--   Coherent information $I_c(\mathcal N,\rho)=H(B)-H(E)$, $Q^{(1)}$ and the regularized quantum capacity $Q$
-- statement:
--   For a channel $\mathcal N$ with input $A$, output $B$ and environment $E$, and an input operator $\rho^A$,
--   $$I_c(\mathcal N,\rho^A)=H(B)-H(E),$$
--   with the entropies of the output $\mathcal N(\rho)$ and of the environment state (SOM p. 1). The **coherent information** of the channel (Eq. (1), p. 3) is
--   $$Q^{(1)}(\mathcal N)=\max_{\rho^A}I_c(\mathcal N,\rho^A),$$
--   the maximum over all density matrices on the input. The **quantum capacity** is its regularization (p. 4, refs 8–10):
--   $$Q(\mathcal N)=\lim_{n\to\infty}\tfrac1n Q^{(1)}(\mathcal N^{\otimes n})=\sup_{n\ge1}\tfrac1n Q^{(1)}(\mathcal N^{\otimes n}).$$
--
--   **Formalization Note** $Q^{(1)}$ is the real supremum over the subtype of density matrices. The values are bounded by $\log_2|B|$ and the maximum is attained. If the input type is empty there is no state, and the supremum is the junk value $0$. $Q$ is written as the supremum over $n\ge1$. The sequence $Q^{(1)}(\mathcal N^{\otimes n})$ is superadditive, so by Fekete's lemma the paper's limit exists and equals this supremum. The operational capacity is not formalized: the paper only uses this formula.
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Eq. (1), p. 3 (PDF 3); p. 4 (PDF 4); SOM p. 1 (PDF 15)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics

/-!
Smith, Yard, *Quantum Communication With Zero-Capacity Channels*, arXiv:0807.4935v2:
coherent information, Eq. (1), p. 3 (PDF 3): "`Q^(1)(N) = max_{ρ^A} (H(B) − H(E))`. The entropies
are measured on the states induced at the output and environment of the channel by the input state
`ρ^A`"; SOM p. 1 (PDF 15): "For a channel with input `A`, output `B` and environment `E`, we
abbreviate `Ic(N, ρ^A) = H(B) − H(E)` so that `Q^(1)(N) = max_{ρ^A} Ic(N, ρ^A)`"; quantum capacity,
p. 4 (PDF 4): "The best known expression for the quantum capacity `Q` is given (8, 9, 10) by the
'regularization' of `Q^(1)`: `Q(N) = lim_{n→∞} (1/n) Q^(1)(N^{×n})`."
-/

open Matrix

namespace ZeroCapacityChannels

open Classical in
/-- `Ic(N, ρ^A) = H(B) − H(E)`: entropy of the output `N(ρ)` minus entropy of the environment
state `ρ^E` of the Kraus-built Stinespring isometry (SOM p. 1). Independent of the Kraus
representation, since all Stinespring environments have the same nonzero spectrum. -/
noncomputable def coherentInfo {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) (ρ : Matrix a a ℂ) : ℝ :=
  vnEntropy (N.apply ρ) - vnEntropy (envApply N ρ)

/-- `Q^(1)(N) = max_{ρ^A} Ic(N, ρ^A)` (Eq. (1), p. 3), the maximum over all density matrices on
the input, written as the real supremum over the nonempty compact set of states (the values are
bounded by `log₂ |B|`, so the supremum is the attained maximum). -/
noncomputable def Q1 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) : ℝ :=
  ⨆ ρ : {ρ : Matrix a a ℂ // IsDensity ρ}, coherentInfo N ρ.1

/-- The quantum capacity in its regularized form (p. 4, refs 8–10):
`Q(N) = lim_{n→∞} (1/n) Q^(1)(N^{×n})`, written as `sup_{n ≥ 1} (1/n) Q^(1)(N^{×n})`; the
sequence `Q^(1)(N^{×n})` is superadditive, so by Fekete's lemma the limit exists and equals this
supremum. The values are bounded by `log₂ |B|`. -/
noncomputable def Q {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) : ℝ :=
  ⨆ n : ℕ, Q1 (tensorPow N (n + 1)) / (n + 1 : ℝ)

end ZeroCapacityChannels


