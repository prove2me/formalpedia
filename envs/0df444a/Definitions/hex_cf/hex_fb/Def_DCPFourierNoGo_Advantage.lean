-- Prove2me | Definitions.hex_cf.hex_fb.Def_DCPFourierNoGo_Advantage
-- name    : DCPFourierNoGo_Advantage
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:29.942385+00:00
-- url     : https://prove2.me/theorems/cffbfc54-0634-53a3-a721-ab57e4a2b197
-- title:
--   Distinguishing advantage of a quantum algorithm (Definition 3.1)
-- statement:
--   Let $A$ be a quantum algorithm with a finite output space $U$, and let $\rho,\sigma$ be quantum states of the system $A$ acts on. The **distinguishing advantage** of $A$ between $\rho$ and $\sigma$ is
--
--   $$
--   \mathrm{adv}_A(\rho,\sigma)=\max_{\Phi:U\to\{0,1\}}\Big|\Pr[\Phi(A(\rho))=1]-\Pr[\Phi(A(\sigma))=1]\Big|,
--   $$
--
--   the largest gap, over all ways $\Phi$ of turning the output into one bit, between the probabilities of answering $1$ on the two inputs. Equivalently, it is the total-variation distance between the output distributions of $A(\rho)$ and $A(\sigma)$.
--
--   This is the success measure of every no-go statement of the mission: an algorithm learns nothing about the least-significant bit of the secret when its advantage between the two cases is small.
--
--   **Formalization Note** An algorithm with finite output space is modelled by a finite-outcome measurement (POVM) $\{E_u\}_{u\in U}$ on the input system (the published `ShadowTomography.QuantumLB.POVM`): any sequence of unitaries, ancillas, channels and intermediate measurements ending in an output $u$ induces such a POVM. $\Pr[A(\rho)\in S]=\sum_{u\in S}\operatorname{Re}\operatorname{tr}(E_u\rho)$. The maximum ranges over the finitely many maps $\Phi:U\to\mathrm{Bool}$.
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Definition 3.1, p. 7

import Mathlib
import Definitions.hex_90.hex_77.Def_ShadowTomography_QuantumLB_POVM

/-!
Gupte, Ragavan, Zhandry, *A Fourier-Label Information-Loss Barrier for Dihedral Coset
Algorithms*, arXiv:2609.40062v1, Definition 3.1, p. 7.

A quantum algorithm with a finite output space `U`, run on a state of a finite-dimensional
system, is modelled by a finite-outcome measurement (POVM) `P : POVM U ι` on that system (any
sequence of unitaries, ancillas, channels and measurements followed by an output is again a POVM
on the input). The probability that the algorithm outputs an element of an event `A ⊆ U` on the
state `ρ` is `P.prob ρ A = Σ_{u ∈ A} Re tr(E_u ρ)` (published
`ShadowTomography.QuantumLB.POVM.prob`).
-/

namespace DCPFourierNoGo

open ShadowTomography.QuantumLB

/-- **Definition 3.1 (Distinguishing advantage)**, arXiv:2609.40062v1, p. 7. For a quantum
algorithm `A`, modelled as a POVM `P` with finite output space `U`, and two states `ρ, σ`,
the distinguishing advantage of `A` between `ρ` and `σ` is
`max_{Φ : U → {0,1}} |Pr[Φ(A(ρ)) = 1] − Pr[Φ(A(σ)) = 1]|`.
The maximum is over the finitely many post-processing maps `Φ : U → Bool`; `Pr[Φ(A(ρ)) = 1]` is
the probability of the event `{u | Φ u = true}`. -/
noncomputable def advantage {U ι : Type} [Fintype U] [Fintype ι] [DecidableEq ι]
    (P : POVM U ι) (ρ σ : Matrix ι ι ℂ) : ℝ := by
  classical
  exact (Finset.univ : Finset (U → Bool)).sup' Finset.univ_nonempty
    (fun Φ => |P.prob ρ (fun u => Φ u = true) - P.prob σ (fun u => Φ u = true)|)

end DCPFourierNoGo


