-- Prove2me | Definitions.hex_fa.hex_7f.Def_AtomicOrbitalSim_Coefficients
-- name    : AtomicOrbitalSim_Coefficients
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:30.099949+00:00
-- url     : https://prove2.me/theorems/fa7fb69b-1012-5d02-a443-680c5e3118e9
-- title:
--   The nuclear potential and the one- and two-electron coefficients $h_{pq}$, $h_{pqrs}$ of Eq. (1)
-- statement:
--   Orbitals are indexed by $p=(P,i)\in[n]\times[L]$; $P$ is the nucleus at which $p$ sits.
--
--   - $v(x)=-\sum_I Z_I/|x-r_I|$, the potential of nuclei at $r_I$ with charges $Z_I$.
--   - $h_{pqrs}=\iint\phi_p(x)\phi_q(x)\phi_r(y)\phi_s(y)/|x-y|\,dy\,dx$.
--   - $h_{pq}=\tfrac12\int\nabla\phi_p\cdot\nabla\phi_q+\int\phi_p\,v\,\phi_q-\tfrac12\sum_r h_{prrq}$, the sum over all $N=nL$ orbitals.
--   - $\max_{I\in\{P,Q\},J\in\{R,S\}}|r_I-r_J|$ (Lemma 10).
--
--   **Formalization Note** The kinetic term $\int\phi_p(-\nabla^2/2)\phi_q$ of Eq. (1) is written in the weak form $\tfrac12\int\nabla\phi_p\cdot\nabla\phi_q$, the form bounded in the proof of Lemma 10 (p. 10); the two agree by integration by parts for twice-differentiable decaying orbitals. The integrals are Lebesgue (Bochner) integrals; at $x=r_I$ and on the diagonal $x=y$ the Lean value of $1/0$ is $0$, a null set.
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, Eq. (1), p. 2; proof of Lemma 10, pp. 9-10

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic

set_option autoImplicit false

open MeasureTheory

/-!
The coefficients `h_pq`, `h_pqrs` of the electronic-structure Hamiltonian, Eq. (1)
(Günther, Harrow, arXiv:2610.00950v1, p. 2; the kinetic term as bounded on p. 10).

Orbitals are indexed by `p = (P, i) ∈ [n] × [L]`; `P = p.1` is the nucleus at which `p` sits.
-/

namespace AtomicOrbitalSim

/-- The potential of the nuclei, `v(x) = −Σ_I Z_I / |x − r_I|` (p. 2), for nuclei at `r_I` with
charges `Z_I`. (At `x = r_I` the Lean value of `1/0` is `0`; this is a null set.) -/
noncomputable def nuclearPotential {n : ℕ} (r : Fin n → E3) (Z : Fin n → ℕ) (x : E3) : ℝ :=
  -∑ I : Fin n, (Z I : ℝ) / ‖x - r I‖

/-- The two-electron (Coulomb) coefficient of Eq. (1), p. 2:
`h_pqrs = ∫∫ ϕ_p(x) ϕ_q(x) ϕ_r(y) ϕ_s(y) / |x − y| dy dx` (iterated Lebesgue integrals over `ℝ³`). -/
noncomputable def twoElectron {ι : Type*} (ϕ : ι → E3 → ℝ) (p q r s : ι) : ℝ :=
  ∫ x, ∫ y, ϕ p x * ϕ q x * ϕ r y * ϕ s y / ‖x - y‖

/-- The one-electron coefficient of Eq. (1), p. 2:
`h_pq = ∫ ϕ_p (−∇²/2 + v) ϕ_q − Σ_r h_prrq / 2`, with the kinetic part in the weak form
`½ ∫ ∇ϕ_p · ∇ϕ_q` (the form bounded in the proof of Lemma 10, p. 10). The sum runs over all
`N = nL` orbitals `r`. -/
noncomputable def oneElectron {n L : ℕ} (rN : Fin n → E3) (Z : Fin n → ℕ)
    (ϕ : Fin n × Fin L → E3 → ℝ) (p q : Fin n × Fin L) : ℝ :=
  (1 / 2) * (∫ x, inner ℝ (gradient (ϕ p) x) (gradient (ϕ q) x))
    + (∫ x, ϕ p x * nuclearPotential rN Z x * ϕ q x)
    - (1 / 2) * ∑ t : Fin n × Fin L, twoElectron ϕ p t t q

/-- `|r_I − r_J|` maximized over `I ∈ {P, Q}`, `J ∈ {R, S}` (Lemma 10, p. 9). -/
noncomputable def maxPairDist {n : ℕ} (r : Fin n → E3) (P Q R S : Fin n) : ℝ :=
  max (max ‖r P - r R‖ ‖r P - r S‖) (max ‖r Q - r R‖ ‖r Q - r S‖)

end AtomicOrbitalSim


