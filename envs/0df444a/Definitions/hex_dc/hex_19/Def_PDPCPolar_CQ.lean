-- Prove2me | Definitions.hex_dc.hex_19.Def_PDPCPolar_CQ
-- name    : PDPCPolar_CQ
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:40.333478+00:00
-- url     : https://prove2.me/theorems/dc192649-2d7a-532d-9632-aba45ac0b5c5
-- title:
--   Pairwise fidelity $F(W)$ (36), minimum discrimination error $P_{\rm err}(W)$ (37) and the $d$-ary Bhattacharyya parameter $Z(W)$ of a CQ channel
-- statement:
--   Let $W:u\mapsto\rho_u$ ($u\in\mathbb F_d$) be a CQ channel with input distribution $\pi$. It is encoded by its unnormalized branches $\omega_u=\pi(u)\rho_u$ (the joint CQ state is $\sum_u|u\rangle\langle u|\otimes\omega_u$).
--
--   * Pairwise fidelity (36): $F(W)=\frac1{d-1}\sum_{u\ne u'}\sqrt{\pi(u)\pi(u')}\,F(\rho_u,\rho_{u'})=\frac1{d-1}\sum_{u\ne u'}F(\omega_u,\omega_{u'})$ over ordered pairs, $F$ the root fidelity.
--   * Minimum discrimination error (37): $P_{\rm err}(W)=\min_{\{M_u\}}\sum_u\pi(u)\operatorname{Tr}[(I-M_u)\rho_u]$ over all POVMs $\{M_u\}_{u\in\mathbb F_d}$ on the output.
--   * $d$-ary Bhattacharyya parameter (p. 10): $Z(W)=\frac1{d-1}\sum_{u\ne u'}\sum_y\sqrt{P_{UY}(u,y)P_{UY}(u',y)}$ for a classical channel with joint distribution $P_{UY}(u,y)=\pi(u)P(y|u)$.
--
--   **Formalization Note.** Writing everything on the branches avoids dividing by $\pi(u)=0$; the root fidelity is homogeneous, so the two forms of (36) agree. $P_{\rm err}$ is written as the infimum over the (nonempty, compact) set of POVMs of a continuous objective that is nonnegative on positive semidefinite branches, so it is the attained minimum of (37).
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Sec. 4.3, Eqs. (36)-(37), pp. 9-10

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic

open Matrix
open scoped ComplexOrder

noncomputable section

namespace PDPCPolar

/-!
# Reliability parameters of a CQ channel: pairwise fidelity `F(W)`, minimum discrimination error
# `P_err(W)` and the `d`-ary Bhattacharyya parameter `Z(W)`

arXiv:2610.03674v1, Sec. 4.3, Eqs. (36)–(37), pp. 9–10.

A CQ channel `W : u ↦ ρ_u` (`u ∈ F_d`, output system `Y`) with input distribution `π` is encoded
by its **unnormalized branches** `ω_u = π(u) ρ_u`, so that the joint CQ state is
`ρ_UY = ∑_u |u⟩⟨u| ⊗ ω_u` (`cqBranches π ρ`). This avoids dividing by `π(u) = 0`; every
quantity of the paper is a function of the branches:

* `pairFid ω = (d−1)^{−1} ∑_{u ≠ u'} F(ω_u, ω_{u'})`; since the root fidelity is homogeneous,
  `F(π(u)ρ_u, π(u')ρ_{u'}) = √(π(u)π(u')) F(ρ_u, ρ_{u'})`, so this is (36) (ordered pairs).
* `perr ω = min_{POVM {M_u}} ∑_u Tr[(I − M_u) ω_u] = min ∑_u π(u) Tr[(I − M_u) ρ_u]` (37). It is
  written as the infimum over all POVMs with outcome set `F_d` on `Y`; the set of POVMs is
  nonempty and compact and the objective is continuous and `≥ 0` on positive semidefinite
  branches, so the infimum is attained (it is the paper's minimum).
* `bhatt P = (d−1)^{−1} ∑_{u ≠ u'} ∑_y √(P(u,y) P(u',y))` for a joint distribution
  `P(u, y) = π(u) P(y|u)` (p. 10).
-/

variable {d : ℕ} [NeZero d]

/-- Unnormalized branches `ω_u = π(u) ρ_u` of the CQ channel `u ↦ ρ_u` with input distribution
`π`. -/
def cqBranches {Y : Type} (π : ZMod d → ℝ) (ρ : ZMod d → Matrix Y Y ℂ) : ZMod d → Matrix Y Y ℂ :=
  fun u => (π u : ℂ) • ρ u

/-- Pairwise fidelity (36): `F(W) = (d−1)^{−1} ∑_{u ≠ u'} √(π(u)π(u')) F(ρ_u, ρ_{u'})`, written
on the branches `ω_u = π(u) ρ_u`; sum over ordered pairs, root fidelity. -/
def pairFid {Y : Type} [Fintype Y] [DecidableEq Y] (ω : ZMod d → Matrix Y Y ℂ) : ℝ :=
  (1 / ((d : ℝ) - 1)) * ∑ u, ∑ u' ∈ Finset.univ.erase u, rootFid (ω u) (ω u')

/-- Minimum discrimination error (37): `P_err(W) = min_{{M_u}} ∑_u π(u) Tr[(I − M_u) ρ_u]` over
all POVMs `{M_u}_{u ∈ F_d}` on `Y`, written on the branches `ω_u = π(u) ρ_u`. -/
def perr {Y : Type} [Fintype Y] [DecidableEq Y] (ω : ZMod d → Matrix Y Y ℂ) : ℝ :=
  ⨅ M : {M : ZMod d → Matrix Y Y ℂ // IsPOVM M}, ∑ u, (((1 - M.1 u) * ω u).trace).re

/-- `d`-ary Bhattacharyya parameter `Z(W) = (d−1)^{−1} ∑_{u ≠ u'} ∑_y √(P_UY(u,y) P_UY(u',y))`
of a classical channel with joint distribution `P_UY(u, y) = π(u) P(y|u)` (p. 10). -/
def bhatt {Y : Type} [Fintype Y] (P : ZMod d → Y → ℝ) : ℝ :=
  (1 / ((d : ℝ) - 1)) * ∑ u, ∑ u' ∈ Finset.univ.erase u, ∑ y, Real.sqrt (P u y * P u' y)

end PDPCPolar


