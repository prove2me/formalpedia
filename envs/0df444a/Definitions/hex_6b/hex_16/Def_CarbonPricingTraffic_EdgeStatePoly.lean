-- Prove2me | Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly
-- name    : CarbonPricingTraffic_EdgeStatePoly
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T18:39:47.280343+00:00
-- url     : https://prove2.me/theorems/6b16520a-0e12-5b68-822a-57d203ed2a7a
-- title:
--   Edge-state polyhedron $P(\mathcal S)$ and price set $\Lambda(\mathcal S)$ (Section 5)
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with commodities $I$, piecewise affine edge travel times with breakpoints $0=\sigma_{e,0}<\sigma_{e,1}<\dots<\sigma_{e,K}<\sigma_{e,K+1}=\infty$, edge externalities $g_e\ge0$, and priced costs $c^\lambda_e(z)=c^0_e(z)+g_e\lambda$. An **edge state** is a pair $\mathcal S=(S,\ell)$ with $S\subseteq I\times E$ (the active commodity–edge pairs) and $\ell\in\{0,\dots,K\}^E$ (the active function part of each edge).
--
--   The **edge-state polyhedron** is
--
--   $$
--   P(\mathcal S)=\Bigl\{(x,\pi,\lambda)\in F\times\mathbb R^{I\times V}\times\mathbb R_{\ge0}\ \Bigm|\
--   \begin{aligned}
--   &\pi_{i,w}-\pi_{i,v}=c^\lambda_e(x_e) &&\text{for } e=vw,\ (i,e)\in S,\\
--   &\pi_{i,w}-\pi_{i,v}\le c^\lambda_e(x_e) &&\text{for } e=vw,\ (i,e)\notin S,\\
--   &x_{i,e}=0 &&\text{for } (i,e)\notin S,\\
--   &\sigma_{e,\ell_e}\le x_e\le\sigma_{e,\ell_e+1} &&\text{for } e\in E
--   \end{aligned}\Bigr\}.
--   $$
--
--   Here $x_e$ is the edge load and $x_{i,e}$ the flow of commodity $i$ on $e$. The **price set** of the edge state is its projection to the price coordinate,
--
--   $$
--   \Lambda(\mathcal S)=\{\lambda\ge0\mid \exists\,(x,\pi):(x,\pi,\lambda)\in P(\mathcal S)\}.
--   $$
--
--   These objects describe the regions on which the equilibrium is an affine function of the price. They are used in Lemmas 5.3 and 5.4 and in the proofs of Theorems 5.1 and 5.2.
--
--   **Formalization Note.** $F$ is the set of feasible path flows on simple paths. The bound $\sigma_{e,0}=0$ is implied by $x\ge0$, and $\sigma_{e,K+1}=\infty$ imposes no constraint; for $1\le m\le K$, $\sigma_{e,m}$ is `bp e (m-1)`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 29 (definition of P(S) before Lemma 5.3) and p. 30 (definition of Λ(S) before Lemma 5.4)

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-!
# The polyhedron `P(S)` and the price set `Λ(S)` of an edge state (Section 5)

Griesbach, Harks, Klimm, Markl and Warode, *Carbon Pricing in Traffic Networks*,
arXiv:2508.09280v2, p. 29 (definition of `P(S)` before Lemma 5.3) and p. 30 (definition of `Λ(S)`
before Lemma 5.4).

**Formalization Note.** An edge state is `S = (S, ℓ)` with `S ⊆ I × E` and `ℓ ∈ ⟦K⟧^E`. A triple
`(x, π, λ)` consists of a feasible path flow `x` (on simple paths), potentials `π ∈ ℝ^{I×V}` and a
price `λ ≥ 0`. The breakpoint constraint `σ_{e,ℓ_e} ≤ x_e ≤ σ_{e,ℓ_e+1}` uses `σ_{e,0} = 0` (implied
by `x ≥ 0`) and `σ_{e,K+1} = ∞` (no constraint); for `1 ≤ m ≤ K`, `σ_{e,m}` is `bp e (m − 1)`.
-/

namespace PANetwork

variable (N : PANetwork)

/-- `P(S)` (p. 29): flows, potentials and prices consistent with the edge state `(S, ℓ)`. -/
def statePoly (hN : N.WellFormed) (S : Finset (Fin N.nI × Fin N.nE))
    (ℓ : Fin N.nE → Fin (N.K + 1)) : Set (N.PFlow × (Fin N.nI → Fin N.nV → ℝ) × ℝ) :=
  {z | z.1 ∈ (N.toInst hN).feasible ∧ 0 ≤ z.2.2 ∧
    (∀ ie ∈ S, z.2.1 ie.1 (N.head ie.2) - z.2.1 ie.1 (N.tail ie.2) =
      N.edgeCost ie.2 z.2.2 (N.load z.1 ie.2)) ∧
    (∀ ie ∉ S, z.2.1 ie.1 (N.head ie.2) - z.2.1 ie.1 (N.tail ie.2) ≤
      N.edgeCost ie.2 z.2.2 (N.load z.1 ie.2)) ∧
    (∀ ie ∉ S, N.ceFlow z.1 ie = 0) ∧
    ∀ e, (∀ k : Fin N.K, k.val + 1 = (ℓ e).val → N.bp e k ≤ N.load z.1 e) ∧
      (∀ k : Fin N.K, k.val = (ℓ e).val → N.load z.1 e ≤ N.bp e k)}

/-- `Λ(S)` (p. 30): the prices `λ ≥ 0` for which some `(x, π, λ)` lies in `P(S)`. -/
def stateInterval (hN : N.WellFormed) (S : Finset (Fin N.nI × Fin N.nE))
    (ℓ : Fin N.nE → Fin (N.K + 1)) : Set ℝ :=
  {t | ∃ x π, (x, π, t) ∈ N.statePoly hN S ℓ}

end PANetwork

end CarbonPricingTraffic


