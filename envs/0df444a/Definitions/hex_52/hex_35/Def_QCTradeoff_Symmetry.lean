-- Prove2me | Definitions.hex_52.hex_35.Def_QCTradeoff_Symmetry
-- name    : QCTradeoff_Symmetry
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:22:45.956498+00:00
-- url     : https://prove2.me/theorems/5235bd32-92b3-5f2d-b592-ea18abbf18ff
-- title:
--   Group actions on the labels, translated and invariant distributions, covariant encodings
-- statement:
--   A finite group $G$ acts on the labels $\iota$. The state set is **$G$-invariant** (Eq. (120)) if there are unitaries $U_g$ with $|\phi_{gi}\rangle\langle\phi_{gi}|=U_g|\phi_i\rangle\langle\phi_i|U_g^\dagger$ for all $g,i$. The translate of a distribution is $p^g(i)=p(g^{-1}i)$, and $\mathcal P_G=\{p\in\mathcal P:p^g=p\ \forall g\}$ (Eq. (122)); $u$ is the uniform distribution $u(i)=1/|\iota|$.
--
--   For an action of $G$ on a finite alphabet $J$, a classical encoding $p(\cdot|\cdot):\iota\to J$ is **covariant** (Eq. (127): $q_{gj}=q_j$ and $q(\cdot|gj)=q(\cdot|j)^g$) when its joint law $P(i,j)=p_ip(j|i)=q_jq(i|j)$ satisfies $P(gi,gj)=P(i,j)$ for all $g,i,j$. The number of $G$-orbits of a $G$-set $X$ is $|X/G|$.
--
--   **Formalization Note** Covariance is written on the joint law. Summing over $i$ gives $q_{gj}=q_j$, and dividing by $q_j$ gives $q(gi|gj)=q(i|j)$, i.e. $q(\cdot|gj)=q(\cdot|j)^g$. For $q_j=0$ the conditional $q(\cdot|j)$ is undefined in the paper and both sides vanish. The invariance (120) asks for unitaries $U_g$ satisfying (120). That each $U_g$ belongs to a projective representation is not required, because only (120) is used (Proposition 5.2 in the proof of Theorem 9.1).
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Section 9, pp. 34-36, Eqs. (120)-(122), (125)-(127)

import Mathlib
import Definitions.hex_01.hex_96.Def_QCTradeoff_Ensemble

set_option autoImplicit false

open Matrix

/-!
Symmetric state sets and covariant encodings (Hayden, Jozsa, Winter, *Trading quantum for classical
resources in quantum data compression*, arXiv:quant-ph/0204038v1, Section 9, pp. 34-36,
Eqs. (120)-(122), (127)).

A finite group `G` acts on the labels `ι` (`MulAction G ι`).
-/

namespace QCTradeoff

/-- The state set is **`G`-invariant** (Eq. (120)): there are unitaries `U_g` with
`|ϕ_{gi}⟩⟨ϕ_{gi}| = U_g |ϕ_i⟩⟨ϕ_i| U_g†` for all `g ∈ G`, `i ∈ ι`. -/
def IsGInvariantStates {ι H : Type} [Fintype H] [DecidableEq H] (G : Type) [Group G]
    [MulAction G ι] (ψ : ι → H → ℂ) : Prop :=
  ∃ U : G → Matrix H H ℂ, (∀ g, U g ∈ Matrix.unitaryGroup H ℂ) ∧
    ∀ g i, proj (ψ (g • i)) = U g * proj (ψ i) * (U g)ᴴ

/-- The translated distribution `p^g(i) = p(g⁻¹ i)` (p. 35). -/
def translate {ι : Type} {G : Type} [Group G] [MulAction G ι] (p : ι → ℝ) (g : G) : ι → ℝ :=
  fun i => p (g⁻¹ • i)

/-- `P_G = {p ∈ P : p^g = p for all g ∈ G}` (Eq. (122)). -/
def invariantPart {ι : Type} (G : Type) [Group G] [MulAction G ι] (P : Set (ι → ℝ)) :
    Set (ι → ℝ) :=
  {p | p ∈ P ∧ ∀ g : G, translate p g = p}

/-- The uniform distribution `u(i) = 1/|ι|`. -/
noncomputable def uniformDist (ι : Type) [Fintype ι] : ι → ℝ :=
  fun _ => 1 / (Fintype.card ι : ℝ)

/-- A classical encoding `p(·|·) : ι → J` is **covariant** for an action of `G` on `J` (Eq. (127)):
`q_{gj} = q_j` and `q(·|gj) = q(·|j)^g`, written on the joint law `P(i, j) = p_i p(j|i) = q_j q(i|j)` as
`P(gi, gj) = P(i, j)` for all `g, i, j` (equivalent to (127) on every `j` with `q_j > 0`; both sides
vanish when `q_j = 0`). -/
def IsCovariantEnc {ι J : Type} (G : Type) [Group G] [MulAction G ι] [MulAction G J]
    (p : ι → ℝ) (ch : ι → J → ℝ) : Prop :=
  ∀ (g : G) (i : ι) (j : J), p (g • i) * ch (g • i) (g • j) = p i * ch i j

/-- The number of `G`-orbits of a `G`-set `X`. -/
noncomputable def numOrbits (G X : Type) [Group G] [MulAction G X] : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient G X)

end QCTradeoff


