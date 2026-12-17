-- Prove2me | Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
-- name    : BorgersOpenQuestion_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:58.239028+00:00
-- url     : https://prove2.me/theorems/31872c09-4d2d-5629-aa5c-96e1c24fb05b
-- title:
--   Ordinal and cardinal states, the domains Θuna and Θstrict, lotteries and expected utility
-- statement:
--   Agents form a type $I$ and outcomes a finite type $Z$.
--
--   1. **Ordinal states** (p. 4): $\Theta^*$ is the set of profiles $\theta=(\succeq^\theta_i)_{i\in I}$ of complete and transitive relations on $Z$ (weak orders; indifference allowed), $z\succeq^\theta_i z'$ written `θ i z z'`.
--   2. **Domains** (p. 6): $\Theta^{\mathrm{una}}=\{\theta\in\Theta^*: z\succeq^\theta_i z'\iff z\succeq^\theta_j z'\ \forall z,z',i,j\}$ and $\Theta^{\mathrm{strict}}=\{\theta\in\Theta^*: z\succeq^\theta_i z'\wedge z'\succeq^\theta_i z\Rightarrow z=z'\}$.
--   3. **Cardinal representations** (pp. 4–5): $u=(u_i:Z\to\mathbb R)_{i\in I}$ represents $\theta$ iff $z\succeq^\theta_i z'\iff u_i(z)\ge u_i(z')$ for all $z,z',i$; $\Omega^{[\theta,\mathbb R]}$ is the set of all of them, $\bigcup_{\theta\in\Theta}\Omega^{[\theta,\mathbb R]}$ their union over $\Theta$ and $\Omega_\theta=\Omega\cap\Omega^{[\theta,\mathbb R]}$.
--   4. **Lotteries** (p. 4): $\Delta(Z)$ is the standard simplex of probability vectors on $Z$; an outcome $z$ is the degenerate lottery at $z$; the expected utility of $y$ under $v=u_i$ is $U(y)=\sum_{z\in Z}y_z\,v(z)$.
--
--   **Formalization Note** Weak orders are the published `ProcNetStab.IsWeakOrder`. The standing assumptions $|I|\ge2$, $|Z|\ge2$ are binders of the theorems.
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Section 2 and Section 3, pp. 4–6

import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder

namespace BorgersOpenQuestion

/-!
# Ordinal and cardinal states, the two domains, lotteries and expected utility

Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Section 2 (pp. 4–5) and Section 3
(p. 6).

**Formalization Note.**
* Agents form a type `I`, social outcomes a finite type `Z` (`[Fintype Z]`); the standing
  assumptions `|I| ≥ 2`, `|Z| ≥ 2` (p. 4) are binders of each theorem, not part of these
  definitions.
* A preference of an agent is a relation `R : Z → Z → Prop`, `R z z'` read as `z ⪰ z'`. An ordinal
  state is a profile `θ : I → Z → Z → Prop`; `θ ∈ ordinalStates` (the paper's `Θ*`) iff every
  `θ i` is complete and transitive, i.e. the published `ProcNetStab.IsWeakOrder` (indifference
  allowed).
* `unaDomain` (`Θuna`) and `strictDomain` (`Θstrict`) are the subsets of `Θ*` defined on p. 6.
* `IsCardinalRep θ u` is the paper's "u is a cardinal representation of θ" (p. 4): an iff,
  `z ⪰θ_i z' ⇔ u_i(z) ≥ u_i(z')`. `cardinalStates θ` is `Ω[θ, ℝ]` (p. 5), `repUnion Θ` is
  `∪_{θ∈Θ} Ω[θ, ℝ]` and `omegaAt Ω θ` is `Ω_θ = Ω ∩ Ω[θ, ℝ]` (p. 5).
* A lottery `y ∈ Δ(Z)` is a point of Mathlib's `stdSimplex ℝ Z` (nonnegative weights summing to
  `1`); `dirac z` is the degenerate lottery at `z` (the paper's identification `Z ⊆ Δ(Z)`), and
  `expectedUtility v y = ∑_z y_z · v(z)` is `U_i(y)` for the utility `v = u_i` (p. 4).
-/

/-- The set `Θ*` of ordinal states (p. 4): profiles of complete and transitive preferences. -/
def ordinalStates (I Z : Type*) : Set (I → Z → Z → Prop) :=
  {θ | ∀ i, ProcNetStab.IsWeakOrder (θ i)}

/-- The unanimity domain `Θuna` (p. 6): all agents rank outcomes identically. -/
def unaDomain (I Z : Type*) : Set (I → Z → Z → Prop) :=
  {θ | θ ∈ ordinalStates I Z ∧ ∀ (z z' : Z) (i j : I), θ i z z' ↔ θ j z z'}

/-- The strict-preference domain `Θstrict` (p. 6): no non-trivial indifference. -/
def strictDomain (I Z : Type*) : Set (I → Z → Z → Prop) :=
  {θ | θ ∈ ordinalStates I Z ∧ ∀ (z z' : Z) (i : I), θ i z z' → θ i z' z → z = z'}

/-- `u` is a cardinal representation of `θ` (p. 4): `z ⪰θ_i z' ⇔ u_i(z) ≥ u_i(z')`. -/
def IsCardinalRep {I Z : Type*} (θ : I → Z → Z → Prop) (u : I → Z → ℝ) : Prop :=
  ∀ (z z' : Z) (i : I), θ i z z' ↔ u i z' ≤ u i z

/-- `Ω[θ, ℝ]` (p. 5): all cardinal representations of `θ`. -/
def cardinalStates {I Z : Type*} (θ : I → Z → Z → Prop) : Set (I → Z → ℝ) :=
  {u | IsCardinalRep θ u}

/-- `∪_{θ∈Θ} Ω[θ, ℝ]`: every cardinal representation of every state of `Θ`. -/
def repUnion {I Z : Type*} (Θ : Set (I → Z → Z → Prop)) : Set (I → Z → ℝ) :=
  {u | ∃ θ ∈ Θ, IsCardinalRep θ u}

/-- `Ω_θ ≡ Ω ∩ Ω[θ, ℝ]` (p. 5). -/
def omegaAt {I Z : Type*} (Ω : Set (I → Z → ℝ)) (θ : I → Z → Z → Prop) : Set (I → Z → ℝ) :=
  Ω ∩ cardinalStates θ

/-- Lotteries `Δ(Z)` (p. 4): probability vectors on the finite outcome set `Z`. -/
abbrev Lottery (Z : Type*) [Fintype Z] : Type _ := ↥(stdSimplex ℝ Z)

/-- The degenerate lottery at `z` (the paper regards `Z ⊆ Δ(Z)`, p. 4). -/
def dirac {Z : Type*} [Fintype Z] [DecidableEq Z] (z : Z) : Lottery Z :=
  ⟨Pi.single z 1, single_mem_stdSimplex ℝ z⟩

/-- Expected utility `U(y) = ∑_{z∈Z} y_z × v(z)` of the lottery `y` under the utility `v` (p. 4). -/
def expectedUtility {Z : Type*} [Fintype Z] (v : Z → ℝ) (y : Lottery Z) : ℝ :=
  ∑ z, (y : Z → ℝ) z * v z

end BorgersOpenQuestion


