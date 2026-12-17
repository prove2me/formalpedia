-- Prove2me | Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation
-- name    : BorgersOpenQuestion_Implementation
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:58.578867+00:00
-- url     : https://prove2.me/theorems/be1613c8-c207-58f9-ad97-d34a6d965796
-- title:
--   Implementation problems, UD- and UD∞-implementation (Definition 1), dictators, S^z_i and Θ^{(i1,i2)-z}
-- statement:
--   1. **Cardinal implementation problem** (p. 6): $[\Theta,\Omega,f:\Theta\to Z]$ with $\Theta\subseteq\Theta^*$, $\Omega\subseteq\bigcup_{\theta\in\Theta}\Omega^{[\theta,\mathbb R]}$ and $\Omega_\theta\ne\emptyset$ for every $\theta\in\Theta$; it is **ordinal** iff moreover $\Omega=\bigcup_{\theta\in\Theta}\Omega^{[\theta,\mathbb R]}$.
--   2. **Definition 1** (p. 6): $f$ is UD-implemented by $M=\langle S,g\rangle$ iff $g[UD(M,u^\theta)]=\{f(\theta)\}$ for every $\theta\in\Theta$ and $u^\theta\in\Omega_\theta$ (an equality of sets of lotteries, $f(\theta)$ the degenerate lottery); UD$^\infty$-implemented likewise with $UD^\infty$.
--   3. **Dictator** (p. 6): $i$ is a dictator iff $f(\theta)\succ^\theta_i z$ for every $z\ne f(\theta)$ and every $\theta\in\Theta$; $f$ is dictatorial iff a dictator exists.
--   4. **Equation (1)** (p. 8): $S^z_i=\{s_i\in S_i:\exists s_{-i}\in S_{-i},\ g(s_i,s_{-i})=z\}$.
--   5. **$\Theta^{(i_1,i_2)\text{-}z}$** (p. 16): the states $\theta\in\Theta^{\mathrm{strict}}$ with $|\{\tilde z: z\succeq^\theta_{i_1}\tilde z\}|=|\{\tilde z: z\succeq^\theta_{i_2}\tilde z\}|=|Z|-1$ and $\{\tilde z: z\succeq^\theta_{i_1}\tilde z\}\ne\{\tilde z: z\succeq^\theta_{i_2}\tilde z\}$.
--
--   **Formalization Note** An SCF is a total function on profiles whose values off $\Theta$ are never used; surjectivity is `Set.SurjOn f Θ univ`.
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Definition 1, Section 3, eq. (1), Section 5.2.1, pp. 6, 8, 16

import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance

namespace BorgersOpenQuestion

/-!
# Implementation problems, Definition 1, dictators, `S^z_i` and `Θ^{(i1,i2)-z}`

Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1: implementation problems and
Definition 1 (p. 6), dictator (p. 6), equation (1) (p. 8), `Θ^{(i1,i2)-z}` (p. 16).

**Formalization Note.**
* A social choice function `f : Θ → Z` is a total function `f : (I → Z → Z → Prop) → Z`; every
  definition and theorem uses its values on `Θ` only. "`f` is surjective" is `Set.SurjOn f Θ univ`.
* `IsCardinalProblem Θ Ω` is "`[Θ, Ω, f]` is a cardinal implementation problem" (p. 6):
  `Θ ⊆ Θ*`, `Ω ⊆ ∪_{θ∈Θ} Ω[θ, ℝ]` and `Ω_θ ≠ ∅` for every `θ ∈ Θ` (no condition on `f`).
  `IsOrdinalProblem` adds `Ω = ∪_{θ∈Θ} Ω[θ, ℝ]`.
* `UDImplements Θ Ω f g` (Definition 1): `g[UD(M, u)] = {f(θ)}` (image of the profile set under
  `g`, an equality of sets of lotteries, `f(θ)` read as the degenerate lottery `dirac (f θ)`) for
  every `θ ∈ Θ` and every `u ∈ Ω_θ`; `UDInfImplements` likewise with `UD∞`.
* `IsDictator Θ f i` (p. 6): `f(θ) ≻θ_i z` for all `z ≠ f(θ)` and all `θ ∈ Θ` (the problem's `Θ`,
  strict preference = `ProcNetStab.strictPart`).
* `Sz g i z` is `S^z_i = {s_i ∈ S_i : ∃ s_{-i} ∈ S_{-i}, g(s_i, s_{-i}) = z}` (eq. (1)); `s_{-i}` is
  encoded as a full profile whose `i`-th coordinate is overwritten.
* `ThetaPair i1 i2 z` is `Θ^{(i1,i2)-z}` (p. 16), literally: `θ ∈ Θstrict`, the lower contour sets
  `{z̃ : z ⪰θ_{i1} z̃}` and `{z̃ : z ⪰θ_{i2} z̃}` both have cardinality `|Z| − 1`, and they differ.
  `Set.ncard`/`Nat.card` are the cardinalities of these subsets of the finite `Z`; since `z`
  itself belongs to each set, `|Z| − 1 ≥ 1` there and the truncated subtraction is never at `0`.
  The distinctness `i1 ≠ i2` is a separate hypothesis of Theorem 4.
-/

variable {I Z : Type*}

/-- `[Θ, Ω, f]` is a cardinal implementation problem (p. 6). -/
def IsCardinalProblem (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) : Prop :=
  Θ ⊆ ordinalStates I Z ∧ Ω ⊆ repUnion Θ ∧ ∀ θ ∈ Θ, (omegaAt Ω θ).Nonempty

/-- `[Θ, Ω, f]` is an ordinal implementation problem (p. 6): a cardinal implementation problem
with `Ω = ∪_{θ∈Θ} Ω[θ, ℝ]`. -/
def IsOrdinalProblem (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) : Prop :=
  IsCardinalProblem Θ Ω ∧ Ω = repUnion Θ

variable [DecidableEq I] [Fintype Z] [DecidableEq Z]

/-- Definition 1 (p. 6): `f` is UD-implemented by `M = ⟨S, g⟩`, i.e.
`g[UD(M, u^θ)] = {f(θ)}` for every `θ ∈ Θ` and every `u^θ ∈ Ω_θ`. -/
def UDImplements (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ))
    (f : (I → Z → Z → Prop) → Z) {S : I → Type*} (g : ((i : I) → S i) → Lottery Z) : Prop :=
  ∀ θ ∈ Θ, ∀ u ∈ omegaAt Ω θ, g '' UD g u = {dirac (f θ)}

/-- Definition 1 (p. 6): `f` is UD∞-implemented by `M = ⟨S, g⟩`, i.e.
`g[UD∞(M, u^θ)] = {f(θ)}` for every `θ ∈ Θ` and every `u^θ ∈ Ω_θ`. -/
def UDInfImplements (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ))
    (f : (I → Z → Z → Prop) → Z) {S : I → Type*} (g : ((i : I) → S i) → Lottery Z) : Prop :=
  ∀ θ ∈ Θ, ∀ u ∈ omegaAt Ω θ, g '' UDInf g u = {dirac (f θ)}

/-- Agent `i` is a dictator (p. 6): `f(θ) ≻θ_i z` for every `z ∈ Z ∖ {f(θ)}` and every `θ ∈ Θ`. -/
def IsDictator (Θ : Set (I → Z → Z → Prop)) (f : (I → Z → Z → Prop) → Z) (i : I) : Prop :=
  ∀ θ ∈ Θ, ∀ z : Z, z ≠ f θ → ProcNetStab.strictPart (θ i) (f θ) z

/-- `f` is dictatorial (p. 6): a dictator exists. -/
def IsDictatorial (Θ : Set (I → Z → Z → Prop)) (f : (I → Z → Z → Prop) → Z) : Prop :=
  ∃ i, IsDictator Θ f i

/-- `S^z_i` (eq. (1), p. 8): strategies of `i` that yield the degenerate lottery `z` against some
strategy profile of the other agents. -/
def Sz {S : I → Type*} (g : ((i : I) → S i) → Lottery Z) (i : I) (z : Z) : Set (S i) :=
  {si | ∃ s : (j : I) → S j, g (Function.update s i si) = dirac z}

/-- `Θ^{(i1,i2)-z}` (p. 16): strict states at which the lower contour sets of `z` for `i1` and for
`i2` both have `|Z| − 1` elements and are different (`z` is second-best for both, with different
tops). -/
def ThetaPair (i1 i2 : I) (z : Z) : Set (I → Z → Z → Prop) :=
  {θ | θ ∈ strictDomain I Z ∧
    {z' : Z | θ i1 z z'}.ncard = Nat.card Z - 1 ∧
    {z' : Z | θ i2 z z'}.ncard = Nat.card Z - 1 ∧
    {z' : Z | θ i1 z z'} ≠ {z' : Z | θ i2 z z'}}

end BorgersOpenQuestion


