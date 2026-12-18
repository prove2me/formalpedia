-- Prove2me | Definitions.hex_25.hex_6d.Def_StatDiscrimInfo_GarblingMLR
-- name    : StatDiscrimInfo_GarblingMLR
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:49.379422+00:00
-- url     : https://prove2.me/theorems/256df54c-433f-5272-a83e-f6297d4b0191
-- title:
--   Garbling kernels, the garbling order ≿_G and MLR signal structures (Section 2, p. 8)
-- statement:
--   **Garbling and MLR** (Section 2, p. 8). A garbling kernel from $\langle S',\pi'\rangle$ to $\langle S,\pi\rangle$ is $g:S\times S'\to[0,1]$ with $\sum_s g(s\mid s')=1$ for every $s'$ and $\pi(s\mid\theta)=\sum_{s'}g(s\mid s')\pi'(s'\mid\theta)$; $\langle S',\pi'\rangle\succsim_G\langle S,\pi\rangle$ if one exists. $\langle S,\pi\rangle$ is MLR if $S\subset\mathbb R$ and $\pi(s\mid\theta)\pi(s'\mid\theta')\ge\pi(s\mid\theta')\pi(s'\mid\theta)$ whenever $s'>s$, $\theta'>\theta$.
--
--   **Formalization Note.** $S\subset\mathbb R$ is a linear order on the finite signal type; only the order enters.
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, p. 8 (PDF 8)

import Mathlib
import Definitions.hex_a2.hex_01.Def_StatDiscrimInfo_SignalStructure

namespace StatDiscrimInfo

variable {Θ : Type*} [Fintype Θ] {S S' : Type*} [Fintype S] [Fintype S']

/-- A **garbling kernel** from `⟨S',π'⟩` to `⟨S,π⟩` (arXiv:2508.20053v3, Section 2, p. 8): a map
`g : S × S' → [0, 1]` with `∑_{s ∈ S} g(s|s') = 1` for each `s' ∈ S'` and
`π(s|θ) = ∑_{s' ∈ S'} g(s|s') π'(s'|θ)` for each `s ∈ S`, `θ ∈ Θ`. Here `g s s' = g(s|s')`. -/
def IsGarbling (σ' : SignalStructure Θ S') (σ : SignalStructure Θ S) (g : S → S' → ℝ) : Prop :=
  (∀ s s', 0 ≤ g s s' ∧ g s s' ≤ 1) ∧ (∀ s', ∑ s, g s s' = 1) ∧
    ∀ s θ, σ.π s θ = ∑ s', g s s' * σ'.π s' θ

/-- `⟨S',π'⟩ ≿_G ⟨S,π⟩` (p. 8): `⟨S',π'⟩` is **more informative** than `⟨S,π⟩` in the garbling sense,
i.e. there exists a garbling kernel from `⟨S',π'⟩` to `⟨S,π⟩`. -/
def MoreInformative (σ' : SignalStructure Θ S') (σ : SignalStructure Θ S) : Prop :=
  ∃ g : S → S' → ℝ, IsGarbling σ' σ g

/-- An **MLR** (monotone likelihood ratio) signal structure (p. 8): `S ⊂ ℝ` and
`π(s|θ) π(s'|θ') ⩾ π(s|θ') π(s'|θ)` whenever `s' > s` and `θ' > θ`.

**Formalization Note.** `S ⊂ ℝ` is encoded as a linear order on the finite signal type `S`; every
finite linear order is order-isomorphic to a finite subset of `ℝ`, and only the order of the
signals enters the condition. -/
def IsMLR [LinearOrder Θ] [LinearOrder S] (σ : SignalStructure Θ S) : Prop :=
  ∀ (s s' : S) (θ θ' : Θ), s < s' → θ < θ' → σ.π s θ' * σ.π s' θ ≤ σ.π s θ * σ.π s' θ'

end StatDiscrimInfo


