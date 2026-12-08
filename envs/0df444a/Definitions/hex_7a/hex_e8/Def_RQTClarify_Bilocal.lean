-- Prove2me | Definitions.hex_7a.hex_e8.Def_RQTClarify_Bilocal
-- name    : RQTClarify_Bilocal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T02:55:50.734304+00:00
-- url     : https://prove2.me/theorems/7ae85c75-162e-5e34-9b7f-61fbf1cc9cd8
-- title:
--   Bilocal distributions with product-state and with operationally independent sources (Eqs. (19)–(20))
-- statement:
--   Four finite-dimensional systems $A,B_1,B_2,C$ over $\mathbb K\in\{\mathbb R,\mathbb C\}$: source 1 emits $A,B_1$, source 2 emits $B_2,C$. Alice measures $A$ with POVMs $\{A_{a|x}\}_a$, Bob measures $B_1B_2$ jointly with one POVM $\{B_b\}_b$, Charlie measures $C$ with POVMs $\{C_{c|z}\}_c$. For a joint state $\omega$ on $A\otimes B_1\otimes B_2\otimes C$ the outcome distribution is
--   $$
--   p(a,b,c|x,z)=\operatorname{tr}\big[\omega\,(A_{a|x}\otimes B_b\otimes C_{c|z})\big]\qquad\text{(Eq. (17); real part over }\mathbb C).
--   $$
--   Given the measurements,
--   1. the **product-source distributions** (Eq. (19), Definition Va) are those with $\omega=\rho_{AB_1}\otimes\sigma_{B_2C}$, $\rho,\sigma$ density matrices;
--   2. the **operationally-independent-source distributions** (Eq. (20a)) are those with $\omega$ a density matrix operationally independent across the cut $AB_1\,|\,B_2C$ (Eq. (20b), Definition Vb): for all local POVMs on $AB_1$ and on $B_2C$ the joint statistics are a product $p(r)p(q)$ of distributions.
--
--   The operator $A\otimes B\otimes C$ lives on $A\otimes(B_1\otimes B_2)\otimes C$ and $\rho\otimes\sigma$ on $(A\otimes B_1)\otimes(B_2\otimes C)$; both are written on the common index of $A\otimes B_1\otimes B_2\otimes C$.
--
--   **Formalization Note** The paper prints the left side of (20a) as $p|_\otimes$; it is the operationally-independent-source distribution (a notation slip). Operational independence is the published `RealQT.IsOpIndep` for the labelling $(A,B_1,B_2,C)\mapsto(0,0,1,1)$, which quantifies over families of measurements indexed by settings; this is equivalent to (20b)'s single pair of measurements. Setting types are arbitrary, outcome types finite.
-- source:
--   Hoffreumon and Woods, Clarifications on the Experimental Status of Real Quantum Theory, arXiv:2610.03644v1, Eqs. (17), (19), (20a)–(20b), pp. 16–17; Definitions I–IV, Va, Vb, pp. 12–13; Definition 1, p. 14

import Mathlib
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep

namespace RQTClarify

/-!
# Bilocal distributions with product and with operationally independent sources (Eqs. (19)–(20))

Hoffreumon and Woods, *Clarifications on the Experimental Status of Real Quantum Theory*,
arXiv:2610.03644v1, App. A.3, Eqs. (19)–(20), p. 17, with Definitions I–IV, Va, Vb (pp. 12–13) and
Definition 1 (p. 14).

Four subsystems `A, B₁, B₂, C` are `0, 1, 2, 3 : Fin 4`, subsystem `i` with Hilbert space indexed by
the finite type `κ i` over `𝕜 ∈ {ℝ, ℂ}`; the joint space `A ⊗ B₁ ⊗ B₂ ⊗ C` is indexed by
`∀ i, κ i`. Source 1 emits `A, B₁`, source 2 emits `B₂, C`. Alice measures `A` with POVMs
`{A_{a|x}}_a` (setting `x`), Bob measures `B₁B₂` jointly with one POVM `{B_b}_b` on
`κ 1 × κ 2`, Charlie measures `C` with POVMs `{C_{c|z}}_c` (setting `z`).

* `bilocalEffect A B C` is `A ⊗ B ⊗ C` on `A ⊗ (B₁ ⊗ B₂) ⊗ C`, written on the joint index:
  entry `(x, y)` is `A_{x₀ y₀} · B_{(x₁, x₂), (y₁, y₂)} · C_{x₃ y₃}`.
* `sourceProduct ρ σ` is `ρ_{AB₁} ⊗ σ_{B₂C}` on `(A ⊗ B₁) ⊗ (B₂ ⊗ C)`, written on the same joint
  index: entry `(x, y)` is `ρ_{(x₀, x₁), (y₀, y₁)} · σ_{(x₂, x₃), (y₂, y₃)}`. Writing both operators on
  the joint index `∀ i, κ i` is the reindexing between the two groupings of the factors.
* `bilocalDist ω A B C` is the distribution `p(a, b, c | x, z) = Re tr[ω (A_{a|x} ⊗ B_b ⊗ C_{c|z})]`
  (for `𝕜 = ℝ`, `tr[ω (A ⊗ B ⊗ C)]`), Eq. (17).
* `sourceCut = (0, 0, 1, 1)` labels the two sources; operational independence across the cut
  `AB₁ | B₂C` (Eq. (20b), Definition Vb) is the published `RealQT.IsOpIndep sourceCut`: for all local
  POVMs of the same theory on `AB₁` and on `B₂C` (any setting types, finite outcome types) the joint
  statistics factor into conditional distributions.
* `ProdDists 𝕜 κ A B C` is the set of distributions (19): `ω = ρ_{AB₁} ⊗ σ_{B₂C}` with `ρ, σ`
  density matrices (Definition Va, product-state independent sources).
* `OpIndDists 𝕜 κ A B C` is the set of distributions (20a): `ω` a density matrix operationally
  independent across `AB₁ | B₂C` (Definition Vb).

**Formalization Note.** The paper prints the left side of (20a) as `p|⊗`; it is the distribution
under operationally independent sources, `p_{op. ind.}` (a notation slip). Setting types are
arbitrary types and outcome types are finite types (`Fintype`); the measurements are fixed
arguments of the two sets, which collect the distributions over all admissible source states.
-/

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {κ : Fin 4 → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- The source labelling of the bilocal scenario: `A, B₁ ↦ source 0`, `B₂, C ↦ source 1`. -/
def sourceCut : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- `A ⊗ B ⊗ C` on `A ⊗ (B₁ ⊗ B₂) ⊗ C`, Bob's operator acting jointly on `B₁ B₂`. -/
def bilocalEffect (A : Matrix (κ 0) (κ 0) 𝕜) (B : Matrix (κ 1 × κ 2) (κ 1 × κ 2) 𝕜)
    (C : Matrix (κ 3) (κ 3) 𝕜) : Matrix (∀ i, κ i) (∀ i, κ i) 𝕜 :=
  Matrix.of fun x y => A (x 0) (y 0) * B (x 1, x 2) (y 1, y 2) * C (x 3) (y 3)

/-- `ρ_{AB₁} ⊗ σ_{B₂C}` on `(A ⊗ B₁) ⊗ (B₂ ⊗ C)`, written on the joint index of `A ⊗ B₁ ⊗ B₂ ⊗ C`. -/
def sourceProduct (ρ : Matrix (κ 0 × κ 1) (κ 0 × κ 1) 𝕜) (σ : Matrix (κ 2 × κ 3) (κ 2 × κ 3) 𝕜) :
    Matrix (∀ i, κ i) (∀ i, κ i) 𝕜 :=
  Matrix.of fun x y => ρ (x 0, x 1) (y 0, y 1) * σ (x 2, x 3) (y 2, y 3)

/-- The bilocal distribution `p(a, b, c | x, z) = Re tr[ω (A_{a|x} ⊗ B_b ⊗ C_{c|z})]` (Eq. (17)). -/
def bilocalDist {X Z α β γ : Type} (ω : Matrix (∀ i, κ i) (∀ i, κ i) 𝕜)
    (A : X → α → Matrix (κ 0) (κ 0) 𝕜) (B : β → Matrix (κ 1 × κ 2) (κ 1 × κ 2) 𝕜)
    (C : Z → γ → Matrix (κ 3) (κ 3) 𝕜) : X → Z → α → β → γ → ℝ :=
  fun x z a b c => RCLike.re (ω * bilocalEffect (A x a) (B b) (C z c)).trace

variable (𝕜 κ) in
/-- Distributions (19): product-state independent sources `ω = ρ_{AB₁} ⊗ σ_{B₂C}` (Definition Va). -/
def ProdDists {X Z α β γ : Type} (A : X → α → Matrix (κ 0) (κ 0) 𝕜)
    (B : β → Matrix (κ 1 × κ 2) (κ 1 × κ 2) 𝕜) (C : Z → γ → Matrix (κ 3) (κ 3) 𝕜) :
    Set (X → Z → α → β → γ → ℝ) :=
  {p | ∃ (ρ : Matrix (κ 0 × κ 1) (κ 0 × κ 1) 𝕜) (σ : Matrix (κ 2 × κ 3) (κ 2 × κ 3) 𝕜),
    RealQT.IsDensity ρ ∧ RealQT.IsDensity σ ∧ p = bilocalDist (sourceProduct ρ σ) A B C}

variable (𝕜 κ) in
/-- Distributions (20): sources operationally independent across `AB₁ | B₂C` (Definition Vb). -/
def OpIndDists {X Z α β γ : Type} (A : X → α → Matrix (κ 0) (κ 0) 𝕜)
    (B : β → Matrix (κ 1 × κ 2) (κ 1 × κ 2) 𝕜) (C : Z → γ → Matrix (κ 3) (κ 3) 𝕜) :
    Set (X → Z → α → β → γ → ℝ) :=
  {p | ∃ ω : Matrix (∀ i, κ i) (∀ i, κ i) 𝕜,
    RealQT.IsDensity ω ∧ RealQT.IsOpIndep sourceCut ω ∧ p = bilocalDist ω A B C}

end RQTClarify


