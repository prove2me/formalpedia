-- Prove2me | Definitions.hex_12.hex_b0.Def_TomamichelThesis_UCR_BasisChoice
-- name    : TomamichelThesis_UCR_BasisChoice
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:36.938262+00:00
-- url     : https://prove2.me/theorems/12b0ca60-5881-55b6-81ee-ef0c7f23bbe7
-- title:
--   Post-measurement states with an explicit basis choice: Eq. (7.35) for the POVM (7.34), and Eq. (7.38) for the n-fold QKD product measurement (7.37)
-- statement:
--   * For a family of POVMs $\mathcal Z^\vartheta=\{L^\vartheta_z\}_z$ on $\mathcal H_A$ with a common outcome set and a state $\rho_{\Theta ABC}=\sum_\vartheta|\vartheta\rangle\langle\vartheta|\otimes\rho^\vartheta_{ABC}$ classical on $\Theta$, the post-measurement state (7.35) of the POVM (7.34) $\mathcal Z=\{\sum_\vartheta|\vartheta\rangle\langle\vartheta|\otimes L^\vartheta_z\}_z$ has marginals $\rho_{Z\Theta B}=\sum_{z,\vartheta}|z\rangle\langle z|\otimes|\vartheta\rangle\langle\vartheta|\otimes\operatorname{tr}_{AC}(\sqrt{L^\vartheta_z}\rho^\vartheta\sqrt{L^\vartheta_z})$ and $\rho_{Z\Theta C}$ (with $\operatorname{tr}_{AB}$).
--   * $\bigotimes_{i=1}^nL_i$ on $\mathcal H_A^{\otimes n}$ (index `Fin n → a`).
--   * For two POVMs $\mathcal Z^0,\mathcal Z^1$ on $\mathcal H_A$ and $\rho_{A^nBC}$, the state (7.38) of the product measurement (7.37) in a uniform independent basis $\Theta^n\in\{0,1\}^n$ has marginals $\rho_{Z^n\Theta^nB}=\sum_{z^n,\vartheta^n}2^{-n}|z^n\rangle\langle z^n|\otimes|\vartheta^n\rangle\langle\vartheta^n|\otimes\operatorname{tr}_{A^nC}\big(\bigotimes_i\sqrt{L^{\vartheta_i}_{z_i}}\,\rho\,\bigotimes_i\sqrt{L^{\vartheta_i}_{z_i}}\big)$ and $\rho_{Z^n\Theta^nC}$ (with $\operatorname{tr}_{A^nB}$); the register $|z^n\rangle\langle z^n|$, omitted in the printed display (7.38), is included (see Corollary 7.6's differences).
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Eqs. (7.34)–(7.35) (p. 119), Eqs. (7.37)–(7.38) (p. 121)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators
import Definitions.hex_77.hex_d5.Def_TomamichelThesis_UCR_Measurements

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-!
# Measurements with an explicit basis choice: Eqs. (7.34)–(7.35) and (7.37)–(7.38)

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Section 7.4.2 (p. 119) and Section 7.4.4 (p. 121).

A family of POVMs `{Z^ϑ}` on `H_A` sharing the output alphabet `z` is `L : θ → z → Matrix a a ℂ`
(`Z^ϑ = {L ϑ z}_z`). A state `ρ_ΘABC = ∑_ϑ |ϑ⟩⟨ϑ|_Θ ⊗ ρ^ϑ_ABC` classical on `Θ` is the family
`ρθ : θ → Matrix ((a × b) × c) ((a × b) × c) ℂ`, i.e. `cqState ρθ`.
-/

/-- **Eq. (7.35)** (p. 119), marginal on `ZΘB`, grouped as `Z ⊗ (Θ ⊗ B)`:
`ρ_ZΘB = ∑_{ϑ,z} |z⟩⟨z| ⊗ |ϑ⟩⟨ϑ| ⊗ tr_AC(√(L^ϑ_z) ρ^ϑ_ABC √(L^ϑ_z))`, the post-measurement state
of the POVM (7.34) `Z = {∑_ϑ |ϑ⟩⟨ϑ| ⊗ L^ϑ_z}_z` on `H_Θ ⊗ H_A`. -/
noncomputable def basisZΘB {a b c θ z : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq θ] [DecidableEq z]
    (L : θ → z → Matrix a a ℂ) (ρθ : θ → Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix (z × (θ × b)) (z × (θ × b)) ℂ :=
  cqState fun k => cqState fun t => margB (conjA (TomamichelThesis.MinMax.msqrt (L t k)) (ρθ t))

/-- **Eq. (7.35)** (p. 119), marginal on `ZΘC`, grouped as `Z ⊗ (Θ ⊗ C)`:
`ρ_ZΘC = ∑_{ϑ,z} |z⟩⟨z| ⊗ |ϑ⟩⟨ϑ| ⊗ tr_AB(√(L^ϑ_z) ρ^ϑ_ABC √(L^ϑ_z))`. -/
noncomputable def basisZΘC {a b c θ z : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq θ] [DecidableEq z]
    (L : θ → z → Matrix a a ℂ) (ρθ : θ → Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix (z × (θ × c)) (z × (θ × c)) ℂ :=
  cqState fun k => cqState fun t => margC (conjA (TomamichelThesis.MinMax.msqrt (L t k)) (ρθ t))

/-- The `n`-fold tensor product `⊗_{i=1}^n L_i` on `H_A^{⊗n}` (index `Fin n → a`). -/
def piKron {n : ℕ} {a : Type} (L : Fin n → Matrix a a ℂ) : Matrix (Fin n → a) (Fin n → a) ℂ :=
  Matrix.of fun i j => ∏ k, L k (i k) (j k)

/-- **Eq. (7.38)** (p. 121), marginal on `Z^n Θ^n B`, grouped as `Z^n ⊗ (Θ^n ⊗ B)`: for the
product POVM (7.37) `Z = {∑_{ϑ^n} |ϑ^n⟩⟨ϑ^n| ⊗ ⊗_i L^{ϑ_i}_{z_i}}_{z^n}` with a uniform independent
basis `Θ^n ∈ {0,1}^n`,
`ρ_{Z^nΘ^nB} = ∑_{z^n, ϑ^n} 2^{−n} |z^n⟩⟨z^n| ⊗ |ϑ^n⟩⟨ϑ^n| ⊗
tr_{A^nC}((⊗_i √(L^{ϑ_i}_{z_i})) ρ_{A^nBC} (⊗_i √(L^{ϑ_i}_{z_i})))`. -/
noncomputable def qkdZΘB {n : ℕ} {a b c z : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq z]
    (L : Fin 2 → z → Matrix a a ℂ) (ρ : Matrix (((Fin n → a) × b) × c) (((Fin n → a) × b) × c) ℂ) :
    Matrix ((Fin n → z) × ((Fin n → Fin 2) × b)) ((Fin n → z) × ((Fin n → Fin 2) × b)) ℂ :=
  cqState fun zs => cqState fun ts =>
    ((2 : ℂ) ^ n)⁻¹ • margB (conjA (piKron fun i => TomamichelThesis.MinMax.msqrt (L (ts i) (zs i))) ρ)

/-- **Eq. (7.38)** (p. 121), marginal on `Z^n Θ^n C`, grouped as `Z^n ⊗ (Θ^n ⊗ C)`:
`ρ_{Z^nΘ^nC} = ∑_{z^n, ϑ^n} 2^{−n} |z^n⟩⟨z^n| ⊗ |ϑ^n⟩⟨ϑ^n| ⊗
tr_{A^nB}((⊗_i √(L^{ϑ_i}_{z_i})) ρ_{A^nBC} (⊗_i √(L^{ϑ_i}_{z_i})))`. -/
noncomputable def qkdZΘC {n : ℕ} {a b c z : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq z]
    (L : Fin 2 → z → Matrix a a ℂ) (ρ : Matrix (((Fin n → a) × b) × c) (((Fin n → a) × b) × c) ℂ) :
    Matrix ((Fin n → z) × ((Fin n → Fin 2) × c)) ((Fin n → z) × ((Fin n → Fin 2) × c)) ℂ :=
  cqState fun zs => cqState fun ts =>
    ((2 : ℂ) ^ n)⁻¹ • margC (conjA (piKron fun i => TomamichelThesis.MinMax.msqrt (L (ts i) (zs i))) ρ)

end TomamichelThesis.UCR


