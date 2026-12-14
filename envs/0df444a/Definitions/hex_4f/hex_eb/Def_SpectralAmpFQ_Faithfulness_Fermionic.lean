-- Prove2me | Definitions.hex_4f.hex_eb.Def_SpectralAmpFQ_Faithfulness_Fermionic
-- name    : SpectralAmpFQ_Faithfulness_Fermionic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-14T22:17:53.925195+00:00
-- url     : https://prove2.me/theorems/4feb6d84-b9a1-521e-8fc8-6688470f1da7
-- title:
--   Antisymmetric (fermionic) states of $\eta$ electrons with spin and the fermionic ground-state energy $E_0$
-- statement:
--   In first quantization the $\eta$ electrons occupy $\eta$ momentum registers, a basis label of the registers is $(p_1,\dots,p_\eta)$ with $p_j\in G$ (the published register space `Reg η n`), and $H=T+V+U$ of Eqs. (4)-(7) acts on these momenta only. Electrons also carry spin, on which $H$ acts as the identity. Fix a number $d$ of internal (spin) states per electron; $d=2$ for electrons.
--
--   - A **label** of the $\eta$ electrons is $x=(x_1,\dots,x_\eta)$ with $x_j=(p_j,s_j)\in G\times\{1,\dots,d\}$.
--   - $H\otimes I_{\mathrm{spin}}$ has matrix elements $\langle y|H\otimes I|x\rangle=\langle p(y)|H|p(x)\rangle$ if the spin labels agree, $s(y)=s(x)$, and $0$ otherwise.
--   - A vector $\psi$ on the labels is **antisymmetric** when $\psi(x\circ\sigma)=\operatorname{sign}(\sigma)\,\psi(x)$ for every permutation $\sigma$ of $\{1,\dots,\eta\}$ and every $x$ (momentum and spin are exchanged together).
--   - The **fermionic energies** are the values $\operatorname{Re}\langle\psi|H\otimes I|\psi\rangle$ for normalized ($\langle\psi|\psi\rangle=1$) antisymmetric $\psi$.
--   - The **fermionic ground-state energy** $E_0$ is the infimum of the fermionic energies.
--
--   **Formalization Note** The infimum is `sInf` in $\mathbb R$. For odd $N^{1/3}=n$ the set is nonempty exactly when $\eta\le d\,n^3=d\,|G|$, and it is then a compact image, so the infimum is a minimum. When the set is empty, `sInf` returns the junk value $0$. The theorem that uses $E_0$ assumes $\eta\le dN$ and proves attainment and the lower-bound property as conclusions. With $d=1$ this is the spin-polarized sector.
-- source:
--   arXiv:2607.15358v1, Section II.A, pp. 3-4; Eqs. (2)-(3), p. 3; p. 16

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

noncomputable section

/-!
# Fermionic states of η electrons with spin, and the fermionic ground-state energy

arXiv:2607.15358v1, Section II.A, pp. 3-4 (first quantization: the η electrons are stored in η
momentum registers; `H = T + V + U` of Eqs. (4)-(7) acts on momenta only), the ground-state
energy `E₀` of Eqs. (2)-(3), p. 3, and the "true ground state electronic energy" of p. 16.

Electrons carry spin, on which `H` acts trivially. A physical state of η electrons is a vector on
the labels `x : Fin η → G × Fin d` (momentum and one of `d` internal states per electron;
`d = 2` for spin-½ electrons) that is antisymmetric under simultaneous exchange of momentum and
spin labels, and its energy is computed with `H ⊗ I_spin`.

* `SpinReg η n d = Fin η → G × Fin d`: basis labels of η electrons with `d` internal states.
* `spinExt d A = A ⊗ I_spin`: `⟨y| A ⊗ I |x⟩ = ⟨mom y| A |mom x⟩` if `spin y = spin x`, else `0`.
* `IsAntisym ψ`: `ψ (x ∘ σ) = sign(σ) ψ(x)` for every permutation `σ` of the η electrons.
* `fermiEnergies d η n Ω ζ R`: the energies `Re ⟨ψ|H ⊗ I|ψ⟩` of normalized antisymmetric `ψ`.
* `fermiGround d η n Ω ζ R = inf` of that set: the fermionic ground-state energy. It is a minimum
  whenever the set is nonempty, i.e. when `η ≤ d·|G| = d·n³` (for odd `n`); the theorems that use
  it assert attainment and the lower-bound property explicitly. (For an empty set `sInf` is `0`.)
-/

namespace SpectralAmpFQ.Faithfulness

open SpectralAmpFQ

/-- Basis labels of η electrons, each with a momentum `p ∈ G` and an internal (spin) state in
`Fin d`. -/
abbrev SpinReg (η n d : ℕ) := Fin η → ↥(gridG n) × Fin d

/-- `A ⊗ I_spin`: an operator on the momentum registers extended trivially to the spin labels. -/
def spinExt {η n : ℕ} (d : ℕ) (A : Matrix (Reg η n) (Reg η n) ℂ) :
    Matrix (SpinReg η n d) (SpinReg η n d) ℂ :=
  Matrix.of fun y x =>
    if (fun i => (y i).2) = (fun i => (x i).2) then A (fun i => (y i).1) (fun i => (x i).1) else 0

/-- `ψ` is antisymmetric under every permutation `σ` of the electrons (momentum and spin labels
exchanged together): `ψ(x ∘ σ) = sign(σ) ψ(x)`. -/
def IsAntisym {η n d : ℕ} (ψ : SpinReg η n d → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin η)) (x : SpinReg η n d), ψ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ψ x

/-- The energies `Re ⟨ψ|H ⊗ I|ψ⟩` of normalized antisymmetric `ψ` (`H = T + V + U`, Eq. (4)). -/
def fermiEnergies {ι : Type*} [Fintype ι] (d η n : ℕ) (Ω : ℝ) (ζ : ι → ℝ)
    (R : ι → Fin 3 → ℝ) : Set ℝ :=
  {E | ∃ ψ : SpinReg η n d → ℂ, IsAntisym ψ ∧ dotProduct (star ψ) ψ = 1 ∧
    (dotProduct (star ψ) ((spinExt d (Ham η n Ω ζ R)).mulVec ψ)).re = E}

/-- The fermionic ground-state energy
`E₀ = inf {Re ⟨ψ|H ⊗ I|ψ⟩ : ψ normalized, antisymmetric}` (`d` internal states per electron). -/
def fermiGround {ι : Type*} [Fintype ι] (d η n : ℕ) (Ω : ℝ) (ζ : ι → ℝ) (R : ι → Fin 3 → ℝ) :
    ℝ :=
  sInf (fermiEnergies d η n Ω ζ R)

end SpectralAmpFQ.Faithfulness


