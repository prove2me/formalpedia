-- Prove2me | Definitions.hex_76.hex_51.Def_RedundancyFreeHam_Gadget
-- name    : RedundancyFreeHam_Gadget
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:38.760772+00:00
-- url     : https://prove2.me/theorems/76515966-b217-5ae1-86fd-13f35d4f8fa2
-- title:
--   The three-qubit block $h$, the code $|0_L\rangle,|1_L\rangle$ and the compressed couplings $M^X_\mu$, $M^Z_\mu$
-- statement:
--   On qubits $a,b,c$ let $O_a=(X_a+Y_a+Z_a)/\sqrt3$, $O_b=(X_b+Z_b)/\sqrt2$ (Eq. (85)) and
--
--   $$h=-X_c-Z_c(X_a+Y_a+Z_a)-Z_c(X_b+Z_b)\qquad(87).$$
--
--   $|a\pm\rangle,|b\pm\rangle$ are unit eigenvectors of $O_a,O_b$ with eigenvalues $\pm1$, and $|c\pm\rangle$ are the unit ground states of $-X_c\mp(\sqrt3+\sqrt2)Z_c$ with $\langle c+|c-\rangle>0$. With $R=\sqrt{6+2\sqrt6}$, $r=\sqrt{6-2\sqrt6}$ and $\chi=1/R$ (Eq. (88)), the code states are $|0_L\rangle=|a+\rangle|b+\rangle|c+\rangle$, $|1_L\rangle=|a-\rangle|b-\rangle|c-\rangle$ (Eq. (89)), $P$ projects onto their span, and
--
--   $$M^X_\mu=P(\sigma^\mu_aX_b)P|_{\operatorname{im}P},\qquad M^Z_\mu=P(\sigma^\mu_aZ_b)P|_{\operatorname{im}P}\qquad(90),$$
--
--   written in the basis $(|0_L\rangle,|1_L\rangle)$, in which the encoded Paulis are the usual matrices.
--
--   **Formalization Note** A basis choice is any family of vectors satisfying these conditions; the phases are otherwise free and are the same in every block.
-- source:
--   Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Section VIII B, Eqs. (85)-(90), p. 27

import Mathlib
import Definitions.hex_04.hex_8e.Def_RedundancyFreeHam_Basic

open Matrix
open scoped Kronecker ComplexOrder

namespace RedundancyFreeHam

/-!
# The three-qubit block `h` and its compressed couplings (Lemma 8)

arXiv:2610.03697v1, Section VIII B, Eqs. (85)–(90), p. 27.

* Qubits `a, b, c` (basis `((a, b), c)`). `O_a = (X_a + Y_a + Z_a)/√3`, `O_b = (X_b + Z_b)/√2`
  (Eq. (85)); `h = −X_c − Z_c(X_a + Y_a + Z_a) − Z_c(X_b + Z_b)` (Eq. (87)).
* `|a±⟩`, `|b±⟩` are unit eigenvectors of `O_a`, `O_b` with eigenvalue `±1`; `|c±⟩` are unit ground
  states of `−X_c ∓ (√3 + √2) Z_c` (energy `−R`) with positive overlap `⟨c+|c−⟩ > 0`.
  `R = √(6 + 2√6)`, `r = √(6 − 2√6)`, `χ = 1/R` (Eq. (88)). The statement holds for every such
  choice of eigenvector phases, the same choice in every block.
* Code states `|0_L⟩ = |a+⟩|b+⟩|c+⟩`, `|1_L⟩ = |a−⟩|b−⟩|c−⟩` (Eq. (89)), `P` the projector onto
  their span, and the compressed couplings `M^X_µ = P(σ^µ_a X_b)P|_{im P}`,
  `M^Z_µ = P(σ^µ_a Z_b)P|_{im P}` written as 2 × 2 matrices in the basis `(|0_L⟩, |1_L⟩)`
  (Eq. (90)); `µ = 0, 1, 2` stands for `x, y, z`. The encoded Paulis are
  `X̄ = |0_L⟩⟨1_L| + |1_L⟩⟨0_L|` and `Ȳ`, i.e. the usual Pauli matrices in that basis.
-/

/-- Basis of the three-qubit block: `((a, b), c)`. -/
abbrev Block3 := (Fin 2 × Fin 2) × Fin 2

/-- `R = √(6 + 2√6)`. -/
noncomputable def gadgetR : ℝ := Real.sqrt (6 + 2 * Real.sqrt 6)

/-- `r = √(6 − 2√6)`. -/
noncomputable def gadgetr : ℝ := Real.sqrt (6 - 2 * Real.sqrt 6)

/-- `χ = 1/R`. -/
noncomputable def gadgetChi : ℝ := 1 / gadgetR

/-- `O_a = (X + Y + Z)/√3`. -/
noncomputable def gadgetOa : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ • (pauli1 1 + pauli1 2 + pauli1 3)

/-- `O_b = (X + Z)/√2`. -/
noncomputable def gadgetOb : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (pauli1 1 + pauli1 3)

/-- The block Hamiltonian `h = −X_c − Z_c(X_a + Y_a + Z_a) − Z_c(X_b + Z_b)` (Eq. (87)). -/
def gadgetH : Matrix Block3 Block3 ℂ :=
  -(((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ pauli1 1)
    - (((pauli1 1 + pauli1 2 + pauli1 3) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ pauli1 3)
    - (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (pauli1 1 + pauli1 3)) ⊗ₖ pauli1 3)

/-- A choice of the single-qubit states `|a±⟩, |b±⟩, |c±⟩`. -/
structure GadgetBasis where
  aP : Fin 2 → ℂ
  aM : Fin 2 → ℂ
  bP : Fin 2 → ℂ
  bM : Fin 2 → ℂ
  cP : Fin 2 → ℂ
  cM : Fin 2 → ℂ

/-- The basis choice of Eqs. (85)–(88): unit eigenvectors of `O_a`, `O_b` with eigenvalues `±1`,
unit ground states of `−X ∓ (√3 + √2) Z` (eigenvalue `−R`), and `⟨c+|c−⟩ > 0`. -/
def GadgetBasis.Valid (B : GadgetBasis) : Prop :=
  star B.aP ⬝ᵥ B.aP = 1 ∧ star B.aM ⬝ᵥ B.aM = 1 ∧ star B.bP ⬝ᵥ B.bP = 1 ∧
  star B.bM ⬝ᵥ B.bM = 1 ∧ star B.cP ⬝ᵥ B.cP = 1 ∧ star B.cM ⬝ᵥ B.cM = 1 ∧
  gadgetOa *ᵥ B.aP = B.aP ∧ gadgetOa *ᵥ B.aM = -B.aM ∧
  gadgetOb *ᵥ B.bP = B.bP ∧ gadgetOb *ᵥ B.bM = -B.bM ∧
  (-pauli1 1 - ((Real.sqrt 3 + Real.sqrt 2 : ℝ) : ℂ) • pauli1 3) *ᵥ B.cP =
    (-(gadgetR : ℂ)) • B.cP ∧
  (-pauli1 1 + ((Real.sqrt 3 + Real.sqrt 2 : ℝ) : ℂ) • pauli1 3) *ᵥ B.cM =
    (-(gadgetR : ℂ)) • B.cM ∧
  0 < star B.cP ⬝ᵥ B.cM

/-- Code states `|0_L⟩ = |a+ b+ c+⟩`, `|1_L⟩ = |a− b− c−⟩` (Eq. (89)). -/
def GadgetBasis.code (B : GadgetBasis) : Fin 2 → Block3 → ℂ
  | 0 => fun x => B.aP x.1.1 * B.bP x.1.2 * B.cP x.2
  | 1 => fun x => B.aM x.1.1 * B.bM x.1.2 * B.cM x.2

/-- The code projector `P = |0_L⟩⟨0_L| + |1_L⟩⟨1_L|`. -/
def GadgetBasis.codeProj (B : GadgetBasis) : Matrix Block3 Block3 ℂ :=
  proj (B.code 0) + proj (B.code 1)

/-- Compression `P M P|_{im P}` written in the basis `(|0_L⟩, |1_L⟩)`. -/
def GadgetBasis.compress (B : GadgetBasis) (M : Matrix Block3 Block3 ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun s t => star (B.code s) ⬝ᵥ (M *ᵥ B.code t)

/-- `M^X_µ = P(σ^µ_a X_b)P|_{im P}` (Eq. (90)); `µ = 0, 1, 2` for `x, y, z`. -/
def GadgetBasis.MX (B : GadgetBasis) (mu : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  B.compress ((pauli1 mu.succ ⊗ₖ pauli1 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- `M^Z_µ = P(σ^µ_a Z_b)P|_{im P}` (Eq. (90)). -/
def GadgetBasis.MZ (B : GadgetBasis) (mu : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  B.compress ((pauli1 mu.succ ⊗ₖ pauli1 3) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

end RedundancyFreeHam


