-- Prove2me | Definitions.hex_27.hex_ed.Def_ModiDiscord_DQC1
-- name    : ModiDiscord_DQC1
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:23:46.614178+00:00
-- url     : https://prove2.me/theorems/27edc60c-8ce7-5fbf-ad08-c1caf4355fb7
-- title:
--   The DQC1 circuit: control state $\frac{1-\alpha}2\mathbb 1+\alpha|0\rangle\langle0|$, Hadamard, controlled-$U$, output $\Omega_f$, Pauli $\sigma_x,\sigma_y$
-- statement:
--   The control qubit $C$ is indexed by $\{0,1\}$, the $n$ target qubits $T$ by $\{0,1\}^n$, and $C\otimes T$ by pairs ($C$ first).
--
--   * Control state $\rho=\frac{1-\alpha}2\mathbb 1+\alpha|0\rangle\langle0|$; Hadamard $H$; controlled unitary $|0\rangle\langle0|\otimes\mathbb 1+|1\rangle\langle1|\otimes U$ ($U$ applied when $C$ is $|1\rangle$, Fig. 9).
--   * **DQC1 output** $\Omega_f=CU\,(H\otimes\mathbb 1)(\rho\otimes\mathbb 1/2^n)(H\otimes\mathbb 1)^\dagger\,CU^\dagger$.
--   * Pauli matrices $\sigma_x$, $\sigma_y$.
--
--   **Formalization Note** Explicit matrices; no optimisation.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. VI.B, Fig. 9, pp. 37-38

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord

open scoped ComplexConjugate Kronecker Matrix

namespace ModiDiscord

/-!
# The DQC1 circuit

Modi et al., arXiv:1112.6238v3, Sec. VI.B, Fig. 9, Eqs. (112)-(115), pp. 37-38. The control
qubit `C` is indexed by `Fin 2`, the `n` target qubits `T` by `Fin n → Fin 2`, and `C ⊗ T` by
`Fin 2 × (Fin n → Fin 2)` (`C` first).
-/

/-- The control state `ρ = (1 − α)/2 · 𝟙 + α |0⟩⟨0|` (p. 37). -/
noncomputable def controlState (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 - α) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (α : ℂ) • Matrix.single 0 0 1

/-- The Hadamard gate `H = (1/√2) [[1, 1], [1, −1]]`. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, 1; 1, -1]

/-- The controlled unitary `|0⟩⟨0| ⊗ 𝟙 + |1⟩⟨1| ⊗ U` (`U` applied when `C` is `|1⟩`, Fig. 9). -/
def controlledU {n : ℕ} (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then
    (if p.1 = 0 then (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) p.2 q.2 else U p.2 q.2)
    else 0

/-- **DQC1 output** `Ω_f = CU (H ⊗ 𝟙)(ρ ⊗ 𝟙/2ⁿ)(H ⊗ 𝟙)† CU†` (p. 37, Fig. 9). -/
noncomputable def dqc1Output {n : ℕ} (α : ℝ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) ℂ :=
  controlledU U * (hadamard ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) *
    (controlState α ⊗ₖ (((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ))) *
    (hadamard ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ))ᴴ * (controlledU U)ᴴ

/-- Pauli `σ_x`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `σ_y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

end ModiDiscord


