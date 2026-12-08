-- Prove2me | Definitions.hex_0f.hex_3f.Def_ModiDiscord_Examples
-- name    : ModiDiscord_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:21:36.327517+00:00
-- url     : https://prove2.me/theorems/0f3f1d69-5d9f-5502-a044-08eb63e3ebd7
-- title:
--   Two-qubit examples: Werner state $\rho_W$, the state of Eq. (48), the state $\mu|0+\rangle\langle0+|+(1-\mu)|11\rangle\langle11|$ of Sec. IV.C.1, $h(x)=-x\log_2x$
-- statement:
--   Qubits are indexed by $\{0,1\}$, two qubits by pairs ($A$ first).
--
--   * $h(x)=-x\log_2x$ ($h(0)=0$), $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$.
--   * **Werner state** $\rho_W=\frac{1-q}4\mathbb 1+q|\Psi^-\rangle\langle\Psi^-|$, $|\Psi^-\rangle=(|01\rangle-|10\rangle)/\sqrt2$.
--   * **The state of Eq. (48)** $\rho_{AB}=\frac14(|00\rangle\langle00|+|11\rangle\langle11|+2|+\rangle\langle+|\otimes\frac{\mathbb 1}2)$.
--   * **The state of Sec. IV.C.1** $\rho_{AB}=\mu|0+\rangle\langle0+|+(1-\mu)|11\rangle\langle11|$.
--
--   **Formalization Note** Explicit matrices; the domains of $q$ and $\mu$ are hypotheses of the theorems.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. II.J.1, p. 15; Sec. IV.C.1, p. 27

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord
import Definitions.hex_3e.hex_57.Def_MadhokDiscord_StateClasses

open scoped ComplexConjugate Kronecker Matrix

namespace ModiDiscord

/-!
# Two-qubit examples: the Werner state, the state of Eq. (48), the state of Eq. (77)

Modi et al., arXiv:1112.6238v3, Sec. II.J.1, p. 15, and Sec. IV.C.1, p. 27. Qubits are indexed by
`Fin 2` (`|0⟩, |1⟩`), two qubits by `Fin 2 × Fin 2` (`(i, j) ↦ |ij⟩`, `A` first).
-/

/-- `h(x) = −x log₂ x` (p. 15; `h 0 = 0`). -/
noncomputable def hlog (x : ℝ) : ℝ := -(x * Real.logb 2 x)

/-- The computational basis vector `|i⟩` of a qubit. -/
def qket (i : Fin 2) : Fin 2 → ℂ := fun j => if j = i then 1 else 0

/-- `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
noncomputable def plusKet : Fin 2 → ℂ := fun _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- The product vector `|v⟩|w⟩` of two qubits. -/
def prodKet (v w : Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ := fun p => v p.1 * w p.2

/-- **Werner state** `ρ_W = (1 − q)/4 · 𝟙 + q |Ψ⁻⟩⟨Ψ⁻|`, `|Ψ⁻⟩ = (|01⟩ − |10⟩)/√2` (p. 15; `Ψ⁻` is
the published `MadhokDiscord.bellVec 3`). -/
noncomputable def wernerState (q : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (((1 - q) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
    (q : ℂ) • Matrix.vecMulVec (MadhokDiscord.bellVec 3) (star (MadhokDiscord.bellVec 3))

/-- **The state of Eq. (48)** (p. 15): `ρ_AB = ¼ (|00⟩⟨00| + |11⟩⟨11| + 2 |+⟩⟨+| ⊗ 𝟙/2)`. -/
noncomputable def eq48State : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • (Matrix.vecMulVec (prodKet (qket 0) (qket 0)) (star (prodKet (qket 0) (qket 0))) +
    Matrix.vecMulVec (prodKet (qket 1) (qket 1)) (star (prodKet (qket 1) (qket 1))) +
    (2 : ℂ) • (Matrix.vecMulVec plusKet (star plusKet) ⊗ₖ
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))))

/-- **The state of Sec. IV.C.1** (p. 27): `ρ_AB = μ |0+⟩⟨0+| + (1 − μ) |11⟩⟨11|`. -/
noncomputable def eq77State (μ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (μ : ℂ) • Matrix.vecMulVec (prodKet (qket 0) plusKet) (star (prodKet (qket 0) plusKet)) +
    ((1 - μ : ℝ) : ℂ) •
      Matrix.vecMulVec (prodKet (qket 1) (qket 1)) (star (prodKet (qket 1) (qket 1)))

example : hlog 0 = 0 := by simp [hlog]

end ModiDiscord


