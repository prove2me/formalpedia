-- Prove2me | Definitions.hex_82.hex_8a.Def_EisertEntQIT_ModifiedREE_TwoQubit
-- name    : EisertEntQIT_ModifiedREE_TwoQubit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:06:38.940963+00:00
-- url     : https://prove2.me/theorems/828a5e00-e787-53d8-926d-13fe9ba3c364
-- title:
--   Bell vectors, Bell diagonal states and the two-qubit classes (ii)–(v) of Proposition 2.5
-- statement:
--   On $\mathcal H=\mathbb C^2\otimes\mathbb C^2$ with product basis $|ij\rangle$ (Alice first):
--
--   * the Bell vectors $|\psi^\pm\rangle=(|01\rangle\pm|10\rangle)/\sqrt2$, $|\phi^\pm\rangle=(|00\rangle\pm|11\rangle)/\sqrt2$ (footnote 7, p. 28);
--   * **Bell diagonal states**: states $\sigma=\sum_k\lambda_k|\beta_k\rangle\langle\beta_k|$ diagonal in the Bell basis;
--   * class (ii) $\lambda|\phi^+\rangle\langle\phi^+|+(1-\lambda)|01\rangle\langle01|$; class (iii) $\lambda|\phi^+\rangle\langle\phi^+|+(1-\lambda)|00\rangle\langle00|$;
--   * class (iv) $\lambda|00\rangle\langle00|+\mu|00\rangle\langle11|+\mu^*|11\rangle\langle00|+(1-\lambda)|11\rangle\langle11|$;
--   * class (v) $a|00\rangle\langle00|+b|00\rangle\langle11|+b^*|11\rangle\langle00|+(1-2a)|01\rangle\langle01|+a|11\rangle\langle11|$.
--
--   The parameter ranges ($\lambda\in[0,1]$, $\lambda(1-\lambda)-|\mu|^2\ge0$, $a\in[0,1/2]$, $a^2-|b|^2\ge0$) are hypotheses of Proposition 2.5, not part of these definitions.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 2.5 and footnote 7, pp. 28–29

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic

/-!
# Two-qubit states of Proposition 2.5

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, Proposition 2.5 and
footnote 7, pp. 28–29 (PDF 38–39). `H = ℂ² ⊗ ℂ²` is indexed by `Fin 2 × Fin 2`, `|ij⟩` the product
basis vector, Alice's index first.
-/

namespace EisertEntQIT.ModifiedREE

open Matrix WildeQIT

/-- The product basis vector `|ij⟩` of `ℂ² ⊗ ℂ²`. -/
def ket2 (i j : Fin 2) : Fin 2 × Fin 2 → ℂ := fun x => if x = (i, j) then 1 else 0

/-- The operator `|v⟩⟨w|`. -/
def ketBra {n : Type} (v w : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec v (star w)

/-- The Bell vectors of footnote 7 (p. 28, PDF 38):
`|ψ±⟩ = (|01⟩ ± |10⟩)/√2`, `|φ±⟩ = (|00⟩ ± |11⟩)/√2`; index `0 ↦ ψ⁺`, `1 ↦ ψ⁻`, `2 ↦ φ⁺`,
`3 ↦ φ⁻`. -/
noncomputable def bellVec : Fin 4 → Fin 2 × Fin 2 → ℂ
  | 0 => ((Real.sqrt 2 : ℂ))⁻¹ • (ket2 0 1 + ket2 1 0)
  | 1 => ((Real.sqrt 2 : ℂ))⁻¹ • (ket2 0 1 - ket2 1 0)
  | 2 => ((Real.sqrt 2 : ℂ))⁻¹ • (ket2 0 0 + ket2 1 1)
  | 3 => ((Real.sqrt 2 : ℂ))⁻¹ • (ket2 0 0 - ket2 1 1)

/-- `|φ⁺⟩ = (|00⟩ + |11⟩)/√2`. -/
noncomputable def phiPlus : Fin 2 × Fin 2 → ℂ := bellVec 2

/-- **Bell diagonal states** (footnote 7, p. 28, PDF 38): states on `ℂ² ⊗ ℂ²` which are diagonal
in the Bell basis, `σ = ∑_k λ_k |β_k⟩⟨β_k|`. -/
def IsBellDiagonal (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  IsDensityOperator σ ∧ ∃ l : Fin 4 → ℝ, σ = ∑ k, (l k : ℂ) • pureState (bellVec k)

/-- Class (ii): `σ = λ|φ⁺⟩⟨φ⁺| + (1 − λ)|01⟩⟨01|`. -/
noncomputable def classII (l : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (l : ℂ) • pureState phiPlus + ((1 - l : ℝ) : ℂ) • pureState (ket2 0 1)

/-- Class (iii): `σ = λ|φ⁺⟩⟨φ⁺| + (1 − λ)|00⟩⟨00|`. -/
noncomputable def classIII (l : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (l : ℂ) • pureState phiPlus + ((1 - l : ℝ) : ℂ) • pureState (ket2 0 0)

/-- Class (iv): `σ = λ|00⟩⟨00| + μ|00⟩⟨11| + μ*|11⟩⟨00| + (1 − λ)|11⟩⟨11|`. -/
noncomputable def classIV (l : ℝ) (μ : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (l : ℂ) • ketBra (ket2 0 0) (ket2 0 0) + μ • ketBra (ket2 0 0) (ket2 1 1) +
    (starRingEnd ℂ μ) • ketBra (ket2 1 1) (ket2 0 0) +
      ((1 - l : ℝ) : ℂ) • ketBra (ket2 1 1) (ket2 1 1)

/-- Class (v): `σ = a|00⟩⟨00| + b|00⟩⟨11| + b*|11⟩⟨00| + (1 − 2a)|01⟩⟨01| + a|11⟩⟨11|`. -/
noncomputable def classV (a : ℝ) (b : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (a : ℂ) • ketBra (ket2 0 0) (ket2 0 0) + b • ketBra (ket2 0 0) (ket2 1 1) +
    (starRingEnd ℂ b) • ketBra (ket2 1 1) (ket2 0 0) +
      ((1 - 2 * a : ℝ) : ℂ) • ketBra (ket2 0 1) (ket2 0 1) +
        (a : ℂ) • ketBra (ket2 1 1) (ket2 1 1)

end EisertEntQIT.ModifiedREE


