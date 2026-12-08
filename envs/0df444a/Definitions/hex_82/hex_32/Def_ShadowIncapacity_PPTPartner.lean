-- Prove2me | Definitions.hex_82.hex_32.Def_ShadowIncapacity_PPTPartner
-- name    : ShadowIncapacity_PPTPartner
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:39.292257+00:00
-- url     : https://prove2.me/theorems/82326128-e488-505b-864c-e237d885a4f3
-- title:
--   The PPT partner M_H: Bell vectors, shields, Ω_H and the channel of J_H = 4Ω_H
-- statement:
--   $A,B,A',B'$ are qubits.
--   1. Bell vectors on two qubits: $\beta_0=(|00\rangle+|11\rangle)/\sqrt2$, $\beta_1=(|00\rangle-|11\rangle)/\sqrt2$, $\beta_2=(|01\rangle+|10\rangle)/\sqrt2$, $\beta_3=(|01\rangle-|10\rangle)/\sqrt2$ (S138)–(S139).
--   2. Shields on $A'B'$: $\tau_0=\tfrac12(|00\rangle\langle00|+|\beta_2\rangle\langle\beta_2|)$, $\tau_1=\tfrac12(|11\rangle\langle11|+|\beta_3\rangle\langle\beta_3|)$, $\tau_2=|\chi_+\rangle\langle\chi_+|$, $\tau_3=|\chi_-\rangle\langle\chi_-|$, with $\chi_\pm$ as in (S143)–(S144).
--   3. $q_H=2-\sqrt2$ and $\Omega_H=\frac{q_H}2\sum_{j=0,1}|\beta_j\rangle\langle\beta_j|_{AB}\otimes\tau_j+\frac{1-q_H}2\sum_{j=2,3}|\beta_j\rangle\langle\beta_j|_{AB}\otimes\tau_j$ in the order $(AB)(A'B')$ (S146), then regrouped as $AA':BB'$.
--   4. $M_H(X)=\operatorname{Tr}_{AA'}[(X^T\otimes1_{BB'})J_H]$ with $J_H=4\Omega_H$ (S153).
--   5. The ensemble $\rho_x=|x\rangle\langle x|_A\otimes\tfrac12 1_{A'}$, $x\in\{0,1\}$ (S154).
--
--   **Formalization Note** The regrouped $\Omega_H$ has index $((a,a'),(b,b'))$, the input pair first. Entrywise, $M_H(X)_{yy'}=\sum_{x,x'}X_{x'x}(J_H)_{(x',y),(x,y')}$, which is (S153).
-- source:
--   arXiv:2607.24693v3, Eqs. (S138)–(S146), (S153), (S154), pp. S25–S27 (PDF 34–36)

import Mathlib
import Definitions.hex_f9.hex_30.Def_ShadowIncapacity_Basic

/-!
# The PPT partner `M_H`: Bell vectors, shields, `Ω_H` and the channel of `J_H = 4Ω_H`

Zhu and Wang, arXiv:2607.24693v3, Section S6.4, Eqs. (S138)–(S146), (S153) and (S154)
(pp. S25–S27, PDF 34–36).

`A, B, A', B'` are qubits (basis `Fin 2`). A two-qubit system is indexed by `Fin 2 × Fin 2`.
`Ω_H` is first written in the tensor order `(AB)(A'B')` (Eq. (S146)) and then regrouped for the
Choi bipartition `AA' : BB'`: its regrouped matrix is indexed by `((a, a'), (b, b'))`.
-/

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators

noncomputable section

/-- The computational basis vector `|ab⟩` of two qubits. -/
def ket2 (a b : Fin 2) : Fin 2 × Fin 2 → ℂ :=
  fun x => if x = (a, b) then 1 else 0

/-- `1/√2` as a complex number. -/
def invSqrt2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The Bell vectors of Eqs. (S138)–(S139): `β₀ = (|00⟩+|11⟩)/√2`, `β₁ = (|00⟩−|11⟩)/√2`,
`β₂ = (|01⟩+|10⟩)/√2`, `β₃ = (|01⟩−|10⟩)/√2`. -/
def bell : Fin 4 → Fin 2 × Fin 2 → ℂ :=
  ![fun x => invSqrt2 * (ket2 0 0 x + ket2 1 1 x), fun x => invSqrt2 * (ket2 0 0 x - ket2 1 1 x),
    fun x => invSqrt2 * (ket2 0 1 x + ket2 1 0 x), fun x => invSqrt2 * (ket2 0 1 x - ket2 1 0 x)]

/-- `|χ₊⟩ = ½(√(2+√2)|00⟩ + √(2−√2)|11⟩)`, Eq. (S143). -/
def chiPlus : Fin 2 × Fin 2 → ℂ :=
  fun x => (1 / 2 : ℂ) * ((Real.sqrt (2 + Real.sqrt 2) : ℂ) * ket2 0 0 x +
    (Real.sqrt (2 - Real.sqrt 2) : ℂ) * ket2 1 1 x)

/-- `|χ₋⟩ = ½(√(2−√2)|00⟩ − √(2+√2)|11⟩)`, Eq. (S144). -/
def chiMinus : Fin 2 × Fin 2 → ℂ :=
  fun x => (1 / 2 : ℂ) * ((Real.sqrt (2 - Real.sqrt 2) : ℂ) * ket2 0 0 x -
    (Real.sqrt (2 + Real.sqrt 2) : ℂ) * ket2 1 1 x)

/-- The shield states on `A'B'`, Eqs. (S140)–(S142): `τ₀ = (|00⟩⟨00| + |β₂⟩⟨β₂|)/2`,
`τ₁ = (|11⟩⟨11| + |β₃⟩⟨β₃|)/2`, `τ₂ = |χ₊⟩⟨χ₊|`, `τ₃ = |χ₋⟩⟨χ₋|`. -/
def shield : Fin 4 → Op (Fin 2 × Fin 2) :=
  ![(1 / 2 : ℂ) • (ketbra (ket2 0 0) + ketbra (bell 2)),
    (1 / 2 : ℂ) • (ketbra (ket2 1 1) + ketbra (bell 3)),
    ketbra chiPlus, ketbra chiMinus]

/-- `q_H = 2 − √2`, Eq. (S145). -/
def qH : ℝ := 2 - Real.sqrt 2

/-- `Ω_H` in the tensor order `(AB)(A'B')`, Eq. (S146):
`Ω_H = (q_H/2) Σ_{j=0,1} |β_j⟩⟨β_j|_{AB} ⊗ τ_j + ((1 − q_H)/2) Σ_{j=2,3} |β_j⟩⟨β_j|_{AB} ⊗ τ_j`. -/
def OmegaHABAB : Op ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  ((qH / 2 : ℝ) : ℂ) • (ketbra (bell 0) ⊗ₖ shield 0 + ketbra (bell 1) ⊗ₖ shield 1) +
    (((1 - qH) / 2 : ℝ) : ℂ) • (ketbra (bell 2) ⊗ₖ shield 2 + ketbra (bell 3) ⊗ₖ shield 3)

/-- `Ω_H` regrouped for the Choi bipartition `AA' : BB'` (p. S26): index `((a, a'), (b, b'))`. -/
def OmegaH : Op ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  Matrix.of fun x y =>
    OmegaHABAB ((x.1.1, x.2.1), (x.1.2, x.2.2)) ((y.1.1, y.2.1), (y.1.2, y.2.2))

/-- The channel `M_H : AA' → BB'` of Eq. (S153), `M_H(X) = Tr_{AA'}[(Xᵀ ⊗ 1_{BB'}) J_H]` with
`J_H = 4Ω_H`; entrywise `M_H(X)_{y y'} = Σ_{x, x'} X_{x' x} (J_H)_{(x', y), (x, y')}`. -/
def MH : SOp (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  fun X => Matrix.of fun y y' => ∑ x, ∑ x', X x' x * (4 * OmegaH (x', y) (x, y'))

/-- The input ensemble of Eq. (S154): `ρ_x = |x⟩⟨x|_A ⊗ ½ 1_{A'}` (`x ∈ {0, 1}`), on `AA'`. -/
def ensH (x : Fin 2) : Op (Fin 2 × Fin 2) :=
  Matrix.single x x (1 : ℂ) ⊗ₖ ((1 / 2 : ℂ) • (1 : Op (Fin 2)))

end

end ShadowIncapacity


