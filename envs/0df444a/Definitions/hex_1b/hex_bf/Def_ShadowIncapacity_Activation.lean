-- Prove2me | Definitions.hex_1b.hex_bf.Def_ShadowIncapacity_Activation
-- name    : ShadowIncapacity_Activation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:22.29249+00:00
-- url     : https://prove2.me/theorems/1bbfb7df-0ab2-5d98-88ab-e2f4d180be9b
-- title:
--   Qubit restriction C of Λ, single-excitation code, dephased erasure T⁽ᵈ⁾_{q,η}, amplitude damping A_γ and the qubit half-erasure E_{2,1/2}
-- statement:
--   1. $|g\rangle=(|0\rangle+i|1\rangle)/\sqrt2$, $|k\rangle=\overline{|g\rangle}=(|0\rangle-i|1\rangle)/\sqrt2$ (S105). $V|0\rangle=|g\rangle$, $V|1\rangle=|2\rangle$ (S106). $R$ has Kraus operators $R_0=|0\rangle\langle2|-|1\rangle\langle k|$ and $R_1=|0\rangle\langle g|$ (S107). $C:=R\circ\Lambda\circ V$ with $V(X)=VXV^\dagger$ (S109).
--   2. $W_d|j\rangle=|e_j\rangle$, the basis vector of $(\mathbb C^2)^{\otimes d}$ with a single $1$ at position $j$, and $|vac\rangle=|0\rangle^{\otimes d}$ (S116). The embedding of $\mathbb C^d\oplus\mathbb C|e\rangle$ sends $|j\rangle\mapsto|e_j\rangle$ and $|e\rangle\mapsto|vac\rangle$.
--   3. $T^{(d)}_{q,\eta}(\rho)=qZ_\eta(\rho)\oplus(1-q)\operatorname{Tr}(\rho)|e\rangle\langle e|$ with $Z_\eta=\eta\,\mathrm{id}+(1-\eta)\Delta$ and $\Delta(\rho)=\sum_j|j\rangle\langle j|\rho|j\rangle\langle j|$ (S118)–(S119).
--   4. Amplitude damping $A_\gamma$ (S59); its standard isometry $V|0\rangle=|0\rangle_B|0\rangle_E$, $V|1\rangle=\sqrt{1-\gamma}|1\rangle_B|0\rangle_E+\sqrt\gamma|0\rangle_B|1\rangle_E$; the explicit inverse of $A_{1-\gamma}$, $[[y_{00},y_{01}],[y_{10},y_{11}]]\mapsto[[y_{00}-\tfrac{1-\gamma}{\gamma}y_{11},y_{01}/\sqrt\gamma],[y_{10}/\sqrt\gamma,y_{11}/\gamma]]$; the reconstruction $J^\dagger=A_\gamma\circ(A^c_\gamma)^{-1}$ of Remark S10; and $J$, its Hilbert–Schmidt adjoint.
--   5. $E_{2,1/2}(X)=\tfrac12X\oplus\tfrac12\operatorname{Tr}(X)|e\rangle\langle e|$ on $\mathbb C^2\oplus\mathbb C|e\rangle$ (S164).
--
--   **Formalization Note** Positions in $(\mathbb C^2)^{\otimes d}$ are indexed by `Fin d`: position $j$ is the paper's $j+1$. $\mathbb C^d\oplus\mathbb C|e\rangle$ is indexed by `Option (Fin d)`, with `none` the flag $|e\rangle$. Remark S10 writes "$(A^c_\gamma)^{-1}$" without a formula; the explicit inverse is stated, and Remark S10 claims it is a two-sided inverse.
-- source:
--   arXiv:2607.24693v3, Eqs. (S105)–(S109), p. S21 (PDF 30); Eqs. (S116), (S118)–(S119), p. S22 (PDF 31); Eq. (S59), p. S13; Eq. (S164), p. S28

import Mathlib
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

/-!
# Qubit restriction `C` of `Λ`, single-excitation code, dephased erasure `T^{(d)}_{q,η}`,
# amplitude damping `A_γ` and the qubit half-erasure channel `E_{2,1/2}`

Zhu and Wang, arXiv:2607.24693v3: Eqs. (S105)–(S109) (p. S21, PDF 30); Eqs. (S116),
(S118)–(S119) (p. S22, PDF 31); Eq. (S59) (p. S13, PDF 22); Eq. (S164) (p. S28, PDF 37).
-/

namespace ShadowIncapacity

open Matrix Complex
open scoped ComplexOrder Kronecker BigOperators

noncomputable section

/-- `|g⟩ = (|0⟩ + i|1⟩)/√2`, Eq. (S105). -/
def gvec : Fin 3 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℝ), Complex.I * ((Real.sqrt 2)⁻¹ : ℝ), 0]

/-- `|k⟩ = conj |g⟩ = (|0⟩ − i|1⟩)/√2`, Eq. (S105). -/
def kvec : Fin 3 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℝ), -(Complex.I * ((Real.sqrt 2)⁻¹ : ℝ)), 0]

/-- The qubit-to-qutrit isometry of Eq. (S106): `V|0⟩ = |g⟩`, `V|1⟩ = |2⟩`. -/
def encV : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j => if j = 0 then gvec i else if i = 2 then 1 else 0

/-- The decoder Kraus operator `R₀ = |0⟩⟨2| − |1⟩⟨k|`, Eq. (S107). -/
def decR0 : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of fun i j => (if i = 0 ∧ j = 2 then 1 else 0) - (if i = 1 then star (kvec j) else 0)

/-- The decoder Kraus operator `R₁ = |0⟩⟨g|`, Eq. (S107). -/
def decR1 : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = 0 then star (gvec j) else 0

/-- The qutrit-to-qubit decoding channel `R(X) = R₀XR₀† + R₁XR₁†`, Eq. (S107). -/
def decR : SOp (Fin 3) (Fin 2) :=
  fun X => decR0 * X * decR0ᴴ + decR1 * X * decR1ᴴ

/-- The qubit channel `C := R ∘ Λ ∘ V` with `V(X) = VXV†`, Eq. (S109). -/
def Cq : SOp (Fin 2) (Fin 2) :=
  fun X => decR (Λ (encV * X * encVᴴ))

/-- The basis vector `|e_j⟩ = |0⟩^{⊗(j−1)}|1⟩|0⟩^{⊗(d−j)}` of `(C²)^{⊗d}`, Eq. (S116), with the
`d` qubits indexed by `Fin d` (position `j ∈ Fin d` is the paper's `j + 1`). -/
def excit (d : ℕ) (j : Fin d) : Fin d → Fin 2 :=
  fun i => if i = j then 1 else 0

/-- The single-excitation isometry `W_d|j⟩ = |e_j⟩`, Eq. (S116). -/
def Wd (d : ℕ) : Matrix (Fin d → Fin 2) (Fin d) ℂ :=
  Matrix.of fun x j => if x = excit d j then 1 else 0

/-- The embedding of `C^d ⊕ C|e⟩` (basis `Option (Fin d)`, `none` the erasure flag `|e⟩`) into
`(C²)^{⊗d}`: `|j⟩ ↦ |e_j⟩`, `|e⟩ ↦ |vac⟩ = |0⟩^{⊗d}` (the identification of Prop. S19). -/
def flagEmb (d : ℕ) : Matrix (Fin d → Fin 2) (Option (Fin d)) ℂ :=
  Matrix.of fun x o => Option.elim o (if x = (fun _ => 0) then 1 else 0) (fun j => Wd d x j)

/-- The flagged dephased-erasure channel of Eqs. (S118)–(S119):
`T^{(d)}_{q,η}(ρ) = q Z_η(ρ) ⊕ (1 − q) Tr(ρ) |e⟩⟨e|` on `C^d ⊕ C|e⟩`, with
`Z_η = η id + (1 − η) Δ` and `Δ(ρ) = Σ_j |j⟩⟨j| ρ |j⟩⟨j|`. -/
def dephErasure (d : ℕ) (q η : ℝ) : SOp (Fin d) (Option (Fin d)) :=
  fun ρ => Matrix.of fun o o' =>
    match o, o' with
    | some i, some j => (q : ℂ) * ((η : ℂ) * ρ i j + ((1 - η : ℝ) : ℂ) * (if i = j then ρ i j else 0))
    | none, none => ((1 - q : ℝ) : ℂ) * ρ.trace
    | _, _ => 0

/-- The qubit amplitude-damping channel of Eq. (S59):
`A_γ [[x₀₀, x₀₁], [x₁₀, x₁₁]] = [[x₀₀ + γx₁₁, √(1−γ) x₀₁], [√(1−γ) x₁₀, (1−γ)x₁₁]]`. -/
def ampDamp (γ : ℝ) : SOp (Fin 2) (Fin 2) :=
  fun X => !![X 0 0 + (γ : ℂ) * X 1 1, (Real.sqrt (1 - γ) : ℂ) * X 0 1;
    (Real.sqrt (1 - γ) : ℂ) * X 1 0, ((1 - γ : ℝ) : ℂ) * X 1 1]

/-- The standard isometry of `A_γ` (Remark S10): `V|0⟩ = |0⟩_B|0⟩_E`,
`V|1⟩ = √(1−γ)|1⟩_B|0⟩_E + √γ|0⟩_B|1⟩_E`, as a matrix `(B × E) × A`. -/
def ampDampIso (γ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun x a =>
    if a = 0 then (if x = (0, 0) then 1 else 0)
    else if x = (1, 0) then (Real.sqrt (1 - γ) : ℂ) else if x = (0, 1) then (Real.sqrt γ : ℂ) else 0

/-- The inverse of `A_{1−γ}` as a linear map (for `0 < γ`):
`[[y₀₀, y₀₁], [y₁₀, y₁₁]] ↦ [[y₀₀ − ((1−γ)/γ) y₁₁, y₀₁/√γ], [y₁₀/√γ, y₁₁/γ]]`. -/
def ampDampCompInv (γ : ℝ) : SOp (Fin 2) (Fin 2) :=
  fun Y => !![Y 0 0 - (((1 - γ) / γ : ℝ) : ℂ) * Y 1 1, Y 0 1 / (Real.sqrt γ : ℂ);
    Y 1 0 / (Real.sqrt γ : ℂ), Y 1 1 / (γ : ℂ)]

/-- The reconstruction `J† := A_γ ∘ (A^c_γ)^{-1}` of Remark S10 (with `A^c_γ = A_{1−γ}`). -/
def ampDampJdag (γ : ℝ) : SOp (Fin 2) (Fin 2) :=
  fun Y => ampDamp γ (ampDampCompInv γ Y)

/-- The map `J` of Remark S10: the Hilbert–Schmidt adjoint of `J† = A_γ ∘ (A^c_γ)^{-1}`. -/
def ampDampJ (γ : ℝ) : SOp (Fin 2) (Fin 2) :=
  hsAdj (ampDampJdag γ)

/-- The qubit half-erasure channel of Eq. (S164): `E_{2,1/2}(X) = X/2 ⊕ Tr(X)|e⟩⟨e|/2` on
`C² ⊕ C|e⟩` (basis `Option (Fin 2)`, `none` the flag `|e⟩`). -/
def erasureHalf : SOp (Fin 2) (Option (Fin 2)) :=
  fun X => Matrix.of fun o o' =>
    match o, o' with
    | some i, some j => X i j / 2
    | none, none => X.trace / 2
    | _, _ => 0

end

end ShadowIncapacity


