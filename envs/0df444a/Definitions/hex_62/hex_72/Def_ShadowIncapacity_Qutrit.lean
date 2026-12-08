-- Prove2me | Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit
-- name    : ShadowIncapacity_Qutrit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:39.171315+00:00
-- url     : https://prove2.me/theorems/6272ed36-8560-5b3a-905a-37af6b8b1ab2
-- title:
--   The qutrit channel Λ, its complement Λᶜ, the shadow map J, the defect Kraus operators G_μ and the Choi state ω^Λ
-- statement:
--   $H_A\simeq H_B\simeq\mathbb C^3$ (indices $0,1,2$), $H_E\simeq\mathbb C^4$.
--   1. $\Lambda(X)=\tfrac12X+\tfrac14(\operatorname{Tr}(X)1-X^T)$ (Eqs. (6), (S61)).
--   2. $(A_\mu)_{jk}=\epsilon_{\mu jk}$ (Levi-Civita, $\epsilon_{012}=1$) (S64); Kraus operators $K_0=1/\sqrt2$, $K_{\mu+1}=A_\mu/2$ (S67); the complement $\langle a|\Lambda^c(X)|b\rangle=\operatorname{Tr}(K_aXK_b^\dagger)$, $0\le a,b\le3$ (S68); and the isometry $V=\sum_aK_a\otimes|a\rangle_E$.
--   3. $a(Y)=(Y_{12}-Y_{21},Y_{20}-Y_{02},Y_{01}-Y_{10})^T$ (S69) and
--   $J(Y)=\frac13\begin{pmatrix}\operatorname{Tr}Y&\sqrt2\,a(Y)^T\\-\sqrt2\,a(Y)&2\operatorname{Tr}(Y)1-Y-2Y^T\end{pmatrix}$ (S73).
--   4. $G_\mu:H_A\to H_B\otimes H_{B'}$, $G_\mu|i\rangle=|i\rangle|\mu\rangle+\tfrac12|\mu\rangle|i\rangle-\tfrac12\delta_{\mu i}\sum_j|j\rangle|j\rangle$ (S80), with matrix elements (S98).
--   5. $\omega^\Lambda_{AB}=(\mathrm{id}_A\otimes\Lambda_{A'\to B})(\Phi_{AA'})$ (S91) and $P^-=(1-F)/2$ (S90).
--
--   **Formalization Note** In $J(Y)$ and $\Lambda^c(X)$ the first row and column carry the index $0\in\{0,1,2,3\}$ and the $3\times3$ block carries $1,2,3$ (the index $\mu+1$ ↔ $K_{\mu+1}$). The explicit block form (S70) of $\Lambda^c$ follows from (S68) and is not repeated here.
-- source:
--   arXiv:2607.24693v3, Eq. (6), p. 4; Eqs. (S61), (S64)–(S69), pp. S13–S14 (PDF 22–23); Eq. (S73), p. S15; Eq. (S80), p. S16; Eqs. (S89)–(S91), pp. S17–S18

import Mathlib
import Definitions.hex_f9.hex_30.Def_ShadowIncapacity_Basic

/-!
# The qutrit channel `Λ`, its complement `Λ^c`, the shadow map `J`, the defect Kraus operators
# `G_μ` and the normalized Choi state `ω^Λ`

Zhu and Wang, arXiv:2607.24693v3: Eq. (6) (p. 4); Eqs. (S61), (S64)–(S70) (pp. S13–S14,
PDF 22–23); Eq. (S73) (p. S15, PDF 24); Eq. (S80) (p. S16, PDF 25); Eqs. (S89)–(S91)
(pp. S17–S18, PDF 26–27).

`H_A ≃ H_B ≃ C³` with basis `Fin 3` (indices `0, 1, 2` as in the paper); `H_E ≃ C⁴` with basis
`Fin 4`, where `|0⟩_E` carries the Kraus operator `K₀` and `|μ + 1⟩_E` carries `K_{μ+1}`.
-/

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators

noncomputable section

/-- The Levi-Civita symbol `ε_{μjk}` on `{0, 1, 2}` with `ε₀₁₂ = 1`. -/
def levi (μ j k : Fin 3) : ℂ :=
  if (μ, j, k) = (0, 1, 2) ∨ (μ, j, k) = (1, 2, 0) ∨ (μ, j, k) = (2, 0, 1) then 1
  else if (μ, j, k) = (0, 2, 1) ∨ (μ, j, k) = (2, 1, 0) ∨ (μ, j, k) = (1, 0, 2) then -1
  else 0

/-- The real skew-symmetric operators `(A_μ)_{jk} = ε_{μjk}`, Eq. (S64). -/
def epsOp (μ : Fin 3) : Op (Fin 3) :=
  Matrix.of fun j k => levi μ j k

/-- The qutrit channel, Eqs. (6) and (S61) (the `x = 1/2` noisy Werner–Holevo channel):
`Λ(X) = X/2 + (Tr(X) 1 − Xᵀ)/4`. -/
def Λ : SOp (Fin 3) (Fin 3) :=
  fun X => (1 / 2 : ℂ) • X + (1 / 4 : ℂ) • (X.trace • (1 : Op (Fin 3)) - Xᵀ)

/-- The Kraus operators of Eq. (S67): `K₀ = 1/√2`, `K_{μ+1} = A_μ/2` (`μ = 0, 1, 2`). -/
def krausΛ : Fin 4 → Op (Fin 3) :=
  Fin.cons ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Op (Fin 3))) (fun μ => (1 / 2 : ℂ) • epsOp μ)

/-- The complementary channel of Eq. (S68): `⟨a|Λ^c(X)|b⟩ = Tr(K_a X K_b†)`, `0 ≤ a, b ≤ 3`. -/
def Λc : SOp (Fin 3) (Fin 4) :=
  fun X => Matrix.of fun a b => (krausΛ a * X * (krausΛ b)ᴴ).trace

/-- The isometric extension `V = Σ_a K_a ⊗ |a⟩_E : H_A → H_B ⊗ H_E` of `Λ` defined by the Kraus
operators (S67); `Λ = Tr_E V·V†` and `Λ^c = Tr_B V·V†` (Eq. (S68)). -/
def isoΛ : Matrix (Fin 3 × Fin 4) (Fin 3) ℂ :=
  Matrix.of fun x i => krausΛ x.2 x.1 i

/-- The vector `a(Y) = (Y₁₂ − Y₂₁, Y₂₀ − Y₀₂, Y₀₁ − Y₁₀)ᵀ` of Eq. (S69). -/
def avec (Y : Op (Fin 3)) : Fin 3 → ℂ :=
  ![Y 1 2 - Y 2 1, Y 2 0 - Y 0 2, Y 0 1 - Y 1 0]

/-- The `4 × 4` block matrix `[[α, uᵀ], [v, C]]` (first row and column indexed by `0 ∈ Fin 4`,
the `3 × 3` block by `1, 2, 3`). -/
def block4 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : Op (Fin 4) :=
  Matrix.of fun i j =>
    (Fin.cons (Fin.cons α u : Fin 4 → ℂ) (fun i' => (Fin.cons (v i') (Cm i') : Fin 4 → ℂ)) :
      Fin 4 → Fin 4 → ℂ) i j

/-- The shadow map of Eqs. (7), (S73):
`J(Y) = (1/3) [[Tr Y, √2 a(Y)ᵀ], [−√2 a(Y), 2 Tr(Y) 1 − Y − 2Yᵀ]]`. -/
def Jsh : SOp (Fin 3) (Fin 4) :=
  fun Y => (1 / 3 : ℂ) •
    block4 Y.trace (fun μ => (Real.sqrt 2 : ℂ) * avec Y μ) (fun μ => -((Real.sqrt 2 : ℂ) * avec Y μ))
      ((2 * Y.trace) • (1 : Op (Fin 3)) - Y - 2 • Yᵀ)

/-- The defect Kraus operators of Eq. (S80), `G_μ : H_A → H_B ⊗ H_{B'}` (`E_{jk} ↔ |j⟩_B|k⟩_{B'}`):
`G_μ|i⟩ = |i⟩|μ⟩ + ½|μ⟩|i⟩ − ½ δ_{μi} Σ_j |j⟩|j⟩`, i.e. the matrix elements (S98)
`(G_μ)_{(j,k),i} = δ_{ji}δ_{kμ} + ½ δ_{jμ}δ_{ki} − ½ δ_{μi}δ_{jk}`. -/
def Gμ (μ : Fin 3) : Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
  Matrix.of fun x i =>
    (if x.1 = i ∧ x.2 = μ then 1 else 0) + (if x.1 = μ ∧ x.2 = i then 1 / 2 else 0) -
      (if μ = i ∧ x.1 = x.2 then 1 / 2 else 0)

/-- The normalized Choi state, Eq. (S91): `ω^Λ_{AB} = (id_A ⊗ Λ_{A'→B})(Φ_{AA'})`. -/
def choiStateΛ : Op (Fin 3 × Fin 3) :=
  ampR Λ (maxEnt (Fin 3))

/-- The antisymmetric projector `P⁻ = (1 − F)/2`, Eq. (S90). -/
def antisymProj : Op (Fin 3 × Fin 3) :=
  (1 / 2 : ℂ) • (1 - swapOp (Fin 3))

end

end ShadowIncapacity


