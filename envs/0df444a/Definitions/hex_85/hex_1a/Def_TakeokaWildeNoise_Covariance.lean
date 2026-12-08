-- Prove2me | Definitions.hex_85.hex_1a.Def_TakeokaWildeNoise_Covariance
-- name    : TakeokaWildeNoise_Covariance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:10.03048+00:00
-- url     : https://prove2.me/theorems/851a09d4-5ded-5269-be6e-0bfdf8d5f345
-- title:
--   Covariance matrices of two-mode states, the matrices $V$ of (38) and $S$ of (42), and $\Omega$
-- statement:
--   Two-mode states live on $\ell^2(\mathbb N\times\mathbb N)$ with first factor $R$ and second factor $B$. The quadrature vector is $\hat R=(\hat x_B,\hat x_R,\hat p_B,\hat p_R)$ with $\hat x=(\hat a+\hat a^\dagger)/\sqrt2$ and $\hat p=(\hat a-\hat a^\dagger)/(i\sqrt2)$. The $B$ mode comes first because the $(1,1)$ entry $a=\eta N_S+(1-\eta)N_B+\frac12$ of (38)-(39) is the variance of the channel output.
--
--   1. The covariance matrix is $V_{ij}=\frac12\langle\hat R_i\hat R_j+\hat R_j\hat R_i\rangle_\rho-\langle\hat R_i\rangle_\rho\langle\hat R_j\rangle_\rho$; the vacuum has $V=I/2$.
--   2. $V(\eta,N_B,N_S)=\begin{pmatrix}a&c&0&0\\c&b&0&0\\0&0&a&-c\\0&0&-c&b\end{pmatrix}$ with $a=\eta N_S+(1-\eta)N_B+\frac12$, $b=N_S+\frac12$ and $c=\sqrt{\eta N_S(N_S+1)}$ (Eqs. (38)-(41)).
--   3. $S=\begin{pmatrix}\omega_+&-\omega_-&0&0\\-\omega_-&\omega_+&0&0\\0&0&\omega_+&\omega_-\\0&0&\omega_-&\omega_+\end{pmatrix}$ with $\omega_+=\sqrt{\frac{1+N_S}{1+(1-\eta)N_S}}$ and $\omega_-=\sqrt{\frac{\eta N_S}{1+(1-\eta)N_S}}$ (Eqs. (42)-(44)).
--   4. $\Omega=\begin{pmatrix}0&I_2\\-I_2&0\end{pmatrix}$.
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, p. 6 (Eqs. (38)-(45))

import Mathlib
import Definitions.hex_5b.hex_61.Def_TakeokaWildeNoise_Operators

/-!
# Covariance matrices of two-mode states and the symplectic transformation of Eqs. (38)-(48)

Takeoka and Wilde, arXiv:1611.09165v1, p. 6, Eqs. (38)-(45).

Two-mode states live on `ℓ²(ℕ × ℕ)` with first factor `R` (reference) and second factor `B`
(channel output). The paper's covariance matrix (38) lists the `B` mode first: its `(1,1)` entry
`a = ηN_S + (1−η)N_B + 1/2` (39) is the variance of the channel output, and `b = N_S + 1/2` (40)
that of the reference. The quadrature vector is therefore `R̂ = (x̂_B, x̂_R, p̂_B, p̂_R)`, with
`x̂ = (â + â†)/√2`, `p̂ = (â − â†)/(i√2)` (vacuum covariance matrix `I/2`), and
`Ω = [[0, I₂], [−I₂, 0]]` in this ordering.

* `annR`, `annB`: Fock matrices of the annihilation operators of the `R` and `B` modes
  (`⟨q|â|p⟩ = √pⱼ` for `q = p − eⱼ`).
* `quadX a = (a + a†)/√2`, `quadP a = (a − a†)/(i√2)`, `quad = (x̂_B, x̂_R, p̂_B, p̂_R)`.
* `expect ρ A = Re Tr[ρA]` and `covMat ρ = [½⟨{R̂ᵢ, R̂ⱼ}⟩ − ⟨R̂ᵢ⟩⟨R̂ⱼ⟩]ᵢⱼ`.
* `cmV η N_B N_S`: the matrix `V` of (38) with `a, b, c` of (39)-(41).
* `omegaS η N_S`: `ω₊ = √((1+N_S)/(1+(1−η)N_S))`, `ω₋ = √(ηN_S/(1+(1−η)N_S))` (43)-(44), and
  `sympS η N_S = S` of (42).
* `omega4 = Ω`.
-/

noncomputable section

open scoped ComplexConjugate

namespace TakeokaWildeNoise

attribute [local instance] Classical.propDecidable

/-- Annihilation operator of the `R` mode (first factor): `⟨q|â_R|p⟩ = √p₁` if `q = (p₁−1, p₂)`. -/
def annR : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  fun q p => if 0 < p.1 ∧ q = (p.1 - 1, p.2) then (Real.sqrt p.1 : ℂ) else 0

/-- Annihilation operator of the `B` mode (second factor): `⟨q|â_B|p⟩ = √p₂` if `q = (p₁, p₂−1)`. -/
def annB : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  fun q p => if 0 < p.2 ∧ q = (p.1, p.2 - 1) then (Real.sqrt p.2 : ℂ) else 0

/-- Position quadrature `x̂ = (â + â†)/√2`. -/
def quadX (a : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ) : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (a + a.conjTranspose)

/-- Momentum quadrature `p̂ = (â − â†)/(i√2)`. -/
def quadP (a : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ) : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  (-(Complex.I / (Real.sqrt 2 : ℂ))) • (a - a.conjTranspose)

/-- The quadrature vector `R̂ = (x̂_B, x̂_R, p̂_B, p̂_R)` (the ordering of Eq. (38)). -/
def quad : Fin 4 → Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  ![quadX annB, quadX annR, quadP annB, quadP annR]

/-- `⟨A⟩_ρ = Re Tr[ρA]`. -/
def expect (ρ A : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ) : ℝ := (traceMul ρ A).re

/-- The covariance matrix `Vᵢⱼ = ½⟨R̂ᵢR̂ⱼ + R̂ⱼR̂ᵢ⟩_ρ − ⟨R̂ᵢ⟩_ρ⟨R̂ⱼ⟩_ρ` (vacuum `I/2`). -/
def covMat (ρ : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (expect ρ (matMul (quad i) (quad j)) + expect ρ (matMul (quad j) (quad i))) / 2 -
    expect ρ (quad i) * expect ρ (quad j)

/-- The matrix `V` of Eq. (38) with `a = ηN_S + (1−η)N_B + 1/2`, `b = N_S + 1/2`,
`c = √(ηN_S(N_S+1))` (Eqs. (39)-(41)). -/
def cmV (η NB NS : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a := η * NS + (1 - η) * NB + 1 / 2
  let b := NS + 1 / 2
  let c := Real.sqrt (η * NS * (NS + 1))
  !![a, c, 0, 0; c, b, 0, 0; 0, 0, a, -c; 0, 0, -c, b]

/-- `ω₊ = √((1+N_S)/(1+(1−η)N_S))` (Eq. (43)). -/
def omegaPlus (η NS : ℝ) : ℝ := Real.sqrt ((1 + NS) / (1 + (1 - η) * NS))

/-- `ω₋ = √(ηN_S/(1+(1−η)N_S))` (Eq. (44)). -/
def omegaMinus (η NS : ℝ) : ℝ := Real.sqrt (η * NS / (1 + (1 - η) * NS))

/-- The symplectic transformation `S` of Eq. (42). -/
def sympS (η NS : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let wp := omegaPlus η NS
  let wm := omegaMinus η NS
  !![wp, -wm, 0, 0; -wm, wp, 0, 0; 0, 0, wp, wm; 0, 0, wm, wp]

/-- The symplectic form `Ω = [[0, I₂], [−I₂, 0]]` for the ordering `(x̂₁, x̂₂, p̂₁, p̂₂)`. -/
def omega4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

end TakeokaWildeNoise


