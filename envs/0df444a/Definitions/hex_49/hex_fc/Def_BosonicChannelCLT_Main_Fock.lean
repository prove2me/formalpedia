-- Prove2me | Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
-- name    : BosonicChannelCLT_Main_Fock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:25.568432+00:00
-- url     : https://prove2.me/theorems/49fca51c-4630-5422-a4f6-3eb83be7d856
-- title:
--   Single-mode Fock space: displacement operators, coherent states, characteristic functions and moments
-- statement:
--   Single-mode bosonic system in the Fock basis $|\ell\rangle$, $\ell\in\mathbb N$. Here $a|\ell\rangle=\sqrt\ell\,|\ell-1\rangle$ and $a^\dagger|\ell\rangle=\sqrt{\ell+1}\,|\ell+1\rangle$. The quadratures are $x=(a+a^\dagger)/\sqrt2$ and $p=(a-a^\dagger)/(i\sqrt2)$, with $R=(x,p)^\top$, and the photon number is $N=a^\dagger a$.
--
--   1. **Displacement operator** $D_z=\exp(za^\dagger-\bar z a)$, $z\in\mathbb C$, with Fock matrix elements
--   $$\langle l|D_z|k\rangle=e^{-|z|^2/2}\sum_{j=0}^{\min(k,l)}\frac{\sqrt{k!\,l!}\,z^{l-j}(-\bar z)^{k-j}}{j!\,(k-j)!\,(l-j)!}.$$
--   On $n$ modes, $D_{\vec z}=D_{z_1}\otimes\cdots\otimes D_{z_n}$.
--   2. **Coherent states** $|\alpha\rangle=D_\alpha|0\rangle=e^{-|\alpha|^2/2}\sum_n\frac{\alpha^n}{\sqrt{n!}}|n\rangle$, their projectors $|\alpha\rangle\langle\alpha|$, and the vacuum $|0\rangle\langle0|$.
--   3. **Characteristic function** $\chi_T(z)=\operatorname{Tr}[TD_z]$ of a trace-class $T$.
--   4. **Moments.** The traces $\operatorname{Tr}[Ta]$, $\operatorname{Tr}[Ta^\dagger]$, $\operatorname{Tr}[Ta^2]$, $\operatorname{Tr}[Ta^{\dagger2}]$, $\operatorname{Tr}[Ta^\dagger a]$ and $\operatorname{Tr}[TR]$ are defined as their Fock-basis series. The first moments are $d(\rho)=\operatorname{Tr}[\rho R]$. The covariance matrix is
--   $$\gamma(\rho)=\operatorname{Tr}\big[\rho\{R-d(\rho),R^\top-d(\rho)^\top\}\big]\qquad(\text{Eq. (3)}),$$
--   so that the vacuum has $\gamma=I$. The moments are $M_\kappa(\rho)=\operatorname{Tr}[\rho N^{\kappa/2}]=\sum_k k^{\kappa/2}\rho_{kk}$. A state is **centered** when $d(\rho)=0$.
--   5. **First moment of a non-positive operator.** A trace-class $T$ has a **finite first-order moment** if $T=T_0+iT_1-T_2-iT_3$ with positive trace-class $T_k$ and $M_1(T_k)<\infty$. For positive $T$ this is the same as $M_1(T)<\infty$.
--   6. **Phase space.** $\xi(z)=\Lambda\hat z=\sqrt2(\operatorname{Im}z,-\operatorname{Re}z)^\top$ and $\Omega=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$. With these, a Gaussian state has $\chi_\sigma(z)=\exp(-\tfrac14\xi^\top\gamma\xi+id^\top\xi)$ (Eq. (4)).
--
--   These are the conventions in which Theorem 1, Eq. (13) and Eqs. (33)–(35) are stated.
--
--   **Formalization Note** The model is $\ell^2(\mathbb N)$, unitarily equivalent to $L^2(\mathbb R)$. The matrix of $D_z$ is the normal-ordered expansion $D_z=e^{-|z|^2/2}e^{za^\dagger}e^{-\bar za}$; it was checked numerically against $\exp(za^\dagger-\bar za)$, the Weyl relation and $\chi_{|\alpha\rangle\langle\alpha|}(z)=\exp(-|z|^2/2+z\bar\alpha-\bar z\alpha)$. The paper defines moments only for states. The definition of a finite first-order moment for the traceless operator $\mathcal N(|1\rangle\langle0|)$ in item 5 is a reading; it is implied by finiteness of $M_1$ on the four Jordan parts. The functionals $d$ and $\gamma$ take real parts, which changes nothing for Hermitian operators.
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Preliminaries, p. 2, Eqs. (1)–(4); Theorem 1, p. 4 (moment hypotheses)

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators

/-!
# Single-mode bosonic system: displacements, coherent states, characteristic functions, moments

Mehrabi, Lami, Wilde, *Central Limit Theorem for Bosonic Quantum Channels*, arXiv:2605.16782v1,
Preliminaries, p. 2 (Eqs. (1)–(4)), and Theorem 1, p. 4.

The single-mode Hilbert space `H ≅ L²(ℝ)` is represented in its Fock basis `|ℓ⟩`, `ℓ ∈ ℕ`, i.e. as
`ℓ²(ℕ)`; operators are matrices `Matrix ℕ ℕ ℂ`. The annihilation operator acts by
`a|ℓ⟩ = √ℓ |ℓ−1⟩`, `a†|ℓ⟩ = √(ℓ+1) |ℓ+1⟩`; the quadratures are `x = (a + a†)/√2`,
`p = (a − a†)/(i√2)`, `R = (x, p)ᵀ`, the photon number is `N = a†a`.

* `disp z` is the displacement operator `D_z = exp(z a† − z̄ a)`, written through its Fock matrix
  elements (normal ordering `D_z = e^{−|z|²/2} e^{z a†} e^{−z̄ a}`):
  `⟨l|D_z|k⟩ = e^{−|z|²/2} ∑_{j ≤ min(k,l)} √(k! l!) z^{l−j} (−z̄)^{k−j} / (j! (k−j)! (l−j)!)`.
* `coh α = |α⟩⟨α|` with `|α⟩ = D_α|0⟩ = e^{−|α|²/2} ∑ₙ αⁿ/√(n!) |n⟩`.
* `chi T z = χ_T(z) = Tr[T D_z]`.
* Trace functionals of `T` against unbounded operators, written as their Fock-basis series:
  `Tr[T a] = ∑ₖ √(k+1) T_{k+1,k}`, `Tr[T a†] = ∑ₖ √(k+1) T_{k,k+1}`,
  `Tr[T a²] = ∑ₖ √((k+1)(k+2)) T_{k+2,k}`, `Tr[T a†²] = ∑ₖ √((k+1)(k+2)) T_{k,k+2}`,
  `Tr[T a†a] = ∑ₖ k T_{kk}`.
* First moments `d(ρ) = Tr[ρ R]`, covariance matrix `γ(ρ) = Tr[ρ {R − d, Rᵀ − dᵀ}]` (Eq. (3)),
  moments `M_κ(ρ) = Tr[ρ N^{κ/2}]`.
* `xi z = ξ(z) = Λẑ = √2 (Im z, −Re z)ᵀ`, the real phase-space vector of Eq. (4), and `Ω`.
-/

noncomputable section

open scoped ENNReal ComplexConjugate

namespace BosonicChannelCLT.Main

attribute [local instance] Classical.propDecidable

/-- Fock matrix of the displacement operator `D_z = exp(z a† − z̄ a)`:
`disp z l k = ⟨l|D_z|k⟩`. -/
def disp (z : ℂ) : Matrix ℕ ℕ ℂ := fun l k =>
  Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) *
    ∑ j ∈ Finset.range (min k l + 1),
      ((Real.sqrt ((k.factorial * l.factorial : ℕ) : ℝ) : ℝ) : ℂ) * z ^ (l - j) * (-(conj z)) ^ (k - j) /
        ((j.factorial * (k - j).factorial * (l - j).factorial : ℕ) : ℂ)

/-- Displacement operator of `n` modes, `D_{z⃗} = D_{z₁} ⊗ ⋯ ⊗ D_{zₙ}`. -/
def dispN {n : ℕ} (z : Fin n → ℂ) : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ :=
  tensorProd (fun j => disp (z j))

/-- Characteristic function `χ_T(z) = Tr[T D_z] = ∑ₖ ∑ₗ T_{kl} ⟨l|D_z|k⟩`. -/
def chi (T : Matrix ℕ ℕ ℂ) (z : ℂ) : ℂ := ∑' k, ∑' l, T k l * disp z l k

/-- Fock coefficients of the coherent vector `|α⟩ = e^{−|α|²/2} ∑ₙ αⁿ/√(n!) |n⟩`. -/
def cohVec (α : ℂ) (n : ℕ) : ℂ :=
  Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) * α ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)

/-- The coherent-state projector `|α⟩⟨α|`. -/
def coh (α : ℂ) : Matrix ℕ ℕ ℂ := fun k l => cohVec α k * conj (cohVec α l)

/-- Product coherent state `|α₁⟩ ⊗ ⋯ ⊗ |αₙ⟩⟨…|` on `n` modes. -/
def cohN {n : ℕ} (α : Fin n → ℂ) : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ :=
  tensorProd (fun j => coh (α j))

/-- The vacuum state `|0⟩⟨0|`. -/
def vac : Matrix ℕ ℕ ℂ := ketBra 0 0

/-- `Tr[T a] = ∑ₖ √(k+1) T_{k+1,k}`. -/
def trA (T : Matrix ℕ ℕ ℂ) : ℂ := ∑' k : ℕ, (Real.sqrt (k + 1) : ℂ) * T (k + 1) k

/-- `Tr[T a†] = ∑ₖ √(k+1) T_{k,k+1}`. -/
def trAd (T : Matrix ℕ ℕ ℂ) : ℂ := ∑' k : ℕ, (Real.sqrt (k + 1) : ℂ) * T k (k + 1)

/-- `Tr[T a²] = ∑ₖ √((k+1)(k+2)) T_{k+2,k}`. -/
def trA2 (T : Matrix ℕ ℕ ℂ) : ℂ :=
  ∑' k : ℕ, (Real.sqrt ((k + 1) * (k + 2)) : ℂ) * T (k + 2) k

/-- `Tr[T a†²] = ∑ₖ √((k+1)(k+2)) T_{k,k+2}`. -/
def trAd2 (T : Matrix ℕ ℕ ℂ) : ℂ :=
  ∑' k : ℕ, (Real.sqrt ((k + 1) * (k + 2)) : ℂ) * T k (k + 2)

/-- `Tr[T a†a] = ∑ₖ k T_{kk}`. -/
def trNum (T : Matrix ℕ ℕ ℂ) : ℂ := ∑' k : ℕ, (k : ℂ) * T k k

/-- `Tr[T R] = (Tr[T x], Tr[T p])` with `x = (a + a†)/√2`, `p = (a − a†)/(i√2)`. -/
def trR (T : Matrix ℕ ℕ ℂ) : Fin 2 → ℂ :=
  ![(trA T + trAd T) / (Real.sqrt 2 : ℂ), -Complex.I * (trA T - trAd T) / (Real.sqrt 2 : ℂ)]

/-- Vector of first moments `d(ρ) = Tr[ρ R] ∈ ℝ²` (real for Hermitian `ρ`). -/
def firstMoments (ρ : Matrix ℕ ℕ ℂ) : Fin 2 → ℝ := fun j => (trR ρ j).re

/-- Covariance matrix `γ(ρ) = Tr[ρ {R − d(ρ), Rᵀ − d(ρ)ᵀ}]` (Eq. (3), anticommutator convention,
vacuum `γ = I`). With `Tr ρ x² = (Tr ρa² + Tr ρa†² + 2 Tr ρa†a + 1)/2`,
`Tr ρ p² = (−Tr ρa² − Tr ρa†² + 2 Tr ρa†a + 1)/2`, `Tr ρ(xp + px) = −i(Tr ρa² − Tr ρa†²)`. -/
def covMat (ρ : Matrix ℕ ℕ ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := firstMoments ρ
  let xx := (trA2 ρ + trAd2 ρ + 2 * trNum ρ + trace ρ).re
  let pp := (-trA2 ρ - trAd2 ρ + 2 * trNum ρ + trace ρ).re
  let xp := (-Complex.I * (trA2 ρ - trAd2 ρ)).re
  !![xx - 2 * d 0 * d 0, xp - 2 * d 0 * d 1; xp - 2 * d 1 * d 0, pp - 2 * d 1 * d 1]

/-- `κ`-order moment `M_κ(T) = Tr[T N^{κ/2}] = ∑ₖ k^{κ/2} T_{kk} ∈ [0, ∞]` of a positive operator. -/
def moment (κ : ℝ) (T : Matrix ℕ ℕ ℂ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) ^ (κ / 2)) * (T k k).re)

/-- A state is **centered** when its vector of first moments vanishes. -/
def IsCentered (ρ : Matrix ℕ ℕ ℂ) : Prop := firstMoments ρ = 0

/-- A trace-class operator `T` (not necessarily positive) has a **finite first-order moment**:
`T = T₀ + i T₁ − T₂ − i T₃` with positive trace-class `Tₖ` of finite first-order moment
`M₁(Tₖ) = Tr[Tₖ N^{1/2}] < ∞`. For positive `T` this is equivalent to `M₁(T) < ∞`. -/
def HasFiniteFirstMoment (T : Matrix ℕ ℕ ℂ) : Prop :=
  ∃ Tk : Fin 4 → Matrix ℕ ℕ ℂ,
    (∀ k, IsTraceClass (Tk k) ∧ IsPositive (Tk k) ∧ moment 1 (Tk k) < ∞) ∧
    T = Tk 0 + Complex.I • Tk 1 - Tk 2 - Complex.I • Tk 3

/-- Real phase-space vector `ξ(z) = Λẑ = √2 (Im z, −Re z)ᵀ` of Eq. (4), so that a Gaussian state
has `χ_σ(z) = exp(−¼ ξᵀγξ + i dᵀξ)`. -/
def xi (z : ℂ) : Fin 2 → ℝ := ![Real.sqrt 2 * z.im, -(Real.sqrt 2 * z.re)]

/-- Inverse of `ξ`: the `z ∈ ℂ` with `ξ(z) = v`, i.e. `z = (−v₂ + i v₁)/√2`. -/
def xiInv (v : Fin 2 → ℝ) : ℂ := ⟨-v 1 / Real.sqrt 2, v 0 / Real.sqrt 2⟩

/-- The symplectic form `Ω = [[0, 1], [−1, 0]]` of Eq. (1). -/
def Omega : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

end BosonicChannelCLT.Main


