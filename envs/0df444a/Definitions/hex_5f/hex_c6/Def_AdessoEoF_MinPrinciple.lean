-- Prove2me | Definitions.hex_5f.hex_c6.Def_AdessoEoF_MinPrinciple
-- name    : AdessoEoF_MinPrinciple
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:33.526469+00:00
-- url     : https://prove2.me/theorems/5fc62e28-d735-5e5f-8146-5e1aca880904
-- title:
--   The quadratic Hamiltonian $T$, calibrated squeezing and the matrices $M(x)$, $K(x)$
-- statement:
--   For $m$ pairs with $\alpha_j,\beta_j,\kappa_j>0$, $\alpha_j\beta_j\ge\kappa_j^2$, let $T=\sum_j[\alpha_jN_{A_j}+\beta_jN_{B_j}-\kappa_j(a_jb_j+a_j^\dagger b_j^\dagger)]$ (Eq. (S78)), and $\langle T\rangle_\psi=\sum_j[\alpha_j\|a_j\psi\|^2+\beta_j\|b_j\psi\|^2-2\kappa_j\,\mathrm{Re}\langle\psi,a_jb_j\psi\rangle]$.
--
--   The calibrated squeezing is $q=e^{-w}$, where $w>0$ is the unique positive root of $\kappa\cosh w-w=(\alpha+\beta)/2$ (Eq. (S79)).
--
--   With $f(x)=x/\sinh x$, $b(x)=x\coth x$ ($f(0)=b(0)=1$),
--
--   $$
--   M(x)=\begin{pmatrix}q(\kappa-q\alpha)e^x+(\alpha-q\kappa)e^{-x}+(1+q^2)f(x) & -\kappa(1-q^2)-2qb(x)\\ -\kappa(1-q^2)-2qb(x) & q(\kappa-q\beta)e^x+(\beta-q\kappa)e^{-x}+(1+q^2)f(x)\end{pmatrix},
--   $$
--
--   $K(x)=\begin{pmatrix}e^{-x}+q^2e^x&-2q\\-2q&e^{-x}+q^2e^x\end{pmatrix}$ (Eqs. (S92), (S94)).
--
--   **Formalization Note** The root $w$ is selected by `Classical.choose` among positive roots; by uniqueness it is the $w$ of Eq. (S79).
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Sec. S6, Eqs. (S78)-(S79), (S92), (S94), pp. 12-13

import Mathlib
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock

open scoped ComplexConjugate

namespace AdessoEoF

/-!
# The quadratic Hamiltonian `T` and the matrices of the minimum principle

G. Adesso, *Optimality of Gaussian Entanglement of Formation*, arXiv:2608.01909v3,
Sec. S6, pp. 12–14, Eqs. (S78), (S79), (S92), (S94).

For `m` mode pairs `(A_j, B_j)` and parameters `α_j, β_j, κ_j > 0` with `α_j β_j ≥ κ_j²`,
`T = ∑_j [α_j N_{A_j} + β_j N_{B_j} − κ_j (a_j b_j + a_j† b_j†)]` (Eq. (S78)).

* `Texp α β κ ψ = ⟨ψ|T|ψ⟩ = ∑_j [α_j ‖a_jψ‖² + β_j ‖b_jψ‖² − 2κ_j Re⟨ψ, a_j b_j ψ⟩]`.
* `calibW α β κ` is the positive root `w` of `κ cosh w − w = (α + β)/2` (Eq. (S79)); the
  calibrated squeezing is `q = e^{−w}`. The page shows that for `α, β, κ > 0`, `αβ ≥ κ²` the root
  exists and is unique.
* `fS x = x / sinh x`, `bC x = x coth x` with the continuous values `fS 0 = bC 0 = 1`.
* `Mmat α β κ x` (Eq. (S92)) and `Kmat α β κ x` (Eq. (S94)), with `q = e^{−calibW α β κ}`.

**Formalization Note.** `Texp` is a real number built from series that converge absolutely for
vectors of finite mean energy (where it is used). `calibW` is selected with `Classical.choose`
among positive roots (`0` if there is none); by uniqueness of the positive root this is the
`w_j` of Eq. (S79) whenever `α, β, κ > 0`, `αβ ≥ κ²`.
-/

/-- `⟨ψ|T|ψ⟩` for `T = ∑_j [α_j N_{A_j} + β_j N_{B_j} − κ_j (a_j b_j + a_j† b_j†)]` (Eq. (S78)). -/
noncomputable def Texp {m : ℕ} (α β κ : Fin m → ℝ) (ψ : BiIdx (Fin m) (Fin m) → ℂ) : ℝ :=
  ∑ j, (α j * ∑' x, ‖aA j ψ x‖ ^ 2 + β j * ∑' x, ‖bB j ψ x‖ ^ 2 -
    2 * κ j * (∑' x, conj (ψ x) * aA j (bB j ψ) x).re)

open Classical in
/-- The positive root `w` of `κ cosh w − w = (α + β)/2` (Eq. (S79)). -/
noncomputable def calibW (α β κ : ℝ) : ℝ :=
  if h : ∃ w : ℝ, 0 < w ∧ κ * Real.cosh w - w = (α + β) / 2 then h.choose else 0

/-- `f(x) = x / sinh x`, with `f(0) = 1`. -/
noncomputable def fS (x : ℝ) : ℝ := if x = 0 then 1 else x / Real.sinh x

/-- `b(x) = x coth x`, with `b(0) = 1`. -/
noncomputable def bC (x : ℝ) : ℝ := if x = 0 then 1 else x * Real.cosh x / Real.sinh x

/-- The matrix `M(x)` of Eq. (S92), with `q = e^{−w}` calibrated by Eq. (S79). -/
noncomputable def Mmat (α β κ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let q := Real.exp (-(calibW α β κ))
  !![q * (κ - q * α) * Real.exp x + (α - q * κ) * Real.exp (-x) + (1 + q ^ 2) * fS x,
      -(κ * (1 - q ^ 2)) - 2 * q * bC x;
    -(κ * (1 - q ^ 2)) - 2 * q * bC x,
      q * (κ - q * β) * Real.exp x + (β - q * κ) * Real.exp (-x) + (1 + q ^ 2) * fS x]

/-- The matrix `K(x)` of Eq. (S94), with `q = e^{−w}` calibrated by Eq. (S79). -/
noncomputable def Kmat (α β κ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let q := Real.exp (-(calibW α β κ))
  !![Real.exp (-x) + q ^ 2 * Real.exp x, -2 * q;
    -2 * q, Real.exp (-x) + q ^ 2 * Real.exp x]

end AdessoEoF


