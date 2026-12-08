-- Prove2me | Definitions.hex_f7.hex_be.Def_WellCondMPF_Remainder
-- name    : WellCondMPF_Remainder
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:46.108954+00:00
-- url     : https://prove2.me/theorems/f7beaae0-c727-53dd-a8ee-ff44438f7713
-- title:
--   Taylor remainder $\mathcal R_n[f]$ at $0$ and the one-step error $\epsilon_\Delta$ (Eqs. (13)-(14))
-- statement:
--   For a function $f$ of the real variable $\Delta$ with values in a real normed space, the **Taylor remainder of degree $n$** at $0$ is
--
--   $$\mathcal R_n[f](\Delta)=f(\Delta)-\sum_{i=0}^{n}\frac{f^{(i)}(0)}{i!}\Delta^i,$$
--
--   the $\mathcal R_{2m}$ of Eq. (13) with $n=2m$. The **one-step error** of an order-$2m$ multiproduct formula with condition number $\|\vec a\|_1$ is $\epsilon_\Delta=\dfrac{2\|\vec a\|_1|\Delta\lambda|^{2m+1}}{(2m+1)!}e^{|\Delta\lambda|}$ (Eq. (14)).
--
--   **Formalization Note** The paper does not define $\mathcal R_{2m}$; it is read as the function minus its Taylor polynomial of degree $2m$ at $0$, the derivatives being Mathlib's `iteratedDeriv`. Operator-valued functions are real normed spaces by restriction of scalars. $\epsilon_\Delta$ is a function of $\lambda$, $\|\vec a\|_1$, $m$ and $\Delta$.
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, Eqs. (13)-(14), p. 4

import Mathlib

set_option autoImplicit false

/-!
# The Taylor remainder `R_n` and the one-step error `ε_Δ`

G. H. Low, V. Kliuchnikov, N. Wiebe, *Well-conditioned multiproduct Hamiltonian simulation*,
arXiv:1907.11679v2, Eqs. (13)-(14), p. 4.
-/

noncomputable section

namespace WellCondMPF

/-- The Taylor remainder of degree `n` at `0` of a function of the real variable `Δ`:
`R_n[f](Δ) = f(Δ) − Σ_{i=0}^{n} f^{(i)}(0) Δ^i / i!` (the `R_{2m}` of arXiv:1907.11679v2,
Eq. (13), p. 4, with `n = 2m`). Derivatives are Mathlib's `iteratedDeriv`. -/
def taylorRemainder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (f : ℝ → F) (Δ : ℝ) : F :=
  f Δ - ∑ i ∈ Finset.range (n + 1), (Δ ^ i / (i.factorial : ℝ)) • iteratedDeriv i f 0

/-- The one-step error `ε_Δ = 2‖a‖_1 |Δλ|^{2m+1} e^{|Δλ|} / (2m+1)!`
(arXiv:1907.11679v2, Eq. (14), p. 4), as a function of `λ`, `‖a‖_1`, `m` and `Δ`. -/
def epsStep (lam aNorm : ℝ) (m : ℕ) (Δ : ℝ) : ℝ :=
  2 * aNorm * |Δ * lam| ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) * Real.exp |Δ * lam|

end WellCondMPF


