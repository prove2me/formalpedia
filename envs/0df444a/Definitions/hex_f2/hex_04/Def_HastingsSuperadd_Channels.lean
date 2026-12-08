-- Prove2me | Definitions.hex_f2.hex_04.Def_HastingsSuperadd_Channels
-- name    : HastingsSuperadd_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:57.181941+00:00
-- url     : https://prove2.me/theorems/f204eb60-ca40-5c7a-85ec-15596e9fbc7c
-- title:
--   The random-unitary channels $E(\rho)=\sum_iP_iU_i^\dagger\rho U_i$ and $\bar E(\rho)=\sum_iP_i\bar U_i^\dagger\rho\bar U_i$
-- statement:
--   Let $U_1,\dots,U_D$ be $N\times N$ unitaries and $P_1,\dots,P_D$ real weights. Define
--   $$E(\rho)=\sum_{i=1}^DP_i\,U_i^\dagger\rho\,U_i,\qquad \bar E(\rho)=\sum_{i=1}^DP_i\,\bar U_i^\dagger\rho\,\bar U_i ,$$
--   where $\bar U$ is the entrywise complex conjugate of $U$, so $\bar U^\dagger=U^T$. In the paper the weights are $P_i=l_i^2/L^2$ with $L^2=\sum_jl_j^2$ (Eqs. (16)–(17)); `weights l` is this vector.
--
--   **Formalization Note** The indices run over $\mathrm{Fin}\,D=\{0,\dots,D-1\}$. When $L=0$, Lean's convention $x/0=0$ makes every weight $0$. This is a null event of the random model of Eq. (15).
-- source:
--   M. B. Hastings, Superadditivity of communication capacity using entangled inputs, arXiv:0809.3972v4, p. 2, Eq. (6); p. 4, Eqs. (16)–(18)

import Mathlib

/-!
# The random-unitary channels `E` and `Ē`

Hastings, *Superadditivity of communication capacity using entangled inputs*, arXiv:0809.3972v4,
p. 2, Eq. (6); p. 4, Eqs. (16)–(18) (PDF pp. 2, 4).

Index base: the `D` Kraus unitaries are indexed by `Fin D` (the paper's `i = 1, …, D`), the input
space is `ℂ^N` with basis `Fin N`, and `E^C` takes values in `D × D` matrices indexed by `Fin D`.

* `weights l i = Pᵢ = lᵢ²/L²`, `L² = ∑ⱼ lⱼ²` (Eqs. (16)–(17)).
* `channelE P U ρ = E(ρ) = ∑ᵢ Pᵢ Uᵢ† ρ Uᵢ` (Eq. (6)).
* `channelEbar P U ρ = Ē(ρ) = ∑ᵢ Pᵢ Ūᵢ† ρ Ūᵢ`, `Ū` the entrywise complex conjugate of `U`
  (Eq. (6), second line; the overbars are visible on the page image only).
-/

noncomputable section

open scoped ComplexConjugate

namespace HastingsSuperadd

/-- The weights `Pᵢ = lᵢ²/L²` with `L² = ∑ⱼ lⱼ²` (Eqs. (16)–(17), arXiv:0809.3972v4, p. 4).

**Formalization Note** At `L = 0` (a null event of the random model of Eq. (15)) Lean's `x / 0 = 0`
makes every weight `0`. -/
def weights {D : ℕ} (l : Fin D → ℝ) (i : Fin D) : ℝ :=
  l i ^ 2 / ∑ j, l j ^ 2

/-- The random-unitary channel `E(ρ) = ∑ᵢ Pᵢ Uᵢ† ρ Uᵢ` on `N × N` matrices (Eq. (6),
arXiv:0809.3972v4, p. 2). -/
def channelE {N D : ℕ} (P : Fin D → ℝ) (U : Fin D → Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i, (P i : ℂ) • (star (U i : Matrix (Fin N) (Fin N) ℂ) * ρ * (U i : Matrix (Fin N) (Fin N) ℂ))

/-- The entrywise complex conjugate `Ū` of a matrix `U`. -/
def conjMat {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  U.map (starRingEnd ℂ)

/-- The complex-conjugate channel `Ē(ρ) = ∑ᵢ Pᵢ Ūᵢ† ρ Ūᵢ` (Eq. (6), second line,
arXiv:0809.3972v4, p. 2), with the same weights `Pᵢ` and `Ūᵢ` the entrywise conjugate of `Uᵢ`
(so `Ūᵢ† = Uᵢᵀ`). -/
def channelEbar {N D : ℕ} (P : Fin D → ℝ) (U : Fin D → Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i, (P i : ℂ) • (star (conjMat (U i : Matrix (Fin N) (Fin N) ℂ)) * ρ *
    conjMat (U i : Matrix (Fin N) (Fin N) ℂ))

end HastingsSuperadd


