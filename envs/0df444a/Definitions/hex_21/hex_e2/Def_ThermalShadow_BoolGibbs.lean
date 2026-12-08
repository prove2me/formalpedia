-- Prove2me | Definitions.hex_21.hex_e2.Def_ThermalShadow_BoolGibbs
-- name    : ThermalShadow_BoolGibbs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:35.315886+00:00
-- url     : https://prove2.me/theorems/21e23dc5-c93d-5fc6-bdfe-ad57f245b115
-- title:
--   Gibbs distributions $\rho_\beta(b)\propto e^{-\beta f(b)}$ and $\rho_\infty$ of a Boolean energy $f$
-- statement:
--   For a Boolean function $f$ on a finite set (in Appendix B, $f:\{0,1\}^n\to\{0,1\}$, the diagonal of a classical Hamiltonian):
--   * $\rho_\beta(b)=e^{-\beta f(b)}/\sum_{b'}e^{-\beta f(b')}$;
--   * $\rho_\infty(b)=\chi[f(b)=0]/|\{b':f(b')=0\}|$, the uniform distribution on the zeros of $f$.
--
--   **Formalization Note** $f$ takes values in Bool, with true read as $1$. If $f$ has no zero, $\rho_\infty$ is the zero vector (division by $0$); Lemma 5 assumes a zero exists.
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Appendix B.1, pp. 18–19

import Mathlib
import Definitions.hex_d2.hex_ea.Def_ThermalShadow_Basic

/-!
# Gibbs distributions of a Boolean energy function at finite and zero temperature

Chen, Gilyén, arXiv:2603.16845v2, Appendix B.1 (pp. 18–19): for `f : {0,1}^n → {0,1}` the classical
(diagonal) Hamiltonian `H_{bb} = f(b)` has the Gibbs distribution
`ρ_β(b) = e^{−βf(b)} / Z_β`, `Z_β = ∑_b e^{−βf(b)}`, and at `β = ∞` the uniform distribution on the
zero set: `ρ_∞(b) = χ[f(b) = 0] / |{b : f(b) = 0}|`.

`f` is encoded as `Qb n → Bool` (`true` is the value `1`), with `bitVal true = 1`, `bitVal false = 0`.
-/

namespace ThermalShadow

/-- The real value of a bit: `1` for `true`, `0` for `false`. -/
def bitVal (b : Bool) : ℝ := if b then 1 else 0

/-- The finite-temperature Gibbs distribution `ρ_β(b) = e^{−βf(b)} / ∑_{b'} e^{−βf(b')}` of a
Boolean energy function `f` on a finite configuration space. -/
noncomputable def boolGibbs {B : Type*} [Fintype B] (β : ℝ) (f : B → Bool) (b : B) : ℝ :=
  Real.exp (-β * bitVal (f b)) / ∑ b', Real.exp (-β * bitVal (f b'))

open Classical in
/-- The zero-temperature Gibbs distribution `ρ_∞(b) = χ[f(b) = 0] / |{b : f(b) = 0}|`. -/
noncomputable def boolGibbsInf {B : Type*} [Fintype B] (f : B → Bool) (b : B) : ℝ :=
  (if f b = false then (1 : ℝ) else 0) / ((Finset.univ.filter fun b' => f b' = false).card : ℝ)

end ThermalShadow


