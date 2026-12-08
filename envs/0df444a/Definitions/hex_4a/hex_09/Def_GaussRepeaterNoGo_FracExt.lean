-- Prove2me | Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt
-- name    : GaussRepeaterNoGo_FracExt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:19.629518+00:00
-- url     : https://prove2.me/theorems/4a09f8d5-f148-5727-a8cd-7905da51a709
-- title:
--   Definition 2 — fractional extendibility: $V_{AB}\ge i\Omega_A\oplus[(1-\gamma)\Delta_B+i\gamma\Omega_B]$ for a QCM $\Delta_B$
-- statement:
--   A bipartite Gaussian state on $A|B$ with QCM $V_{AB}$ is $1/\gamma$-extendable, for $\gamma\in[0,1]$, if there is a covariance matrix $\Delta_B$ on $B$ with $\Delta_B\ge i\Omega_B$ such that $V_{AB}\ge i\Omega_A\oplus[(1-\gamma)\Delta_B+i\gamma\Omega_B]$ (Eq. (1)). `FracExt V γ` states this: $0\le\gamma\le1$ and such a $\Delta_B$ exists.
--
--   **Formalization Note** The inequalities are complex Loewner inequalities (the Hermitian difference is positive semidefinite) between complexified real matrices. "$\Delta_B$ a covariance matrix with $\Delta_B\ge i\Omega_B$" is the published `GaussEITomo.IsValidCov` (real symmetric, $\Delta+i\Omega\ge0$, equivalent to $\Delta-i\Omega\ge0$ by complex conjugation). The property depends only on the QCM, so it is stated for a real matrix on the quadratures of $A\sqcup B$; it forces $V$ to be a QCM. The parameter is $\gamma$ itself, so $\gamma=0$ (where "$1/\gamma$" is undefined) is included, as Definition 2's range $\gamma\in[0,1]$ says.
-- source:
--   arXiv:2606.05097v2, Definition 2, p. 3

import Mathlib
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace

open scoped MatrixOrder ComplexOrder
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (Omega IsValidCov)

/-!
# Fractional extendibility (Definition 2)

Ahmed, Smith, arXiv:2606.05097v2, Definition 2, p. 3.

A bipartite bosonic Gaussian state on `A|B` with QCM `V_AB` is `1/γ`-extendable if there is a
covariance matrix `Δ_B ≥ iΩ_B` on `B` such that, for `γ ∈ [0, 1]`,
`V_AB ≥ iΩ_A ⊕ [(1 − γ)Δ_B + iγΩ_B]` (Eq. (1)).

`FracExt V γ` is this predicate. The inequalities are in the complex Loewner order (the
difference is a positive semidefinite Hermitian matrix). The property depends only on the QCM, so
it is stated for a real matrix `V` on the quadratures of `A ⊕ B`. The parameter is `γ` itself (not
`1/γ`), so `γ = 0`, where `1/γ` is undefined, is included as Definition 2's range `γ ∈ [0, 1]`
says. "`Δ_B` is a covariance matrix on `B` with `Δ_B ≥ iΩ_B`" is the published
`GaussEITomo.IsValidCov Δ` (real symmetric, `Δ + iΩ ≥ 0`, equivalently `Δ − iΩ ≥ 0`).
-/

namespace GaussRepeaterNoGo

/-- Definition 2 (p. 3), fractional extendibility: `V` is `1/γ`-extendable on `A|B`, i.e.
`γ ∈ [0, 1]` and there is a QCM `Δ_B` on `B` (`Δ_B` real symmetric, `Δ_B ≥ iΩ_B`) with
`V ≥ iΩ_A ⊕ [(1 − γ)Δ_B + iγΩ_B]` in the complex Loewner order (Eq. (1)). -/
def FracExt {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (V : OscillatorCovariance (A ⊕ B)) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧
    ∃ Δ : OscillatorCovariance B, IsValidCov Δ ∧
      (cplx V - dsum (Complex.I • cplx (Omega A))
          (((1 - γ : ℝ) : ℂ) • cplx Δ + (Complex.I * (γ : ℂ)) • cplx (Omega B))).PosSemidef

end GaussRepeaterNoGo


