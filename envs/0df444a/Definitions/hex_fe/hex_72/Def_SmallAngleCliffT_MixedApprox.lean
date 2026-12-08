-- Prove2me | Definitions.hex_fe.hex_72.Def_SmallAngleCliffT_MixedApprox
-- name    : SmallAngleCliffT_MixedApprox
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:57.294765+00:00
-- url     : https://prove2.me/theorems/fe72e529-08e0-5b76-a0bb-ded632f51eff
-- title:
--   The mixed approximation of Kliuchnikov et al. with identity under-rotation, $p'$ (Eq. (F4)), and its diamond-norm error $\varepsilon_\diamond$ (Eq. (6))
-- statement:
--   Let $\theta,r,\varphi\in\mathbb R$ and $U\in SU(2)$ an over-rotation (with top-left entry $re^{i\varphi}$ in the theorems that use it).
--
--   1. The probability of the over-rotation in the mixed approximation of Kliuchnikov et al. [19, Appendix C], with the identity as under-rotation, is (Eq. (F4))
--   $$p'=\frac{\sin2\theta}{\sin2\theta+r^2\sin(2(\varphi-\theta))}.$$
--   2. The mixed channel with probability $q$ is $\tilde{\mathcal Z}(\rho)=q\,\mathcal T_U(\rho)+(1-q)\,\rho$.
--   3. The diamond-norm distance of two maps $\Phi,\Psi$ on $2\times2$ complex matrices is $\|\Phi-\Psi\|_\diamond$, with $\|\Lambda\|_\diamond=\sup_{\|Y\|_1\le1}\|(\mathrm{id}\otimes\Lambda)(Y)\|_1$ and the full trace norm $\|Y\|_1=\operatorname{Tr}\sqrt{Y^\dagger Y}$ (no factor $1/2$).
--   4. The diamond-norm error of the mixed approximation is (Eq. (6)) $\varepsilon_\diamond=\|p'\mathcal T_U+(1-p')\,\mathrm{id}-\mathcal Z_\theta\|_\diamond$.
--
--   These are the quantities of the probabilistic scheme that Proposition 1 compares with the quasi-probability method.
--
--   **Formalization Note** The diamond norm is the published unhalved `RandomDimReduction.Channel.diamond` (reference system of the input dimension $2$, inputs of trace norm at most $1$), valued in $[0,\infty]$; it is finite on linear maps and `toReal` reads off its value. For the difference of two channels this equals the supremum over all reference dimensions and density operators of Eq. (6). $\varepsilon_\diamond$ is the diamond norm itself, not the closed form (F13) quoted from [19]. The parameters $(r,\varphi)$ of $p'$ are passed separately; the theorems tie them to $U$ by $U_{00}=re^{i\varphi}$.
-- source:
--   Bothe, Sünderhauf, Witham, Campbell, Blunt, arXiv:2605.31544v2, Eq. (F4), p. 38; Eq. (6), p. 4

import Mathlib
import Definitions.hex_bd.hex_b0.Def_SmallAngleCliffT_Basic
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

/-!
# The mixed approximation of Kliuchnikov et al. with identity under-rotation, and its
diamond-norm error

Bothe, Sünderhauf, Witham, Campbell, Blunt, arXiv:2605.31544v2, Appendix F (Eq. (F4), p. 38) and
Eq. (6) (p. 4).

With the under-rotation the identity and an over-rotation `U ∈ SU(2)` with top-left entry
`u = r e^{iφ}`, the mixed approximation of [19, Appendix C] uses the twirled over-rotation with
probability `p′ = sin 2θ / (sin 2θ + r² sin(2(φ − θ)))` (Eq. (F4)) and the identity with
probability `1 − p′`. Its diamond-norm error is `ε_⋄ = ‖Z̃_θ − Z_θ‖_⋄` (Eq. (6)), where the diamond
norm is the published unhalved one, `‖Φ‖_⋄ = sup_{‖Y‖₁ ≤ 1} ‖(id ⊗ Φ)(Y)‖₁` with the full trace norm
`‖Y‖₁ = Tr √(Y†Y)` (no factor `1/2`, so `ε_⋄ ≤ 2` for two channels).
-/

noncomputable section

namespace SmallAngleCliffT

/-- Eq. (F4): the probability of the over-rotation in the mixed approximation,
`p′ = sin 2θ / (sin 2θ + r² sin(2(φ − θ)))`. -/
def mixedP (θ r φ : ℝ) : ℝ :=
  Real.sin (2 * θ) / (Real.sin (2 * θ) + r ^ 2 * Real.sin (2 * (φ - θ)))

/-- The mixed channel `Z̃(ρ) = q T_U(ρ) + (1 − q) ρ`: the twirled over-rotation `U` with
probability `q` and the identity (under-rotation) with probability `1 − q`. -/
def mixedChannel (q : ℝ) (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (q : ℂ) • twirl U ρ + ((1 - q : ℝ) : ℂ) • ρ

/-- The diamond-norm distance `‖Φ − Ψ‖_⋄` of two maps on `2 × 2` complex matrices, using the
published unhalved diamond norm (`RandomDimReduction.Channel.diamond`, valued in `ℝ≥0∞`; it is
finite on linear maps, and `toReal` reads off its value). -/
def diamondDist (Φ Ψ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (RandomDimReduction.Channel.diamond (fun ρ => Φ ρ - Ψ ρ)).toReal

/-- Eq. (6) for the mixed approximation of [19, App. C] with identity under-rotation:
`ε_⋄ = ‖p′ T_U + (1 − p′) id − Z_θ‖_⋄`, where `p′ = mixedP θ r φ` and `(r, φ)` are the modulus
and phase of the top-left entry of the over-rotation `U` (supplied by the theorem that uses it). -/
def epsDiamond (θ : ℝ) (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (r φ : ℝ) : ℝ :=
  diamondDist (mixedChannel (mixedP θ r φ) U) (rotChannel θ)

end SmallAngleCliffT


