-- Prove2me | Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational
-- name    : RegChannelRenyi_Variational
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:19.490861+00:00
-- url     : https://prove2.me/theorems/2c8d797d-84e5-553c-9587-9641588999a6
-- title:
--   q_s and C_s (11)-(12), V_s (32)-(33), f_{s,A} (35), confinement (Definition 3.9), N_s(T), µ_s, the Fejér kernel ω_L and entrywise matrix integrals
-- statement:
--   For linear maps $E,F:L(A)\to L(B)$, a finite reference $R$, $T>0$ on $R\otimes B$ and $\rho$ on $R\otimes A$:
--
--   - $q_s(T,\rho)=\frac1s\log\frac{\operatorname{tr}[E_R(\rho)T^s]}{\operatorname{tr}[\rho F^*_R(T)^s]}$ for $s\in(0,1)$ and $q_0(T,\rho)=\operatorname{tr}[E_R(\rho)\log T]-\operatorname{tr}[\rho\log F^*_R(T)]$ (11);
--   - $C_s(E,F)=\sup_{R,\,T>0,\,\rho\in S(RA)}q_s(T,\rho)$ (12), over every finite reference $R=\mathbb C^{k+1}$ (unrestricted dimension), with values in $[-\infty,+\infty]$;
--   - $V_s(X,\rho,\sigma)=\frac1s\log\operatorname{tr}[\rho X^s]-\log\operatorname{tr}[\sigma X]$ (32), $V_0(X,\rho,\sigma)=\operatorname{tr}[\rho\log X]+1-\operatorname{tr}[\sigma X]$ (33);
--   - $f_{s,A}(\rho)=\frac1s\frac{d}{dt}(A+t\rho)^s|_{t=0}$ ($0<s<1$), $\frac{d}{dt}\log(A+t\rho)|_{t=0}$ ($s=0$) (35), derivatives taken entrywise;
--   - Definition 3.9: a Hermitian $Z$ is confined to width $L\ge0$ for a Hermitian $Y$ if $\operatorname{supp}Z\subseteq\operatorname{ran}1_{[x,x+L]}(Y)$ for some $x\in\mathbb R$;
--   - $N_s(T)=A^{-s/2}E^*_R(T^s)A^{-s/2}$ with $A=F^*_R(T)$; $\mu_s(t)=\frac2{s\cosh(2\pi t/s)}$ (107); $\omega_L(t)=\frac{2\sin^2(Lt/2)}{\pi Lt^2}$ (116) (value $0$ at the single point $t=0$);
--   - a probability density on $\mathbb R$ is measurable, nonnegative, Lebesgue integrable with integral one; the integral of a matrix-valued function is taken entrywise.
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Equations (11)-(12), p. 3; (32)-(33), (35), p. 5; Definition 3.9, p. 9; Lemma 3.13, p. 11; Lemma 3.14, p. 12

import Mathlib
import Definitions.hex_4d.hex_5f.Def_RegChannelRenyi_ChannelDiv

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap

noncomputable section

open Classical

/-!
The variational quantities of Section 3 (Schmitt–Sutter, arXiv:2609.29885v1, pp. 3-12).

* `qfun E F s T ρ` is `q_s(T, ρ)` of Equation (11) for a finite reference `R = r`, a test
  `T > 0` on `R ⊗ B` and `ρ` on `R ⊗ A`:
  `q_s = (1/s) log(tr[E_R(ρ) T^s] / tr[ρ F*_R(T)^s])` for `s ∈ (0,1)`,
  `q_0 = tr[E_R(ρ) log T] − tr[ρ log F*_R(T)]`.
* `Cvar E F s` is `C_s(E,F)` of Equation (12): the supremum of `q_s` over every finite reference
  `R = ℂ^{k+1}` (`k : ℕ`, dimension unrestricted, p. 3), every `T > 0` and every density matrix `ρ`.
* `Vfun s X ρ σ` is `V_s` of (32)-(33); `fsA s A ρ` is `f_{s,A}(ρ)` of (35) (the derivative at
  `t = 0`, taken entrywise).
* `IsConfined Z Y L` is Definition 3.9.
* `Nop E F s T` is `N_s(T) = A^{−s/2} E*_R(T^s) A^{−s/2}` with `A = F*_R(T)` (p. 4 and Lemma 3.13).
* `muDensity s` (107) and `fejer L` (116) are the densities of Lemmas 3.13 and 3.14
  (`fejer L 0 = 0` by Lean's `x / 0 = 0`: a single point, irrelevant for every integral).
* `matIntegral f` is the Bochner integral of a matrix-valued function, taken entrywise.
-/

namespace RegChannelRenyi

variable {a b d r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]

/-- `q_s(T, ρ)` of Equation (11) (with `q_0` at `s = 0`), for the pair `(E, F)` and the
reference `r`; `F*_R = (I_R ⊗ F)*`. -/
def qfun (E F : MatrixMap a b ℂ) (s : ℝ) (T : Matrix (r × b) (r × b) ℂ)
    (ρ : Matrix (r × a) (r × a) ℂ) : ℝ :=
  if s = 0 then
    (idTensor r E ρ * mlog T).trace.re - (ρ * mlog (adjointMap (idTensor r F) T)).trace.re
  else
    (1 / s) * Real.log ((idTensor r E ρ * mpow T s).trace.re /
      (ρ * mpow (adjointMap (idTensor r F) T) s).trace.re)

/-- `C_s(E,F) = sup_{R, T > 0, ρ ∈ S(RA)} q_s(T, ρ)`, Equation (12); `Cvar E F 0 = C_0(E,F)`. -/
def Cvar (E F : MatrixMap a b ℂ) (s : ℝ) : EReal :=
  ⨆ (k : ℕ) (T : Matrix (Fin (k + 1) × b) (Fin (k + 1) × b) ℂ) (_ : T.PosDef)
    (ρ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ) (_ : IsDensity ρ),
    ((qfun E F s T ρ : ℝ) : EReal)

/-- `V_s(X, ρ, σ)` of Equations (32) (`s ∈ (0,1)`) and (33) (`s = 0`). -/
def Vfun (s : ℝ) (X ρ σ : Matrix d d ℂ) : ℝ :=
  if s = 0 then (ρ * mlog X).trace.re + 1 - (σ * X).trace.re
  else (1 / s) * Real.log (ρ * mpow X s).trace.re - Real.log (σ * X).trace.re

/-- `f_{s,A}(ρ)` of Equation (35): `(1/s) d/dt (A + tρ)^s |_{t=0}` for `0 < s < 1` and
`d/dt log(A + tρ) |_{t=0}` for `s = 0` (derivatives of the matrix entries in `t ∈ ℝ`). -/
def fsA (s : ℝ) (A ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  if s = 0 then Matrix.of fun i j => deriv (fun t : ℝ => mlog (A + (t : ℂ) • ρ) i j) 0
  else Matrix.of fun i j => (1 / s : ℂ) * deriv (fun t : ℝ => mpow (A + (t : ℂ) • ρ) s i j) 0

/-- Definition 3.9: a Hermitian `Z` is confined to width `L ≥ 0` for a Hermitian `Y` if
`supp Z ⊆ ran 1_{[x, x+L]}(Y)` for some `x ∈ ℝ` (`supp Z = ran Z` for Hermitian `Z`). -/
def IsConfined (Z Y : Matrix d d ℂ) (L : ℝ) : Prop :=
  Z.IsHermitian ∧ Y.IsHermitian ∧ 0 ≤ L ∧
    ∃ x : ℝ, LinearMap.range Z.mulVecLin ≤
      LinearMap.range (specProj (Set.Icc x (x + L)) Y).mulVecLin

/-- `N_s(T) = A^{−s/2} E*_R(T^s) A^{−s/2}` with `A = F*_R(T)`. -/
def Nop (E F : MatrixMap a b ℂ) (s : ℝ) (T : Matrix (r × b) (r × b) ℂ) :
    Matrix (r × a) (r × a) ℂ :=
  mpow (adjointMap (idTensor r F) T) (-s / 2) * adjointMap (idTensor r E) (mpow T s) *
    mpow (adjointMap (idTensor r F) T) (-s / 2)

/-- `µ_s(t) = 2 / (s cosh(2πt/s))`, Equation (107). -/
def muDensity (s t : ℝ) : ℝ :=
  2 / (s * Real.cosh (2 * Real.pi * t / s))

/-- The Fejér kernel `ω_L(t) = 2 sin²(Lt/2) / (π L t²)`, Equation (116). -/
def fejer (L t : ℝ) : ℝ :=
  2 * Real.sin (L * t / 2) ^ 2 / (Real.pi * L * t ^ 2)

/-- A probability density on `ℝ`: measurable, nonnegative, Lebesgue integrable, integral one. -/
def IsProbDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ t, 0 ≤ f t) ∧ MeasureTheory.Integrable f ∧ ∫ t, f t = 1

/-- Entrywise Bochner integral `∫_ℝ f(t) dt` of a matrix-valued function. -/
def matIntegral (f : ℝ → Matrix d d ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j => ∫ t, f t i j

/-- Entrywise integrability of a matrix-valued function. -/
def MatIntegrable (f : ℝ → Matrix d d ℂ) : Prop :=
  ∀ i j, MeasureTheory.Integrable fun t => f t i j

end RegChannelRenyi


