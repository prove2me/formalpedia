-- Prove2me | Definitions.hex_96.hex_bf.Def_Chemotaxis_Paper3_IntervalDomainMinimalLinearizedNormSmoothing
-- name    : Chemotaxis_Paper3_IntervalDomainMinimalLinearizedNormSmoothing
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:57.294538+00:00
-- url     : https://prove2.me/theorems/96bf0a98-de8f-502e-b995-c03da7ede929
-- title:
--   Fractional-power smoothing for the mass-constrained Neumann linearization on the unit interval
-- statement:
--   Consider the parabolic–elliptic chemotaxis linearization on $(0,1)$ with homogeneous Neumann boundary conditions. The model parameters consist of a positive integer $N$ and real parameters satisfying $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$, with no sign restriction on $\chi_0$. A constant equilibrium $(u_*,v_*)$ satisfies $u_*>0$, $v_*\ge 0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. The Neumann eigenvalues for an interval of length $L$ are $(n\pi/L)^2$ for integers $n\ge 0$. At $L=1$ this gives $\lambda_n=n^2\pi^2$, with $\lambda_0=0$ and $\lambda_n\ge\pi^2>0$ for every $n\ge 1$. The scalar growth rate of mode $n$ is $g_n=-\lambda_n+\chi_0\nu\gamma u_*^{m+\gamma-1}\lambda_n/\bigl((1+v_*)^\beta(\mu+\lambda_n)\bigr)-a\alpha$. The diagonal evolution is $(T(t)c)_n=e^{tg_n}c_n$ for complex coefficient sequences $c$. A spectral upper bound $\omega$ requires $g_n\le\omega$ for every $n\ge 1$, so a gap of size $d$ requires $d>0$ and $g_n\le-d$ for every $n\ge 1$, with no bound imposed on $g_0$.
--
--   The fractional energy summand at order $s\in\mathbb R$ is the squared coefficient modulus times the shifted weight $(1+(n\pi/L)^2)^{2s}$. These summands are nonnegative. On the unit interval their sum is denoted by $E_s(c)$ when finite, and $X_2^s$ is the coefficient space of finite energy with norm $E_s(c)^{1/2}$. At order zero the energy is exactly $\sum_{n\ge 0}|c_n|^2$, whose square root is the coefficient $\ell^2$ norm. Set $B=1+\left|\chi_0\nu\gamma u_*^{m+\gamma-1}/(1+v_*)^\beta\right|$, $\eta=d/(2(d+B))$, and $C_r=(r/(e\eta))^r$. The auxiliary constant is positive for $d>0$ and $r>0$, and for $t>0$ the identity $(r/(e\eta t))^r=C_rt^{-r}$ separates the time singularity from the constant.
--
--   Fix such an equilibrium and spectral gap. For every $\sigma>0$, every $t>0$, and every $c\in\ell^2$ with $c_0=0$, the order-$\sigma$ energy summands of $T(t)c$ are summable and satisfy
--   $$
--   \left(\sum_{n\ge 0}(1+\lambda_n)^{2\sigma}|(T(t)c)_n|^2\right)^{1/2}
--   \le C_\sigma t^{-\sigma}e^{-dt/2}\left(\sum_{n\ge 0}|c_n|^2\right)^{1/2}.
--   $$
--   The auxiliary modewise estimate holds for every real base order $s$, every gain $\theta>0$, every $t>0$, and every sequence with $c_0=0$, without a summability assumption. For every $n\ge 0$, the evolved order-$(s+\theta)$ summand is bounded above by the initial order-$s$ summand times $(C_\theta t^{-\theta}e^{-dt/2})^2$. If the initial order-$s$ summands are summable, the evolved summands are also summable and the same factor bounds the total energy by $E_{s+\theta}(T(t)c)\le (C_\theta t^{-\theta}e^{-dt/2})^2E_s(c)$.
--
--   The result gives a positive-time map from the zero-mean $L^2$ subspace into $X_2^\sigma$, quantifying the gain of fractional regularity by $t^{-\sigma}$ and the decay by $e^{-dt/2}$. The zero-mean restriction removes the constant Neumann mode from the estimate.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalLinearizedNormSmoothing.lean, lines 20-108, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_24.hex_5e.Def_Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.PDE.FractionalPower
noncomputable section
/-- Mass-constrained `L² -> X_2^sigma` smoothing. -/
theorem unitIntervalLinearizedMass_fractionalPowerNorm_le
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (ht : 0 < t)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ => ‖a n‖ ^ 2)
    (ha0 : a 0 = 0) :
    Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
      unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma * t ^ (-sigma) *
        Real.exp (-(gap / 2) * t) * coeffL2Norm a := by
  have haEnergy : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 0 a n := by
    simpa [fractionalPowerEnergyTerm, fractionalPowerWeight] using ha
  have henergy := unitIntervalLinearized_fractionalPowerEnergy_le_on_nonzero
    p heq hgap hsigma ht haEnergy ha0
  rw [unitInterval_fractionalPowerEnergy_zero_eq_coeffL2Energy] at henergy
  let K := unitIntervalLinearizedStrongSmoothingConstant
      p uStar vStar gap sigma * t ^ (-sigma) *
        Real.exp (-(gap / 2) * t)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg
      (mul_nonneg
        (unitIntervalLinearizedStrongSmoothingConstant_pos
          p hgap.1 hsigma).le
        (Real.rpow_nonneg ht.le _))
      (Real.exp_nonneg _)
  have hfactor :
      (sigma /
          (Real.exp 1 *
            ((gap /
              (2 *
                (gap +
                  (|p.χ₀ * p.ν * p.γ *
                      uStar ^ (p.m + p.γ - 1) /
                    (1 + vStar) ^ p.β| + 1)))) * t))) ^ sigma *
          Real.exp (-(gap / 2) * t) = K := by
    rw [unitIntervalLinearized_smoothing_factor_eq p hgap.1 hsigma ht]
  rw [hfactor] at henergy
  have hroot := Real.sqrt_le_sqrt henergy
  unfold coeffL2Norm
  calc
    Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
        Real.sqrt (K ^ 2 * coeffL2Energy a) := by simpa using hroot
    _ = K * Real.sqrt (coeffL2Energy a) := by
      rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
    _ = _ := rfl
/-- Positive time maps a zero-mean `L²` sequence into the strong space. -/
theorem unitIntervalLinearizedMass_fractionalPower_summable
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (ht : 0 < t)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ => ‖a n‖ ^ 2)
    (ha0 : a 0 = 0) :
    Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 sigma
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) t a) n := by
  have haEnergy : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 0 a n := by
    simpa [fractionalPowerEnergyTerm, fractionalPowerWeight] using ha
  let K : ℝ :=
    ((sigma /
        (Real.exp 1 *
          ((gap /
            (2 *
              (gap +
                (|p.χ₀ * p.ν * p.γ *
                    uStar ^ (p.m + p.γ - 1) /
                  (1 + vStar) ^ p.β| + 1)))) * t))) ^ sigma *
      Real.exp (-(gap / 2) * t)) ^ 2
  have hmajor : Summable fun n : ℕ =>
      K * fractionalPowerEnergyTerm 1 0 a n := haEnergy.mul_left K
  apply Summable.of_nonneg_of_le
    (fun n => fractionalPowerEnergyTerm_nonneg 1 sigma _ n)
    (fun n => ?_) hmajor
  simpa [K] using
    unitIntervalLinearized_fractionalPowerEnergyTerm_le_on_nonzero
      p heq hgap hsigma ht (sigma := 0) ha0 n
end
end Chemotaxis.Paper3
end


