-- Prove2me | Definitions.hex_8c.hex_53.Def_Chemotaxis_Paper3_IntervalDomainMinimalStrongDuhamel
-- name    : Chemotaxis_Paper3_IntervalDomainMinimalStrongDuhamel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:48:14.547437+00:00
-- url     : https://prove2.me/theorems/8c536705-8416-568f-931d-33552e2275bc
-- title:
--   Mass-constrained Duhamel integrand on the Neumann unit interval
-- statement:
--   On $[0,1]$, let $P_n(s)=\widehat u_n(s)-u_*\delta_{n0}$ be the perturbation coefficient in the Neumann cosine basis, with the zeroth coefficient unscaled and the positive coefficients normalized by a factor of $2$. Write $g_n$ for the full diagonal linearized growth rate about the constant state $(u_*,v_*)$ and $S_n(s)$ for the cosine coefficient of the chemotactic and logistic source. The exact nonlinear remainder is $R_n(s)=S_n(s)-((n\pi)^2+g_n)P_n(s)$. It is the sum of the chemotactic remainder after removal of the eliminated linear chemotactic contribution and the logistic remainder after removal of the linear reaction contribution.
--
--   Two auxiliary facts identify the zeroth mode. If both logistic coefficients vanish, then $R_0(s)=0$ for every real $s$, without a solution hypothesis. Independently, if $(u,v)$ is a classical solution up to time $T$ and $\int_0^1u(s,x)\,dx=u_*$ for every $s>0$, then $P_0(s)=0$ for every $0<s<T$. Here a classical solution has $T>0$ and classical regularity, with $u>0$ and $v\ge0$ on the closed interval at each time in $(0,T)$. Its population equation consists of diffusion, chemotactic flux divergence, and logistic reaction, and its chemical equation is $0=v_{xx}-\mu v+\nu u^\gamma$ in the interior. Both fields satisfy homogeneous Neumann conditions at both endpoints throughout $(0,T)$.
--
--   With both logistic coefficients zero, assume that $(u_*,v_*)$ is a constant equilibrium and that the linearized growth rates have a mass-constrained spectral gap $\eta>0$, so that $g_n\le-\eta$ for every $n\ge1$. Fix real $a,t$ and $\sigma>0$, and suppose $\sum_{n\ge0}|R_n(r)|^2<\infty$ for every $r\in(a,t)$. The source restricted to $(a,t)$ and extended by zero has finite $X_2^\sigma$ energy after diagonal propagation for every real $s$. With $w_{\sigma,n}$ denoting the coefficient weight whose square gives the fractional-power energy weight, the resulting weighted Duhamel integrand $F$ takes values in complex $\ell^2$ and satisfies
--   $$
--   F_n(s)=\begin{cases}
--   w_{\sigma,n}e^{(t-s)g_n}R_n(s)&a<s<t,\\
--   0&s\notin(a,t),
--   \end{cases}
--   \qquad
--   \|F(s)\|_{\ell^2}\le C(t-s)^{-\sigma}e^{-\eta(t-s)/2}\|R(s)\|_{\ell^2}\quad(a<s<t).
--   $$
--   The positive smoothing constant $C$ depends only on the model parameters, the equilibrium, the gap, and $\sigma$. The pointwise estimate is stated on $(a,t]$ with the real-power convention $0^{-\sigma}=0$ at $s=t$, where $F(t)=0$ and no square summability of $R(t)$ is required. If $(u,v)$ is a classical solution with $m=1$, $0<a\le t<T$, and $0<\sigma<1$, and if there is a $B\ge0$ such that $\|R(s)\|_{\ell^2}\le B$ for every $s\in(a,t)$, then $F$ is Bochner integrable over $[a,t]$ with respect to Lebesgue measure.
--
--   The zeroth-mode identities separate the absence of mean nonlinear forcing from the physical mass condition on the perturbation. The smoothing and integrability statements make the nonlinear term of the restarted Duhamel formula well defined as an integral in weighted coefficient space on the subspace with vanishing zeroth mode.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalStrongDuhamel.lean, lines 28-319, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_59.hex_fd.Def_Chemotaxis_PDE_RestartedMildSmoothing
import Definitions.hex_a6.hex_af.Def_Chemotaxis_Paper2_IntervalConjugateSourceTransferIdentities
import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_7f.hex_9d.Def_Chemotaxis_Paper3_IntervalDomainDuhamelDecomposition
import Definitions.hex_96.hex_bf.Def_Chemotaxis_Paper3_IntervalDomainMinimalLinearizedNormSmoothing
import Definitions.hex_43.hex_53.Def_Chemotaxis_Paper3_IntervalDomainStrongDuhamel
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- With no reaction, the exact full nonlinear remainder has zero mean. -/
@[simp] theorem paper3FullModeNonlinearRemainderCoeffM_zero_of_minimal
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0)
    (uStar vStar : ℝ) (u v : ℝ → intervalDomainPoint → ℝ) (t : ℝ) :
    paper3FullModeNonlinearRemainderCoeffM
      p uStar vStar u v t 0 = 0 := by
  rw [paper3FullModeNonlinearRemainderCoeffM_eq_parts,
    paper3ChemotaxisRemainderCoeffM_zero]
  simp only [paper3LogisticRemainderCoeffM, logisticLiftedM, ha, hb,
    zero_mul, sub_self, mul_zero, add_zero]
  have hliftZero : intervalDomainLift
      (fun _ : intervalDomainPoint => (0 : ℝ)) = fun _ => 0 := by
    funext x
    simp [intervalDomainLift]
  rw [hliftZero,
    Chemotaxis.Paper2.IntervalConjugateSourceTransfer.cosineCoeffs_zero_fun]
  simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Physical mass compatibility removes the zeroth perturbation coefficient
at every positive classical time. -/
theorem intervalDomainPerturbationCosineCoeff_zero_of_physicalMass
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar) :
    intervalDomainPerturbationCosineCoeff uStar (u t) 0 = 0 := by
  have hphi : IntervalIntegrable
      (fun x => intervalDomainLift (u t) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn).sub
      continuousOn_const
  have hcoeff := paper3PerturbationCoeffM_eq_cosineCoeff_sub_const
    (u := u) (uStar := uStar) (t := t) 0 hphi
  change ((cosineCoeffs
    (fun x => intervalDomainLift (u t) x - uStar) 0 : ℝ) : ℂ) = 0
  rw [← hcoeff]
  have hmass' : intervalDomain.integral (u t) = uStar := by
    simpa [intervalDomain] using hmass t ht.1
  simp [paper3PerturbationCoeffM, solutionCoeffM,
    paper3EquilibriumCosineCoeff,
    intervalDomain_cosineCoeffs_zero_eq_integral (u t), hmass']
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The windowed nonlinear source belongs to `X_2^sigma` after propagation on
the mass-constrained subspace. -/
theorem paper3WindowedNonlinearCoeff_mass_X2SigmaSummable
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0)
    {uStar vStar gap sigma a t : ℝ}
    (u v : ℝ → intervalDomainPoint → ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma)
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (s : ℝ) :
    Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma
      (diagonalSemigroupCoeff
        (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
        (paper3WindowedNonlinearCoeff p uStar vStar a t u v s)) n := by
  by_cases hs : s ∈ Set.Ioo a t
  · have hsource :
        paper3WindowedNonlinearCoeff p uStar vStar a t u v s =
          fun n => ((paper3FullModeNonlinearRemainderCoeffM
            p uStar vStar u v s n : ℝ) : ℂ) := by
      funext n
      simp [paper3WindowedNonlinearCoeff, hs]
    rw [hsource]
    apply unitIntervalLinearizedMass_fractionalPower_summable
      p heq hgap hsigma (sub_pos.mpr hs.2) (hN s hs)
    simp [paper3FullModeNonlinearRemainderCoeffM_zero_of_minimal
      p ha hb uStar vStar u v s]
  · have hsource :
        paper3WindowedNonlinearCoeff p uStar vStar a t u v s = 0 := by
      funext n
      simp [paper3WindowedNonlinearCoeff, hs]
    rw [hsource]
    simp [diagonalSemigroupCoeff, fractionalPowerEnergyTerm]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Complete weighted Duhamel integrand on the neutral-mode-free subspace. -/
def paper3MassStrongDuhamelIntegrand
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0)
    {uStar vStar gap sigma a t : ℝ}
    (u v : ℝ → intervalDomainPoint → ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma)
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (s : ℝ) : CoeffL2 :=
  weightedCoeffToLp 1 sigma
    (diagonalSemigroupCoeff
      (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
      (paper3WindowedNonlinearCoeff p uStar vStar a t u v s))
    (paper3WindowedNonlinearCoeff_mass_X2SigmaSummable
      p ha hb u v heq hgap hsigma hN s)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise singular smoothing estimate for the mass-constrained Duhamel
integrand. -/
theorem paper3MassStrongDuhamelIntegrand_norm_le
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0)
    {a t sigma uStar vStar gap s : ℝ}
    (u v : ℝ → intervalDomainPoint → ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma)
    (hN : ∀ r ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v r n : ℝ) : ℂ)‖ ^ 2)
    (hs : s ∈ Set.Ioc a t) :
    ‖paper3MassStrongDuhamelIntegrand
        p ha hb u v heq hgap hsigma hN s‖ ≤
      unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma *
        (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) *
          coeffL2Norm (fun n =>
            ((paper3FullModeNonlinearRemainderCoeffM
              p uStar vStar u v s n : ℝ) : ℂ)) := by
  by_cases hst : s = t
  · subst s
    have hnot : t ∉ Set.Ioo a t := by simp
    have hintegrand : paper3MassStrongDuhamelIntegrand
        p ha hb u v heq hgap hsigma hN t = 0 := by
      ext n
      change paper3MassStrongDuhamelIntegrand
        p ha hb u v heq hgap hsigma hN t n = (0 : ℂ)
      simp [paper3MassStrongDuhamelIntegrand, weightedCoeffSequence,
        diagonalSemigroupCoeff, paper3WindowedNonlinearCoeff, hnot]
    rw [hintegrand, norm_zero]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (unitIntervalLinearizedStrongSmoothingConstant_pos
            p hgap.1 hsigma).le
          (Real.rpow_nonneg (sub_nonneg.mpr (le_refl t)) _))
        (Real.exp_nonneg _))
      (coeffL2Norm_nonneg _)
  · have hsopen : s ∈ Set.Ioo a t :=
      ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hsourceZero :
        (fun n => ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) 0 = 0 := by
      simp [paper3FullModeNonlinearRemainderCoeffM_zero_of_minimal
        p ha hb uStar vStar u v s]
    have hsmooth := unitIntervalLinearizedMass_fractionalPowerNorm_le
      p heq hgap hsigma (sub_pos.mpr hsopen.2) (hN s hsopen) hsourceZero
    have hsourceEq :
        paper3WindowedNonlinearCoeff p uStar vStar a t u v s =
          fun n => ((paper3FullModeNonlinearRemainderCoeffM
            p uStar vStar u v s n : ℝ) : ℂ) := by
      funext n
      simp [paper3WindowedNonlinearCoeff, hsopen]
    rw [show ‖paper3MassStrongDuhamelIntegrand
          p ha hb u v heq hgap hsigma hN s‖ =
        Real.sqrt (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
            (paper3WindowedNonlinearCoeff
              p uStar vStar a t u v s)) n) by
      exact norm_weightedCoeffToLp _ _ _ _]
    rw [hsourceEq]
    exact hsmooth
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- On a compact positive restart window, a bounded physical nonlinear source
makes the mass-constrained Bochner integrand interval-integrable. -/
theorem paper3MassStrongDuhamelIntegrand_intervalIntegrable
    {p : CM2Params} {T a t sigma uStar vStar gap B : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (hB : 0 ≤ B)
    (hNnorm : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ B) :
    IntervalIntegrable
      (paper3MassStrongDuhamelIntegrand
        p ha0 hb0 u v heq hgap hsigma hN) volume a t := by
  have _hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    p hm hsol
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let major : ℝ → ℝ := fun s =>
    B * Chemotaxis.PDE.restartedSmoothingKernel C sigma (gap / 2) (t - s)
  have hC : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap.1 hsigma
  have hkernel : IntervalIntegrable
      (Chemotaxis.PDE.restartedSmoothingKernel C sigma (gap / 2))
      volume 0 (t - a) :=
    Chemotaxis.PDE.restartedSmoothingKernel_intervalIntegrable_positive
      hsigma hsigma1 (by linarith [hgap.1]) (sub_nonneg.mpr hat)
  have hkernelComp : IntervalIntegrable
      (fun s => Chemotaxis.PDE.restartedSmoothingKernel
        C sigma (gap / 2) (t - s)) volume a t := by
    simpa using (hkernel.comp_sub_left t).symm
  have hmajor : IntervalIntegrable major volume a t := by
    simpa [major] using hkernelComp.const_mul B
  have hcoordAE : ∀ n : ℕ, AEStronglyMeasurable
      (fun s => weightedCoeffSequence 1 sigma
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
          (paper3WindowedNonlinearCoeff p uStar vStar a t u v s)) n)
      (volume.restrict (Set.Ioo a t)) := by
    intro n
    let actual : ℝ → ℂ := fun s => weightedCoeffSequence 1 sigma
      (diagonalSemigroupCoeff
        (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
        (fun k => ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s k : ℝ) : ℂ))) n
    have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
      p hm hsol
    have hrem := paper3FullModeNonlinearRemainderCoeffM_continuousOn
      (uStar := uStar) (vStar := vStar) hsolM ha hat htT n
    have hremC : ContinuousOn
        (fun s => ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) (Set.Icc a t) :=
      Complex.continuous_ofReal.comp_continuousOn hrem
    have hactual : ContinuousOn actual (Set.Icc a t) := by
      unfold actual weightedCoeffSequence diagonalSemigroupCoeff
      exact continuousOn_const.mul ((by fun_prop : Continuous
        (fun s : ℝ =>
          ((Real.exp ((t - s) *
            unitIntervalLinearizedGrowth p uStar vStar n) : ℝ) : ℂ))).continuousOn.mul
          hremC)
    have haeActual : AEStronglyMeasurable actual
        (volume.restrict (Set.Ioo a t)) :=
      (hactual.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo
    refine haeActual.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp [actual, weightedCoeffSequence, diagonalSemigroupCoeff,
      paper3WindowedNonlinearCoeff, hs]
  have hAE : AEStronglyMeasurable
      (paper3MassStrongDuhamelIntegrand
        p ha0 hb0 u v heq hgap hsigma hN)
      (volume.restrict (Set.Ioo a t)) := by
    exact aestronglyMeasurable_weightedCoeffToLp_of_ae
      1 sigma
      (fun s => diagonalSemigroupCoeff
        (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
        (paper3WindowedNonlinearCoeff p uStar vStar a t u v s))
      (paper3WindowedNonlinearCoeff_mass_X2SigmaSummable
        p ha0 hb0 u v heq hgap hsigma hN) hcoordAE
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hat]
  apply Integrable.mono'
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp hmajor) hAE
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hsmooth := paper3MassStrongDuhamelIntegrand_norm_le
    p ha0 hb0 u v heq hgap hsigma hN
      (show s ∈ Set.Ioc a t from ⟨hs.1, hs.2.le⟩)
  have hfactor : 0 ≤
      unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma *
        (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) := by
    exact mul_nonneg
      (mul_nonneg
        (unitIntervalLinearizedStrongSmoothingConstant_pos
          p hgap.1 hsigma).le
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
      (Real.exp_nonneg _)
  calc
    ‖paper3MassStrongDuhamelIntegrand
        p ha0 hb0 u v heq hgap hsigma hN s‖ ≤
        unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma *
          (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) *
            coeffL2Norm (fun n =>
              ((paper3FullModeNonlinearRemainderCoeffM
                p uStar vStar u v s n : ℝ) : ℂ)) := hsmooth
    _ ≤ unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma *
          (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) * B :=
      mul_le_mul_of_nonneg_left (hNnorm s hs) hfactor
    _ ≤ major s := by
      dsimp [major, C, Chemotaxis.PDE.restartedSmoothingKernel]
      have hrpow : 0 ≤ (t - s) ^ (-sigma) :=
        Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
      have hexp : 0 ≤ Real.exp (-(gap / 2) * (t - s)) :=
        Real.exp_nonneg _
      nlinarith [mul_nonneg hC.le hexp,
        mul_nonneg (add_nonneg zero_le_one hrpow) hexp,
        mul_nonneg hB (mul_nonneg hC.le hexp)]
end
end Chemotaxis.Paper3
end


