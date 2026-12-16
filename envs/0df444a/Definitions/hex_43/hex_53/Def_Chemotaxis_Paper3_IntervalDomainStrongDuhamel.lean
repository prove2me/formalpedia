-- Prove2me | Definitions.hex_43.hex_53.Def_Chemotaxis_Paper3_IntervalDomainStrongDuhamel
-- name    : Chemotaxis_Paper3_IntervalDomainStrongDuhamel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:20:57.653067+00:00
-- url     : https://prove2.me/theorems/4353b67e-e3a2-5e6b-a85f-e466f484f0c4
-- title:
--   Neumann cosine representation of the nonlinear restart formula
-- statement:
--   An auxiliary identity identifies each physical perturbation coefficient with the corresponding cosine coefficient of $u(t,\cdot)-u_*$ when the perturbation is integrable. The definitions introduce the full nonlinear coefficient in complex coefficient space, set it to zero outside the open restart window $(a,t)$, and form the weighted Duhamel integrand from its linear propagation. The propagated source belongs to $X_2^\sigma$ at each time argument under the stated smoothing and summability hypotheses. For a classical Neumann solution on $[0,1]$ with $m=1$ and $0<a\le t<T$, the auxiliary restart theorem gives, for each $n\in\mathbb N$,
--   $$
--   y_n(t)=e^{\lambda_n(t-a)}y_n(a)+\int_a^t e^{\lambda_n(t-s)}F_n^{(a,t)}(s)\,ds,
--   $$
--   where $y_n$ is the perturbation coefficient, $\lambda_n$ is the linear growth rate of the mode, and $F_n^{(a,t)}$ is the windowed nonlinear coefficient.
--
--   These objects express the positive-time restart in coefficient space and avoid evaluating the singular smoothing factor at the terminal time without changing the time integral.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongDuhamel.lean, lines 21-582, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_57.hex_39.Def_Chemotaxis_PDE_Interval_WeightedCoefficientSpace
import Definitions.hex_8c.hex_e5.Def_Chemotaxis_Paper2_IntervalDomainResolverStrictPos
import Definitions.hex_24.hex_47.Def_Chemotaxis_Paper3_IntervalDomainEllipticRemainderCoeffs
import Definitions.hex_4a.hex_8d.Def_Chemotaxis_Paper3_IntervalDomainFullModeDuhamel
import Definitions.hex_f9.hex_14.Def_Chemotaxis_Paper3_IntervalDomainLinearizationAtUnitExponent
import Definitions.hex_24.hex_5e.Def_Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
import Definitions.hex_5a.hex_1c.Def_Chemotaxis_Paper3_StrongExponentialStability
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The physical perturbation coefficient agrees with the modal coefficient
used in the faithful PDE restart formula. -/
theorem paper3PerturbationCoeffM_eq_cosineCoeff_sub_const
    {u : ℝ → intervalDomainPoint → ℝ} {t uStar : ℝ} (n : ℕ)
    (hphi : IntervalIntegrable
      (fun x => intervalDomainLift (u t) x - uStar) volume 0 1) :
    paper3PerturbationCoeffM u uStar t n =
      cosineCoeffs (fun x => intervalDomainLift (u t) x - uStar) n := by
  let phi : ℝ → ℝ := fun x => intervalDomainLift (u t) x - uStar
  have hconst : IntervalIntegrable (fun _ : ℝ => uStar) volume 0 1 :=
    intervalIntegrable_const
  have hadd := cosineCoeffs_add_of_intervalIntegrable n hphi hconst
  have hpoint : ∀ x, phi x + uStar = intervalDomainLift (u t) x := by
    intro x
    simp [phi]
  rw [paper3PerturbationCoeffM]
  change cosineCoeffs (intervalDomainLift (u t)) n -
      paper3EquilibriumCosineCoeff uStar n = cosineCoeffs phi n
  have heq : cosineCoeffs (intervalDomainLift (u t)) n =
      cosineCoeffs (fun x => phi x + uStar) n := by
    apply congrArg (fun f : ℝ → ℝ => cosineCoeffs f n)
    funext x
    exact (hpoint x).symm
  rw [heq, hadd]
  have hc := Chemotaxis.IntervalDomainResolverStrictPos.cosineCoeffs_const
    uStar n
  unfold paper3EquilibriumCosineCoeff
  rw [← hc]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Full nonlinear coefficient, viewed in the complex coefficient space and
cut off outside the open restart window.  Endpoint replacement is essential:
the `L² -> X^sigma` smoothing factor is singular at `s=t`, while a single
endpoint has no effect on the interval integral. -/
def paper3WindowedNonlinearCoeff
    (p : CM2Params) (uStar vStar a t : ℝ)
    (u v : ℝ → intervalDomainPoint → ℝ) (s : ℝ) (n : ℕ) : ℂ :=
  if s ∈ Set.Ioo a t then
    ((paper3FullModeNonlinearRemainderCoeffM
      p uStar vStar u v s n : ℝ) : ℂ)
  else 0
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The windowed full nonlinear source is in `X_2^sigma` after propagation
for every time argument.  Inside the window this is the full-mode
`L² -> X^sigma` estimate; outside it the source is zero. -/
theorem paper3WindowedNonlinearCoeff_X2SigmaSummable
    (p : CM2Params) {uStar vStar gap sigma a t : ℝ}
    (u v : ℝ → intervalDomainPoint → ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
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
    exact unitIntervalLinearized_fractionalPower_summable_full
      p heq hgap hsigma (sub_pos.mpr hs.2) (hN s hs)
  · have hsource :
        paper3WindowedNonlinearCoeff p uStar vStar a t u v s = 0 := by
      funext n
      simp [paper3WindowedNonlinearCoeff, hs]
    rw [hsource]
    simp [diagonalSemigroupCoeff, fractionalPowerEnergyTerm]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The complete weighted coefficient-space Duhamel integrand on a positive
restart window. -/
def paper3StrongDuhamelIntegrand
    (p : CM2Params) {uStar vStar gap sigma a t : ℝ}
    (u v : ℝ → intervalDomainPoint → ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma)
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (s : ℝ) : CoeffL2 :=
  weightedCoeffToLp 1 sigma
    (diagonalSemigroupCoeff
      (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
      (paper3WindowedNonlinearCoeff p uStar vStar a t u v s))
    (paper3WindowedNonlinearCoeff_X2SigmaSummable
      p u v heq hgap hsigma hN s)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Coordinate form of the physical restart formula with the endpoint-safe
windowed nonlinear source. -/
theorem intervalDomainPerturbationCosineCoeff_full_restart_windowed
    {p : CM2Params} {T a t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (n : ℕ) :
    intervalDomainPerturbationCosineCoeff uStar (u t) n =
      diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
          (intervalDomainPerturbationCosineCoeff uStar (u a)) n +
        ∫ s in a..t,
          diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
            (paper3WindowedNonlinearCoeff
              p uStar vStar a t u v s) n := by
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    p hm hsol
  have haT : a < T := lt_of_le_of_lt hat htT
  have ht0 : 0 < t := lt_of_lt_of_le ha hat
  have hphiA : IntervalIntegrable
      (fun x => intervalDomainLift (u a) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hsol.regularity.2.2.2.2.1 a ⟨ha, haT⟩).1.1.continuousOn).sub
      continuousOn_const
  have hphiT : IntervalIntegrable
      (fun x => intervalDomainLift (u t) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.continuousOn).sub
      continuousOn_const
  have hmodal := paper3PerturbationCoeffM_full_restart
    (uStar := uStar) (vStar := vStar) hsolM ha hat htT n
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hmodal
  push_cast at hcast
  rw [← intervalIntegral.integral_ofReal] at hcast
  have hwindow :
      (∫ s in a..t,
        diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
          (paper3WindowedNonlinearCoeff p uStar vStar a t u v s) n) =
      ∫ s in a..t,
        ((Real.exp ((t - s) *
              unitIntervalLinearizedGrowth p uStar vStar n) *
            paper3FullModeNonlinearRemainderCoeffM
              p uStar vStar u v s n : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne t] with s hst hs
    rw [Set.uIoc_of_le hat] at hs
    have hsopen : s ∈ Set.Ioo a t := ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    simp [diagonalSemigroupCoeff, paper3WindowedNonlinearCoeff, hsopen]
  rw [hwindow]
  unfold intervalDomainPerturbationCosineCoeff
  unfold diagonalSemigroupCoeff
  simp only
  rw [← paper3PerturbationCoeffM_eq_cosineCoeff_sub_const n hphiT,
    ← paper3PerturbationCoeffM_eq_cosineCoeff_sub_const n hphiA]
  simpa [diagonalSemigroupCoeff] using hcast
end
end Chemotaxis.Paper3
end


