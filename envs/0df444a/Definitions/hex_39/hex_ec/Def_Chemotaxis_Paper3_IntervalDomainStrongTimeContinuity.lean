-- Prove2me | Definitions.hex_39.hex_ec.Def_Chemotaxis_Paper3_IntervalDomainStrongTimeContinuity
-- name    : Chemotaxis_Paper3_IntervalDomainStrongTimeContinuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:48:20.909256+00:00
-- url     : https://prove2.me/theorems/39ec112f-a92a-55d0-87c0-436a0dcde083
-- title:
--   Fractional Neumann graph bounds and the strong coefficient trajectory
-- statement:
--   On $[0,1]$ with homogeneous Neumann boundary conditions, let $\lambda_n=(n\pi)^2$ for $n\geq0$. For $\sigma\leq1$, if the complex coefficients at mode $n$ satisfy $b_n=-\lambda_n a_n$, then
--   $$
--   (1+\lambda_n)^{2\sigma}|a_n|^2\leq 2|a_n|^2+2|b_n|^2.
--   $$
--   If the relation holds at every mode and both sequences are square summable, then the weighted energy is summable. For a classical solution on $(0,T)$, the physical right-hand side solved for $u_{xx}$, with the chemotactic divergence represented up to the endpoints, defines a representative continuous on $[a,b]\times[0,1]$ whenever $0<a\leq b<T$. It agrees with $u_{xx}$ on $(0,T)\times(0,1)$. For every $0<t<T$, every real $u_*$ and every $n\geq0$, its cosine coefficient is $-\lambda_n$ times that of $u(t,\cdot)-u_*$. Consequently each such perturbation slice has finite fractional Neumann energy for $\sigma\leq1$. For $\sigma<1$, the strong coefficient trajectory is defined by the weighted cosine coefficients of the perturbation on $(0,T)$ and by zero outside that interval.
--
--   The auxiliary bounds identify the physical second derivative with the spectral graph data and provide the slice membership needed to define the trajectory. The zero extension imposes no continuity at the lifespan endpoints.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongTimeContinuity.lean, lines 23-407, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_cd.hex_46.Def_Chemotaxis_Paper2_IntervalChiNegH1ChemDivRepresentative
import Definitions.hex_82.hex_53.Def_Chemotaxis_Paper2_IntervalChiNegH1LiftDeriv2Transfer
import Definitions.hex_bf.hex_fa.Def_Chemotaxis_Paper2_IntervalSpectralBasicLemmas
import Definitions.hex_43.hex_53.Def_Chemotaxis_Paper3_IntervalDomainStrongDuhamel
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
open Chemotaxis.Paper2.IntervalChiNegH1LiftDeriv2Transfer
open Chemotaxis.Paper2.IntervalChiNegH1ChemDivRepresentative
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- For exponents at most one, the fractional Neumann weight is controlled by
the graph norm of the Laplacian. -/
theorem fractionalPowerEnergyTerm_le_graphEnergy
    {sigma : ℝ} (hsigma1 : sigma ≤ 1)
    (a b : ℕ → ℂ) (n : ℕ)
    (hrel : b n = -((neumannEigenvalue 1 n : ℝ) : ℂ) * a n) :
    fractionalPowerEnergyTerm 1 sigma a n ≤
      2 * ‖a n‖ ^ 2 + 2 * ‖b n‖ ^ 2 := by
  let lam := neumannEigenvalue 1 n
  have hlam0 : 0 ≤ lam := neumannEigenvalue_nonneg 1 n
  have hbase : 1 ≤ 1 + lam := by linarith
  have hexp : 2 * sigma ≤ (2 : ℝ) := by linarith
  have hweight : (1 + lam) ^ (2 * sigma) ≤ (1 + lam) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hb : ‖b n‖ ^ 2 = lam ^ 2 * ‖a n‖ ^ 2 := by
    rw [hrel]
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg hlam0]
    ring
  have hgraph : (1 + lam) ^ (2 : ℝ) * ‖a n‖ ^ 2 ≤
      2 * ‖a n‖ ^ 2 + 2 * (lam ^ 2 * ‖a n‖ ^ 2) := by
    rw [Real.rpow_two]
    nlinarith [sq_nonneg (lam - 1), sq_nonneg ‖a n‖]
  unfold fractionalPowerEnergyTerm fractionalPowerWeight
  dsimp [lam] at hweight hb hgraph ⊢
  calc
    (1 + neumannEigenvalue 1 n) ^ (2 * sigma) * ‖a n‖ ^ 2 ≤
        (1 + neumannEigenvalue 1 n) ^ (2 : ℝ) * ‖a n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
    _ ≤ 2 * ‖a n‖ ^ 2 +
        2 * (neumannEigenvalue 1 n ^ 2 * ‖a n‖ ^ 2) := hgraph
    _ = 2 * ‖a n‖ ^ 2 + 2 * ‖b n‖ ^ 2 := by rw [hb]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Square-summable coefficients and square-summable Laplacian coefficients
give membership in every fractional power below the full Laplacian domain. -/
theorem fractionalPowerEnergy_summable_of_graphCoeffs
    {sigma : ℝ} (hsigma1 : sigma ≤ 1)
    {a b : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖ ^ 2)
    (hb : Summable fun n => ‖b n‖ ^ 2)
    (hrel : ∀ n, b n = -((neumannEigenvalue 1 n : ℝ) : ℂ) * a n) :
    Summable fun n => fractionalPowerEnergyTerm 1 sigma a n := by
  apply Summable.of_nonneg_of_le
    (fun n => fractionalPowerEnergyTerm_nonneg 1 sigma a n)
    (fun n => fractionalPowerEnergyTerm_le_graphEnergy
      hsigma1 a b n (hrel n))
  exact (ha.mul_left 2).add (hb.mul_left 2)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Endpoint-safe continuous representative of the physical second spatial
derivative on positive time slabs. -/
abbrev paper3UxxPhysicalRep (p : CM2Params)
    (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  liftDeriv2PhysicalRHSWithChemRep p u
    (liftChemotaxisDivPhysicalRep p u v) t x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3UxxPhysicalRep_continuousOn_strictSlab
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {T a b : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    ContinuousOn (Function.uncurry (paper3UxxPhysicalRep p u v))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
  exact liftDeriv2PhysicalRHSWithChemRep_continuousOn_of_components
    (p := p) (u := u)
    (chemRep := liftChemotaxisDivPhysicalRep p u v)
    (s := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)
    (liftTimeDeriv_continuousOn_strictSlab_of_classicalSolution
      hsol ha hab hbT)
    (liftChemotaxisDivPhysicalRep_continuousOn_strictSlab_of_classicalSolution
      hsol ha hab hbT)
    (logisticReaction_continuousOn_strictSlab_of_classicalSolution
      hsol ha hab hbT)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3UxxPhysicalRep_eq_liftDeriv2_interior
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {T t x : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    paper3UxxPhysicalRep p u v t x = liftDeriv2 u t x := by
  have hphys :=
    liftDeriv2_eq_liftDeriv2PhysicalRHS_interior_of_classicalSolution
      hsol ht hx
  have hchem :=
    lift_chemotaxisDiv_eq_liftChemotaxisDivPhysicalRep_interior
      hsol ht hx
  rw [hphys]
  simp [paper3UxxPhysicalRep, liftDeriv2PhysicalRHS,
    liftDeriv2PhysicalRHSWithChemRep, hchem]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The endpoint-safe representative has the same Laplacian coefficient as
the physical slice, and hence is the spectral graph coefficient of the
perturbation. -/
theorem paper3UxxPhysicalRep_cosineCoeff_eq_graphCoeff
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {T t uStar : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (n : ℕ) :
    ((cosineCoeffs (paper3UxxPhysicalRep p u v t) n : ℝ) : ℂ) =
      -((neumannEigenvalue 1 n : ℝ) : ℂ) *
        intervalDomainPerturbationCosineCoeff uStar (u t) n := by
  have hC2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
  have htend := (hsol.regularity.2.2.2.1 t ht).1
  have hbc := (hsol.regularity.2.2.2.2.1 t ht).1
  have hrep : cosineCoeffs (paper3UxxPhysicalRep p u v t) n =
      cosineCoeffs (fun x => liftDeriv2 u t x) n := by
    exact Chemotaxis.Paper2.BankChemSliceFix.cosineCoeffs_congr_on_Ioo
      (fun x hx => paper3UxxPhysicalRep_eq_liftDeriv2_interior hsol ht hx) n
  have hlap : cosineCoeffs (fun x => liftDeriv2 u t x) n =
      -(unitIntervalCosineEigenvalue n) * solutionCoeffM u t n := by
    exact Chemotaxis.Paper2.IntervalChiNegH1EnergyDeriv.lapCoeff_eq_neg_lam_coeff
              (u := u) (τ := t) n hC2 htend.1 htend.2 hbc.2.1 hbc.2.2
  have hlam : neumannEigenvalue 1 n = unitIntervalCosineEigenvalue n := by
    simp [neumannEigenvalue, unitIntervalCosineEigenvalue]
  have heqzero := unitIntervalCosineEigenvalue_mul_equilibriumCoeff uStar n
  have hphi : IntervalIntegrable
      (fun x => intervalDomainLift (u t) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hC2.continuousOn.sub continuousOn_const)
  have hpert := paper3PerturbationCoeffM_eq_cosineCoeff_sub_const
    (u := u) (t := t) (uStar := uStar) n hphi
  have hreal : cosineCoeffs (paper3UxxPhysicalRep p u v t) n =
      -neumannEigenvalue 1 n *
        cosineCoeffs (fun x => intervalDomainLift (u t) x - uStar) n := by
    calc
      cosineCoeffs (paper3UxxPhysicalRep p u v t) n =
          -unitIntervalCosineEigenvalue n * solutionCoeffM u t n := by
        rw [hrep, hlap]
      _ = -unitIntervalCosineEigenvalue n *
          paper3PerturbationCoeffM u uStar t n := by
        unfold paper3PerturbationCoeffM
        nlinarith
      _ = -neumannEigenvalue 1 n *
          cosineCoeffs (fun x => intervalDomainLift (u t) x - uStar) n := by
        rw [hlam, hpert]
  simpa [intervalDomainPerturbationCosineCoeff] using congrArg Complex.ofReal hreal
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Every positive classical slice belongs to `X_2^sigma` for `sigma ≤ 1`.
The proof uses the endpoint-safe physical representative of `u_xx`; endpoint
values are irrelevant to both its `L²` class and its cosine coefficients. -/
theorem intervalDomainX2SigmaPerturbation_of_classical_positive
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {T t sigma uStar : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (hsigma1 : sigma ≤ 1) :
    IntervalDomainX2SigmaPerturbation sigma uStar (u t) := by
  let phi : ℝ → ℝ := fun x => intervalDomainLift (u t) x - uStar
  let F : ℝ → ℝ := paper3UxxPhysicalRep p u v t
  have hphiCont : ContinuousOn phi (Set.Icc (0 : ℝ) 1) := by
    dsimp [phi]
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn).sub
      continuousOn_const
  have hFjoint := paper3UxxPhysicalRep_continuousOn_strictSlab
    hsol ht.1 le_rfl ht.2
  have hFCont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    have hpair : ContinuousOn (fun x : ℝ => ((t, x) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.prodMk continuousOn_id
    have hmaps : Set.MapsTo (fun x : ℝ => ((t, x) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1)
        (Set.Icc t t ×ˢ Set.Icc (0 : ℝ) 1) := by
      intro x hx
      exact ⟨⟨le_rfl, le_rfl⟩, hx⟩
    simpa [F, Function.comp_def] using hFjoint.comp hpair hmaps
  have hphiLp : MemLp phi 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hphiCont
  have hFLp : MemLp F 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hFCont
  have hphiSumR :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hphiLp).1
  have hFSumR :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hFLp).1
  have hphiSum : Summable fun n =>
      ‖intervalDomainPerturbationCosineCoeff uStar (u t) n‖ ^ 2 := by
    simpa [intervalDomainPerturbationCosineCoeff, phi,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using hphiSumR
  have hFSum : Summable fun n =>
      ‖((cosineCoeffs F n : ℝ) : ℂ)‖ ^ 2 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hFSumR
  exact fractionalPowerEnergy_summable_of_graphCoeffs hsigma1
    hphiSum hFSum (fun n => by
      simpa [F] using
        paper3UxxPhysicalRep_cosineCoeff_eq_graphCoeff
          (uStar := uStar) hsol ht n)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Complete weighted coefficient trajectory, extended by zero outside the
positive classical time interval.  All later continuity statements restrict
back to strict positive slabs, so the extension values are immaterial. -/
def intervalDomainStrongCoeffTrajectory
    (p : CM2Params) (T sigma uStar : ℝ)
    (hsigma1 : sigma < 1)
    (u v : ℝ → intervalDomainPoint → ℝ)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (t : ℝ) : CoeffL2 :=
  if ht : t ∈ Set.Ioo (0 : ℝ) T then
    weightedCoeffToLp 1 sigma
      (intervalDomainPerturbationCosineCoeff uStar (u t))
      (intervalDomainX2SigmaPerturbation_of_classical_positive
        hsol ht hsigma1.le)
  else 0
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp] theorem intervalDomainStrongCoeffTrajectory_of_mem
    {p : CM2Params} {T sigma uStar t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hsigma1 : sigma < 1) (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    intervalDomainStrongCoeffTrajectory p T sigma uStar hsigma1 u v hsol t =
      weightedCoeffToLp 1 sigma
        (intervalDomainPerturbationCosineCoeff uStar (u t))
        (intervalDomainX2SigmaPerturbation_of_classical_positive
          hsol ht hsigma1.le) := by
  simp only [intervalDomainStrongCoeffTrajectory, dif_pos ht]
end
end Chemotaxis.Paper3
end


