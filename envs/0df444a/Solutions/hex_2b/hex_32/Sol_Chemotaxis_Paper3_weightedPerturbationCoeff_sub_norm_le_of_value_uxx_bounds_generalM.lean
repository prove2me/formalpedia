-- Prove2me | solution 1 for Chemotaxis.Paper3.weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds_generalM
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:05:50.092034+00:00
-- url     : https://prove2.me/submissions/405cd742-ddb7-4e50-80a8-8e860d7197de

import Definitions.hex_25.hex_56.Def_Chemotaxis_Paper3_IntervalDomainNonlinearStrongEstimate
import Definitions.hex_01.hex_ee.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceMembershipGeneralM
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Subtractivity under the same minimal interval-integrability hypothesis. -/
theorem cosineCoeffs_sub_of_intervalIntegrable
    {f g : ℝ → ℝ} (k : ℕ)
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    cosineCoeffs (fun x => f x - g x) k =
      cosineCoeffs f k - cosineCoeffs g k := by
  have hneg : IntervalIntegrable (fun x => -g x) volume 0 1 := hg.neg
  rw [show (fun x => f x - g x) = (fun x => f x + (-g x)) by
    funext x
    ring]
  rw [cosineCoeffs_add_of_intervalIntegrable k hf hneg]
  rw [show cosineCoeffs (fun x => -g x) k = -cosineCoeffs g k by
    simpa using cosineCoeffs_const_mul_of_intervalIntegrable (-1) k hg]
  ring
end
end Chemotaxis.Paper3
end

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
theorem fractionalPowerEnergy_tsum_le_graphCoeffs
    {sigma : ℝ} (hsigma1 : sigma ≤ 1)
    {a b : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖ ^ 2)
    (hb : Summable fun n => ‖b n‖ ^ 2)
    (hrel : ∀ n, b n = -((neumannEigenvalue 1 n : ℝ) : ℂ) * a n) :
    (∑' n, fractionalPowerEnergyTerm 1 sigma a n) ≤
      2 * (∑' n, ‖a n‖ ^ 2) + 2 * (∑' n, ‖b n‖ ^ 2) := by
  have henergy := fractionalPowerEnergy_summable_of_graphCoeffs
    hsigma1 ha hb hrel
  have hmajor : Summable fun n =>
      2 * ‖a n‖ ^ 2 + 2 * ‖b n‖ ^ 2 :=
    (ha.mul_left 2).add (hb.mul_left 2)
  have hle := henergy.tsum_le_tsum
    (fun n => fractionalPowerEnergyTerm_le_graphEnergy
      hsigma1 a b n (hrel n)) hmajor
  rw [Summable.tsum_add (ha.mul_left 2) (hb.mul_left 2),
    ha.tsum_mul_left, hb.tsum_mul_left] at hle
  exact hle
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Any continuous closed-interval representative of the faithful population
Laplacian has the spectral graph coefficient of the perturbation. -/
theorem paper3UxxSlabRep_cosineCoeff_eq_graphCoeff_generalM
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {T t uStar : ℝ} {F : ℝ → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hF_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, F x = liftDeriv2 u t x)
    (n : ℕ) :
    ((cosineCoeffs F n : ℝ) : ℂ) =
      -((neumannEigenvalue 1 n : ℝ) : ℂ) *
        intervalDomainPerturbationCosineCoeff uStar (u t) n := by
  have hC2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
  have htend := (hsol.regularity.2.2.2.1 t ht).1
  have hbc := (hsol.regularity.2.2.2.2.1 t ht).1
  have hrep : cosineCoeffs F n =
      cosineCoeffs (fun x => liftDeriv2 u t x) n :=
    Chemotaxis.Paper2.BankChemSliceFix.cosineCoeffs_congr_on_Ioo hF_eq n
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
    exact hC2.continuousOn.sub continuousOn_const
  have hpert := paper3PerturbationCoeffM_eq_cosineCoeff_sub_const
    (u := u) (t := t) (uStar := uStar) n hphi
  have hreal : cosineCoeffs F n =
      -neumannEigenvalue 1 n *
        cosineCoeffs (fun x => intervalDomainLift (u t) x - uStar) n := by
    calc
      cosineCoeffs F n =
          -unitIntervalCosineEigenvalue n * solutionCoeffM u t n := by
        rw [hrep, hlap]
      _ = -unitIntervalCosineEigenvalue n *
          paper3PerturbationCoeffM u uStar t n := by
        unfold paper3PerturbationCoeffM
        nlinarith
      _ = -neumannEigenvalue 1 n *
          cosineCoeffs (fun x => intervalDomainLift (u t) x - uStar) n := by
        rw [hlam, hpert]
  simpa [intervalDomainPerturbationCosineCoeff] using
    congrArg Complex.ofReal hreal
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {T s t sigma uStar B : ℝ} {Fs Ft : ℝ → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs : s ∈ Set.Ioo (0 : ℝ) T) (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hsigma1 : sigma ≤ 1) (hB : 0 ≤ B)
    (hFsCont : ContinuousOn Fs (Set.Icc (0 : ℝ) 1))
    (hFtCont : ContinuousOn Ft (Set.Icc (0 : ℝ) 1))
    (hFsEq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Fs x = liftDeriv2 u s x)
    (hFtEq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Ft x = liftDeriv2 u t x)
    (huBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |intervalDomainLift (u s) x - intervalDomainLift (u t) x| ≤ B)
    (huxxBound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Fs x - Ft x| ≤ B) :
    ‖weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u s))
          (intervalDomainMX2SigmaPerturbation_of_classical_positive
            hsol hs hsigma1) -
        weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u t))
          (intervalDomainMX2SigmaPerturbation_of_classical_positive
            hsol ht hsigma1)‖ ≤ 4 * B := by
  let phi : ℝ → ℝ := fun x =>
    intervalDomainLift (u s) x - intervalDomainLift (u t) x
  let F : ℝ → ℝ := fun x => Fs x - Ft x
  let ac : ℕ → ℂ := fun n => ((cosineCoeffs phi n : ℝ) : ℂ)
  let bc : ℕ → ℂ := fun n => ((cosineCoeffs F n : ℝ) : ℂ)
  have huS : ContinuousOn (intervalDomainLift (u s)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 s hs).1.1.continuousOn
  have huT : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hphiCont : ContinuousOn phi (Set.Icc (0 : ℝ) 1) := by
    exact huS.sub huT
  have hFCont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    exact hFsCont.sub hFtCont
  have hphiData := cosineCoeffs_l2_norm_le_of_pointwise_abs_bound hB
    (hphiCont.aestronglyMeasurable measurableSet_Icc)
    (by simpa [phi] using huBound)
  have hFData := cosineCoeffs_l2_norm_le_of_pointwise_abs_bound hB
    (hFCont.aestronglyMeasurable measurableSet_Icc)
    (by simpa [F] using huxxBound)
  have ha : Summable fun n => ‖ac n‖ ^ 2 := by
    simpa [ac, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hphiData.1
  have hb : Summable fun n => ‖bc n‖ ^ 2 := by
    simpa [bc, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hFData.1
  have hphiSInt : IntervalIntegrable
      (fun x => intervalDomainLift (u s) x - uStar) volume 0 1 :=
    (huS.sub continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
  have hphiTInt : IntervalIntegrable
      (fun x => intervalDomainLift (u t) x - uStar) volume 0 1 :=
    (huT.sub continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
  have hphiCoeff : ∀ n,
      ac n = intervalDomainPerturbationCosineCoeff uStar (u s) n -
        intervalDomainPerturbationCosineCoeff uStar (u t) n := by
    intro n
    have hsub := cosineCoeffs_sub_of_intervalIntegrable n hphiSInt hphiTInt
    have hcongr : cosineCoeffs phi n =
        cosineCoeffs (fun x =>
          (intervalDomainLift (u s) x - uStar) -
            (intervalDomainLift (u t) x - uStar)) n :=
      paper3_cosineCoeffs_congr_on_Icc (fun x _hx => by ring) n
    dsimp [ac]
    rw [hcongr, hsub]
    simp [intervalDomainPerturbationCosineCoeff]
  have hFsInt : IntervalIntegrable Fs volume 0 1 :=
    hFsCont.intervalIntegrable_of_Icc (by norm_num)
  have hFtInt : IntervalIntegrable Ft volume 0 1 :=
    hFtCont.intervalIntegrable_of_Icc (by norm_num)
  have hFCoeff : ∀ n, bc n =
      ((cosineCoeffs Fs n : ℝ) : ℂ) -
        ((cosineCoeffs Ft n : ℝ) : ℂ) := by
    intro n
    have hsub := cosineCoeffs_sub_of_intervalIntegrable n hFsInt hFtInt
    dsimp [bc, F]
    rw [hsub]
    push_cast
    rfl
  have hrel : ∀ n, bc n =
      -((neumannEigenvalue 1 n : ℝ) : ℂ) * ac n := by
    intro n
    rw [hFCoeff n,
      paper3UxxSlabRep_cosineCoeff_eq_graphCoeff_generalM
        (uStar := uStar) hsol hs hFsEq n,
      paper3UxxSlabRep_cosineCoeff_eq_graphCoeff_generalM
        (uStar := uStar) hsol ht hFtEq n,
      hphiCoeff n]
    ring
  have hmem := fractionalPowerEnergy_summable_of_graphCoeffs
    hsigma1 ha hb hrel
  have henergy := fractionalPowerEnergy_tsum_le_graphCoeffs
    hsigma1 ha hb hrel
  let A : ℝ := ∑' n, ‖ac n‖ ^ 2
  let D : ℝ := ∑' n, ‖bc n‖ ^ 2
  have hA0 : 0 ≤ A := tsum_nonneg fun n => sq_nonneg ‖ac n‖
  have hD0 : 0 ≤ D := tsum_nonneg fun n => sq_nonneg ‖bc n‖
  have hAroot : Real.sqrt A ≤ 2 * B := by
    simpa [A, ac, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hphiData.2
  have hDroot : Real.sqrt D ≤ 2 * B := by
    simpa [D, bc, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hFData.2
  have hAle : A ≤ 4 * B ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg A) hAroot
    have hsqrt := Real.sq_sqrt hA0
    nlinarith [hsqrt]
  have hDle : D ≤ 4 * B ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg D) hDroot
    have hsqrt := Real.sq_sqrt hD0
    nlinarith [hsqrt]
  have henergy16 : (∑' n, fractionalPowerEnergyTerm 1 sigma ac n) ≤
      16 * B ^ 2 := by
    dsimp [A, D] at hAle hDle
    exact henergy.trans (by nlinarith)
  have hvec :
      weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u s))
          (intervalDomainMX2SigmaPerturbation_of_classical_positive
            hsol hs hsigma1) -
        weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u t))
          (intervalDomainMX2SigmaPerturbation_of_classical_positive
            hsol ht hsigma1) =
      weightedCoeffToLp 1 sigma ac hmem := by
    ext n
    change
      (((1 + neumannEigenvalue 1 n) ^ sigma : ℝ) : ℂ) *
          intervalDomainPerturbationCosineCoeff uStar (u s) n -
        (((1 + neumannEigenvalue 1 n) ^ sigma : ℝ) : ℂ) *
          intervalDomainPerturbationCosineCoeff uStar (u t) n =
        (((1 + neumannEigenvalue 1 n) ^ sigma : ℝ) : ℂ) * ac n
    rw [hphiCoeff n]
    ring
  rw [hvec, norm_weightedCoeffToLp]
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (by norm_num) hB, ?_⟩
  nlinarith
