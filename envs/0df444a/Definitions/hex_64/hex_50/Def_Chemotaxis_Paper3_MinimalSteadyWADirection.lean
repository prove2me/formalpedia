-- Prove2me | Definitions.hex_64.hex_50.Def_Chemotaxis_Paper3_MinimalSteadyWADirection
-- name    : Chemotaxis_Paper3_MinimalSteadyWADirection
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:55:36.286035+00:00
-- url     : https://prove2.me/theorems/6450303a-eeca-56f1-9f3b-2167e8e4b6e2
-- title:
--   Polynomial flux residual and amplitude derivatives of the steady branch
-- statement:
--   The definitions introduce the coefficient preserving inclusion from the order two to the order one weighted Wiener algebra and continuous Fourier differentiation between those spaces. Their real linear restrictions place the mean zero even profile $h$, the resolved signal $Rh$, and their derivatives in the order one algebra. For amplitude $a$ and sensitivity $\chi$, the inverse free polynomial flux residual is
--   $$
--   \mathcal P(a,z,\chi)=(2+aRh)h_x-\chi(1+ah)^3(Rh)_x,\qquad h(x)=\cos(\pi x)+z(x).
--   $$
--   The parameterized branch supplies $z(a)$, $\chi(a)$, and $h_a$. Further definitions record the first and second derivatives of the pair $(z,\chi)$ at $a=0$ and their separate complement and sensitivity components. They also give the projected sensitivity derivative along the branch and the directional expressions for the profile, signal, population, denominator, cubic population factor, and flux through second order.
--
--   The polynomial form organizes the first and second amplitude derivatives of the steady flux without differentiating the reciprocal of the signal denominator. These definitions do not give values or signs for the sensitivity derivatives.
-- source:
--   Chemotaxis/Paper3/MinimalSteadyWADirection.lean, lines 29-1182, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8c.hex_18.Def_Chemotaxis_Paper3_MinimalSteadyWAImplicitBranch
import Definitions.hex_7a.hex_98.Def_Chemotaxis_Wiener_WeightedL1EvalDeriv
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open scoped Topology
/-- The coefficient-preserving inclusion `WA 2 → WA 1`. -/
def incl21Lin : WA 2 →ₗ[ℂ] WA 1 where
  toFun a := ⟨a.toFun, memW_mono (Nat.le_succ 1) a.mem⟩
  map_add' _ _ := by
    apply WA.ext
    rfl
  map_smul' _ _ := by
    apply WA.ext
    rfl
/-- The inclusion `WA 2 →A[ℂ] WA 1`. -/
def incl21 : WA 2 →A[ℂ] WA 1 where
  toFun := incl21Lin
  map_zero' := incl21Lin.map_zero
  map_add' := incl21Lin.map_add
  map_one' := by
    apply WA.ext
    rfl
  map_mul' _ _ := by
    apply WA.ext
    rfl
  commutes' _ := by
    apply WA.ext
    rfl
  cont := by
    refine AddMonoidHomClass.continuous_of_bound incl21Lin 1 ?_
    intro a
    rw [one_mul, WA.norm_def, WA.norm_def]
    exact wNorm_mono_le (Nat.le_succ 1) a.mem
@[simp]
theorem incl21_toFun (a : WA 2) :
    (incl21 a).toFun = a.toFun :=
  rfl
/-- Fourier differentiation `WA 2 →L[ℂ] WA 1`. -/
def derivative21Lin : WA 2 →ₗ[ℂ] WA 1 where
  toFun a := WA.wD a
  map_add' a b := by
    apply WA.ext
    funext n
    change
      wDeriv (a.toFun + b.toFun) n =
        wDeriv a.toFun n + wDeriv b.toFun n
    simp only [wDeriv, Pi.add_apply]
    ring
  map_smul' c a := by
    apply WA.ext
    funext n
    change
      wDeriv (c • a.toFun) n =
        c • wDeriv a.toFun n
    simp only [wDeriv, Pi.smul_apply, smul_eq_mul]
    ring
def derivative21CLM : WA 2 →L[ℂ] WA 1 :=
  derivative21Lin.mkContinuous Real.pi (fun a => by
    rw [WA.norm_def, WA.norm_def]
    exact wNorm_wDeriv_le a.mem)
@[simp]
theorem derivative21CLM_coeff (a : WA 2) (n : ℤ) :
    (derivative21CLM a).toFun n =
      (Complex.I * Real.pi * (n : ℂ)) * a.toFun n :=
  rfl
/-- Real-linear inclusion used by the branch calculus. -/
def incl21RCLM : WA 2 →L[ℝ] WA 1 :=
  realifyWACLM incl21.toContinuousLinearMap
/-- Derivative of a mean-zero even branch profile, in `WA 1`. -/
def branchDerivativeAmbientCLM : BranchSpace →L[ℝ] WA 1 :=
  (realifyWACLM derivative21CLM).comp branchSpaceAmbientCLM
/-- Inclusion of a branch profile in `WA 1`. -/
def branchProfileAmbient21CLM : BranchSpace →L[ℝ] WA 1 :=
  incl21RCLM.comp branchSpaceAmbientCLM
/-- Inclusion of its resolved signal in `WA 1`. -/
def branchResolvedAmbient21CLM : BranchSpace →L[ℝ] WA 1 :=
  incl21RCLM.comp signalResolverAmbientCLM
/-- Inclusion of `D R h` in `WA 1`. -/
def branchDerivResolvedAmbient21CLM : BranchSpace →L[ℝ] WA 1 :=
  incl21RCLM.comp branchDerivResolverAmbientCLM
@[simp]
theorem branchDerivativeAmbientCLM_coeff
    (h : BranchSpace) (n : ℤ) :
    (branchDerivativeAmbientCLM h).toFun n =
      (Complex.I * Real.pi * (n : ℂ)) * h.1.1.toFun n :=
  rfl
@[simp]
theorem branchProfileAmbient21CLM_coeff
    (h : BranchSpace) (n : ℤ) :
    (branchProfileAmbient21CLM h).toFun n = h.1.1.toFun n :=
  rfl
@[simp]
theorem branchResolvedAmbient21CLM_coeff
    (h : BranchSpace) (n : ℤ) :
    (branchResolvedAmbient21CLM h).toFun n =
      ((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
        h.1.1.toFun n :=
  rfl
@[simp]
theorem branchDerivResolvedAmbient21CLM_coeff
    (h : BranchSpace) (n : ℤ) :
    (branchDerivResolvedAmbient21CLM h).toFun n =
      (Complex.I * ((n : ℝ) * Real.pi : ℝ)) *
        ((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
          h.1.1.toFun n :=
  rfl
/-- The inverse-free polynomial flux equation in `WA 1`. -/
def blownPolynomialFluxResidual (p : BranchVariables) : WA 1 :=
  incl21 (blownDenominator p) *
      branchDerivativeAmbientCLM (blownProfile p) -
    branchSensitivityCLM p •
      (incl21 (blownPopulation p ^ 3) *
        branchDerivResolvedAmbient21CLM (blownProfile p))
def minimalSteadyBranchPoint (a : ℝ) : BranchVariables :=
  (a, minimalSteadyImplicitBranch a)
@[simp]
theorem minimalSteadyBranchPoint_zero :
    minimalSteadyBranchPoint 0 = blownBase := by
  rw [minimalSteadyBranchPoint,
    minimalSteadyImplicitBranch_base]
  rfl
def minimalSteadyComplement (a : ℝ) : BranchComplement :=
  branchComplementCLM (minimalSteadyBranchPoint a)
def minimalSteadySensitivity (a : ℝ) : ℝ :=
  branchSensitivityCLM (minimalSteadyBranchPoint a)
def minimalSteadyProfile (a : ℝ) : BranchSpace :=
  blownProfile (minimalSteadyBranchPoint a)
@[simp]
theorem minimalSteadyComplement_zero :
    minimalSteadyComplement 0 = 0 := by
  rw [minimalSteadyComplement, minimalSteadyBranchPoint_zero]
  rfl
@[simp]
theorem minimalSteadySensitivity_zero :
    minimalSteadySensitivity 0 = minimalChiLin := by
  rw [minimalSteadySensitivity, minimalSteadyBranchPoint_zero]
  rfl
@[simp]
theorem minimalSteadyProfile_zero :
    minimalSteadyProfile 0 = firstModeMeanZero 2 := by
  rw [minimalSteadyProfile, minimalSteadyBranchPoint_zero,
    blownProfile_base]
/-- First jet of the full implicit coordinate `(z, χ)`. -/
def minimalImplicitFirstJet : BranchImplicit :=
  deriv minimalSteadyImplicitBranch 0
/-- Second jet of the full implicit coordinate `(z, χ)`. -/
def minimalImplicitSecondJet : BranchImplicit :=
  deriv (deriv minimalSteadyImplicitBranch) 0
/-- First complement jet `z'(0)`. -/
def minimalComplementFirstJet : BranchComplement :=
  minimalImplicitFirstJet.1
/-- Second complement jet `z''(0)`. -/
def minimalComplementSecondJet : BranchComplement :=
  minimalImplicitSecondJet.1
/-- First sensitivity jet `χ'(0)`. -/
def minimalSensitivityFirstJet : ℝ :=
  minimalImplicitFirstJet.2
/-- Second sensitivity jet `χ''(0)`. -/
def minimalSensitivitySecondJet : ℝ :=
  minimalImplicitSecondJet.2
def implicitSensitivityCLM : BranchImplicit →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ BranchComplement ℝ
def minimalSteadySensitivityDeriv (a : ℝ) : ℝ :=
  implicitSensitivityCLM
    (deriv minimalSteadyImplicitBranch a)
@[simp]
theorem minimalSteadySensitivityDeriv_zero :
    minimalSteadySensitivityDeriv 0 =
      minimalSensitivityFirstJet :=
  rfl
def implicitProfileAmbient21CLM :
    BranchImplicit →L[ℝ] WA 1 :=
  branchProfileAmbient21CLM.comp implicitProfileDerivativeCLM
def implicitResolvedAmbient21CLM :
    BranchImplicit →L[ℝ] WA 1 :=
  branchResolvedAmbient21CLM.comp implicitProfileDerivativeCLM
def implicitDerivativeAmbient21CLM :
    BranchImplicit →L[ℝ] WA 1 :=
  branchDerivativeAmbientCLM.comp implicitProfileDerivativeCLM
def implicitDerivResolvedAmbient21CLM :
    BranchImplicit →L[ℝ] WA 1 :=
  branchDerivResolvedAmbient21CLM.comp implicitProfileDerivativeCLM
@[simp]
theorem implicitProfileAmbient21CLM_coeff
    (q : BranchImplicit) (n : ℤ) :
    (implicitProfileAmbient21CLM q).toFun n =
      q.1.1.1.1.toFun n :=
  rfl
@[simp]
theorem implicitResolvedAmbient21CLM_coeff
    (q : BranchImplicit) (n : ℤ) :
    (implicitResolvedAmbient21CLM q).toFun n =
      ((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
        q.1.1.1.1.toFun n :=
  rfl
@[simp]
theorem implicitDerivativeAmbient21CLM_coeff
    (q : BranchImplicit) (n : ℤ) :
    (implicitDerivativeAmbient21CLM q).toFun n =
      (Complex.I * Real.pi * (n : ℂ)) *
        q.1.1.1.1.toFun n :=
  rfl
@[simp]
theorem implicitDerivResolvedAmbient21CLM_coeff
    (q : BranchImplicit) (n : ℤ) :
    (implicitDerivResolvedAmbient21CLM q).toFun n =
      (Complex.I * ((n : ℝ) * Real.pi : ℝ)) *
        ((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
          q.1.1.1.1.toFun n :=
  rfl
def directionProfile21 (q : BranchImplicit) : WA 1 :=
  branchProfileAmbient21CLM (firstModeMeanZero 2) +
    implicitProfileAmbient21CLM q
def directionResolved21 (q : BranchImplicit) : WA 1 :=
  branchResolvedAmbient21CLM (firstModeMeanZero 2) +
    implicitResolvedAmbient21CLM q
def directionDerivative21 (q : BranchImplicit) : WA 1 :=
  branchDerivativeAmbientCLM (firstModeMeanZero 2) +
    implicitDerivativeAmbient21CLM q
def directionDerivResolved21 (q : BranchImplicit) : WA 1 :=
  branchDerivResolvedAmbient21CLM (firstModeMeanZero 2) +
    implicitDerivResolvedAmbient21CLM q
def directionPopulation21 (a : ℝ) (q : BranchImplicit) : WA 1 :=
  1 + a • directionProfile21 q
def directionDenominator21 (a : ℝ) (q : BranchImplicit) : WA 1 :=
  (2 : ℝ) • (1 : WA 1) + a • directionResolved21 q
def directionPolynomialFlux (a : ℝ) (q : BranchImplicit) : WA 1 :=
  directionDenominator21 a q * directionDerivative21 q -
    q.2 •
      (directionPopulation21 a q ^ 3 *
        directionDerivResolved21 q)
@[simp]
theorem directionProfile21_coeff (q : BranchImplicit) (n : ℤ) :
    (directionProfile21 q).toFun n =
      (firstModeMeanZero 2).1.1.toFun n +
        q.1.1.1.1.toFun n :=
  rfl
@[simp]
theorem directionResolved21_coeff (q : BranchImplicit) (n : ℤ) :
    (directionResolved21 q).toFun n =
        ((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
        ((firstModeMeanZero 2).1.1.toFun n +
          q.1.1.1.1.toFun n) := by
  change
    (((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
        (firstModeMeanZero 2).1.1.toFun n) +
      (((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
        q.1.1.1.1.toFun n) =
      _
  ring
@[simp]
theorem directionDerivative21_coeff (q : BranchImplicit) (n : ℤ) :
    (directionDerivative21 q).toFun n =
      (Complex.I * Real.pi * (n : ℂ)) *
        ((firstModeMeanZero 2).1.1.toFun n +
          q.1.1.1.1.toFun n) := by
  change
    (Complex.I * Real.pi * (n : ℂ)) *
          (firstModeMeanZero 2).1.1.toFun n +
        (Complex.I * Real.pi * (n : ℂ)) *
          q.1.1.1.1.toFun n =
      _
  ring
@[simp]
theorem directionDerivResolved21_coeff
    (q : BranchImplicit) (n : ℤ) :
    (directionDerivResolved21 q).toFun n =
      (Complex.I * ((n : ℝ) * Real.pi : ℝ)) *
          ((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
          ((firstModeMeanZero 2).1.1.toFun n +
            q.1.1.1.1.toFun n) := by
  change
    (Complex.I * ((n : ℝ) * Real.pi : ℝ)) *
          ((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
            (firstModeMeanZero 2).1.1.toFun n +
        (Complex.I * ((n : ℝ) * Real.pi : ℝ)) *
          ((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
            q.1.1.1.1.toFun n =
      _
  ring
def directionPopulationDot
    (a : ℝ) (q qdot : BranchImplicit) : WA 1 :=
  directionProfile21 q + a • implicitProfileAmbient21CLM qdot
def directionDenominatorDot
    (a : ℝ) (q qdot : BranchImplicit) : WA 1 :=
  directionResolved21 q + a • implicitResolvedAmbient21CLM qdot
def directionPopulationCubeDot
    (a : ℝ) (q qdot : BranchImplicit) : WA 1 :=
  (3 : WA 1) * directionPopulation21 a q ^ 2 *
    directionPopulationDot a q qdot
def directionFluxCore
    (a : ℝ) (q : BranchImplicit) : WA 1 :=
  directionPopulation21 a q ^ 3 *
    directionDerivResolved21 q
def directionFluxCoreDot
    (a : ℝ) (q qdot : BranchImplicit) : WA 1 :=
  directionPopulationCubeDot a q qdot *
      directionDerivResolved21 q +
    directionPopulation21 a q ^ 3 *
      implicitDerivResolvedAmbient21CLM qdot
def directionPolynomialFirstJet
    (a : ℝ) (q qdot : BranchImplicit) : WA 1 :=
  directionDenominatorDot a q qdot *
      directionDerivative21 q +
    directionDenominator21 a q *
      implicitDerivativeAmbient21CLM qdot -
    (qdot.2 • directionFluxCore a q +
      q.2 • directionFluxCoreDot a q qdot)
def minimalDirectionPolynomial (a : ℝ) : WA 1 :=
  directionPolynomialFlux a (minimalSteadyImplicitBranch a)
def minimalDirectionPolynomialFirstDeriv (a : ℝ) : WA 1 :=
  directionPolynomialFirstJet a
    (minimalSteadyImplicitBranch a)
      (deriv minimalSteadyImplicitBranch a)
@[simp]
theorem directionProfile21_base_coeff (n : ℤ) :
    (directionProfile21 implicitBase).toFun n =
      firstModeSeq n := by
  rw [directionProfile21_coeff]
  simp [implicitBase, firstModeMeanZero, firstModeEvenReal,
    firstModeWA]
@[simp]
theorem directionResolved21_base_coeff (n : ℤ) :
    (directionResolved21 implicitBase).toFun n =
      ((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
        firstModeSeq n := by
  rw [directionResolved21_coeff]
  simp [implicitBase, firstModeMeanZero, firstModeEvenReal,
    firstModeWA]
@[simp]
theorem directionDerivative21_base_coeff (n : ℤ) :
    (directionDerivative21 implicitBase).toFun n =
      (Complex.I * Real.pi * (n : ℂ)) * firstModeSeq n := by
  rw [directionDerivative21_coeff]
  simp [implicitBase, firstModeMeanZero, firstModeEvenReal,
    firstModeWA]
@[simp]
theorem directionDerivResolved21_base_coeff (n : ℤ) :
    (directionDerivResolved21 implicitBase).toFun n =
      (Complex.I * ((n : ℝ) * Real.pi : ℝ)) *
        ((1 / (1 + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ) *
          firstModeSeq n := by
  rw [directionDerivResolved21_coeff]
  simp [implicitBase, firstModeMeanZero, firstModeEvenReal,
    firstModeWA]
def directionPopulationDDot
    (a : ℝ) (_q qdot qddot : BranchImplicit) : WA 1 :=
  (2 : ℝ) • implicitProfileAmbient21CLM qdot +
    a • implicitProfileAmbient21CLM qddot
def directionDenominatorDDot
    (a : ℝ) (_q qdot qddot : BranchImplicit) : WA 1 :=
  (2 : ℝ) • implicitResolvedAmbient21CLM qdot +
    a • implicitResolvedAmbient21CLM qddot
def directionPopulationCubeDDot
    (a : ℝ) (q qdot qddot : BranchImplicit) : WA 1 :=
  (6 : WA 1) * directionPopulation21 a q *
      directionPopulationDot a q qdot ^ 2 +
    (3 : WA 1) * directionPopulation21 a q ^ 2 *
      directionPopulationDDot a q qdot qddot
def directionFluxCoreDDot
    (a : ℝ) (q qdot qddot : BranchImplicit) : WA 1 :=
  directionPopulationCubeDDot a q qdot qddot *
      directionDerivResolved21 q +
    (2 : WA 1) * directionPopulationCubeDot a q qdot *
      implicitDerivResolvedAmbient21CLM qdot +
    directionPopulation21 a q ^ 3 *
      implicitDerivResolvedAmbient21CLM qddot
def directionPolynomialSecondJet
    (a : ℝ) (q qdot qddot : BranchImplicit) : WA 1 :=
  directionDenominatorDDot a q qdot qddot *
      directionDerivative21 q +
    (2 : WA 1) * directionDenominatorDot a q qdot *
      implicitDerivativeAmbient21CLM qdot +
    directionDenominator21 a q *
      implicitDerivativeAmbient21CLM qddot -
    (qddot.2 • directionFluxCore a q +
      (2 : ℝ) • qdot.2 • directionFluxCoreDot a q qdot +
      q.2 • directionFluxCoreDDot a q qdot qddot)
end Chemotaxis.M3Counterexample
end
end


