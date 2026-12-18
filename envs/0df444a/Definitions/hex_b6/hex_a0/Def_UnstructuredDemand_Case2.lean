-- Prove2me | Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2
-- name    : UnstructuredDemand_Case2
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:06.355507+00:00
-- url     : https://prove2.me/theorems/b6a03d9b-da51-5815-b09b-6093dd1cf589
-- title:
--   Case 2 choice experiment, estimator (20)-(21), score and LM1 (24), proxy projection, and Assumptions 3-4
-- statement:
--   The independent-individual choice experiment with one outside and J inside choices: i.i.d. observations with k_i and sigma_i fixed measurable functionals of the covariates (p_i, y_i); the inside-choice covariance, bias-corrected estimator (20)-(21) and variance estimator (22); the all-choice score and LM1 diagnostic (24); H and Vbc; the composite structural/proxy parameterization with gammaHat = gamma(thetaHat, eTilde); the projection off structural directions and the projected proxy Jacobian; and Assumptions 3-4 on a neighbourhood N of gamma0, including an existential moment exponent greater than two.
-- source:
--   arXiv:2601.05374v2, Sections 3.1-3.3 and 6.2, pp. 18-23, 38-41 (PDF 19-24, 39-42)

import Mathlib
import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Topology

namespace UnstructuredDemand

/-- The individual-choice experiment, including the structural/proxy parameterization
needed only by Proposition 7.  Choices and probabilities include the outside option
(`Fin (J+1)`); covariance corrections use precisely the `J` inside choices. -/
structure Case2Experiment (Ω : Type*) (dγ J dθ de dObs : ℕ) where
  Γ : Set (Vec dγ)
  γ0 : Vec dγ
  γHat : ℕ → Ω → Vec dγ
  obsState : ℕ → Ω → Vec dObs
  choice : ℕ → Ω → Vec (J + 1)
  probability : ℕ → Vec dγ → Ω → Vec (J + 1)
  counterfactual : ℕ → Vec dγ → Ω → ℝ
  θHat : ℕ → Ω → Vec dθ
  proxyHat : ℕ → Ω → Vec de
  θStar : Vec dθ
  proxyStar : Vec de
  composite : Vec dθ → Vec de → Vec dγ

variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}

def insideChoice (E : Case2Experiment Ω dγ J dθ de dObs)
    (i : ℕ) (w : Ω) : Vec J :=
  fun j ↦ E.choice i w j.castSucc

def insideProbability (E : Case2Experiment Ω dγ J dθ de dObs)
    (i : ℕ) (g : Vec dγ) (w : Ω) : Vec J :=
  fun j ↦ E.probability i g w j.castSucc

/-- `V_i = diag(σ_i) - σ_i σ_i'` for the inside choices only. -/
noncomputable def choiceCovariance
    (E : Case2Experiment Ω dγ J dθ de dObs) (i : ℕ) (g : Vec dγ) (w : Ω) : Mat J J :=
  Matrix.diagonal (insideProbability E i g w) -
    outer (insideProbability E i g w) (insideProbability E i g w)

noncomputable def insideJacobian
    (E : Case2Experiment Ω dγ J dθ de dObs) (i : ℕ) (g : Vec dγ) (w : Ω) : Mat J dγ :=
  jacobian (fun x ↦ insideProbability E i x w) g

noncomputable def case2HHat
    (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) : Mat dγ dγ :=
  matrixMean (fun i : Fin n ↦
    (insideJacobian E i (E.γHat n w) w).transpose *
      (choiceCovariance E i (E.γHat n w) w)⁻¹ *
      insideJacobian E i (E.γHat n w) w)

noncomputable def case2KGradHat
    (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) : Vec dγ :=
  vecMean (fun i : Fin n ↦ gradient (fun g ↦ E.counterfactual i g w) (E.γHat n w))

noncomputable def case2cHat
    (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (i : Fin n) (w : Ω) : Vec J :=
  Matrix.mulVec ((choiceCovariance E i (E.γHat n w) w)⁻¹ *
    insideJacobian E i (E.γHat n w) w * (case2HHat E n w)⁻¹)
    (case2KGradHat E n w)

/-- Equations (20)--(21), with the inside-choice covariance convention. -/
noncomputable def case2BiasCorrected
    (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) : ℝ :=
  scalarMean (fun i : Fin n ↦ E.counterfactual i (E.γHat n w) w +
    dotProduct (case2cHat E n i w)
      (insideChoice E i w - insideProbability E i (E.γHat n w) w))

/-- The plug-in variance estimator (22). -/
noncomputable def case2VarianceHat
    (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) : ℝ :=
  sampleVariance (fun i : Fin n ↦ E.counterfactual i (E.γHat n w) w) +
    scalarMean (fun i : Fin n ↦
      quadForm (choiceCovariance E i (E.γHat n w) w) (case2cHat E n i w))

/-- The score in (24), summing over the outside option and all inside choices. -/
noncomputable def case2Score
    (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) : Vec dγ :=
  vecMean (fun i : Fin n ↦
    ∑ j : Fin (J + 1),
      (E.choice i w j / E.probability i (E.γHat n w) w j) •
        gradient (fun g ↦ E.probability i g w j) (E.γHat n w))

noncomputable def case2LM1
    (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) : ℝ :=
  ‖(Real.sqrt n) • Matrix.mulVec (matrixInvSqrt (case2HHat E n w)) (case2Score E n w)‖ ^ 2

noncomputable def case2H
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) : Mat dγ dγ :=
  fun a b ↦ ∫ w,
    ((insideJacobian E 0 E.γ0 w).transpose * (choiceCovariance E 0 E.γ0 w)⁻¹ *
      insideJacobian E 0 E.γ0 w) a b ∂μ

noncomputable def case2Kappa0
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) : ℝ :=
  ∫ w, E.counterfactual 0 E.γ0 w ∂μ

noncomputable def case2KGradientMean
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) : Vec dγ :=
  fun j ↦ ∫ w, gradient (fun g ↦ E.counterfactual 0 g w) E.γ0 j ∂μ

noncomputable def case2Variance
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) : ℝ :=
  variance (E.counterfactual 0 E.γ0) μ +
    quadForm ((case2H E μ)⁻¹) (case2KGradientMean E μ)

/-- The `Z_n` term in Lemma 2. -/
noncomputable def case2LeadingScore
    (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) : Vec dγ :=
  (Real.sqrt n) • vecMean (fun i : Fin n ↦
    Matrix.mulVec ((insideJacobian E i E.γ0 w).transpose *
      (choiceCovariance E i E.γ0 w)⁻¹)
      (insideChoice E i w - insideProbability E i E.γ0 w))

/-- The matrix-valued function `σ̇_i(γ)' V_i(γ)^{-1}` in Assumption 3(ii), flattened
only for applying the common envelope predicate. -/
noncomputable def weightedChoiceJacobian
    (E : Case2Experiment Ω dγ J dθ de dObs) (i : ℕ) (w : Ω) (g : Vec dγ) : Vec (dγ * J) :=
  fun q ↦ ((insideJacobian E i g w).transpose * (choiceCovariance E i g w)⁻¹)
    (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

/-- Assumption 3 and the independent-individual standing conditions.  The
observations `(d_i, p_i, y_i)` are i.i.d.; `k_i(·)` and `σ_i(·)` are the same measurable
functionals of individual `i`'s covariates `(p_i, y_i)`; the model (23) is correctly
specified at `γ0`; and choice probabilities (outside option included) sum to one on `Γ`.
Smoothness, envelopes and the positivity that makes `V_i(·)⁻¹` exist are required on a
neighbourhood `N` of `γ0`. -/
def Case2Assumption3
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) : Prop :=
  0 < dγ ∧ 0 < J ∧ E.γ0 ∈ E.Γ ∧ IsOpen E.Γ ∧ Convex ℝ E.Γ ∧
  (∀ i, Measurable (E.obsState i) ∧ Measurable (E.choice i)) ∧
  iIndepFun (fun i w ↦ (E.obsState i w, E.choice i w)) μ ∧
  (∀ i, IdentDistrib (fun w ↦ (E.obsState 0 w, E.choice 0 w))
    (fun w ↦ (E.obsState i w, E.choice i w)) μ μ) ∧
  (∃ (kFun : Vec dγ → Vec dObs → ℝ) (pFun : Vec dγ → Vec dObs → Vec (J + 1)),
    (∀ g ∈ E.Γ, Measurable (kFun g) ∧ Measurable (pFun g)) ∧
    ∀ (i : ℕ) (g : Vec dγ) (w : Ω),
      E.counterfactual i g w = kFun g (E.obsState i w) ∧
      E.probability i g w = pFun g (E.obsState i w)) ∧
  (∀ i : ℕ, ∀ᵐ w ∂μ,
    (∀ j : Fin (J + 1), E.choice i w j = 0 ∨ E.choice i w j = 1) ∧
    (∑ j : Fin (J + 1), E.choice i w j) = 1) ∧
  (∀ (i : ℕ) (g : Vec dγ), g ∈ E.Γ → ∀ᵐ w ∂μ,
    (∑ j : Fin (J + 1), E.probability i g w j) = 1) ∧
  (∀ (i : ℕ) (A : Set Ω),
    MeasurableSet[MeasurableSpace.comap (E.obsState i) inferInstance] A →
      ∀ j : Fin (J + 1),
        (∫ w in A, E.choice i w j ∂μ) = ∫ w in A, E.probability i E.γ0 w j ∂μ) ∧
  (∃ N : Set (Vec dγ), IsOpen N ∧ E.γ0 ∈ N ∧ N ⊆ E.Γ ∧
    (∀ (i : ℕ) (g : Vec dγ), g ∈ N → ∀ᵐ w ∂μ,
      ∀ j : Fin (J + 1), 0 < E.probability i g w j) ∧
    C2Envelope μ N
      (fun i w g ↦ fun _ : Fin 1 ↦ E.counterfactual i g w) 2 ∧
    C2Envelope μ N (fun i w g ↦ E.probability i g w) 2 ∧
    (∃ p : ℝ, 2 < p ∧ C1Envelope μ N (weightedChoiceJacobian E) p)) ∧
  IsPositiveDefinite (case2H E μ)

noncomputable def case2GTheta
    (E : Case2Experiment Ω dγ J dθ de dObs) : Mat dθ dγ :=
  (jacobian (fun th ↦ E.composite th E.proxyStar) E.θStar).transpose

noncomputable def case2GE
    (E : Case2Experiment Ω dγ J dθ de dObs) : Mat de dγ :=
  (jacobian (fun e ↦ E.composite E.θStar e) E.proxyStar).transpose

noncomputable def case2GThetaHat
    (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) : Mat dθ dγ :=
  (jacobian (fun th ↦ E.composite th (E.proxyHat n w)) (E.θHat n w)).transpose

/-- The projection `M = I - H^{1/2}Gθ'(GθHGθ')^{-1}GθH^{1/2}`. -/
noncomputable def proxyProjection
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) : Mat dγ dγ :=
  let S := matrixSqrt (case2H E μ)
  1 - S * (case2GTheta E).transpose *
    (case2GTheta E * case2H E μ * (case2GTheta E).transpose)⁻¹ *
    case2GTheta E * S

noncomputable def proxyJacobianMap
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) : Mat dγ de :=
  proxyProjection E μ * matrixSqrt (case2H E μ) * (case2GE E).transpose

def FullRowRank {m n : ℕ} (A : Mat m n) : Prop :=
  Function.Injective (Matrix.mulVec A.transpose)

def FullColumnRank {m n : ℕ} (A : Mat m n) : Prop :=
  Function.Injective (Matrix.mulVec A)

/-- Assumption 4, with the paper's definition `γ̂ = γ(θ̂, ẽ)` (p. 20) of the
composite-parameter estimator.  `proxyStar` is only required to represent `γ0`; it is
not declared to be the true latent attribute vector. -/
def Case2Assumption4
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) : Prop :=
  0 < dθ ∧ 0 < de ∧ E.composite E.θStar E.proxyStar = E.γ0 ∧
  (∀ n w, E.γHat n w = E.composite (E.θHat n w) (E.proxyHat n w)) ∧
  InProbability μ E.θHat (fun _ ↦ E.θStar) ∧
  InProbability μ E.proxyHat (fun _ ↦ E.proxyStar) ∧
  ContDiffAt ℝ 1 (fun p : Vec dθ × Vec de ↦ E.composite p.1 p.2) (E.θStar, E.proxyStar) ∧
  FullRowRank (case2GTheta E) ∧
  (∀ n w, Matrix.mulVec (case2GThetaHat E n w) (case2Score E n w) = 0) ∧
  (∃ C : ℝ, 0 ≤ C ∧ WithProbabilityOne μ (fun n w ↦
    ‖E.θHat n w - E.θStar‖ ≤ C * ‖E.proxyHat n w - E.proxyStar‖)) ∧
  FullColumnRank (proxyJacobianMap E μ)

end UnstructuredDemand


