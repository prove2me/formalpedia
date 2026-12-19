-- Prove2me | Definitions.hex_96.hex_ea.Def_DatasetValuationPMI_Bayesian
-- name    : DatasetValuationPMI_Bayesian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:12.893387+00:00
-- url     : https://prove2.me/theorems/96eaa492-48dc-5eac-ac0f-acfd048beb5a
-- title:
--   Bayesian dataset densities, curation, mutual information, and strategy-proofness
-- statement:
--   Defines probability densities relative to an explicit common reference measure, deterministic measurable data-curation methods, Markov-chain strategic curation, finite KL divergence, Shannon mutual information as KL from the product of marginals, and strategy-proof scoring. It also packages a Bayesian model for two conditionally independent datasets with compatible prior, likelihood, marginal, posterior, joint, and predictive density versions. Discrete models use counting reference measures and continuous models use suitable continuous reference measures. Every real integral carries the integrability condition needed to avoid the Bochner integral's non-integrable zero fallback.
-- source:
--   arXiv:2405.18253v4, Definitions 3.1 and 3.4-3.6 and Section 3 model assumptions, pp. 5-7

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace DatasetValuationPMI

/-- A probability density with respect to an explicitly named reference measure.  The
integrability field prevents the Bochner integral's non-integrable zero convention from
turning a purported density into a probability density. -/
structure Density (α : Type*) [MeasurableSpace α] (μ : Measure α) where
  val : α → ℝ
  measurable_val : Measurable val
  nonnegative : ∀ x, 0 ≤ val x
  integrable_val : Integrable val μ
  integral_eq_one : ∫ x, val x ∂μ = 1

instance {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    CoeFun (Density α μ) (fun _ => α → ℝ) := ⟨Density.val⟩

/-- The measure represented by a nonnegative real density. -/
def Density.toMeasure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : Density α μ) : Measure α :=
  μ.withDensity (fun x => ENNReal.ofReal (p x))

/-- A measurable deterministic curation map.  Section 4 suppresses the auxiliary input and
uses exactly this dataset-to-dataset form. -/
structure DataCurationMethod (D : Type*) [MeasurableSpace D] where
  toFun : D → D
  measurable_toFun : Measurable toFun

instance {D : Type*} [MeasurableSpace D] :
    CoeFun (DataCurationMethod D) (fun _ => D → D) := ⟨DataCurationMethod.toFun⟩

/-- The identity data-curation method from Definition 3.6. -/
def identityCuration (D : Type*) [MeasurableSpace D] : DataCurationMethod D where
  toFun := id
  measurable_toFun := measurable_id

/-- `X → Y → Z`: the endpoints are conditionally independent given the middle variable. -/
def IsMarkovChain {Ω X Y Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Xv : Ω → X) (Yv : Ω → Y) (Zv : Ω → Z)
    (hY : Measurable Yv) : Prop :=
  CondIndepFun (MeasurableSpace.comap Yv inferInstance) hY.comap_le Xv Zv μ

/-- Definition 3.4 specialized to Section 4's deterministic curation maps. -/
def StrategicCuration {Ω Θ D : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Θ] [MeasurableSpace D]
    (μ : Measure Ω) [IsFiniteMeasure μ] (θ : Ω → Θ) (data : Ω → D)
    (hdata : Measurable data) (f : DataCurationMethod D) : Prop :=
  IsMarkovChain μ θ data (fun ω => f (data ω)) hdata

/-- The real Radon--Nikodym integrand for finite KL divergence. -/
def relativeEntropyIntegrand {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) (x : α) : ℝ :=
  let r := (P.rnDeriv Q x).toReal
  if r = 0 then 0 else r * Real.log r

/-- KL divergence in the paper's finite, computable regime.  `FiniteRelativeEntropy` records
the hypotheses under which this real integral represents KL rather than a total-function
fallback. -/
def relativeEntropy {α : Type*} [MeasurableSpace α] (P Q : Measure α) : ℝ :=
  ∫ x, relativeEntropyIntegrand P Q x ∂Q

/-- The absolute-continuity and integrability conditions implicit in "when computable". -/
def FiniteRelativeEntropy {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) : Prop :=
  P ≪ Q ∧ Integrable (relativeEntropyIntegrand P Q) Q

/-- Joint law of two measurable random variables. -/
def jointLaw {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (Xv : Ω → X) (Yv : Ω → Y)
    (_hX : Measurable Xv) (_hY : Measurable Yv) : Measure (X × Y) :=
  μ.map (fun ω => (Xv ω, Yv ω))

/-- Classical Shannon mutual information as KL of the joint law from the product of its
marginals. -/
def mutualInformation {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure Ω) (Xv : Ω → X) (Yv : Ω → Y)
    (hX : Measurable Xv) (hY : Measurable Yv) : ℝ :=
  relativeEntropy (jointLaw μ Xv Yv hX hY) ((μ.map Xv).prod (μ.map Yv))

/-- The explicit computability condition for the mutual-information integral. -/
def ComputableMutualInformation {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure Ω)
    (Xv : Ω → X) (Yv : Ω → Y) (hX : Measurable Xv) (hY : Measurable Yv) : Prop :=
  FiniteRelativeEntropy (jointLaw μ Xv Yv hX hY) ((μ.map Xv).prod (μ.map Yv))

/-- Definition 3.6: strategic methods do not beat identity, and the score is nonconstant. -/
def StrategyProof {M : Type*} (strategic : M → Prop) (score : M → ℝ) (identity : M) : Prop :=
  (∀ f, strategic f → score f ≤ score identity) ∧ ∃ f g, score f ≠ score g

/-- A common-reference-density Bayesian model for two conditionally independent datasets.
Counting reference measures give the discrete case and Lebesgue-type reference measures give
the continuous case.  The Bayes identities choose compatible density versions pointwise. -/
structure BayesianDatasetModel
    (Θ D T : Type*) [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    (μΘ : Measure Θ) (μD : Measure D) (μT : Measure T) where
  prior : Density Θ μΘ
  likelihoodD : Θ → Density D μD
  likelihoodT : Θ → Density T μT
  marginalD : Density D μD
  marginalT : Density T μT
  jointData : Density (D × T) (μD.prod μT)
  posteriorD : D → Density Θ μΘ
  posteriorT : T → Density Θ μΘ
  posteriorDT : D → T → Density Θ μΘ
  conditionalTGivenD : D → Density T μT
  bayesD : ∀ η d, posteriorD d η * marginalD d = prior η * likelihoodD η d
  bayesT : ∀ η t, posteriorT t η * marginalT t = prior η * likelihoodT η t
  bayesDT : ∀ η d t,
    posteriorDT d t η * jointData (d, t) =
      prior η * likelihoodD η d * likelihoodT η t
  conditional_density : ∀ d t,
    conditionalTGivenD d t * marginalD d = jointData (d, t)

/-- Pointwise mutual information of the two observed datasets. -/
def pointwiseMutualInformation
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (d : D) (t : T) : ℝ :=
  Real.log (M.jointData (d, t) / (M.marginalD d * M.marginalT t))

/-- Equation (1), evaluated using common-reference posterior densities. -/
def posteriorPMIScore
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (η : Θ) (d : D) (t : T) : ℝ :=
  Real.log ((M.posteriorD d η * M.posteriorT t η) /
    (M.prior η * M.posteriorDT d t η))

/-- The support condition needed for the printed real logarithmic ratios to be defined without
`0 / 0` or Mathlib's `Real.log 0 = 0` boundary convention. -/
def PMISupported
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (η : Θ) (d : D) (t : T) : Prop :=
  0 < M.prior η ∧ 0 < M.posteriorD d η ∧ 0 < M.posteriorT t η ∧
    0 < M.posteriorDT d t η ∧ 0 < M.marginalD d ∧ 0 < M.marginalT t ∧
    0 < M.jointData (d, t) ∧ 0 < M.conditionalTGivenD d t

/-- KL divergence between two densities with the same reference measure. -/
def densityKL {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p q : Density α μ) : ℝ :=
  ∫ x, if p x = 0 then 0 else p x * Real.log (p x / q x) ∂μ

/-- Finiteness/support guard for a real-valued density KL expression. -/
def FiniteDensityKL {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p q : Density α μ) : Prop :=
  (∀ᵐ x ∂μ, p x = 0 ∨ 0 < q x) ∧
    Integrable (fun x => if p x = 0 then 0 else p x * Real.log (p x / q x)) μ

end DatasetValuationPMI


