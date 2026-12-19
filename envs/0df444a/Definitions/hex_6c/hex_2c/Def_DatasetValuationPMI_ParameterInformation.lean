-- Prove2me | Definitions.hex_6c.hex_2c.Def_DatasetValuationPMI_ParameterInformation
-- name    : DatasetValuationPMI_ParameterInformation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:29:15.39939+00:00
-- url     : https://prove2.me/theorems/6c2c96c3-4550-5469-8ee0-3db723556c47
-- title:
--   Pointwise and conditional parameter information
-- statement:
--   For fixed datasets d and t, packages the prior and the three relevant posteriors and defines pointwise parameter information for d, t, and their union as reductions in KL divergence from the joint posterior. It also defines both conditional parameter informations and their inclusion-exclusion mutual parameter information.
-- source:
--   arXiv:2405.18253v4, Definition E.3, p. 40

import Definitions.hex_96.hex_ea.Def_DatasetValuationPMI_Bayesian

open MeasureTheory

noncomputable section

namespace DatasetValuationPMI

/-- The four beliefs used by Definition E.3 for fixed datasets `d,t`. -/
structure PosteriorBundle (Θ : Type*) [MeasurableSpace Θ] (μΘ : Measure Θ) where
  prior : Density Θ μΘ
  afterD : Density Θ μΘ
  afterT : Density Θ μΘ
  afterDT : Density Θ μΘ

/-- The posterior bundle induced by a Bayesian dataset model at observations `d,t`. -/
def posteriorBundle
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (d : D) (t : T) :
    PosteriorBundle Θ μΘ where
  prior := M.prior
  afterD := M.posteriorD d
  afterT := M.posteriorT t
  afterDT := M.posteriorDT d t

/-- `PI_{d,t}(d)` from Definition E.3. -/
def parameterInformationD
    {Θ : Type*} [MeasurableSpace Θ] {μΘ : Measure Θ}
    (B : PosteriorBundle Θ μΘ) : ℝ :=
  densityKL B.afterDT B.prior - densityKL B.afterDT B.afterD

/-- `PI_{d,t}(t)` from Definition E.3. -/
def parameterInformationT
    {Θ : Type*} [MeasurableSpace Θ] {μΘ : Measure Θ}
    (B : PosteriorBundle Θ μΘ) : ℝ :=
  densityKL B.afterDT B.prior - densityKL B.afterDT B.afterT

/-- `PI_{d,t}(d ∪ t)` from Definition E.3. -/
def parameterInformationUnion
    {Θ : Type*} [MeasurableSpace Θ] {μΘ : Measure Θ}
    (B : PosteriorBundle Θ μΘ) : ℝ :=
  densityKL B.afterDT B.prior - densityKL B.afterDT B.afterDT

/-- `PI_{d,t}(d | t)` from Definition E.3. -/
def conditionalParameterInformationDGivenT
    {Θ : Type*} [MeasurableSpace Θ] {μΘ : Measure Θ}
    (B : PosteriorBundle Θ μΘ) : ℝ :=
  densityKL B.afterDT B.afterT - densityKL B.afterDT B.afterDT

/-- `PI_{d,t}(t | d)` from Definition E.3. -/
def conditionalParameterInformationTGivenD
    {Θ : Type*} [MeasurableSpace Θ] {μΘ : Measure Θ}
    (B : PosteriorBundle Θ μΘ) : ℝ :=
  densityKL B.afterDT B.afterD - densityKL B.afterDT B.afterDT

/-- The pointwise mutual parameter information defined in Theorem E.4. -/
def pointwiseMutualParameterInformation
    {Θ : Type*} [MeasurableSpace Θ] {μΘ : Measure Θ}
    (B : PosteriorBundle Θ μΘ) : ℝ :=
  parameterInformationD B + parameterInformationT B - parameterInformationUnion B

end DatasetValuationPMI


