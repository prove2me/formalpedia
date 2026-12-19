-- Prove2me | Definitions.hex_7d.hex_4b.Def_DatasetValuationPMI_Blackwell
-- name    : DatasetValuationPMI_Blackwell
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:48.31918+00:00
-- url     : https://prove2.me/theorems/7d4bc5c4-e0f8-58be-add5-3451ed3ba832
-- title:
--   Blackwell information structures, garbling, decision rules, and Bayes risk
-- statement:
--   Defines a Blackwell information structure as a Markov kernel from states to signals, the more-informative order by a further garbling kernel, a decision problem with a prior probability and a real-valued loss (the negative of the utility, with no sign or boundedness assumption), measurable signal-dependent decision rules, the expected loss of a rule over the state and its signal, and optimal expected loss as the extended-real infimum over all measurable rules whose expected loss is defined (integrable).
-- source:
--   arXiv:2405.18253v4, Definitions A.1-A.3, p. 32

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace DatasetValuationPMI

/-- A Markov kernel packaged with the probability-mass condition from Definition A.2. -/
structure MarkovKernel (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] where
  toKernel : Kernel α β
  isMarkov : IsMarkovKernel toKernel

attribute [instance] MarkovKernel.isMarkov

/-- Definition A.2: an observation space together with its conditional signal law. -/
structure InformationStructure (Ω Y : Type*) [MeasurableSpace Ω] [MeasurableSpace Y] where
  signal : MarkovKernel Ω Y

/-- Definition A.3: `S₂` is a garbling of `S₁`. -/
def BlackwellMoreInformative
    {Ω Y₁ Y₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (S₁ : InformationStructure Ω Y₁) (S₂ : InformationStructure Ω Y₂) : Prop :=
  ∃ κ : MarkovKernel Y₁ Y₂,
    S₂.signal.toKernel = κ.toKernel ∘ₖ S₁.signal.toKernel

/-- Definition A.1 in loss-minimization form: the loss is the negative of the real-valued
utility `u : A × Ω → ℝ`, so it may take any real value (no sign or boundedness assumption). -/
structure DecisionProblem (Ω A : Type*) [MeasurableSpace Ω] [MeasurableSpace A] where
  prior : Measure Ω
  prior_isProbability : IsProbabilityMeasure prior
  loss : A → Ω → ℝ
  measurable_loss : Measurable (fun z : A × Ω => loss z.1 z.2)

attribute [instance] DecisionProblem.prior_isProbability

/-- A measurable signal-dependent decision rule. -/
structure DecisionRule (Y A : Type*) [MeasurableSpace Y] [MeasurableSpace A] where
  toFun : Y → A
  measurable_toFun : Measurable toFun

instance {Y A : Type*} [MeasurableSpace Y] [MeasurableSpace A] :
    CoeFun (DecisionRule Y A) (fun _ => Y → A) := ⟨DecisionRule.toFun⟩

/-- The rule's loss has a well-defined finite expectation under the joint law of the state
`ω ∼ P` and the signal `y ∼ π(·|ω)`. -/
def RiskIntegrable
    {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    (P : DecisionProblem Ω A) (S : InformationStructure Ω Y)
    (δ : DecisionRule Y A) : Prop :=
  Integrable (fun z : Ω × Y => P.loss (δ z.2) z.1) (P.prior ⊗ₘ S.signal.toKernel)

/-- Prior-averaged expected loss `E[L(δ(Y), ω)]` of a signal-dependent rule, the expectation
being over `ω ∼ P` and `y ∼ π(·|ω)`. -/
def decisionRuleRisk
    {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    (P : DecisionProblem Ω A) (S : InformationStructure Ω Y)
    (δ : DecisionRule Y A) : ℝ :=
  ∫ z, P.loss (δ z.2) z.1 ∂(P.prior ⊗ₘ S.signal.toKernel)

/-- Optimal expected loss: the infimum, in `EReal`, of the expected loss over all measurable
rules whose expected loss is defined (integrable).  It is `⊤` when no such rule exists and may
be `⊥` when the expected losses are unbounded below; no real `sInf` fallback is used. -/
def bayesRisk
    {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    (P : DecisionProblem Ω A) (S : InformationStructure Ω Y) : EReal :=
  ⨅ δ : {δ : DecisionRule Y A // RiskIntegrable P S δ}, ((decisionRuleRisk P S δ.1 : ℝ) : EReal)

end DatasetValuationPMI


