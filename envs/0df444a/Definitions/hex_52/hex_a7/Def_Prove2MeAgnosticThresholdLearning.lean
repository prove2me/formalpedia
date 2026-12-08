-- Prove2me | Definitions.hex_52.hex_a7.Def_Prove2MeAgnosticThresholdLearning
-- name    : Prove2MeAgnosticThresholdLearning
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:27:18.149836+00:00
-- url     : https://prove2.me/theorems/52a79290-5394-5834-8699-7ed9b4e54800
-- title:
--   Steinke–Zakynthinou’s proper agnostic threshold learner — definitions
-- statement:
--   A labeled observation consists of a real feature and a Boolean label. The paired pool has 2n independent draws. The selector is uniform over all n-bit strings. Conditional information integrates the Kullback–Leibler divergence from the conditional joint law to the conditional product of the marginals. Empirical loss is the fraction of wrong threshold predictions.
-- source:
--   Steinke and Zakynthinou, Reasoning About Generalization via Conditional Mutual Information, COLT 2020, §3, separately rewarded proper case of Conjecture 6, https://proceedings.mlr.press/v125/steinke20b/steinke20b.pdf

import Mathlib

namespace Prove2MeAgnosticThresholdLearning

open MeasureTheory ProbabilityTheory

abbrev Observation := ℝ × Bool
abbrev Sample (n : ℕ) := Fin n → Observation
abbrev Pool (n : ℕ) := Fin n → Bool → Observation
abbrev Selector (n : ℕ) := Fin n → Bool

def select {n : ℕ} (T : Pool n) (s : Selector n) : Sample n :=
  fun i => T i (s i)

noncomputable def selectorLaw (n : ℕ) : Measure (Selector n) :=
  (Fintype.card (Selector n) : ENNReal)⁻¹ • Measure.count

noncomputable def poolLaw (n : ℕ) (D : Measure Observation) : Measure (Pool n) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Bool => D

noncomputable def jointLaw {n : ℕ} (A : Kernel (Sample n) ℝ) (T : Pool n) :
    Measure (Selector n × ℝ) :=
  ∑ s : Selector n, (selectorLaw n {s}) •
    Measure.map (fun t => (s, t)) (A (select T s))

noncomputable def conditionalInformation {n : ℕ} (A : Kernel (Sample n) ℝ)
    (D : Measure Observation) : ENNReal :=
  ∫⁻ T, InformationTheory.klDiv (jointLaw A T)
    ((selectorLaw n).prod ((jointLaw A T).map Prod.snd)) ∂poolLaw n D

noncomputable def predict (t : Option ℝ) (x : ℝ) : Bool :=
  match t with
  | none => false
  | some a => decide (a ≤ x)

noncomputable def empiricalLoss {n : ℕ} (z : Sample n) (t : Option ℝ) : ℝ :=
  (∑ i : Fin n, (if predict t (z i).1 = (z i).2 then 0 else 1 : ℝ)) / n

noncomputable def expectedLoss {n : ℕ} (A : Kernel (Sample n) ℝ) (z : Sample n) : ℝ :=
  ∫ t, empiricalLoss z (some t) ∂A z

end Prove2MeAgnosticThresholdLearning


