-- Prove2me | Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal
-- name    : ExPostPrivacy_Terminal
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-12T03:50:54.26208+00:00
-- url     : https://prove2.me/theorems/4352de65-cd34-53de-886a-dee16156b05d
-- title:
--   Terminal observations and exact privacy loss
-- statement:
--   Project a stopped report to its index and last vector. Compare full and projected log density ratios under the first law with absolute continuity in each comparison. Define the signed projection, the $\ell_1$ norm, and a Laplace model specified by marginals and independent differences.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 4.1, Theorem 4 and Lemma A.1

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

namespace ExPostPrivacy
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ}

def lastPair (y : Report d) : ℕ × Vec d := (y.1, y.2 y.1)

def logRatio {Y : Type} [MeasurableSpace Y] (P Q : Measure Y) (y : Y) :=
  Real.log ((P.rnDeriv Q y).toReal)

def Reduces (P Q : Measure (Report d)) : Prop :=
  P ≪ Q ∧ P.map lastPair ≪ Q.map lastPair ∧
  ∀ᵐ y ∂P, logRatio P Q y = logRatio (P.map lastPair) (Q.map lastPair) (lastPair y)

def along (h z : Vec d) := (∑ i, h i * z i) / Real.sqrt (square h)
def taxicab (h : Vec d) := ∑ i, |h i|

def LaplaceMarginals (g : Schedule) (μ : Measure (Trace d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ n : ℕ,
    iIndepFun (parts (d := d) n) μ ∧
    μ.map (fun w => w n) = Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace (g.t n))

end
end ExPostPrivacy


