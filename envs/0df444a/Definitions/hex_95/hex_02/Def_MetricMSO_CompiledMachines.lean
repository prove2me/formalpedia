-- Prove2me | Definitions.hex_95.hex_02.Def_MetricMSO_CompiledMachines
-- name    : MetricMSO_CompiledMachines
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-11-28T07:46:06.159469+00:00
-- url     : https://prove2.me/theorems/95020255-21ab-469b-b2b8-bb3fea01e556
-- title:
--   Binary machine specifications for constructing and interpreting weighted marking models
-- statement:
--   One fixed machine per task compiles raw graph-and-formula inputs within a uniform width-parameterized bound. A single binary evaluator must compute the DP answer on arbitrary explicit marking models in polynomial time.
-- source:
--   Auxiliary constructions for Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Theorem 2.8, pp. 16-17.

import Mathlib
import Definitions.hex_da.hex_71.Def_MetricMSO_CompiledModel
import Definitions.hex_37.hex_db.Def_MetricMSO_encodeInput
import Definitions.hex_b6.hex_ce.Def_MetricMSO_IsCMSO1
import Definitions.hex_58.hex_2e.Def_MetricMSO_IsFormulaIn
import Definitions.hex_b6.hex_b4.Def_PlantedSubgraphLD_tw
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

namespace MetricMSO.Compiled

open HMBinPacking (OutputsWithin)
open PlantedSubgraphLD (tw)

/-- From the original task input alone, produce a binary marking model for its solution family. -/
def HasModelCompiler : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∃ a : ℕ, ∀ task : Task,
    ∃ M : Turing.TM2ComputableAux Bool Bool,
      ∀ (I : Instance) (rV rE : ℕ) (φ : Formula) (w : Weights I rV rE),
        NoMetric φ → IsFormulaIn φ rV rE →
        ∃ p : Model, Presents p task I φ rV rE w ∧
          (p.encode task).length ≤
            f (φ.length + tw I.G) * ((encodeInput task I φ rV rE w).length + 1)^a ∧
          OutputsWithin M (encodeInput task I φ rV rE w) (p.encode task)
            (f (φ.length + tw I.G) * ((encodeInput task I φ rV rE w).length + 1)^a)

/-- A fixed binary machine interprets the explicit tree, including all table arithmetic. -/
def HasModelEvaluator : Prop :=
  ∃ (E : Turing.TM2ComputableAux Bool Bool) (b d : ℕ), ∀ (task : Task) (p : Model),
    OutputsWithin E (p.encode task) (p.answer task) (b * ((p.encode task).length + 1)^d)

end MetricMSO.Compiled


