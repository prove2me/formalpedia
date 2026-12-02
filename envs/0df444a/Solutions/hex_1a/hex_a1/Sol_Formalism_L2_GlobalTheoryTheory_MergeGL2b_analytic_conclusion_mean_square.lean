-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2b.analytic_conclusion_mean_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T13:12:05.112672+00:00
-- url     : https://prove2.me/submissions/fa88d6c1-0a82-4b20-926a-0e4bbc9c8958

import Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
import Definitions.hex_5b.hex_a8.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountAllStatement
import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareOfPrimeNumberTheorem
import Definitions.hex_88.hex_6c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareWeakOfPrimeNumberTheorem
import Definitions.hex_4f.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionCompatibleMeanSquare
import Theorems.hex_2d.hex_69.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2b_analyticEndFinal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.MergeGL2b
open Formalism.LFunctionChainParameters Formalism.HermitianLattices Formalism.L2.GlobalTheoryTheory.MergeGL2
namespace Formalism.L2.GlobalTheoryTheory.MergeGL2b
theorem _root_.solution :
    ∃ c' : ℝ, 0 < c' ∧ ∀ ε A x₄ : ℝ, 0 < ε → ε ≤ 1 → 0 < A → WeakMeanSquareEstimates.MeanSquareHypW ε 36 x₄ →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → FiltrationCocycleLiftCriterion.QDExists ε CVal0 x ∧
        ∃ (_ : Fact (q1At ε x).Prime) (_ : Fact (dAt ε x).Prime), EndFor c' ε A CVal0 x (q1At ε x) (dAt ε x) := by
  obtain ⟨c', hc', h⟩ := analyticEndFinal
  exact ⟨c', hc', fun ε A x₄ hε hε1 hA hM => h ε A 36 x₄ hε hε1 hA (by norm_num) hM⟩
end Formalism.L2.GlobalTheoryTheory.MergeGL2b
