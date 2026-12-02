-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2b.analyticEndPNT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T13:11:56.121467+00:00
-- url     : https://prove2.me/submissions/55cefa4a-ebe9-4136-b912-32dbe7cda5f1

import Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
import Definitions.hex_5b.hex_a8.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountAllStatement
import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareOfPrimeNumberTheorem
import Definitions.hex_88.hex_6c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareWeakOfPrimeNumberTheorem
import Definitions.hex_4f.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionCompatibleMeanSquare
import Theorems.hex_2d.hex_69.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2b_analyticEndFinal
import Theorems.hex_1d.hex_c5.Thm_Formalism_HermitianLattices_WeakMeanSquareEstimates_mean_square_weak_of_prime_number_theorem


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
theorem _root_.solution : AnalyticEndPNT := by
  obtain ⟨c', hc', h⟩ := analyticEndFinal
  refine ⟨c', hc', fun hP ε A hε hε1 hA => ?_⟩
  obtain ⟨C₄, x₄, hC₄, hM⟩ := WeakMeanSquareEstimates.mean_square_weak_of_prime_number_theorem hP ε hε hε1
  exact h ε A C₄ x₄ hε hε1 hA hC₄ hM
end Formalism.L2.GlobalTheoryTheory.MergeGL2b
