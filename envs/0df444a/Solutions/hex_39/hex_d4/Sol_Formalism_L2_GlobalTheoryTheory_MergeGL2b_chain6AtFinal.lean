-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2b.chain6AtFinal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T13:11:27.0894+00:00
-- url     : https://prove2.me/submissions/082c1541-0aac-43b8-8eca-affc05974f11

import Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
import Definitions.hex_5b.hex_a8.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountAllStatement
import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareOfPrimeNumberTheorem
import Definitions.hex_88.hex_6c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareWeakOfPrimeNumberTheorem
import Definitions.hex_4f.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionCompatibleMeanSquare
import Theorems.hex_2d.hex_69.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2b_analyticEndFinal
import Theorems.hex_f2.hex_bc.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_chain6At
import Theorems.hex_a2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_core_of_coreAt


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
theorem _root_.solution : Chain6AtFinal := by
  obtain ⟨Cord, hC, h⟩ := chain6At
  obtain ⟨c', _, hE⟩ := analyticEndFinal
  refine ⟨Cord, hC, fun eD eL A K cHH eK eW KW ε C₄ x₄ hε hε4 hA hC₄ hM => ?_⟩
  obtain ⟨xa, hxa⟩ := h eD eL A K cHH eK CVal0 eW KW ε hε hε4 hA
  obtain ⟨xb, hxb⟩ := hE ε A C₄ x₄ hε (by linarith) hA hC₄ hM
  refine ⟨max xa xb, fun x hx => ?_⟩
  obtain ⟨_, iq, id, hEnd⟩ := hxb x (le_trans (le_max_right _ _) hx)
  exact ⟨iq, id, fun hc => hxa x (le_trans (le_max_left _ _) hx)
    (core_of_coreAt _ _ A Cord eD eL K cHH eK CVal0 eW KW ε x hEnd.1 hc)⟩
end Formalism.L2.GlobalTheoryTheory.MergeGL2b
