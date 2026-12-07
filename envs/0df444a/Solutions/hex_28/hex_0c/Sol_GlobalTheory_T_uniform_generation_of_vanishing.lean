-- Prove2me | solution 1 for GlobalTheory.T.uniform_generation_of_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:47:21.842354+00:00
-- url     : https://prove2.me/submissions/db3c913b-ae09-4f67-81a2-160401c02f9b

import Mathlib
import Definitions.hex_23.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformGenerationOfVanishing
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_68.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformGenerationOfVanishingStatement
import Theorems.hex_10.hex_d8.Thm_GlobalTheory_CompanionTheory_GE_uniformGen_of_gradedNoeth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GradedNoeth → UniformVanishing → UniformGen := by
  first | exact @GlobalTheory.CompanionTheory.GE.uniformGen_of_gradedNoeth | exact GlobalTheory.CompanionTheory.GE.uniformGen_of_gradedNoeth | (intros; apply GlobalTheory.CompanionTheory.GE.uniformGen_of_gradedNoeth <;> assumption)
end _root_.GlobalTheory.T
