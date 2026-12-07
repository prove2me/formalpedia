-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KFock.piProdSch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:31.860237+00:00
-- url     : https://prove2.me/submissions/155c3c1b-5717-4cfc-8583-8ff40b3510c2

import Definitions.hex_3f.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_PiProdSchAlt
import Definitions.hex_8f.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_EvXTemperate
import Definitions.hex_8e.hex_14.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_PiProdSch
import Theorems.hex_35.hex_85.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFock_piProdSch__2821d6960c62


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFock
namespace PositivityTheory.SiegelWeilFormula.KFock
theorem _root_.solution (W : Type) [Fintype W] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (S : W → 𝓢(V, ℂ)) :
    ∃ T : 𝓢(W → V, ℂ), ∀ y, T y = ∏ w, S w (y w) :=
  piProdSch' W S
end PositivityTheory.SiegelWeilFormula.KFock
