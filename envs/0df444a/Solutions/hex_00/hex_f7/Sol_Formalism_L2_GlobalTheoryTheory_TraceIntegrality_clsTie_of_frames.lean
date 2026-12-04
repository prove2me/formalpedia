-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsTie_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:01:44.548669+00:00
-- url     : https://prove2.me/submissions/65a31e68-a43b-46c7-a766-a66fffede8bf

import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
import Theorems.hex_1c.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clauseP_of_framesP
import Theorems.hex_47.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsTie_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word)
    (hF : ∀ i ≤ D.R.m, FramesStep D u i) (hP : FramesP X u) : Formalism.MainNotions.flipTwoThree.ClsTie D u :=
  clsTie_of X u hF (clauseP_of_framesP X u hP)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
