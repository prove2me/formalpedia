-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clauseP_of_framesP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:02:41.3884+00:00
-- url     : https://prove2.me/submissions/6a5ec22a-eb7c-43b3-8b35-939e4a1cb391

import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
import Theorems.hex_cb.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_localLattice_selfDual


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
theorem _root_.solution {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word) (hF : FramesP X u) : ClauseP D u :=
  ⟨(X.atT u).lattice₂, fun c => localLattice_selfDual X u c, hF⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
