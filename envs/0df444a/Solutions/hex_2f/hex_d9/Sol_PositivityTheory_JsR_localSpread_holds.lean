-- Prove2me | solution 1 for PositivityTheory.JsR.localSpread_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:52:50.818089+00:00
-- url     : https://prove2.me/submissions/1ad88363-8a85-41b4-a270-b6403cff4e7f

import Definitions.hex_7e.hex_32.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_RamifiedExponentBounds_LocalSpreadOfLocalExpBound
import Definitions.hex_17.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_ExpBound
import Definitions.hex_bf.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenericUnitary_IsGenericOfEquiv
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_b6.hex_79.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_RamifiedExponentBounds_LocalExpBoundHolds
import Theorems.hex_53.hex_da.Thm_PositivityTheory_JsR_localExpBound_holds
import Theorems.hex_f2.hex_24.Thm_PositivityTheory_JsR_localSpread_of_localExpBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.JsR
namespace PositivityTheory.JsR
theorem _root_.solution : LocalSpread := localSpread_of_localExpBound localExpBound_holds
end PositivityTheory.JsR
