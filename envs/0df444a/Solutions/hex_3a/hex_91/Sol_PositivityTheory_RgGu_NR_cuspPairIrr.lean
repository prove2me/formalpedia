-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.cuspPairIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:23:57.314093+00:00
-- url     : https://prove2.me/submissions/bdf9a959-2745-4ec9-863f-5a20bcdadedd

import Definitions.hex_5f.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ComapTwKer
import Definitions.hex_9b.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_DerFin
import Definitions.hex_a6.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_JacquetModuleThetaTwist
import Definitions.hex_0f.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_NontrivialOfIsIrreducible
import Definitions.hex_d8.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_CuspPair
import Definitions.hex_aa.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHoldsStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_f3.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_CuspPairIrr
import Theorems.hex_c9.hex_0a.Thm_PositivityTheory_RgGu_NR_nuPair
import Theorems.hex_df.hex_be.Thm_PositivityTheory_RgGu_NR_cuspPairIrr_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgGu.NR
theorem _root_.solution : GlobalTheory.BZSeg.CuspPairIrr k := cuspPairIrr_of k (nuPair k)
end PositivityTheory.RgGu.NR
