-- Prove2me | solution 1 for PositivityTheory.Groth.lUnlinkedIrr_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T08:30:46.033389+00:00
-- url     : https://prove2.me/submissions/6a8f55c8-fedb-4918-98d5-85e6f4fa9854

import Mathlib
import Definitions.hex_4f.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
import Definitions.hex_45.hex_49.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_HeadSeg
import Definitions.hex_8c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegmentRepresentation
import Definitions.hex_bd.hex_68.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_EssSquareIntegrableSegmentsHolds
import Theorems.hex_83.hex_43.Thm_PositivityTheory_Exh_lUnlinkedIrr_of_seg
import Theorems.hex_b5.hex_7d.Thm_PositivityTheory_RgGu_segmentRepresentation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Groth
namespace PositivityTheory.Groth
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    GlobalTheory.BZSeg.LUnlinkedIrr k := PositivityTheory.Exh.lUnlinkedIrr_of_seg PositivityTheory.RgGu.segmentRepresentation k
end PositivityTheory.Groth
