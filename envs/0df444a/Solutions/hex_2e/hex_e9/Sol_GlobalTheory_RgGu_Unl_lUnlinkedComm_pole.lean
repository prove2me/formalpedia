-- Prove2me | solution 1 for GlobalTheory.RgGu.Unl.lUnlinkedComm_pole
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:21:08.292966+00:00
-- url     : https://prove2.me/submissions/47dd66ad-d5fb-4a2b-9fbb-2c7a67aa09d0

import Mathlib
import Definitions.hex_c7.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedIrrOfHeredity
import Definitions.hex_f3.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_CuspPairIrr
import Definitions.hex_85.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetAll
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GeometricSplitting_Imports
import Definitions.hex_1d.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedCommPole
import Theorems.hex_c0.hex_ba.Thm_GlobalTheory_RgGu_Unl_lUnlinkedIrr_pole
import Theorems.hex_be.hex_73.Thm_GlobalTheory_RgGu_Unl_lUnlinkedComm_of_irr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RgGu GlobalTheory.RgGu.Unl
namespace GlobalTheory.RgGu.Unl
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
      GlobalTheory.BZSeg.LUnlinkedComm k :=
  fun k _ _ _ _ => lUnlinkedComm_of_irr k (lUnlinkedIrr_pole hZ k)
end GlobalTheory.RgGu.Unl
