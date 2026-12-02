-- Prove2me | solution 1 for LateralTheory.EtaleTrace.tateTwistSection_constantOnPoints_of_twLoc_ptCov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:29:36.214387+00:00
-- url     : https://prove2.me/submissions/4cabc37e-14a0-417b-a81a-a8651a468c6c

import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Definitions.hex_7f.hex_0f.Def_Development_EtaleCohomology_EtaleTrace_TateTwistSectionConstantOnPointsOfTwLocPtCov
import Theorems.hex_62.hex_48.Thm_LateralTheory_EtaleTrace_ConnLoc_pf
import Theorems.hex_00.hex_54.Thm_LateralTheory_EtaleTrace_PtLift_of
import Theorems.hex_cb.hex_a5.Thm_LateralTheory_EtaleTrace_tateTwistSection_constantOnPoints_of_connLoc_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace
namespace LateralTheory.EtaleTrace
theorem _root_.solution (hT : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.TwLoc) (hC : PtCov) : EtaleTateTwistSectionConstantOnPointsOfConnectedProper :=
  tateTwistSection_constantOnPoints_of_connLoc_lift hT ConnLoc_pf (PtLift_of hC)
end LateralTheory.EtaleTrace
