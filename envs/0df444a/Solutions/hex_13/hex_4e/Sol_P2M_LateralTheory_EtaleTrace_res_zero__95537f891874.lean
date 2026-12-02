-- Prove2me | solution 1 for P2M_LateralTheory_EtaleTrace_res_zero__95537f891874
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:41:03.977514+00:00
-- url     : https://prove2.me/submissions/4ad60bba-a4cd-44e2-9206-13b10e1fe8b8

import Definitions.hex_a6.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionsDeterminedByPointsOfProper
import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected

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
theorem _root_.solution {q : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) : Sec.res g (0 : Sec (tw q 0) U) = 0 := map_zero _
end LateralTheory.EtaleTrace
