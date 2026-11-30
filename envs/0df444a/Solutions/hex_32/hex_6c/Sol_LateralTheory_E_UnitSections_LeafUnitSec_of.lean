-- Prove2me | solution 1 for LateralTheory.E.UnitSections.LeafUnitSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:08:45.08813+00:00
-- url     : https://prove2.me/submissions/3c296b0e-ea8a-4654-8dd0-7284920aa380

import Definitions.hex_4e.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators_LeafTwGenIndepOf
import Definitions.hex_c0.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafPrimCoverPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Definitions.hex_35.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_UnitSections
import Theorems.hex_dc.hex_43.Thm_LateralTheory_E_UnitSections_powLocal
import Theorems.hex_b3.hex_cf.Thm_LateralTheory_E_LeafPrimCoverPf_LeafPrimCover_of
import Theorems.hex_50.hex_fa.Thm_LateralTheory_E_LeafUnitSecPf_Indep_LeafUnitSec_of
import Theorems.hex_c0.hex_f5.Thm_LateralTheory_E_LeafUnitSecPf_LeafUnitSec_of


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
open LateralTheory LateralTheory.E LateralTheory.E.UnitSections
namespace LateralTheory.E.UnitSections
theorem _root_.solution : LateralTheory.E.LeafOneExistsPf.LeafUnitSec :=
  LateralTheory.E.LeafUnitSecPf.Indep.LeafUnitSec_of LateralTheory.E.LeafPrimCoverPf.LeafPrimCover_of powLocal
end LateralTheory.E.UnitSections
