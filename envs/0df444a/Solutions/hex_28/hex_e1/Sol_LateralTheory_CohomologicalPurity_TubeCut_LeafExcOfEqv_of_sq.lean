-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafExcOfEqv_of_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:31:40.213331+00:00
-- url     : https://prove2.me/submissions/2c6fbc67-ede8-4692-bc66-a6332b41cb32

import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
import Theorems.hex_d8.hex_12.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafFix_of
import Theorems.hex_ad.hex_64.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafChiExc_of
import Theorems.hex_94.hex_e9.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafExcOfEqv_of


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hS : LeafChiSq) : LeafExcOfEqv := LeafExcOfEqv_of LeafFix_of (LeafChiExc_of hS)
end LateralTheory.CohomologicalPurity.TubeCut
