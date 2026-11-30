-- Prove2me | solution 1 for LateralTheory.E.LeafKumFieldPf.etale_kummer_sequence_degree_zero_global_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:40:25.050132+00:00
-- url     : https://prove2.me/submissions/ddeaee85-80c7-44d7-9324-f92006ab9279

import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Definitions.hex_b3.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
import Definitions.hex_e0.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuPf
import Definitions.hex_6a.hex_1f.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_H0Naturality
import Definitions.hex_6b.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_GmSecSurj
import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
import Definitions.hex_be.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields
import Theorems.hex_8e.hex_30.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_etale_kummer_degree_zero_cohomology_of_sections_and_units_surjective
import Theorems.hex_8b.hex_47.Thm_LateralTheory_E_H2CurveOrder_kumSecSurj
import Theorems.hex_17.hex_e9.Thm_LateralTheory_E_LeafKumFieldPf_GmSecSurj_LeafGmSecSurj_of
import Theorems.hex_a6.hex_8d.Thm_LateralTheory_E_LeafKumFieldPf_H0Naturality_etale_degree_zero_cohomology_natural_in_sheaf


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
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumFieldPf
open LateralTheory.E.E4
namespace LateralTheory.E.LeafKumFieldPf
theorem _root_.solution : LateralTheory.E.H2CurveOrder.LeafKumSeqPf.KummerUnitsSurjectH0 := fun hy =>
  LateralTheory.E.H2CurveOrder.KummerH0Surjection.etale_kummer_degree_zero_cohomology_of_sections_and_units_surjective LateralTheory.E.H2CurveOrder.kumSecSurj
    (LateralTheory.E.LeafKumFieldPf.H0Naturality.etale_degree_zero_cohomology_natural_in_sheaf hy.2.2.2.2.2.2.2.1)
    LateralTheory.E.LeafKumFieldPf.GmSecSurj.LeafGmSecSurj_of hy
end LateralTheory.E.LeafKumFieldPf
