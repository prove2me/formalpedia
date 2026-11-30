-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_TubeCut_LeafPrdAff_of__ba0b398182df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:09.795183+00:00
-- url     : https://prove2.me/submissions/3c336372-1938-49ec-8697-bd1e3a7516ed

import Definitions.hex_1d.hex_34.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPf
import Definitions.hex_55.hex_95.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPfQuot
import Theorems.hex_1f.hex_53.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafAffQuot_pf
import Theorems.hex_a7.hex_5c.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafPrdAff_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hT : LeafThom) (hA : LeafActNat) (h1 : LeafHensH) (h3 : LeafExcAff)
    (hQ : LeafQuot) (hI : LeafIndExc) : LeafPrdAff :=
  LeafPrdAff_of hT hA h1 leafAffQuot_pf h3 hQ hI
end LateralTheory.CohomologicalPurity.TubeCut
