-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.jj_gM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:00:58.20827+00:00
-- url     : https://prove2.me/submissions/801dc88a-ae59-482c-9cad-b9eb1d4746b9

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_0c.hex_d1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcIdentPf
import Definitions.hex_36.hex_b2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChPushPf
import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf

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
variable {P' P : Arrow Spc} (φ : P' ⟶ P)
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution : jj φ ≫ gM φ = dbl.inr P := pushout.inr_desc _ _ _
end LateralTheory.CohomologicalPurity.TubeCut
