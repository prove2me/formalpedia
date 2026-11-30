-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_kummer_class_specification_of_existence_naturality_additivity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:40.746823+00:00
-- url     : https://prove2.me/submissions/24fd9bd9-6e56-4757-b667-8cff70c8a20a

import Definitions.hex_67.hex_0e.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassExplicitCocycle
import Definitions.hex_ca.hex_db.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassSpecificationOfExistenceNaturali
import Theorems.hex_46.hex_81.Thm_LateralTheory_EtaleFoundations_kum_spec_of_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (he : kum_exists) (hn : kum_nat) (ha : kum_add) : EtaleKummerClassExplicitCocycle := by
  intro q _
  exact ⟨fun X u hq => kum_spec_of_exists he q X u hq, fun f u hq => hn q f u hq, fun u v hq => ha q u v hq⟩
end LateralTheory.EtaleFoundations
