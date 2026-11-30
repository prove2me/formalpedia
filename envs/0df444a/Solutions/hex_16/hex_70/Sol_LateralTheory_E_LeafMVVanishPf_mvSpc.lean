-- Prove2me | solution 1 for LateralTheory.E.LeafMVVanishPf.mvSpc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:04:12.503768+00:00
-- url     : https://prove2.me/submissions/2535dbf8-9036-480e-bc1c-6fbf78478061

import Definitions.hex_24.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafAffCoverVanishPf
import Definitions.hex_b4.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_MVSpcPf
import Definitions.hex_34.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneHighPf
import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_c2.hex_e7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionLocallyIffOfPresheafFacts
import Definitions.hex_17.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosureProperties
import Definitions.hex_99.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleFreeSheafHomUniversalPropertyHolds
import Definitions.hex_cd.hex_6f.Def_Development_EtaleCohomology_TateTwists_EtaleMayerVietorisShortExactSequenceFreeOfCompon
import Definitions.hex_d1.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_LeafMVVanishPf
import Theorems.hex_21.hex_9a.Thm_LateralTheory_E_MVPf_MVSpc_of
import Theorems.hex_cb.hex_ee.Thm_LateralTheory_Fin_EtaleMayerVietorisChainsShortExact_intersectionNumber_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafMVVanishPf
namespace LateralTheory.E.LeafMVVanishPf
theorem _root_.solution : LateralTheory.E.MVPf.MVSpc :=
  LateralTheory.E.MVPf.MVSpc_of (fun R _ _ _ _ f g h => LateralTheory.Fin.EtaleMayerVietorisChainsShortExact.intersectionNumber_baseChange R f g h)
end LateralTheory.E.LeafMVVanishPf
