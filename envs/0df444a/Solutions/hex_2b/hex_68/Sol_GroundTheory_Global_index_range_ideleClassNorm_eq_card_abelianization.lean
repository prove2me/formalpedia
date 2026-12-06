-- Prove2me | solution 1 for GroundTheory.Global.index_range_ideleClassNorm_eq_card_abelianization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:32:51.13472+00:00
-- url     : https://prove2.me/submissions/2d0bf853-912e-42ba-bc0f-90373c62bade

import Mathlib
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_ef.hex_fd.Def_GroundTheory_GlobalFields_ExistenceTheorem_NormLimitation
import Theorems.hex_2d.hex_ac.Thm_GroundTheory_Global_finrank_maxAbelian
import Theorems.hex_b9.hex_0f.Thm_GroundTheory_Global_range_ideleClassNorm_maxAbelian
import Theorems.hex_c8.hex_5b.Thm_GroundTheory_Global_index_range_ideleClassNorm_eq_finrank_of_isMulCommutative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
universe u
variable {K M : Type u} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
namespace GroundTheory.Global
theorem _root_.solution :
    (ideleClassNorm K M).range.index = Nat.card (Abelianization Gal(M/K)) := by
  rw [← range_ideleClassNorm_maxAbelian, index_range_ideleClassNorm_eq_finrank_of_isMulCommutative,
    finrank_maxAbelian]
end GroundTheory.Global
