-- Prove2me | solution 1 for GroundTheory.Global.Cyclotomic.isClosed_decompositionDegreeImageIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:28.388635+00:00
-- url     : https://prove2.me/submissions/12f79792-baa2-4ebb-a798-46afdcb31334

import Mathlib
import Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Theorems.hex_b2.hex_39.Thm_GroundTheory_Global_Cyclotomic_continuous_degree
import Theorems.hex_02.hex_1a.Thm_GroundTheory_Global_Cyclotomic_isClosed_stabilizer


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
open GroundTheory.Global.Cyclotomic
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract ProfiniteInteger
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (P : Ideal (𝓞 ℚ̄))
namespace GroundTheory.Global.Cyclotomic
theorem _root_.solution (L : IntermediateField ℚ ℚ̄) :
    IsClosed (decompositionDegreeImageIn P L : Set ℤ̂) :=
  (((isClosed_stabilizer P).inter (InfiniteGalois.fixingSubgroup_isClosed L)).isCompact.image
    (continuous_toAdd.comp continuous_degree)).isClosed
end GroundTheory.Global.Cyclotomic
