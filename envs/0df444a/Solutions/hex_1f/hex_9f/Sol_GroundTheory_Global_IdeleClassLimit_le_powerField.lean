-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.le_powerField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:51:33.060197+00:00
-- url     : https://prove2.me/submissions/48d4c21c-89c5-4c96-a9c8-b49a23e963c5

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Definitions.hex_49.hex_ce.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PowInvariant
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
import Theorems.hex_69.hex_bd.Thm_GroundTheory_Global_IdeleClassLimit_le_ofOpenSubgroup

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
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] (m : ℕ+) (s : Gal(ℚ̄/ℚ))
  (hs : s ∈ K.1.fixingSubgroup)
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution : K ≤ powerField K L m s hs := by
  refine le_ofOpenSubgroup fun τ ⟨k, u, hu, hτu⟩ ↦ ?_
  have h1 : u ∈ K.1.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (show K.1 ≤ L.1 from hKL.out) hu.1
  rw [hτu]
  exact mul_mem (zpow_mem hs k) h1
end GroundTheory.Global.IdeleClassLimit
