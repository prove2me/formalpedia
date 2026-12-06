-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.classSymbolEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:13:11.264482+00:00
-- url     : https://prove2.me/submissions/0cb41fff-f71f-49be-95f0-515603251720

import Mathlib
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Definitions.hex_b6.hex_4a.Def_GroundTheory_GlobalFields_GlobalReciprocity_RangeDiagonalLeKerIdeleSymbol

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
open IsDedekindDomain NumberField IntermediateField IdeleGroup Filter Topology
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (x : IdeleGroup K.1) :
    classSymbolEquiv K L (QuotientGroup.mk (IdeleClassGroup.mk K.1 x)) = ideleSymbol K.1 L.1 x :=
  rfl
end GroundTheory.Global.IdeleClassLimit
