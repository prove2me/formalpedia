-- Prove2me | Definitions.hex_e1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionCommutesPullbackCmEndoFourLe
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionCommutesPullbackCmEndoFourLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:25:44.534326+00:00
-- url     : https://prove2.me/theorems/e1a90cd5-4da4-503e-9b34-c8e135e61b3c
-- title:
--   Expansion Commutes Pullback Cm Endo Four Le
-- statement:
--   Definitions and structural lemmas for Expansion Commutes Pullback Cm Endo Four Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExpansionCommutesPullbackCmEndoFourLe.lean

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_5e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEInst
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_b1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MixedCrossIdentityGenericFibreStatement
import Definitions.hex_e4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSectionGenericFibreStatement
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemBasicOpenIffGs
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.PullExpansion
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
section
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
end
end GlobalTheory.PullExpansion


