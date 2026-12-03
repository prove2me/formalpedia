-- Prove2me | Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemBasicOpenIffGs
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemBasicOpenIffGs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:37:01.861245+00:00
-- url     : https://prove2.me/theorems/44ec74f6-7a58-5982-b568-83ae982f66fb
-- title:
--   Mem Basic Open Iff Gs
-- statement:
--   Definitions and structural lemmas for Mem Basic Open Iff Gs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MemBasicOpenIffGs.lean

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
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
namespace GlobalTheory.SectionRatio
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
end GlobalTheory.SectionRatio


