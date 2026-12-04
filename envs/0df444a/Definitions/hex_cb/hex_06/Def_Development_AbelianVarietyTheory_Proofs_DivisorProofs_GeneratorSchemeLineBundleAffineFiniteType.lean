-- Prove2me | Definitions.hex_cb.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorSchemeLineBundleAffineFiniteType
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorSchemeLineBundleAffineFiniteType
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T22:33:49.847882+00:00
-- url     : https://prove2.me/theorems/cb06f1ac-a3d3-5dc1-802c-611f5a23760b
-- title:
--   Generator Scheme Line Bundle Affine Finite Type
-- statement:
--   Definitions and structural lemmas for Generator Scheme Line Bundle Affine Finite Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratorSchemeLineBundleAffineFiniteType.lean

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_3b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InverseBundleGeneratorPointOfChartUnitsSections
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
namespace GenAffine
open GeneratorFunctor
set_option backward.isDefEq.respectTransparency false
end GenAffine
end GlobalTheory


