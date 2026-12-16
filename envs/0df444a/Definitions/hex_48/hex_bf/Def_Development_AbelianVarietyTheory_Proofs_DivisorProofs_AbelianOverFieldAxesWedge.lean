-- Prove2me | Definitions.hex_48.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOverFieldAxesWedge
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOverFieldAxesWedge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:12.197567+00:00
-- url     : https://prove2.me/theorems/48bf1130-714d-564e-87a5-f29d1c59756a
-- title:
--   Abelian Over Field Axes Wedge
-- statement:
--   Definitions and structural lemmas for Abelian Over Field Axes Wedge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianOverFieldAxesWedge.lean

import Mathlib
import Definitions.hex_c3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyStructureSheafCohomologyAnyFieldStatement
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.AbCoh.FieldSq
end GlobalTheory.AbCoh.FieldSq


