-- Prove2me | Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitThroughModuliGenericPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitThroughModuliGenericPoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:08:08.215526+00:00
-- url     : https://prove2.me/theorems/6136caad-112f-577c-88ff-117cc579b350
-- title:
--   Exists Unitary Trait Through Moduli Generic Point
-- statement:
--   Definitions and structural lemmas for Exists Unitary Trait Through Moduli Generic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryTraitThroughModuliGenericPoint.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiabelianExtensionDvr
import Definitions.hex_15.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFiniteExtPelUnif
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMonomialLevelFormDvr
import Definitions.hex_7b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionUnitaryPointGenericFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UTraitExt
end GlobalTheory.UTraitExt
namespace GlobalTheory.UTraitExt
end GlobalTheory.UTraitExt


