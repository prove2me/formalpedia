-- Prove2me | Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueUnitsGlueArtinFibreProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueUnitsGlueArtinFibreProduct
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-11T05:41:41.292305+00:00
-- url     : https://prove2.me/theorems/331994dd-c093-5726-b91e-de66b6f929a9
-- title:
--   Exists Unique Units Glue Artin Fibre Product
-- statement:
--   Definitions and structural lemmas for Exists Unique Units Glue Artin Fibre Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueUnitsGlueArtinFibreProduct.lean

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_ac.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOverArtinFibreProductIsPushoutStatement
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_e6.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_FnOfComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.PinchUnits
open ReciprocityTheory.ChartRestriction.G.Out.TLinPf
end GlobalTheory.PinchUnits


