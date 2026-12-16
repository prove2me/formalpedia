-- Prove2me | Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureCohomologyResidueFieldFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureCohomologyResidueFieldFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:07:33.022664+00:00
-- url     : https://prove2.me/theorems/6e9fd4ca-fc72-5353-8988-01f24cc71d1d
-- title:
--   Structure Cohomology Residue Field Fibre
-- statement:
--   Definitions and structural lemmas for Structure Cohomology Residue Field Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StructureCohomologyResidueFieldFibre.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_04.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapAlgHomAlgebraMap
import Definitions.hex_2e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteProjectiveModel
import Definitions.hex_c5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimLEIsLocalRingQuotPow
import Definitions.hex_5b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomSplitBaseChange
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
namespace GlobalTheory.AbCoh.CohBaseChange
end GlobalTheory.AbCoh.CohBaseChange


