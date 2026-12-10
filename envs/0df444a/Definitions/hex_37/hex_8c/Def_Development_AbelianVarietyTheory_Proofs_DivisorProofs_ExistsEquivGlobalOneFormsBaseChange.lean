-- Prove2me | Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivGlobalOneFormsBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivGlobalOneFormsBaseChange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T09:54:52.338233+00:00
-- url     : https://prove2.me/theorems/378c783f-6331-5b56-9dd1-277b45e4a5c1
-- title:
--   Exists Equiv Global One Forms Base Change
-- statement:
--   Definitions and structural lemmas for Exists Equiv Global One Forms Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivGlobalOneFormsBaseChange.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_f8.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveOfLTensorFlatFamilyStatement
import Definitions.hex_8f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionsAffineOpenOfFlatSchemeStatement
import Definitions.hex_90.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineMapNeTopStatement
import Definitions.hex_6f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LTensorLiftBaseChangeGlobalOneFormsAffinePreimagStatement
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
open GlobalTheory.DeRham
namespace GlobalTheory.AbCoh
end GlobalTheory.AbCoh


