-- Prove2me | Definitions.hex_06.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalRepOfReadingLaws
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalRepOfReadingLaws
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:02:29.141399+00:00
-- url     : https://prove2.me/theorems/0650358c-0e41-5c04-b325-668a4dc0787c
-- title:
--   Local Rep Of Reading Laws
-- statement:
--   Definitions and structural lemmas for Local Rep Of Reading Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalRepOfReadingLaws.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_30.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraicModularFormsStrongMultiplicityOneStatement
import Definitions.hex_16.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNonsplitPlaceWithInertDatumStatement
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSatakeParameterAtInertPlaceOfSphericalStatement
import Definitions.hex_c2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySatakeEqOfSameUnramifiedBaseChangeStatement
import Definitions.hex_7a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceOfSplitPlaceRealSubfieldHostStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.RepOfLocal
end GlobalTheory.RepOfLocal


