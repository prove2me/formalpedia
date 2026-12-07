-- Prove2me | Definitions.hex_52.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SphRead
-- name    : Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SphRead
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:27:25.855412+00:00
-- url     : https://prove2.me/theorems/522d0b0c-b3c7-5d8e-9b5a-203b0d6e59f9
-- title:
--   Sph Read
-- statement:
--   Definitions and structural lemmas for Sph Read, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/SphRead.lean

import Definitions.hex_9d.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_GoodAUIso
import Definitions.hex_df.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSatakeParameterSphericalInertPlaceStatement
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSatakeParameterAtInertPlaceOfSphericalStatement
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSatakeParameterInertDatumOfDictionarySpherStatement
import Definitions.hex_14.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedOfSphericalVectorDictionaryStatement
import Definitions.hex_45.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertSatakeParametersAgreeUnderDictionaryStatement
import Definitions.hex_a9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalReciprocityUnramifiedSpherical
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.One.M.Sph
end UpperTheory.One.M.Sph


