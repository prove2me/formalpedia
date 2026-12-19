-- Prove2me | Definitions.hex_69.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PCuspIne
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PCuspIne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T03:11:15.172888+00:00
-- url     : https://prove2.me/theorems/69f90899-7e67-5d92-a5ce-59f369c03ddc
-- title:
--   PCusp Ine
-- statement:
--   Definitions and structural lemmas for PCusp Ine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PCuspIne.lean

import Definitions.hex_07.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_ResEmbCompat
import Definitions.hex_17.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_ExtEx
import Definitions.hex_a0.hex_77.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_FinrankK
import Definitions.hex_2f.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_TypeIff
import Definitions.hex_69.hex_51.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_TypeEx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open NumberField IsDedekindDomain ValuativeRel Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Shin
open GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.V.Published UpperTheory.CBC UpperTheory.Gal.InertialTypesAlt
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


