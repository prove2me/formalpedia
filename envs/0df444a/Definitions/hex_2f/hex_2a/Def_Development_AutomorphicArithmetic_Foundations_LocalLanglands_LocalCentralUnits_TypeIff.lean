-- Prove2me | Definitions.hex_2f.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_TypeIff
-- name    : Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_TypeIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:35:44.099389+00:00
-- url     : https://prove2.me/theorems/2f2a8a69-97b2-5993-9975-1eb4daa988c4
-- title:
--   Type Iff
-- statement:
--   Definitions and structural lemmas for Type Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/TypeIff.lean

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
import Definitions.hex_a0.hex_77.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_FinrankK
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
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Zero.LLC
end UpperTheory.Zero.LLC
end


