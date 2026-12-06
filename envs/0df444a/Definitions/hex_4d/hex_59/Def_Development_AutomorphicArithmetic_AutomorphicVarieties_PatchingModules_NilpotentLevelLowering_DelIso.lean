-- Prove2me | Definitions.hex_4d.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_DelIso
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_DelIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:12:52.779162+00:00
-- url     : https://prove2.me/theorems/4d59df08-21d7-5546-b229-9236616b89da
-- title:
--   Del Iso
-- statement:
--   Definitions and structural lemmas for Del Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/DelIso.lean

import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_b9.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwIwQuot
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Pa.Lev
end UpperTheory.V.Pa.Lev


