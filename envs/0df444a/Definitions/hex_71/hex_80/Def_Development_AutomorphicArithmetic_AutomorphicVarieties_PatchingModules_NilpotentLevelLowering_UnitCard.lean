-- Prove2me | Definitions.hex_71.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_UnitCard
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_UnitCard
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T11:36:40.185409+00:00
-- url     : https://prove2.me/theorems/71803736-05b9-5cee-a02d-6f1f881d6ad2
-- title:
--   Unit Card
-- statement:
--   Definitions and structural lemmas for Unit Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/UnitCard.lean

import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_5a.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_HkHypOf
import Definitions.hex_9f.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_MultiTwo
import Definitions.hex_90.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_SymOfVieta
import Definitions.hex_35.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_TwoMul
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_74.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_HomTwo
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


