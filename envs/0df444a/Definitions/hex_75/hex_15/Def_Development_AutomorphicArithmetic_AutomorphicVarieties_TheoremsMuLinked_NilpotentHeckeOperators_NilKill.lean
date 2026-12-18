-- Prove2me | Definitions.hex_75.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NilpotentHeckeOperators_NilKill
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NilpotentHeckeOperators_NilKill
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T11:02:55.984901+00:00
-- url     : https://prove2.me/theorems/7515bd8b-6bda-5295-8f53-91c22ea7db32
-- title:
--   Nil Kill
-- statement:
--   Definitions and structural lemmas for Nil Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NilpotentHeckeOperators/NilKill.lean

import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_16.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_IsoFix
import Definitions.hex_11.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ThetaLoc
import Definitions.hex_07.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqLine
import Definitions.hex_02.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NilpotentHeckeOperators_AbsNil
import Definitions.hex_fb.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NilpotentHeckeOperators_ThetaFin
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
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev UpperTheory.V.Th
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


