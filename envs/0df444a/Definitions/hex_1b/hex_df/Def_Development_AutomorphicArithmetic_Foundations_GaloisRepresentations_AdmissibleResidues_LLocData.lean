-- Prove2me | Definitions.hex_1b.hex_df.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_LLocData
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_LLocData
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T16:01:28.439783+00:00
-- url     : https://prove2.me/theorems/1bdf90ac-acec-57b1-a2b5-e7a7182668d8
-- title:
--   LLoc Data
-- statement:
--   Definitions and structural lemmas for LLoc Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/LLocData.lean

import Definitions.hex_8c.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_RealAway
import Definitions.hex_a0.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_CsdSsOfFull
import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_ba.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_WdChar
import Definitions.hex_bb.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ArtinEl
import Definitions.hex_a0.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_NuChar
import Definitions.hex_c0.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_PairRel
import Definitions.hex_14.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqEmbed
import Definitions.hex_45.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwTamePair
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
open GlobalTheory.PRep


