-- Prove2me | Definitions.hex_a1.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IrreducibleWeilDeligneTameLevelEqCharacter
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IrreducibleWeilDeligneTameLevelEqCharacter
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T19:14:50.194863+00:00
-- url     : https://prove2.me/theorems/a1dae10b-227e-5bad-8f77-f427a96a2de3
-- title:
--   Irreducible Weil Deligne Tame Level Eq Character
-- statement:
--   Definitions and structural lemmas for Irreducible Weil Deligne Tame Level Eq Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IrreducibleWeilDeligneTameLevelEqCharacter.lean

import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N ValuativeRel
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


