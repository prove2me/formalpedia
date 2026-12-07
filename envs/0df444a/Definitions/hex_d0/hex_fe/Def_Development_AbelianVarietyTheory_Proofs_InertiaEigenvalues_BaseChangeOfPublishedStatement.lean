-- Prove2me | Definitions.hex_d0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeOfPublishedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeOfPublishedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:57:20.771179+00:00
-- url     : https://prove2.me/theorems/d0fec9dc-a187-5aa5-8cae-3932374b06d3
-- title:
--   Base Change Of Published Statement
-- statement:
--   Definitions and structural lemmas for Base Change Of Published Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangeOfPublishedStatement.lean

import Mathlib
import Definitions.hex_e0.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeOfHyp
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsSpehOne
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_74.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecT
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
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


