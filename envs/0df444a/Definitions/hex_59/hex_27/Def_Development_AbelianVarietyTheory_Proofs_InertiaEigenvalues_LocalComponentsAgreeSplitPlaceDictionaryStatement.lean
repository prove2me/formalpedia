-- Prove2me | Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsAgreeSplitPlaceDictionaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsAgreeSplitPlaceDictionaryStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T19:48:43.962176+00:00
-- url     : https://prove2.me/theorems/592753bb-ced7-50d9-ab7f-e77378a2892e
-- title:
--   Local Components Agree Split Place Dictionary Statement
-- statement:
--   Definitions and structural lemmas for Local Components Agree Split Place Dictionary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalComponentsAgreeSplitPlaceDictionaryStatement.lean

import Mathlib
import Definitions.hex_21.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsAgreeSplitPlaceDictionary
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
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


