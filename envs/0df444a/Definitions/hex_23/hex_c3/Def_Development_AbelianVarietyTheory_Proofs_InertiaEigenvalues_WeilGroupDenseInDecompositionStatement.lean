-- Prove2me | Definitions.hex_23.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupDenseInDecompositionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupDenseInDecompositionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:08:14.080625+00:00
-- url     : https://prove2.me/theorems/23c32fb4-542b-5057-81b3-c5b4ac08336a
-- title:
--   Weil Group Dense In Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Weil Group Dense In Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeilGroupDenseInDecompositionStatement.lean

import Mathlib
import Definitions.hex_f9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupDenseInDecomposition
import Mathlib
import Definitions.hex_8e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharZeroAdicCompletion
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


