-- Prove2me | Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:37.553843+00:00
-- url     : https://prove2.me/theorems/cf5be8a8-6eb9-5716-92d5-c41dcc9874d2
-- title:
--   Lubin Tate Action
-- statement:
--   Definitions and structural lemmas for Lubin Tate Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateAction.lean

import Mathlib
import Definitions.hex_8e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharZeroAdicCompletion
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Definitions.hex_07.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateTorsionGaloisActionStatement
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinFrobeniusActionStatement
import Definitions.hex_23.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupDenseInDecompositionStatement
import Definitions.hex_4d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinUnitOfUniformizerStatement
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
noncomputable section
namespace GlobalTheory.LTRecip
end GlobalTheory.LTRecip
end


