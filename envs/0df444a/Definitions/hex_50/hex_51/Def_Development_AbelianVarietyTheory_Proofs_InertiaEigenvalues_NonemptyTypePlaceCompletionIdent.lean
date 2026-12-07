-- Prove2me | Definitions.hex_50.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTypePlaceCompletionIdent
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTypePlaceCompletionIdent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:03:05.289889+00:00
-- url     : https://prove2.me/theorems/5051e50f-3c17-5227-a0a4-cb5f411f5399
-- title:
--   Nonempty Type Place Completion Ident
-- statement:
--   Definitions and structural lemmas for Nonempty Type Place Completion Ident, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyTypePlaceCompletionIdent.lean

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_70.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRingEquivPadicOfResidueCardUniformizer
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixOfStabilizerTrivial
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain ValuativeRel
namespace GlobalTheory.TypeIdent
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.TypeRec.factG
end GlobalTheory.TypeIdent
end


