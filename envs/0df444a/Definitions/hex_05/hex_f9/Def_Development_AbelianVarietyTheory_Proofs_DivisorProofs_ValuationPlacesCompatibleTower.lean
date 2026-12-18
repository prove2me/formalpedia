-- Prove2me | Definitions.hex_05.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPlacesCompatibleTower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPlacesCompatibleTower
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T09:52:14.561346+00:00
-- url     : https://prove2.me/theorems/05f99e53-d233-5328-a29a-90f35b5a78bc
-- title:
--   Valuation Places Compatible Tower
-- statement:
--   Definitions and structural lemmas for Valuation Places Compatible Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationPlacesCompatibleTower.lean

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Statement
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_aa.hex_e6.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_RealStructures_Imports
import Definitions.hex_8b.hex_62.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_ImportsBis
import Definitions.hex_74.hex_72.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_RamificationIdxEqOneAndInertiaDegEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.LocalDegreeOne
open scoped Pointwise
end GlobalTheory.LocalDegreeOne


