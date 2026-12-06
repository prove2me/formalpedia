-- Prove2me | Definitions.hex_25.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCentralizerCompactPart
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCentralizerCompactPart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:09:18.736246+00:00
-- url     : https://prove2.me/theorems/251a7abd-0f5a-5d77-86d9-1d0ccd1e6c66
-- title:
--   Twisted Centralizer Compact Part
-- statement:
--   Definitions and structural lemmas for Twisted Centralizer Compact Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedCentralizerCompactPart.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.CompanionTheory.CentOk
end GlobalTheory.CompanionTheory.CentOk


