-- Prove2me | Definitions.hex_8f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDiagUnit
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDiagUnit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T18:52:31.108672+00:00
-- url     : https://prove2.me/theorems/8fb3ee7c-3e73-51d7-b2a9-9665683d2302
-- title:
--   Exists Diag Unit
-- statement:
--   Definitions and structural lemmas for Exists Diag Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDiagUnit.lean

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
namespace GlobalTheory.CompanionTheory.UnitaryCorrection
section Val
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end Val
section Anti
variable {L : Type} [Field L]
end Anti
section Core
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end Core
end GlobalTheory.CompanionTheory.UnitaryCorrection


