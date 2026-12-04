-- Prove2me | Definitions.hex_63.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicElementBlockForm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicElementBlockForm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:39:04.316321+00:00
-- url     : https://prove2.me/theorems/631afd42-ad0a-5879-b307-cec67e919c4a
-- title:
--   Parabolic Element Block Form
-- statement:
--   Definitions and structural lemmas for Parabolic Element Block Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicElementBlockForm.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BCT ValuativeRel
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.ParabBlock
end GlobalTheory.CompanionTheory.ParabBlock


