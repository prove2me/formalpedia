-- Prove2me | Definitions.hex_13.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionBaseChangePlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionBaseChangePlacesStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:59:17.392139+00:00
-- url     : https://prove2.me/theorems/13f9d8f0-44ab-51d7-861d-1b1613ee93e8
-- title:
--   Completion Base Change Places Statement
-- statement:
--   Definitions and structural lemmas for Completion Base Change Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompletionBaseChangePlacesStatement.lean

import Mathlib
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionBaseChangePlaces
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


