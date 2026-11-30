-- Prove2me | Definitions.hex_f2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiSumEqCharSumAgainstCuspForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiSumEqCharSumAgainstCuspForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:48:42.30845+00:00
-- url     : https://prove2.me/theorems/f204b51a-8092-5fea-8192-d949df48d781
-- title:
--   Psi Sum Eq Char Sum Against Cusp Form
-- statement:
--   Definitions and structural lemmas for Psi Sum Eq Char Sum Against Cusp Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiSumEqCharSumAgainstCuspForm.lean

import Mathlib
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical


