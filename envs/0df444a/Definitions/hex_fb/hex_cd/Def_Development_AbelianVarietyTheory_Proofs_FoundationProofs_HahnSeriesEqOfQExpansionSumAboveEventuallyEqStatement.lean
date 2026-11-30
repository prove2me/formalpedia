-- Prove2me | Definitions.hex_fb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesEqOfQExpansionSumAboveEventuallyEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesEqOfQExpansionSumAboveEventuallyEqStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:34:08.260333+00:00
-- url     : https://prove2.me/theorems/fbcd5a9c-a744-4a10-896d-430ccd2f2f91
-- title:
--   Hahn Series Eq Of QExpansion Sum Above Eventually Eq Statement
-- statement:
--   Definitions and structural lemmas for Hahn Series Eq Of QExpansion Sum Above Eventually Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesEqOfQExpansionSumAboveEventuallyEqStatement.lean

import Mathlib
import Definitions.hex_5e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesEqOfQExpansionSumAboveEventuallyEq
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)


