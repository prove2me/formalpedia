-- Prove2me | Definitions.hex_9e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHahnSeriesInvConverges
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHahnSeriesInvConverges
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:52:58.347335+00:00
-- url     : https://prove2.me/theorems/9e6b5b3c-5935-45ff-abd0-3430ab332b0b
-- title:
--   Fn Hahn Series Inv Converges
-- statement:
--   Definitions and structural lemmas for Fn Hahn Series Inv Converges, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FnHahnSeriesInvConverges.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_d2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesAsRatHahnSeriesFractionalQStatement
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHasSumReindexNat
import Definitions.hex_5e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumPowerSeriesInvOfConvergentStatement
import Definitions.hex_e8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCommonDenominatorEqMonomialMulPowerSerStatement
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
namespace GlobalTheory
end GlobalTheory


