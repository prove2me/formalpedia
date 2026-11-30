-- Prove2me | Definitions.hex_af.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NonemptyTensorQuotientEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NonemptyTensorQuotientEquiv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:15:12.216583+00:00
-- url     : https://prove2.me/theorems/afedfdef-0034-5ae0-a68f-d65a41ca45a0
-- title:
--   Nonempty Tensor Quotient Equiv
-- statement:
--   Definitions and structural lemmas for Nonempty Tensor Quotient Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/NonemptyTensorQuotientEquiv.lean

import Mathlib
import Definitions.hex_dc.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsPolynomialSubMem
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_a2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfPowLeOfPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
namespace GlobalTheory.QuotientBaseChange
open MvPowerSeries
end GlobalTheory.QuotientBaseChange


