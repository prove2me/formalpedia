-- Prove2me | Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmithNormalFormGeneratorsExactOrders
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmithNormalFormGeneratorsExactOrders
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:07:08.907637+00:00
-- url     : https://prove2.me/theorems/5d855664-8561-5814-9757-195092e25846
-- title:
--   Exists Smith Normal Form Generators Exact Orders
-- statement:
--   Definitions and structural lemmas for Exists Smith Normal Form Generators Exact Orders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSmithNormalFormGeneratorsExactOrders.lean

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace GlobalTheory.Hk3.SnfGen
open GlobalTheory.Hk3.Smith
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.Hk3.SnfGen


