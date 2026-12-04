-- Prove2me | Definitions.hex_cc.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormDiscreteValuationField
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormDiscreteValuationField
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:01:03.267167+00:00
-- url     : https://prove2.me/theorems/ccc84d1d-93f4-58be-a83b-2a9ac5d94ca9
-- title:
--   Smith Normal Form Discrete Valuation Field
-- statement:
--   Definitions and structural lemmas for Smith Normal Form Discrete Valuation Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormDiscreteValuationField.lean

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_aa.hex_66.Def_ReciprocityTheory_DualLattices_BlockOneMulMulBlockOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace GlobalTheory.SmithValued
variable (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))]
noncomputable def vNN : Valuation L NNReal :=
  (Valued.v : Valuation L (WithZero (Multiplicative ℤ))).map
    (WithZeroMulInt.toNNReal (e := 2) (by norm_num))
    (WithZeroMulInt.toNNReal_strictMono (e := 2) (by norm_num)).monotone
end GlobalTheory.SmithValued


