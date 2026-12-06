-- Prove2me | Definitions.hex_9a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqMulMatIntOrbO
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqMulMatIntOrbO
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:47:53.382955+00:00
-- url     : https://prove2.me/theorems/9a6b6150-b7f0-5719-8140-797fea77d3a3
-- title:
--   Exists Eq Mul Mat Int Orb O
-- statement:
--   Definitions and structural lemmas for Exists Eq Mul Mat Int Orb O, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqMulMatIntOrbO.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_ed.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatIntIndicatorNeZero
import Definitions.hex_d0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenIntegrabilityFullRankOrbit
import Definitions.hex_b0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbit
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
namespace GlobalTheory.FullRankCoinv.LeftScale
end GlobalTheory.FullRankCoinv.LeftScale


