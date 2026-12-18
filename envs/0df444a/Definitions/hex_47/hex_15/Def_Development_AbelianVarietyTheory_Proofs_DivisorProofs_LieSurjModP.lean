-- Prove2me | Definitions.hex_47.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSurjModP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSurjModP
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T03:26:36.626174+00:00
-- url     : https://prove2.me/theorems/471513f0-8bfb-58be-90ae-37df7cafb17b
-- title:
--   Lie Surj Mod P
-- statement:
--   Definitions and structural lemmas for Lie Surj Mod P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieSurjModP.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_38.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualEqSmulOfForallDvdStatement
import Definitions.hex_27.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsLieStatement
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLieExistsAdditiveEvalModPrimePowStatement
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveModPrimeEqQuasiLogarithmDefectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
namespace GlobalTheory.QLog
end GlobalTheory.QLog


