-- Prove2me | Definitions.hex_7e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLieRightActionRealCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLieRightActionRealCoordinates
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:19:47.130394+00:00
-- url     : https://prove2.me/theorems/7eda789a-5022-5a99-b5a5-f9900af75e52
-- title:
--   Exists Symplectic Lie Right Action Real Coordinates
-- statement:
--   Definitions and structural lemmas for Exists Symplectic Lie Right Action Real Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLieRightActionRealCoordinates.lean

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_b8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLieOfIndefiniteUnitaryLieRightAc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
open GlobalTheory.HoweD
namespace GlobalTheory.HoweD.SpLieD
open Matrix GlobalTheory.RealLift.SpLie
end GlobalTheory.HoweD.SpLieD


