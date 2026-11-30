-- Prove2me | Definitions.hex_33.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompletedTensorMatrixSplitSemilocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompletedTensorMatrixSplitSemilocal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T21:05:51.921149+00:00
-- url     : https://prove2.me/theorems/33a3f048-9eed-57d0-88bd-b2c4386888c3
-- title:
--   Eventually Completed Tensor Matrix Split Semilocal
-- statement:
--   Definitions and structural lemmas for Eventually Completed Tensor Matrix Split Semilocal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyCompletedTensorMatrixSplitSemilocal.lean

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_89.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralMatrixUnitsAtPlacesStatement
import Definitions.hex_e6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixUnitsGiveMatrixAlgebraIso
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfMonicAevalPowersLinearIndependentStatement
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralLocalCenterFiniteMaximalIdealsStatement
import Definitions.hex_bd.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowersLinearIndependentOverLocalTensorCenterStatement
import Definitions.hex_8c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTensorCenterInclusionInjectiveCentralFinranStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.OrbFinAf
end GlobalTheory.OrbFinAf


