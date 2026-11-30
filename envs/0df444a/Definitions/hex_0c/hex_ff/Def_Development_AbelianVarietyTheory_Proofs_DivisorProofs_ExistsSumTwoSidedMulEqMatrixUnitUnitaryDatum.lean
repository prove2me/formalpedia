-- Prove2me | Definitions.hex_0c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSumTwoSidedMulEqMatrixUnitUnitaryDatum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSumTwoSidedMulEqMatrixUnitUnitaryDatum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:05:00.260133+00:00
-- url     : https://prove2.me/theorems/0cff99ef-fae9-5662-99ab-4a1caf120b38
-- title:
--   Exists Sum Two Sided Mul Eq Matrix Unit Unitary Datum
-- statement:
--   Definitions and structural lemmas for Exists Sum Two Sided Mul Eq Matrix Unit Unitary Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSumTwoSidedMulEqMatrixUnitUnitaryDatum.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
namespace GlobalTheory
section DensityCentralizer
variable {F C : Type} [Field F] [Ring C] [Algebra F C] [FiniteDimensional F C]
  [Algebra.IsCentral F C] [IsSimpleRing C]
end DensityCentralizer
end GlobalTheory


