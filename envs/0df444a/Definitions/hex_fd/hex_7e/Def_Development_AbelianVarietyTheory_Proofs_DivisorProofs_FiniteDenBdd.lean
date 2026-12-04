-- Prove2me | Definitions.hex_fd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDenBdd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDenBdd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:25:59.009938+00:00
-- url     : https://prove2.me/theorems/fd7e3d6e-7e26-5ba5-b213-397c41a51cd9
-- title:
--   Finite Den Bdd
-- statement:
--   Definitions and structural lemmas for Finite Den Bdd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDenBdd.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairValueLinear
import Definitions.hex_a9.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishOfTrivialFlags
import Definitions.hex_67.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalCharacterIdealPowers
import Definitions.hex_28.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalIdealFrobeniusProduct
import Definitions.hex_c1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactRationalBoundedDenominators
import Definitions.hex_3a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularElementsBoundedPadic
import Definitions.hex_b4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCoordinatesPPowerDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
namespace GlobalTheory.FinFix
end GlobalTheory.FinFix


