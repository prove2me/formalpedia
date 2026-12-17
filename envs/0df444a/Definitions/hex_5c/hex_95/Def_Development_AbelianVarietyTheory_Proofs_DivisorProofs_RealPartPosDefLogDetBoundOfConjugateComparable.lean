-- Prove2me | Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPartPosDefLogDetBoundOfConjugateComparable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPartPosDefLogDetBoundOfConjugateComparable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:12:38.012488+00:00
-- url     : https://prove2.me/theorems/5c958836-ed0e-58a3-a019-fd287d9d735f
-- title:
--   Real Part Pos Def Log Det Bound Of Conjugate Comparable
-- statement:
--   Definitions and structural lemmas for Real Part Pos Def Log Det Bound Of Conjugate Comparable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealPartPosDefLogDetBoundOfConjugateComparable.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_df.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReLePowMulDetReStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
namespace GlobalTheory.RealPartDet
open Matrix
end GlobalTheory.RealPartDet


