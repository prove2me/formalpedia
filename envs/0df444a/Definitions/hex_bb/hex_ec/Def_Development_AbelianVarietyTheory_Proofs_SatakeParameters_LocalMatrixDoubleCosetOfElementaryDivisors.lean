-- Prove2me | Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:51:09.062647+00:00
-- url     : https://prove2.me/theorems/bbec829c-293c-5877-af6f-b7825c911953
-- title:
--   Local Matrix Double Coset Of Elementary Divisors
-- statement:
--   Definitions and structural lemmas for Local Matrix Double Coset Of Elementary Divisors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalMatrixDoubleCosetOfElementaryDivisors.lean

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_c4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralFiniteAdelesTensorIffLocalOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
namespace GlobalTheory.PlaceDiv
section Abstract
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (O : Subring R)
end Abstract
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.PlaceDiv


