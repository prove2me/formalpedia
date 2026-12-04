-- Prove2me | Definitions.hex_e2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsElementaryDivisorsIntegralPreimageLattice
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsElementaryDivisorsIntegralPreimageLattice
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:37:40.865614+00:00
-- url     : https://prove2.me/theorems/e2b33bf5-55aa-5bd1-880f-e581062be0be
-- title:
--   Exists Elementary Divisors Integral Preimage Lattice
-- statement:
--   Definitions and structural lemmas for Exists Elementary Divisors Integral Preimage Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsElementaryDivisorsIntegralPreimageLattice.lean

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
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
namespace GlobalTheory.Hk3.IntWitt.ElemDiv
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.Hk3.IntWitt.ElemDiv
end


