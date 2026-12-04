-- Prove2me | Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstEqAddOfCob1EqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstEqAddOfCob1EqZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:33:00.681944+00:00
-- url     : https://prove2.me/theorems/1d09ef7e-a20a-5f46-a4b5-f59286910ee0
-- title:
--   Subst Eq Add Of Cob1 Eq Zero
-- statement:
--   Definitions and structural lemmas for Subst Eq Add Of Cob1 Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstEqAddOfCob1EqZero.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_a9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvSubstNatMultiplePrimePowConstantStatement
import Definitions.hex_c9.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfForallInvariantDifferentialDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LieZero
variable {R : Type} [CommRing R] {d : ℕ}
end GlobalTheory.LieZero


