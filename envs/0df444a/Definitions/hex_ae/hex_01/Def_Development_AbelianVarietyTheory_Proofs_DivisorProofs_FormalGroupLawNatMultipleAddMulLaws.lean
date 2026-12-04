-- Prove2me | Definitions.hex_ae.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawNatMultipleAddMulLaws
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawNatMultipleAddMulLaws
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:19:36.897687+00:00
-- url     : https://prove2.me/theorems/ae01cdc3-c5cd-5345-9da3-79c1d986d87d
-- title:
--   Formal Group Law Nat Multiple Add Mul Laws
-- statement:
--   Definitions and structural lemmas for Formal Group Law Nat Multiple Add Mul Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawNatMultipleAddMulLaws.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_cf.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawPointsCommMonoidSubstHomStatement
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
namespace GlobalTheory.NMul
variable {R : Type} [CommRing R] {d : ℕ}
end GlobalTheory.NMul


