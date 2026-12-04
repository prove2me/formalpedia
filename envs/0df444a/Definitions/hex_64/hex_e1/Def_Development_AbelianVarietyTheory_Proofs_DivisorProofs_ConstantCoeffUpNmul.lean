-- Prove2me | Definitions.hex_64.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffUpNmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffUpNmul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:32:03.497601+00:00
-- url     : https://prove2.me/theorems/64e19d30-3fbd-54e2-833a-7941c152b04c
-- title:
--   Constant Coeff Up Nmul
-- statement:
--   Definitions and structural lemmas for Constant Coeff Up Nmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffUpNmul.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_39.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffNmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DefectComp
variable {R Q : Type} [CommRing R] [CommRing Q] [Algebra R Q] {d : ℕ}
end GlobalTheory.DefectComp


