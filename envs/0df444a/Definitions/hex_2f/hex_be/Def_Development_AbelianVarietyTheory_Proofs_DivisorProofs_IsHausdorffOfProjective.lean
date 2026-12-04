-- Prove2me | Definitions.hex_2f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHausdorffOfProjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHausdorffOfProjective
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:29:26.956156+00:00
-- url     : https://prove2.me/theorems/2fbe896c-8342-55bf-93a0-f8b3c72f9773
-- title:
--   Is Hausdorff Of Projective
-- statement:
--   Definitions and structural lemmas for Is Hausdorff Of Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHausdorffOfProjective.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
namespace GlobalTheory.CEval
end GlobalTheory.CEval
namespace GlobalTheory.QLog.Chart
open GlobalTheory.CEval
variable {p : ℕ} {O : Type} [CommRing O] [IsHausdorff (Ideal.span {(p : O)}) O]
  {G : PDivGroup p O} {d : ℕ} (c : Chart G d)
end GlobalTheory.QLog.Chart
namespace GlobalTheory.QLog.Chart
end GlobalTheory.QLog.Chart


