-- Prove2me | Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:14:12.964235+00:00
-- url     : https://prove2.me/theorems/4b13ced3-5932-5655-880c-17d105ed3bc8
-- title:
--   Padic Continuous Evaluation Exists Unique Subst Natura
-- statement:
--   Definitions and structural lemmas for Padic Continuous Evaluation Exists Unique Subst Natura, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousEvaluationExistsUniqueSubstNatura.lean

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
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
namespace GlobalTheory.CEval
section Adic
variable {A : Type} [CommRing A] (p : ℕ)
end Adic
section Ext
variable {σ R A : Type} [Fintype σ] [CommRing R] [CommRing A]
end Ext
section Exist
variable {σ R A : Type} [Fintype σ] [CommRing R] [CommRing A] [Algebra R A]
end Exist
end GlobalTheory.CEval


