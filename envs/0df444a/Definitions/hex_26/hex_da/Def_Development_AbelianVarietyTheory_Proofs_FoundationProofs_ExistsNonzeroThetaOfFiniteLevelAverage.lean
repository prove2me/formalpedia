-- Prove2me | Definitions.hex_26.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNonzeroThetaOfFiniteLevelAverage
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNonzeroThetaOfFiniteLevelAverage
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:36:38.135281+00:00
-- url     : https://prove2.me/theorems/26da3dfe-d449-4af8-a5be-eef2b7a5acb4
-- title:
--   Exists Nonzero Theta Of Finite Level Average
-- statement:
--   Definitions and structural lemmas for Exists Nonzero Theta Of Finite Level Average, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNonzeroThetaOfFiniteLevelAverage.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.GalTheta.Avg
variable (D : D7) (T : Tor D) {N N' : ℕ}
def W (x : VC D N N') (G : VC D N N' → ℂ) : VC D N N' → ℂ := fun z => al D T x * U D T x G z
end GlobalTheory.GalTheta.Avg
namespace GlobalTheory.GalTheta
open Avg
end GlobalTheory.GalTheta


