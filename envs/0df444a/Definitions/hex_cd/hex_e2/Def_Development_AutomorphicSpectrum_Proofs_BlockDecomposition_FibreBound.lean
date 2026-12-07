-- Prove2me | Definitions.hex_cd.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:56.721323+00:00
-- url     : https://prove2.me/theorems/cde2a32b-2dcd-5e03-91b3-4e71463d84e8
-- title:
--   Fibre Bound
-- statement:
--   Definitions and structural lemmas for Fibre Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FibreBound.lean

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
namespace GlobalTheory.CompanionTheory.ParsC.Fib
def J : ℝ := ∫ w : ℂ, ((1 + ‖w‖) ^ 5)⁻¹
end GlobalTheory.CompanionTheory.ParsC.Fib


