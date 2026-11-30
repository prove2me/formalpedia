-- Prove2me | Definitions.hex_46.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleLoweringPowMemIdeal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleLoweringPowMemIdeal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:03:28.75313+00:00
-- url     : https://prove2.me/theorems/466a41dd-a8e7-54c3-b04b-74e7984cbea2
-- title:
--   Simple Lowering Pow Mem Ideal
-- statement:
--   Definitions and structural lemmas for Simple Lowering Pow Mem Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleLoweringPowMemIdeal.lean

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
namespace GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}
def adL (F u : U n) : U n := F * u - u * F
end GlobalTheory.CompanionTheory.PresRho


