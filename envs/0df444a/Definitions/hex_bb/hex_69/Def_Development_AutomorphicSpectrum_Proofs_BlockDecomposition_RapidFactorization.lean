-- Prove2me | Definitions.hex_bb.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RapidFactorization
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RapidFactorization
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:18:09.380056+00:00
-- url     : https://prove2.me/theorems/bb697d1a-4671-5b3a-a6eb-333710479181
-- title:
--   Rapid Factorization
-- statement:
--   Definitions and structural lemmas for Rapid Factorization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RapidFactorization.lean

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ZeroAtInfty
namespace GlobalTheory.CompanionTheory.KerFc
def phaseRoot (z : ℂ) : ℂ := z / ((Real.sqrt ‖z‖ : ℝ) : ℂ)
end GlobalTheory.CompanionTheory.KerFc


