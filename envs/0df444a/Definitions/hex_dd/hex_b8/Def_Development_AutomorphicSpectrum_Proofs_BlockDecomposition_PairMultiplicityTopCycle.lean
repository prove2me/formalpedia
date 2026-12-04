-- Prove2me | Definitions.hex_dd.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityTopCycle
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityTopCycle
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:07.896857+00:00
-- url     : https://prove2.me/theorems/ddb8b653-9d58-546c-a198-a3cece47b15f
-- title:
--   Pair Multiplicity Top Cycle
-- statement:
--   Definitions and structural lemmas for Pair Multiplicity Top Cycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairMultiplicityTopCycle.lean

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.PairMult
noncomputable section
open Finset
open CompanionTheory.D.LK (Pos)
namespace GlobalTheory.CompanionTheory.PairMult.TopCycQ
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
end GlobalTheory.CompanionTheory.PairMult.TopCycQ


