-- Prove2me | Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorMemLowSpanSupVerma
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorMemLowSpanSupVerma
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:03:30.865132+00:00
-- url     : https://prove2.me/theorems/4e0bc014-8c7f-517e-b428-9db33734289d
-- title:
--   Weight Vector Mem Low Span Sup Verma
-- statement:
--   Definitions and structural lemmas for Weight Vector Mem Low Span Sup Verma, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorMemLowSpanSupVerma.lean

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
namespace Verma
def lowPart (m : Fin n × Fin n →₀ ℕ) : Fin n × Fin n →₀ ℕ := m.filter fun a => IsLower a
end Verma
end GlobalTheory.CompanionTheory.PresRho


