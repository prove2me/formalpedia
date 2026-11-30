-- Prove2me | Definitions.hex_45.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPermNormalizedMinors
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPermNormalizedMinors
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:38:32.53427+00:00
-- url     : https://prove2.me/theorems/45f49cd1-e5a6-4e04-bcfa-36818dd8ab13
-- title:
--   Exists Perm Normalized Minors
-- statement:
--   Definitions and structural lemmas for Exists Perm Normalized Minors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPermNormalizedMinors.lean

import Mathlib
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
def castEmb {m n : ℕ} (h : m ≤ n) : Fin m ↪ Fin n := ⟨Fin.castLE h, Fin.castLE_injective h⟩
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell


