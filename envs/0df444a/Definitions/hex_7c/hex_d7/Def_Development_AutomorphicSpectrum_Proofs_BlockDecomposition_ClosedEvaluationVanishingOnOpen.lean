-- Prove2me | Definitions.hex_7c.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationVanishingOnOpen
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationVanishingOnOpen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:18:37.856064+00:00
-- url     : https://prove2.me/theorems/7cd7e35c-6081-57c9-b147-4c915461da64
-- title:
--   Closed Evaluation Vanishing On Open
-- statement:
--   Definitions and structural lemmas for Closed Evaluation Vanishing On Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationVanishingOnOpen.lean

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.BZPhiPG.Off
variable {k : Type} [Field k]
end GlobalTheory.CompanionTheory.BZPhiPG.Off
end


